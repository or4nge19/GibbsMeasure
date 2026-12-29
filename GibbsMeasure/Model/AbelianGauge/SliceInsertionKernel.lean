/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceRealisationKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferReflection

/-!
# Regularised insertion kernels on the slice quotient

The local insertion modes and the slice realisation have the same gauge action. Scalar
normalisation and phase migration identify the transfer kernel of each regularised normal-form
term, retaining the spatial background, temporal phases, and both magnetic multipliers.
Localisation and absolutely summable periodisation preserve finite sums. The transfer operator
of a finite regularised normal form is the sum of translated, gauge-projected magnetic sandwiches
(`transferOp_sliceInsIntegrand_sum_regularizedKernel`). The complete operator identification for
every local Weyl element remains the C10-MT item in `Divergences.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell ExteriorAlgebra Complex
open scoped ENNReal RealInnerProductSpace

namespace AbelianGauge


/-- The unfolded sector representative is a local lift in every degree on cells missed by
the section cocycles. The phase and curvature identities follow from the sector splitting. -/
theorem isLiftOn_sectorRep {ι : Type*} [LinearOrder ι] [Fintype ι]
    {k : ℕ} {m : ι → ℕ} [∀ i, NeZero (m i)]
    (sec : (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps m) (k + 1))
    (hsec : ∀ w, periods 0 ((sec w : cocycles ℤ (torusSteps m) (k + 1)) :
      CubicalCell (∀ i, ZMod (m i)) ι (k + 1) → ℤ) = w)
    {B₁ : Set (CubicalCell (ι → ℤ) ι k)}
    {B₂ : Set (CubicalCell (ι → ℤ) ι (k + 1))}
    (hzero : ∀ w, ∀ σ ∈ B₂, ((sec w : cocycles ℤ (torusSteps m) (k + 1)) :
      CubicalCell (∀ i, ZMod (m i)) ι (k + 1) → ℤ)
        ⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ = 0)
    {r : ℝ} (c : Configuration (torusSteps m) r k) :
    IsLiftOn (Fintype.linearCombination ℤ (torusSteps m)) c B₁ B₂
      (fun b ↦ sectorRep r sec hsec c
        ⟨Fintype.linearCombination ℤ (torusSteps m) b.site, b.dirs⟩) := by
  have hφ (x : ι → ℤ) (i : ι) :
      Fintype.linearCombination ℤ (torusSteps m) (x + Pi.single i 1) =
        Fintype.linearCombination ℤ (torusSteps m) x + torusSteps m i := by
    simp only [map_add, Fintype.linearCombination_apply_single, one_smul]
  have hc := (sectorEquiv sec hsec).apply_symm_apply c
  rw [sectorEquiv_symm_eq_sectorRep, sectorEquiv_apply_mk] at hc
  refine ⟨fun b _ ↦ ?_, fun σ hσ ↦ ?_⟩
  · conv_rhs => rw [← hc, phase_mk]
  · rw [coboundary_comp hφ]
    have hF := congrFun (fieldStrength_sectorEquiv (r := r) sec hsec
      (periods 0 ((boxRep (torusSteps m) r k c).2 :
        CubicalCell (∀ i, ZMod (m i)) ι (k + 1) → ℤ)) (sectorRep r sec hsec c))
      ⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩
    rw [sectorEquiv_apply_mk, hc] at hF
    simpa only [Pi.add_apply, hzero _ σ hσ, Int.cast_zero, mul_zero, add_zero] using hF.symm

/-- The flux section supported at a free top cell constructs the local lift. In a two
dimensional spatial slice this is the free-column choice of the plaquette `σ₀` in
[LP1, proof of prop:diag-coordinate-insertions]. -/
theorem isLiftOn_sectorRep_cellSection {ι : Type*} [LinearOrder ι] [Fintype ι]
    {k : ℕ} {m : ι → ℕ} [∀ i, NeZero (m i)]
    (hι : Fintype.card ι = k + 1) (σ₀ : CubicalCell (∀ i, ZMod (m i)) ι (k + 1))
    {B₁ : Set (CubicalCell (ι → ℤ) ι k)}
    {B₂ : Set (CubicalCell (ι → ℤ) ι (k + 1))}
    (hfree : ∀ σ ∈ B₂,
      (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
        CubicalCell (∀ i, ZMod (m i)) ι (k + 1)) ≠ σ₀)
    {r : ℝ} (c : Configuration (torusSteps m) r k) :
    IsLiftOn (Fintype.linearCombination ℤ (torusSteps m)) c B₁ B₂
      (fun b ↦ sectorRep r (cellSection m hι σ₀) (periods_cellSection hι σ₀) c
        ⟨Fintype.linearCombination ℤ (torusSteps m) b.site, b.dirs⟩) :=
  isLiftOn_sectorRep (cellSection m hι σ₀) (periods_cellSection hι σ₀)
    (fun w σ hσ ↦ cellSection_apply_of_ne hι (hfree σ hσ) w) c

/-- The free spatial plaquette constructs the measurable slab lifts, their phases and
curvatures, simultaneously for every time and every spatial flux sector. -/
theorem sectorRep_cellSection_add_configurationSlice_isLift
    {T : Type*} [AddCommGroup T] {τ : T} {m : Fin 2 → ℕ} [∀ i, NeZero (m i)]
    {r : ℝ} (hr : r ≠ 0)
    {β₀ : Configuration (timeSteps τ (torusSteps m)) r 1}
    (hβ₀ : fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0) (t : T)
    (σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2)
    {H : Set (CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2)} (hfree : σ₀ ∉ H) :
    let sec := cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
    let hsec := periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
    let Ā := fun x ↦ sectorRep r sec hsec
      (x + configurationSlice τ (torusSteps m) r 1 t β₀)
    Measurable Ā ∧
      (∀ x b, (Ā x b : AddCircle r) =
        phase (torusSteps m) r 1 (x + configurationSlice τ (torusSteps m) r 1 t β₀) b) ∧
      ∀ x, ∀ σ ∈ H, coboundary (torusSteps m) 1 (Ā x) σ =
        fieldStrength (torusSteps m) r 1 x σ := by
  intro sec hsec Ā
  refine sectorRep_add_configurationSlice_isLift (τ := τ) sec hsec hr hβ₀ t ?_
  intro w σ hσ
  exact cellSection_apply_of_ne (n := m) (σ₀ := σ₀) (σ := σ)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (fun h ↦ hfree (h ▸ hσ)) w

/-- Multiplication by a function of the quotient commutes with complex periodisation.
This is `QuotientAddGroup.automorphize_smul_left` on the zero-flux summand. -/
theorem cfibreDensity_mul_realShift {X ι : Type*} [AddCommGroup X] [Fintype X]
    [LinearOrder ι] [Fintype ι] (e : ι → X) (r : ℝ) (k : ℕ) (ψ : Configuration e r k → ℂ)
    (h : (CubicalCell X ι k → ℝ) → ℂ) :
    cfibreDensity e r k (fun A ↦ ψ (realShift e r k A) * h A) =
      fun c ↦ ψ c * cfibreDensity e r k h c := by
  classical
  unfold cfibreDensity
  have hf : (fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      if p.2 = 0 then ψ (realShift e r k p.1) * h p.1 else 0) =
      (ψ ∘ (QuotientAddGroup.mk' (integerShift e r k).range)) •
        (fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
        if p.2 = 0 then h p.1 else 0) := by
    funext p
    obtain ⟨A, z⟩ := p
    change (if z = 0 then ψ (realShift e r k A) * h A else 0) =
      ψ ((A, z) : Configuration e r k) * (if z = 0 then h A else 0)
    by_cases hz : z = 0
    · subst z
      simp only [realShift_apply, ↓reduceIte]
    · simp only [hz, ↓reduceIte, mul_zero]
  rw [hf]
  exact QuotientAddGroup.automorphize_smul_left
    (fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      if p.2 = 0 then h p.1 else 0) ψ


/-- Complex periodisation preserves finite sums when each fibre is absolutely summable.
For regularised densities its norm-fibre hypothesis is supplied by
`exists_fibreDensity_norm_sliceRegularizedDensity_le`. -/
theorem cfibreDensity_finsetSum {X ι J : Type*} [AddCommGroup X] [Fintype X]
    [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ} {k : ℕ} (hr : r ≠ 0)
    (s : Finset J) (h : J → (CubicalCell X ι k → ℝ) → ℂ)
    (hfin : ∀ j ∈ s, ∀ c, fibreDensity e r k (fun A ↦ ‖h j A‖ₑ) c ≠ ∞) :
    cfibreDensity e r k (fun A ↦ ∑ j ∈ s, h j A) =
      fun c ↦ ∑ j ∈ s, cfibreDensity e r k (h j) c := by
  classical
  funext c
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    simp only [cfibreDensity_mk hr]
    have hs (j : J) (hj : j ∈ s) : Summable fun n : CubicalCell X ι k → ℤ ↦
        if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          h j (fun b ↦ A b + r * n b) else 0 := by
      apply Summable.of_norm
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      have hf := hfin j hj ((A, z) : Configuration e r k)
      rw [fibreDensity_mk hr] at hf
      simpa only [apply_ite, enorm_zero] using hf
    calc _ = ∑' n : CubicalCell X ι k → ℤ, ∑ j ∈ s,
        if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          h j (fun b ↦ A b + r * n b) else 0 := by
            apply tsum_congr
            intro n
            split_ifs <;> simp
      _ = _ := Summable.tsum_finsetSum hs


open scoped Classical in
/-- Removing the normalized one-link Gaussians on one side of a partition leaves normalized
heat on its complement and the full power of `√(2π)`. This is the normalization in the
insertion-to-realisation kernel identification. -/
theorem exp_mul_inv_prod_gaussianPDFReal_eq_kernel_compl
    {X ι S S' : Type*} [Fintype X] [Fintype ι] [Fintype S] [Fintype S'] {k : ℕ}
    (s : S → CubicalCell X ι k) (s' : S' → CubicalCell X ι k)
    (hs : Function.Bijective (Sum.elim s s')) (E : CubicalCell X ι k → ℝ) :
    (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
        (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s σ)))⁻¹ : ℝ) : ℂ) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
          (fun σ ↦ E (s' σ)) := by
  classical
  have hp : (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (E b)) =
      (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s σ))) *
        ∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s' σ)) := by
    simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using
      (hs.prod_comp (fun b ↦ ProbabilityTheory.gaussianPDFReal 0 1 (E b))).symm
  have he : Real.exp (-(∑ b, E b ^ 2) / 2) =
      √(2 * Real.pi) ^ Fintype.card (CubicalCell X ι k) *
        ∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (E b) := by
    simpa only [Pi.zero_apply, add_zero] using exp_neg_sum_sq_add_eq (0 : CubicalCell X ι k → ℝ) E
  have hn : (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s σ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun σ _ ↦
      (ProbabilityTheory.gaussianPDFReal_pos 0 1 (E (s σ)) one_ne_zero).ne'
  have hreal : Real.exp (-(∑ b, E b ^ 2) / 2) *
      (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s σ)))⁻¹ =
      √(2 * Real.pi) ^ Fintype.card (CubicalCell X ι k) *
        ∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s' σ)) := by
    rw [he, hp]
    field_simp [hn]
  simpa only [Matrix.gaussianKernel_half_one, ← Complex.ofReal_mul] using
    congrArg Complex.ofReal hreal

/-- At the negative electric difference the two Bloch factors are precisely the curvature
character on all links. The heat parameters and the Gaussian symbol remain arbitrary. -/
theorem sliceRegularizedDensity_neg_eq
    {X ι S S' : Type*} [Fintype X] [Fintype ι] [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] {k : ℕ} (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι k) (s' : S' → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (t' : ℝ) (β E : CubicalCell X ι k → ℝ) :
    sliceRegularizedDensity φ s s' t Q lam a δ
        (-(2 * Real.pi)⁻¹ • linkRead k s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) t'
        (-(2 * Real.pi)⁻¹ • linkRead k s' (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (-E) =
      cexp ((∑ b, β b * E b : ℝ) * I) *
        Lp.regularizedDensity t Q lam a δ
          (-linkRead k s (fun b ↦ E ⟨φ b.site, b.dirs⟩)) *
        Matrix.gaussianKernel (t' • 1) 0
          (linkRead k s' (fun b ↦ E ⟨φ b.site, b.dirs⟩)).ofLp := by
  have hsum :
      inner ℝ (linkRead k s fun b ↦ β ⟨φ b.site, b.dirs⟩)
          (linkRead k s fun b ↦ E ⟨φ b.site, b.dirs⟩) +
        inner ℝ (linkRead k s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
          (linkRead k s' fun b ↦ E ⟨φ b.site, b.dirs⟩) = ∑ b, β b * E b := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ σ, E ⟨φ (s σ).site, (s σ).dirs⟩ * β ⟨φ (s σ).site, (s σ).dirs⟩) +
      (∑ σ, E ⟨φ (s' σ).site, (s' σ).dirs⟩ * β ⟨φ (s' σ).site, (s' σ).dirs⟩) = _
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_comm] using
      hg.sum_comp (fun b ↦ β b * E b)
  simp only [sliceRegularizedDensity, show
    (fun b : CubicalCell (ι → ℤ) ι k ↦ (-E) ⟨φ b.site, b.dirs⟩) =
      -(fun b ↦ E ⟨φ b.site, b.dirs⟩) from rfl, map_neg, neg_neg]
  have hc := Lp.fourierChar_neg_inv_twoPi
    (linkRead k s fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (-linkRead k s fun b ↦ E ⟨φ b.site, b.dirs⟩)
  have hc' := Lp.fourierChar_neg_inv_twoPi
    (linkRead k s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (-linkRead k s' fun b ↦ E ⟨φ b.site, b.dirs⟩)
  rw [real_inner_comm] at hc hc'
  simp only [smul_neg, ← neg_smul, neg_neg] at hc hc'
  rw [hc, hc', mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, ← ofReal_add, hsum]
  ring



variable {n : ℕ} {J spin S : Type*} [Fintype J] [Fintype spin] [Fintype S]
  [LinearOrder (J × Fin 2 × spin)]

/-- The crossing-mode Fock weight is the existing local gauge unitary, on the same modes
with their printed charges and sites. -/
theorem fockGauge_eq_toEuclideanCLM_fockWeight_modePhase (q : ℝ)
    (yJ : J → Fin n → ℤ) (a : (Fin n → ℤ) → ℝ) :
    fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
        (fun v ↦ a (vertexEquiv.symm v)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight (modePhase q (siteEval yJ) a)) := by
  unfold fockGauge
  apply congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ))
  unfold fockWeight
  apply congrArg Matrix.diagonal
  funext A
  simp only [fockGaugePhase, modePhase, siteEval, LinearMap.toAddMonoidHom_coe,
    LinearMap.funLeft_apply, Equiv.symm_apply_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype J] [Fintype spin] [Fintype S] [LinearOrder (J × Fin 2 × spin)] in
/-- Reading the lattice coboundary on the insertion links is the insertion's link gradient. -/
theorem linkCoboundary_linkEquiv (L : S → (Fin n → ℤ) × Fin n)
    (a : (Fin n → ℤ) → ℝ) :
    linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))
        (fun v ↦ a (vertexEquiv.symm v)) =
      WithLp.toLp 2 (linkGradient L a) := by
  ext σ
  change coboundary (fun i : Fin n ↦ Pi.single i 1) 0
    (fun v ↦ a (vertexEquiv.symm v)) (linkEquiv (L σ)) =
      a ((L σ).1 + Pi.single (L σ).2 1) - a (L σ).1
  rw [coboundary_zero_apply]
  rfl


/-- The regularised insertion kernel satisfies the source gauge covariance because its
Fock coefficient has the local gauge grade. The kernel is the native `regularizedKernel`,
written as a matrix by the existing Euclidean matrix equivalence. -/
theorem regularizedKernel_linkGradient_mul_fockWeight_modePhase [DecidableEq S]
    {q : ℝ} {yJ : J → Fin n → ℤ} {L : S → (Fin n → ℤ) × Fin n}
    {δ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    (hΥ : Υ ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (c : ℂ)
    (x y : EuclideanSpace ℝ S) (a : (Fin n → ℤ) → ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (Lp.regularizedKernel t Q lam c δ Υ
          (x + WithLp.toLp 2 (linkGradient L a))
          (y + WithLp.toLp 2 (linkGradient L a))) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel t Q lam c δ Υ x y) := by
  have h := Lp.regularizedKernel_mul_gauge hΥ t Q lam c x y
    (fun v ↦ a (vertexEquiv.symm v))
  simp only [LinearMap.toAddMonoidHom_coe, linkCoboundary_linkEquiv,
    fockGauge_eq_toEuclideanCLM_fockWeight_modePhase] at h
  simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using
    congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm h



section Parity

variable [DecidableEq S]

omit [Fintype J] [Fintype spin] [LinearOrder (J × Fin 2 × spin)] in
/-- The constant gauge rotation by π acts as minus one on every crossing mode. -/
theorem modePhase_pi_div {q : ℝ} (hq : q ≠ 0) (yJ : J → Fin n → ℤ)
    (m : J × Fin 2 × spin) :
    modePhase q (siteEval yJ) (fun _ ↦ Real.pi / q) m = -1 := by
  simp only [modePhase, siteEval, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply]
  have h : q * (modeCharge m : ℝ) * (Real.pi / q) = Real.pi * modeCharge m := by
    field_simp
  rw [h]
  unfold modeCharge
  split_ifs
  · simp only [Int.cast_one, mul_one]
    rw [mul_comm, Complex.exp_pi_mul_I]
  · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, ofReal_neg]
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]
    norm_num

omit [DecidableEq S] in
/-- Constant gauge rotations force a graded local Fock coefficient to preserve parity. -/
theorem even_of_mem_gaugeGrading_modeCharge {q : ℝ} (hq : q ≠ 0)
    {yJ : J → Fin n → ℤ} {L : S → (Fin n → ℤ) × Fin n} {δ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    (hM : Υ ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (A B : Finset (J × Fin 2 × spin)) (hAB : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Υ A B ≠ 0) :
    Even (A.card + B.card) := by
  have h := hM (fun v ↦ (fun _ ↦ Real.pi / q) (vertexEquiv.symm v))
  have hd : linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))
      (fun v ↦ (fun _ ↦ Real.pi / q) (vertexEquiv.symm v)) = 0 := by
    refine (linkCoboundary_linkEquiv L (fun _ ↦ Real.pi / q)).trans ?_
    ext σ
    simp [linkGradient]
  have hg := fockGauge_eq_toEuclideanCLM_fockWeight_modePhase (spin := spin) q yJ
    (fun _ ↦ Real.pi / q)
  simp only [LinearMap.toAddMonoidHom_coe, hd, inner_zero_right, ofReal_zero,
    zero_mul, Complex.exp_zero, one_smul, hg] at h
  have he := congrArg (fun U ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm U A B) h
  simp only [map_mul, StarAlgEquiv.symm_apply_apply, fockWeight, Matrix.diagonal_mul,
    Matrix.mul_diagonal, modePhase_pi_div hq yJ, Finset.prod_const] at he
  have hp : (-1 : ℂ) ^ A.card = (-1 : ℂ) ^ B.card :=
    mul_right_cancel₀ hAB (by simpa only [mul_comm] using he)
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1
  rw [pow_add, hp, ← pow_add, ← two_mul]
  exact (even_two_mul B.card).neg_one_pow

/-- A regularized local term has entries only between crossing states of equal parity.
This discharges the parity premise of the insertion trace from its actual gauge grade. -/
theorem regularizedKernel_even {q : ℝ} (hq : q ≠ 0) {yJ : J → Fin n → ℤ}
    {L : S → (Fin n → ℤ) × Fin n} {δ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    (hΥ : Υ ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (c : ℂ)
    (x y : EuclideanSpace ℝ S) (A B : Finset (J × Fin 2 × spin))
    (hAB : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam c δ Υ x y) A B ≠ 0) : Even (A.card + B.card) := by
  apply even_of_mem_gaugeGrading_modeCharge hq hΥ A B
  intro h0
  apply hAB
  simp only [Lp.regularizedKernel, map_smul, Matrix.smul_apply, smul_eq_mul, h0, mul_zero]

/-- Finite regularized normal forms satisfy the insertion trace's evenness condition. -/
theorem sum_regularizedKernel_even {κ : Type*} [Fintype κ] {q : ℝ} (hq : q ≠ 0)
    {yJ : J → Fin n → ℤ} {L : S → (Fin n → ℤ) × Fin n}
    {δ : κ → EuclideanSpace ℝ S}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    (t : ℝ) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (c : κ → ℂ)
    (x y : EuclideanSpace ℝ S) (A B : Finset (J × Fin 2 × spin))
    (hAB : (∑ j, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t (Q j) (lam j) (c j) (δ j) (Υ j) x y)) A B ≠ 0) :
    Even (A.card + B.card) := by
  have hne : (∑ j, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t (Q j) (lam j) (c j) (δ j) (Υ j) x y) A B) ≠ 0 := by
    simpa only [Matrix.sum_apply] using hAB
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact regularizedKernel_even hq (hΥ j) t (Q j) (lam j) (c j) x y A B hj


end Parity


section SlabGauge

open AffineSignedPerm

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] {e' : Fin n → Y} {r q : ℝ}

omit [DecidableEq Y] in
/-- Insertion step matrices preserve finite sums of their local kernels, on the same
support links and crossing modes. -/
theorem insStepMatrix_finsetSum {ι : Type*} (s : Finset ι) (ev : spin → ℝ)
    (cl : J ↪ SlabLabel n Y) (L : S → (Fin n → ℤ) × Fin n)
    (k : ι → (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (E : CubicalCell Y (Fin n) 1 → ℝ) :
    insStepMatrix e' spin ev cl L (fun x y ↦ ∑ j ∈ s, k j x y) A ā θ E =
      ∑ j ∈ s, insStepMatrix e' spin ev cl L (k j) A ā θ E := by
  simp only [insStepMatrix, linkInsMatrix, Finset.sum_mul, fockMap_finsetSum,
    Finset.mul_sum, fockTensor_finsetSum_left, Finset.smul_sum]


omit [DecidableEq Y] in
/-- Absolutely summable periodisation preserves finite sums of insertion kernels.
The strict Gaussian bounds discharge summability for every temporal lift and phase. -/
theorem insLinkMatrix_finsetSum [Fact (0 < r)] {ι : Type*} [Fintype ι]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    (k : ι → (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    {C ε : ι → ℝ} (hε : ∀ j, 0 < ε j)
    (hkb : ∀ j x y i i', ‖k j x y i i'‖ ≤
      C j * Real.exp (-(ε j * ∑ σ, (x σ - y σ) ^ 2)))
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ)
    (x' : Configuration e' r 1) :
    insLinkMatrix e' spin ev cl L (fun A' A ↦ ∑ j, k j A' A) Ā bph β x α x' =
      ∑ j, insLinkMatrix e' spin ev cl L (k j) Ā bph β x α x' := by
  have hr : 0 < r := Fact.out
  ext i i'
  simp only [insLinkMatrix, Matrix.of_apply, insStepMatrix_finsetSum, Matrix.sum_apply,
    Finset.mul_sum]
  apply congrFun (cfibreDensity_finsetSum hr.ne' Finset.univ _ ?_)
  intro j _ c
  obtain ⟨C', hC'⟩ := exists_norm_exp_mul_insStepMatrix_apply_le
    (r := r) hev cl hL (hε j) (hkb j) β
  apply fibreDensity_ne_top_of_le_exp_neg_mul hr
    (C := C') (ε := min (ε j) (1 / 2) / 2)
      (div_pos (lt_min (hε j) (by norm_num)) (by norm_num))
  intro E
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC' _ _ _ E i i')

omit [DecidableEq Y] in
/-- Integrating a finite sum of insertion kernels gives the sum of their slab kernels,
with both magnetic multipliers retained. Gaussian bounds justify every Bochner sum. -/
theorem transferKernel_sliceInsIntegrand_insLinkMatrix_sum [Fact (0 < r)]
    {ι Kout : Type*} [Fintype ι] {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    (cl : J ↪ SlabLabel n Y) {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    (k : ι → (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hkm : ∀ j a b, Measurable (Function.uncurry fun A' A ↦ k j A' A a b))
    {C ε : ι → ℝ} (hε : ∀ j, 0 < ε j)
    (hkb : ∀ j x y i i', ‖k j x y i i'‖ ≤
      C j * Real.exp (-(ε j * ∑ σ, (x σ - y σ) ^ 2)))
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (p : (Configuration e' r 1 × Kout) × (Configuration e' r 1 × Kout)) :
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (sliceInsIntegrand e' r N b b'
          (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β)) p =
      ∑ j, transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (sliceInsIntegrand e' r N b b' (insLinkMatrix e' spin ev cl L (k j) Ā bph β)) p := by
  have hint j := integrable_insLinkMatrix hev cl hL (hkm j) (hε j) (hkb j) Ā bph β
  let Ψ j := insLinkMatrix e' spin ev cl L (k j) Ā bph β
  have hint' (j : ι) (x x' : Configuration e' r 1) (a a' : Kout) :
      Integrable (fun α ↦ sliceInsIntegrand e' r N b b' (Ψ j) x α x' a a')
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
    simp only [sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact integrable_finsetSum Finset.univ fun i' _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦
        (hint j x x' i i').const_mul _).mul_const _
  have hfun : insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β =
      fun x α x' ↦ ∑ j, Ψ j x α x' := by
    funext x α x'
    exact insLinkMatrix_finsetSum hev cl hL k hε hkb Ā bph β x α x'
  have hslab : sliceInsIntegrand e' r N b b'
      (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β) =
      fun x α x' ↦ ∑ j, sliceInsIntegrand e' r N b b' (Ψ j) x α x' := by
    funext x α x'
    rw [hfun]
    exact sliceInsIntegrand_finsetSum Finset.univ N b b' Ψ x α x'
  rw [hslab]
  exact congrFun (transferKernel_finsetSum Finset.univ _ (fun j _ ↦ hint' j)) p

omit [DecidableEq Y] in
/-- The insertion transfer operator preserves finite normal forms. The Gaussian bounds
supply interior integrability and square-integrable transfer kernels for every summand,
so this is the source instance of `MeasureTheory.transferOp_finsetSum`. -/
theorem transferOp_sliceInsIntegrand_insLinkMatrix_sum [Fact (0 < r)]
    {ι Kout : Type*} [Fintype ι] [Finite Kout]
    [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    (k : ι → (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hkm : ∀ j a b, Measurable (Function.uncurry fun A' A ↦ k j A' A a b))
    {C ε : ι → ℝ} (hε : ∀ j, 0 < ε j)
    (hkb : ∀ j x y i i', ‖k j x y i i'‖ ≤
      C j * Real.exp (-(ε j * ∑ σ, (x σ - y σ) ^ 2)))
    {Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ} (hĀ : Measurable Ā)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1)))
        (sliceInsIntegrand e' r N b b'
          (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β)) =
      ∑ j, transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1)))
        (sliceInsIntegrand e' r N b b' (insLinkMatrix e' spin ev cl L (k j) Ā bph β)) := by
  let Ψ j := insLinkMatrix e' spin ev cl L (k j) Ā bph β
  have hint j := integrable_insLinkMatrix hev cl hL (hkm j) (hε j) (hkb j) Ā bph β
  have hint' (j : ι) (x x' : Configuration e' r 1) (a a' : Kout) :
      Integrable (fun α ↦ sliceInsIntegrand e' r N b b' (Ψ j) x α x' a a')
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
    simp only [sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact integrable_finsetSum Finset.univ fun i' _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦
        (hint j x x' i i').const_mul _).mul_const _
  have hfun : insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β =
      fun x α x' ↦ ∑ j, Ψ j x α x' := by
    funext x α x'
    exact insLinkMatrix_finsetSum hev cl hL k hε hkb Ā bph β x α x'
  have hslab : sliceInsIntegrand e' r N b b'
      (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β) =
      fun x α x' ↦ ∑ j, sliceInsIntegrand e' r N b b' (Ψ j) x α x' := by
    funext x α x'
    rw [hfun]
    exact sliceInsIntegrand_finsetSum Finset.univ N b b' Ψ x α x'
  rw [hslab]
  exact transferOp_finsetSum (ζ := (volume : Measure (Configuration e' r (0 + 1))))
    Finset.univ _ (fun j _ ↦ hint' j) fun j ↦
    memLp_transferKernel_sliceInsIntegrand_insLinkMatrix hev cl hL (hkm j) (hε j)
      (hkb j) hĀ bph β hN hNC b b'

omit [DecidableEq Y] in
/-- Before periodisation, the normalized electric weight of a regularised insertion is
the all-link regularised density times its upper phase and localized Fock coefficient.
The temporal lift and phases are arbitrary, so the seam is retained in this identity. -/
theorem exp_mul_insStepMatrix_regularizedKernel [DecidableEq S]
    {S' : Type*} [Fintype S'] [DecidableEq S'] (ev : spin → ℝ)
    (cl : J ↪ SlabLabel n Y) (L : S → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (β E : CubicalCell Y (Fin n) 1 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let k := fun x y : S → ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    ((Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I)) •
        insStepMatrix e' spin ev cl L k A ā θ E =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
        cexp ((inner ℝ δ (linkRead 1 s fun b ↦
          (A + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
        sliceRegularizedDensity φ s s' t Q lam a δ
          (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
          (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (-E)) •
        (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
          (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M *
            fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) * fockWeight (slabModePhase spin θ)) := by
  intro φ s k
  have hdiff :
      WithLp.toLp 2 (fun σ ↦ (A + coboundary e' 0 ā)
        (linkEquiv (φ (L σ).1, (L σ).2))) -
        WithLp.toLp 2 (fun σ ↦ (A + coboundary e' 0 ā + E)
          (linkEquiv (φ (L σ).1, (L σ).2))) =
      -linkRead 1 s (fun b ↦ E ⟨φ b.site, b.dirs⟩) := by
    ext σ
    change (A _ + coboundary e' 0 ā _) - (A _ + coboundary e' 0 ā _ + E _) = -E _
    ring_nf
    rfl
  have hk (x y : S → ℝ) : k x y =
      (cexp ((inner ℝ δ (WithLp.toLp 2 x) : ℝ) * I) *
        Lp.regularizedDensity t Q lam a δ (WithLp.toLp 2 y - WithLp.toLp 2 x)) • M := by
    exact (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel_eq t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))).trans (by
          rw [map_smul, StarAlgEquiv.symm_apply_apply])
  have hG := exp_mul_inv_prod_gaussianPDFReal_eq_kernel_compl
    (fun σ ↦ (linkEquiv (φ (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    (fun σ ↦ (⟨φ (s' σ).site, (s' σ).dirs⟩ : CubicalCell Y (Fin n) 1)) hg E
  have hH := sliceRegularizedDensity_neg_eq φ s s' hg t Q lam a δ (1 / 2) β E
  simp only [insStepMatrix, hk, linkInsMatrix_eq_fockLocalisation_mul_fockWeight,
    Matrix.mul_smul, Matrix.smul_mul, fockLocalisation_smul, smul_smul]
  rw [hH]
  congr 1
  rw [hdiff]
  change (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
      ((((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (E (linkEquiv (φ (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ) *
        (cexp ((inner ℝ δ (linkRead 1 s fun b ↦
          (A + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
          Lp.regularizedDensity t Q lam a δ
            (-linkRead 1 s (fun b ↦ E ⟨φ b.site, b.dirs⟩)))) = _
  have hdec : (fun i j : S' ↦ Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq S') := Subsingleton.elim _ _
  rw [hdec] at hG
  change (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (E (linkEquiv (φ (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
        Matrix.gaussianKernel ((1 / 2 : ℝ) • 1) 0
          (linkRead 1 s' (fun b ↦ E ⟨φ b.site, b.dirs⟩)).ofLp at hG
  linear_combination
    (cexp ((inner ℝ δ (linkRead 1 s fun b ↦
      (A + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
      cexp ((∑ b, β b * E b : ℝ) * I) *
        Lp.regularizedDensity t Q lam a δ
          (-linkRead 1 s (fun b ↦ E ⟨φ b.site, b.dirs⟩))) * hG

/-- The gauge grade of a local Fock coefficient becomes the row/column charge identity
on the insertion slab's existing modes. This is the charge relation needed to move the
phase through the gauge average. -/
theorem fockLocalisation_entry_gaugeCharacter (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) {δ : EuclideanSpace ℝ S}
    {M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (a : CubicalCell Y (Fin n) 0 → ℝ) (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    gaugeCharacter r (slabCharge spin i) a *
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M i i' =
      Complex.exp ((inner ℝ δ (WithLp.toLp 2 (linkGradient L
        (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))))) : ℂ) * I) *
        (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M i i' *
          gaugeCharacter r (slabCharge spin i') a) := by
  let ap : (Fin n → ℤ) → ℝ := fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))
  let d := slabModePhase spin (fun v ↦ (a v : AddCircle r))
  have hweight (A : Finset (J × Fin 2 × spin)) :
      ∏ m ∈ A, d (revLinkModeEmb cl m) =
        cexp (fockGaugePhase q
          (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
          (fun v ↦ ap (vertexEquiv.symm v)) A * I) := by
    simp only [d, ← modePhase_siteEval_eq_slabModePhase (s := spin) e' hrq cl yJ hcl a,
      modePhase, siteEval, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
      fockGaugePhase, Equiv.symm_apply_apply, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hglobal := fockTensor_fockMap_mul_fockWeight (revLinkModeEmb cl) M d
    (cexp ((inner ℝ δ (WithLp.toLp 2 (linkGradient L ap)) : ℂ) * I)) (by
      ext A B
      simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul, hweight]
      have h := Lp.entry_of_toEuclideanCLM_mem_gaugeGrading
        (u := fun a A ↦ cexp (fockGaugePhase q
          (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge a A * I))
        hM (fun v ↦ ap (vertexEquiv.symm v)) A B
      simpa only [LinearMap.toAddMonoidHom_coe, linkCoboundary_linkEquiv] using h)
  have hent := congrFun (congrFun hglobal i) i'
  simpa only [d, fockLocalisation, fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, prod_slabModePhase_eq_phaseCharacter, phaseCharacter_coe]
    using hent


/-- The phase of a gauge-graded insertion moves outside the gauge average, changing its
row charge to its column charge. Both charges are the existing `slabCharge`. -/
theorem gaugeAverage_slicePhase_fockLocalisation (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ)
    {M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (f : Configuration e' r 1 → ℂ) (c c' : Configuration e' r 1)
    (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    gaugeAverage e' r 0 (slabCharge spin i) (fun z ↦
        slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
          (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L σ)) δ (c + z, i) *
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M i i' * f z)
        (c' - c) =
      slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L σ)) δ (c', i) *
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M i i' *
        gaugeAverage e' r 0 (slabCharge spin i') f (c' - c) := by
  let Φ := fun x : Configuration e' r 1 ↦
    slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L σ)) δ (x, i)
  let U := fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M i i'
  have hφ (x : Fin n → ℤ) (j : Fin n) :
      Fintype.linearCombination ℤ e' (x + Pi.single j 1) =
        Fintype.linearCombination ℤ e' x + e' j := by
    simp only [map_add, Fintype.linearCombination_apply_single, one_smul]
  have hphase (a : CubicalCell Y (Fin n) 0 → ℝ) :
      Φ (c + (c' - c - realShift e' r 1 (coboundary e' 0 a))) =
        cexp (-(inner ℝ δ (WithLp.toLp 2 (linkGradient L
          (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))))) : ℂ) * I) * Φ c' := by
    have hc : c + (c' - c - realShift e' r 1 (coboundary e' 0 a)) =
        c' + realShift e' r 1 (-coboundary e' 0 a) := by
      rw [map_neg]
      abel
    have hd : linkRead 1 (fun σ ↦ linkEquiv (L σ))
        (fun b ↦ coboundary e' 0 a ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩) =
        WithLp.toLp 2 (linkGradient L
          (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y)))) := by
      ext σ
      change coboundary e' 0 a
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)) = _
      exact (congrFun (linkGradient_eq_coboundary (e' := e') L a) σ).symm
    change cexp _ = _
    rw [hc, exp_inner_linkRead_boxRepLift_add_realShift hr.ne' hφ hrq hδ]
    change cexp ((inner ℝ δ (linkRead 1 (fun σ ↦ linkEquiv (L σ))
      (-(fun b ↦ coboundary e' 0 a
        ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))) : ℂ) * I) * Φ c' = _
    rw [map_neg, hd, inner_neg_right, ofReal_neg]
  have hpoint (a : CubicalCell Y (Fin n) 0 → ℝ) :
      gaugeCharacter r (slabCharge spin i) a *
          (Φ (c + (c' - c - realShift e' r 1 (coboundary e' 0 a))) * U *
            f (c' - c - realShift e' r 1 (coboundary e' 0 a))) =
        (Φ c' * U) * (gaugeCharacter r (slabCharge spin i') a *
          f (c' - c - realShift e' r 1 (coboundary e' 0 a))) := by
    rw [hphase]
    have h := fockLocalisation_entry_gaugeCharacter hrq cl yJ hcl L hM a i i'
    change gaugeCharacter r (slabCharge spin i) a * U = _ at h
    let p : ℂ := (inner ℝ δ (WithLp.toLp 2 (linkGradient L
      (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))))))
    change gaugeCharacter r (slabCharge spin i) a * U =
      cexp (p * I) * (U * gaugeCharacter r (slabCharge spin i') a) at h
    have hp : cexp (-p * I) * cexp (p * I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc _ = cexp (-p * I) * (gaugeCharacter r (slabCharge spin i) a * U) * Φ c' *
          f (c' - c - realShift e' r 1 (coboundary e' 0 a)) := by ring
      _ = _ := by
        rw [h]
        rw [← mul_assoc, ← mul_assoc, hp, one_mul]
        ring
  change gaugeAverage e' r 0 (slabCharge spin i) (fun z ↦ Φ (c + z) * U * f z) (c' - c) =
    Φ c' * U * gaugeAverage e' r 0 (slabCharge spin i') f (c' - c)
  unfold gaugeAverage
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul]
  ring


/-- Periodisation and gauge projection identify a regularised insertion with the explicit
quotient kernel, for any genuine local lift on its support box. The temporal lift contributes
its exact local phase; in particular this formula keeps the flat seam background. -/
theorem gaugeAverage_cfibreDensity_insStepMatrix_regularizedKernel [DecidableEq S]
    {S' : Type*} [Fintype S'] [DecidableEq S'] (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (ev : spin → ℝ) (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)
    (c c' : Configuration e' r 1) (A : CubicalCell Y (Fin n) 1 → ℝ)
    (hA : IsLiftOn (Fintype.linearCombination ℤ e') c
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ A ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (ā : CubicalCell Y (Fin n) 0 → ℝ) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let k := fun x y : S → ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := sliceRegularizedDensity φ s s' t Q lam a δ
      (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    gaugeAverage e' r 0 (slabCharge spin i) (cfibreDensity e' r 1 fun E ↦
        (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
          insStepMatrix (r := r) e' spin ev cl L k A ā 0 E i i') (c' - c) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
        cexp ((inner ℝ δ (linkRead 1 s fun b ↦ coboundary e' 0 ā
          ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
        slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ s δ (c', i) *
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
          (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M *
            fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) i i' *
        gaugeAverage e' r 0 (slabCharge spin i') (fun z ↦ cfibreDensity e' r 1 H (-z))
          (c' - c) := by
  intro φ s k H
  let M' := fockWeight (fun m : J × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) * M *
    fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ))
  let C : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  let z : ℂ := cexp ((inner ℝ δ (linkRead 1 s fun b ↦ coboundary e' 0 ā
    ⟨φ b.site, b.dirs⟩) : ℝ) * I)
  let Φ := fun x : Configuration e' r 1 ↦
    slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ s δ (x, i)
  have hφ (x : Fin n → ℤ) (j : Fin n) : φ (x + Pi.single j 1) = φ x + e' j := by
    simp only [φ, map_add, Fintype.linearCombination_apply_single, one_smul]
  have hgrade : Matrix.toEuclideanCLM (𝕜 := ℂ) M' ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 s).toAddMonoidHom δ :=
    Lp.diagonal_mul_mem_gaugeGrading
      (u := fun a A ↦ cexp (fockGaugePhase q
        (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge a A * I)) hM _ _
  have hbase := exp_inner_linkRead_boxRepLift_eq_of_isLiftOn_boxCells hr.ne' hφ hrq hδ hs hA
  change Φ c = cexp ((inner ℝ δ (linkRead 1 s fun b ↦ A ⟨φ b.site, b.dirs⟩) : ℝ) * I)
    at hbase
  have hphase (E : CubicalCell Y (Fin n) 1 → ℝ) :
      cexp ((inner ℝ δ (linkRead 1 s fun b ↦
        (A + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I) =
      z * Φ (c + realShift e' r 1 E) := by
    change _ = z * cexp _
    rw [exp_inner_linkRead_boxRepLift_add_realShift hr.ne' hφ hrq hδ]
    change _ = z * (cexp _ * Φ c)
    rw [hbase]
    have hread : linkRead 1 s (fun b ↦ (A + coboundary e' 0 ā + E)
        ⟨φ b.site, b.dirs⟩) =
        linkRead 1 s (fun b ↦ A ⟨φ b.site, b.dirs⟩) +
          linkRead 1 s (fun b ↦ coboundary e' 0 ā ⟨φ b.site, b.dirs⟩) +
          linkRead 1 s (fun b ↦ E ⟨φ b.site, b.dirs⟩) := by
      change linkRead 1 s (_ + _ + _) = _
      rw [map_add, map_add]
    rw [hread, inner_add_right, inner_add_right, ofReal_add, ofReal_add,
      add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    dsimp only [z]
    ring
  have hθ : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      (fun _ ↦ (1 : ℂ)) := by
    funext m
    simp [slabModePhase]
  have hpoint (E : CubicalCell Y (Fin n) 1 → ℝ) :
      (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
        insStepMatrix (r := r) e' spin ev cl L k A ā 0 E i i' =
      (C * z) * (Φ (c + realShift e' r 1 E) *
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M' i i' * H (-E)) := by
    have h := congrArg (fun N ↦ N i i')
      (exp_mul_insStepMatrix_regularizedKernel (r := r) ev cl L s' hg t Q lam a δ M A ā 0 β E)
    simp only [hθ, fockWeight_one, mul_one, Matrix.smul_apply, smul_eq_mul] at h
    change _ = (C * cexp _ * H (-E)) *
      fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M' i i' at h
    rw [hphase E] at h
    exact h.trans (by ring)
  let U : ℂ := fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M' i i'
  have hcf (x : Configuration e' r 1) :
      cfibreDensity e' r 1 (fun E ↦
        (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
          insStepMatrix (r := r) e' spin ev cl L k A ā 0 E i i') x =
      (C * z) * (Φ (c + x) * U * cfibreDensity e' r 1 H (-x)) := by
    refine (congrArg (fun f : (CubicalCell Y (Fin n) 1 → ℝ) → ℂ ↦
      cfibreDensity e' r 1 f x) (funext hpoint)).trans ?_
    change cfibreDensity e' r 1
      (fun E ↦ (C * z) * (Φ (c + realShift e' r 1 E) * U * H (-E))) x = _
    rw [cfibreDensity_const_mul hr.ne']
    have hf : (fun E ↦ Φ (c + realShift e' r 1 E) * U * H (-E)) =
        (fun E ↦ Φ (c + realShift e' r 1 E) * (U * H (-E))) := by
      funext E
      ring
    rw [hf]
    have hperiod := congrFun (cfibreDensity_mul_realShift e' r 1 (fun x ↦ Φ (c + x))
      (fun E ↦ U * H (-E))) x
    rw [hperiod, cfibreDensity_const_mul hr.ne', ← cfibreDensity_neg hr.ne']
    ring
  refine (congrArg (fun f : Configuration e' r 1 → ℂ ↦
    gaugeAverage e' r 0 (slabCharge spin i) f (c' - c)) (funext hcf)).trans ?_
  have hconst : gaugeAverage e' r 0 (slabCharge spin i)
      (fun x ↦ (C * z) * (Φ (c + x) * U * cfibreDensity e' r 1 H (-x))) (c' - c) =
      (C * z) * gaugeAverage e' r 0 (slabCharge spin i)
        (fun x ↦ Φ (c + x) * U * cfibreDensity e' r 1 H (-x)) (c' - c) := by
    unfold gaugeAverage
    conv_rhs => rw [mul_left_comm (C * z)]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with a
    ring
  refine hconst.trans ?_
  have hga := gaugeAverage_slicePhase_fockLocalisation hr hrq cl yJ hcl L hδ hgrade
    (fun x ↦ cfibreDensity e' r 1 H (-x)) c c' i i'
  exact (congrArg (fun w : ℂ ↦ (C * z) * w) hga).trans (by ring)

/-- The transfer kernel of a regularised normal-form insertion, including both magnetic
multipliers, the spatial background and temporal phases, is its explicit quotient kernel.
This is the one-term reduction of K4(c); the full source statement also requires finite
presentations and the operator identification. -/
theorem transferKernel_sliceInsIntegrand_regularizedKernel [DecidableEq S] [Fact (0 < r)]
    {S' Kout : Type*} [Fintype S'] [DecidableEq S']
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ) (η : Configuration e' r 1)
    (hĀ : ∀ c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ Ā c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (p : (Configuration e' r 1 × Kout) × (Configuration e' r 1 × Kout)) :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let k := fun x y : S → ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := sliceRegularizedDensity φ s s' t Q lam a δ
      (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (sliceInsIntegrand e' r N b b' (insLinkMatrix e' spin ev cl L k Ā bph β)) p =
      sliceInsIntegrand e' r N b b' (fun c _ c' ↦ Matrix.of fun i i' ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
          ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
          cexp ((inner ℝ δ (linkRead 1 s fun b ↦
            coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
              ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
          slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ s δ (c' + η, i) *
          fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
            (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M *
              fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) i i' *
          gaugeAverage e' r 0 (slabCharge spin i') (fun z ↦ cfibreDensity e' r 1 H (-z))
            (c' - c)) p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  intro φ s k H
  have hr : 0 < r := Fact.out
  have hL : Function.Injective fun σ ↦
      (linkEquiv (φ (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1) := by
    intro x y h
    exact Sum.inl_injective (hg.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) h)
  have hk := regularizedKernel_linkGradient_mul_fockWeight_modePhase hM t Q lam a
  have he : Continuous ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J × Fin 2 × spin))).symm :
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (J × Fin 2 × spin))).symm.toAlgEquiv
      |>.toLinearMap.continuous_of_finiteDimensional
  have hxy : Continuous fun p : (S → ℝ) × (S → ℝ) ↦
      (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
  have hkm (i j) : Measurable (Function.uncurry fun x y ↦ k x y i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel t Q lam a δ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M)).comp hxy)))).measurable
  obtain ⟨C, ε, hε, hC⟩ := Lp.exists_norm_regularizedKernel_entry_le ht hQ lam a δ M
  have hkb (x y : S → ℝ) (i j) : ‖k x y i j‖ ≤
      C * Real.exp (-(ε * ∑ σ, (x σ - y σ) ^ 2)) :=
    hC (WithLp.toLp 2 x) (WithLp.toLp 2 y) i j
  have hcov (x y : S → ℝ) (a : (Fin n → ℤ) → ℝ) :
      k (x + linkGradient L a) (y + linkGradient L a) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) * k x y :=
    hk (WithLp.toLp 2 x) (WithLp.toLp 2 y) a
  refine (transferKernel_sliceInsIntegrand_insLinkMatrix hev hrq cl yJ hcl hL
    hcov hkm hε hkb Ā bph β N b b' p).trans ?_
  apply congrArg (fun Ψ ↦ sliceInsIntegrand e' r N b b' Ψ p.2.1 0 p.1.1 p.1.2 p.2.2)
  funext c α c'
  ext i i'
  have h := gaugeAverage_cfibreDensity_insStepMatrix_regularizedKernel hr hrq ev cl yJ hcl
    L s' hg t Q lam a δ hδ M hM hs (c + η) (c' + η) (Ā c) (hĀ c)
    (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ)) β i i'
  simp only [add_sub_add_right_eq_sub] at h
  simpa only [φ, s, k, H, Matrix.of_apply, mul_assoc] using
    congrArg (fun z : ℂ ↦ ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * z) h


/-- The complete finite normal-form insertion kernel, with arbitrary background and temporal
phases, agrees with the sum of its quotient densities. This is the kernel calculation for
K4(c); the source operator statement also requires the concrete slice localization. -/
theorem transferKernel_sliceInsIntegrand_sum_regularizedKernel [DecidableEq S] [Fact (0 < r)]
    {S' Kout ι₀ : Type*} [Fintype S'] [DecidableEq S'] [Fintype ι₀]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : ι₀ → Matrix S S ℝ} (hQ : ∀ j, (Q j).PosSemidef)
    (lam : ι₀ → S → ℂ) (a : ι₀ → ℂ) (δ : ι₀ → EuclideanSpace ℝ S)
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ j))
    (M : ι₀ → Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ) (η : Configuration e' r 1)
    (hĀ : ∀ c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ Ā c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (p : (Configuration e' r 1 × Kout) × (Configuration e' r 1 × Kout)) :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let k := fun (j : ι₀) (x y : S → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := fun j ↦ sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let Ψ := fun j (c c' : Configuration e' r 1) ↦ Matrix.of fun i i' ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
          ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
          cexp ((inner ℝ (δ j) (linkRead 1 s fun b ↦
            coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
              ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
          slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ s (δ j) (c' + η, i) *
          fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
            (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M j *
              fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) i i' *
          gaugeAverage e' r 0 (slabCharge spin i') (fun z ↦ cfibreDensity e' r 1 (H j) (-z))
            (c' - c)
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (sliceInsIntegrand e' r N b b'
          (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β)) p =
      sliceInsIntegrand e' r N b b' (fun c _ c' ↦ ∑ j, Ψ j c c') p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  intro φ s k H Ψ
  have hL : Function.Injective fun σ ↦
      (linkEquiv (φ (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1) := by
    intro x y h
    exact Sum.inl_injective (hg.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) h)
  have he : Continuous ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J × Fin 2 × spin))).symm :
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (J × Fin 2 × spin))).symm.toAlgEquiv
      |>.toLinearMap.continuous_of_finiteDimensional
  have hxy : Continuous fun p : (S → ℝ) × (S → ℝ) ↦
      (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
  have hkm (j : ι₀) (i i') : Measurable (Function.uncurry fun x y ↦ k j x y i i') :=
    ((continuous_apply i').comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel t (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))).comp hxy)))).measurable
  choose C ε hε hC using fun j ↦
    Lp.exists_norm_regularizedKernel_entry_le ht (hQ j) (lam j) (a j) (δ j) (M j)
  have hkb (j : ι₀) (x y : S → ℝ) (i i') : ‖k j x y i i'‖ ≤
      C j * Real.exp (-(ε j * ∑ σ, (x σ - y σ) ^ 2)) :=
    hC j (WithLp.toLp 2 x) (WithLp.toLp 2 y) i i'
  refine (transferKernel_sliceInsIntegrand_insLinkMatrix_sum hev cl hL k hkm hε hkb
    Ā bph β N b b' p).trans ?_
  have hterm j := transferKernel_sliceInsIntegrand_regularizedKernel hev hrq cl yJ hcl
    L s' hg ht (hQ j) (lam j) (a j) (δ j) (hδ j) (M j) (hM j) hs Ā η hĀ bph β N b b' p
  refine (Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_
  exact (congrArg (fun m ↦ m p.1.2 p.2.2)
    (sliceInsIntegrand_finsetSum Finset.univ N b b'
      (fun j c _ c' ↦ Ψ j c c') p.2.1 0 p.1.1)).trans (Matrix.sum_apply _ _ _ _) |>.symm

end SlabGauge

section Magnetic
variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ}
  {I J : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]

/-- The magnetic fibre multiplier in LPM1.tex:3205, with weight defined at
LPM1.tex:2258–2269. Boundedness is proved from the amplitude bound. -/
def sliceMagneticOp (hr : 0 < r) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) J) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact Lp.fibreMatrixMul volume (fun c ↦ Matrix.of (magneticWeight e r k b N c))
    (memLp_top_magneticWeight b hN hNC)

/-- The magnetic fibre multiplier acts by its pointwise matrix. -/
theorem coeFn_sliceMagneticOp (hr : 0 < r)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (f : Lp ℂ 2 (sliceMeasure e r (k + 1) J)) :
    (sliceMagneticOp hr b hN hNC f : Configuration e r (k + 1) × I → ℂ) =ᵐ[
      sliceMeasure e r (k + 1) I] fun p ↦
        ∑ j, magneticWeight e r k b N p.1 p.2 j * f (p.1, j) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact Lp.coeFn_fibreMatrixMul _ _ f

/-- The conjugate magnetic fibre multiplier in LPM1.tex:3205. -/
def sliceMagneticOpStar (hr : 0 < r) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) J) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact Lp.fibreMatrixMul volume (fun c ↦ (Matrix.of (magneticWeight e r k b N c)).conjTranspose)
    (fun i j ↦ (memLp_top_magneticWeight b hN hNC j i).star)

/-- The translated slice operator between the magnetic multipliers of
LPM1.tex:3192–3216. The translation records the spatial background. -/
def sliceInsertionSandwich (hr : 0 < r)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (η : Configuration e r (k + 1))
    (T : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) J) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) J) :=
  sliceMagneticOpStar hr b' hN hNC ∘L
    ((sliceTranslation I hr η).val ∘L T ∘L
      (sliceTranslation I hr (-η)).val) ∘L
    sliceMagneticOp hr b hN hNC

/-- The kernel of the named magnetic sandwich is the translated kernel between
both magnetic weights. This is operator bookkeeping for LPM1.tex:3192–3216. -/
theorem hasL2Kernel_sliceInsertionSandwich (hr : 0 < r)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (η : Configuration e r (k + 1))
    {T : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I)}
    {K : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × I) → ℂ}
    (hT : HasL2Kernel T K)
    (hK : ∀ p : Configuration e r (k + 1) × I,
      MemLp (fun q : Configuration e r (k + 1) × I ↦
        K ((p.1 + η, p.2), (q.1 + η, q.2))) 2 (sliceMeasure e r (k + 1) I)) :
    HasL2Kernel (sliceInsertionSandwich hr b b' hN hNC η T) fun p ↦
      ∑ i, ∑ i', star (magneticWeight e r k b' N p.1.1 i p.1.2) *
        K ((p.1.1 + η, i), (p.2.1 + η, i')) *
        magneticWeight e r k b N p.2.1 i' p.2.2 := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact (HasL2Kernel.conj_sliceTranslation hr η hT).fibreMatrixMul_sandwich (ae_of_all _ hK)
    (fun c ↦ (Matrix.of (magneticWeight e r k b' N c)).conjTranspose)
    (fun i j ↦ (memLp_top_magneticWeight b' hN hNC j i).star)
    (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)

section Linearity

variable {N : Configuration e r (k + 1) → Matrix I J ℂ}

/-- The translated magnetic sandwich preserves finite sums of electric operators. -/
theorem sliceInsertionSandwich_finsetSum (hr : 0 < r)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (η : Configuration e r (k + 1))
    {κ : Type*} (a : Finset κ)
    (T : κ → Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    sliceInsertionSandwich hr b b' hN hNC η (∑ j ∈ a, T j) =
      ∑ j ∈ a, sliceInsertionSandwich hr b b' hN hNC η (T j) := by
  ext1 f
  simp only [sliceInsertionSandwich, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]

/-- The translated magnetic sandwich preserves complex scalar multiplication. -/
theorem sliceInsertionSandwich_smul (hr : 0 < r)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (η : Configuration e r (k + 1)) (z : ℂ)
    (T : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    sliceInsertionSandwich hr b b' hN hNC η (z • T) =
      z • sliceInsertionSandwich hr b b' hN hNC η T := by
  ext1 f
  simp only [sliceInsertionSandwich, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, map_smul]

end Linearity

end Magnetic

section Electric
variable {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] [Fintype S]
  {e : ι → X} {r : ℝ} {k : ℕ}
  {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- One normal-form term of the gauge-projected slice operator in
LPM1.tex:3192–3216: the Weyl phase, localized Fock matrix, and all-link
translation integral, followed by the gauge projection. -/
def sliceInsertionW (hr : 0 < r) (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : EuclideanSpace ℝ S)
    (M : Matrix (Finset K) (Finset K) ℂ)
    (H : (CubicalCell X ι (k + 1) → ℝ) → ℂ)
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact (slicePhase e (Finset K) hr φ s δ ∘L Lp.fibreMatrix M ∘L
    ContinuousLinearMap.weakIntegral volume (fun u ↦ H u •
      (sliceTranslation (Finset K) hr (realShift e r (k + 1) u)).val)) ∘L
    sliceGaugeProjection e r k (Finset K) hr ζ

/-- The explicit kernel of one projected normal-form term. The analytic
hypotheses are discharged for regularized densities by their Gaussian bound. -/
theorem hasL2Kernel_sliceInsertionW (hr : 0 < r) (δ : EuclideanSpace ℝ S)
    (M : Matrix (Finset K) (Finset K) ℂ)
    (ζ : Finset K → CubicalCell X ι k → ℤ)
    {H : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hH : Measurable H)
    (hint : ∫⁻ x, ‖H x‖ₑ ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hfd : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖H x‖ₑ) c ≤ C) :
    HasL2Kernel (sliceInsertionW hr φ s δ M H ζ) fun p ↦
      slicePhaseFun e (Finset K) φ s δ p.1 * M p.1.2 p.2.2 *
        gaugeAverage e r k (ζ p.2.2) (fun x ↦ cfibreDensity e r (k + 1) H (-x))
          (p.1.1 - p.2.1) := by
  simpa only [sliceInsertionW, Fintype.sum_unique] using
    hasL2Kernel_sum_slicePhase_fibreMatrix_weakIntegral_sliceGaugeProjection
      (φ := φ) (s := s) hr (fun _ : Unit ↦ δ) (fun _ ↦ M) ζ
      (fun _ ↦ hH) (fun _ ↦ hint) hC (fun _ ↦ hfd)

/-- Scaling a Fock coefficient scales its projected normal-form operator. -/
theorem sliceInsertionW_smul (hr : 0 < r) (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : EuclideanSpace ℝ S) (z : ℂ)
    (M : Matrix (Finset K) (Finset K) ℂ)
    (H : (CubicalCell X ι (k + 1) → ℝ) → ℂ)
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    sliceInsertionW (e := e) hr φ s δ (z • M) H ζ =
      z • sliceInsertionW (e := e) hr φ s δ M H ζ := by
  ext1 f
  simp only [sliceInsertionW, Lp.fibreMatrix, ContinuousLinearMap.comp_apply,
    _root_.sum_apply, _root_.smul_apply, Matrix.smul_apply, map_smul, map_sum,
    smul_eq_mul, Finset.smul_sum, smul_smul]

end Electric

section Realisation

open BoundedContinuousFunction

variable {X ι K S Λ' : Type*} [AddCommGroup X] [Fintype X]
  [LinearOrder ι] [Fintype ι] [LinearOrder K] [Fintype K] [Fintype S]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [LinearOrder Λ'] [Fintype Λ']
  {e : ι → X} {r : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)} (emb : Λ' ↪ K)

/-- The projected normal-form terms are the translated local Weyl heat sandwich,
complementary electric heat, and gauge projection. This identifies the electric operator in
K4(c); the source slab product and mixed trace are the C10-MT item of `Divergences.md`. -/
theorem sum_sliceInsertionW_regularized_eq [DecidableEq S] (hr : 0 < r)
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
    (∑ j, sliceInsertionW (e := e) (k := k) hr φ s (δ j) (fockLocalisation K emb (Υ j))
      (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
        (-(2 * Real.pi)⁻¹ • β) t' (-(2 * Real.pi)⁻¹ • β')) ζ) =
    ((sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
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
      sliceGaugeProjection e r k (Finset K) hr ζ := by
  symm
  refine (congrArg (· ∘L sliceGaugeProjection e r k (Finset K) hr ζ)
    (sliceRealisation_conj_heat_mul_mul_heat_comp_twistedOp emb hr hφ hg hrq ht hQ
      lam a δ Υ hu hδ hx β ht' β')).trans ?_
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
    sliceInsertionW, sliceRegularizedDensity]


end Realisation

section RegularizedBound

open AffineSignedPerm

variable {n : ℕ} {J spin S Kout : Type*} [Fintype J] [Fintype spin] [Fintype S]
  [DecidableEq S] [LinearOrder (J × Fin 2 × spin)]
  {Y : Type*} [AddCommGroup Y] [Fintype Y] {e' : Fin n → Y} {r : ℝ} [Fact (0 < r)]
  [MeasurableSpace Kout] [MeasurableSingletonClass Kout] [Finite Kout]

/-- Strict heat regularisation gives an L² transfer kernel for one Gaussian normal-form
insertion, retaining the character and both magnetic weights. -/
theorem memLp_transferKernel_sliceInsIntegrand_regularizedKernel
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    {Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ} (hĀ : Measurable Ā)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let k := fun (x y : S → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    MemLp (transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' (insLinkMatrix e' spin ev cl L k Ā bph β))) 2
      ((sliceMeasure e' r 1 Kout).prod (sliceMeasure e' r 1 Kout)) := by
  intro k
  have he : Continuous ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J × Fin 2 × spin))).symm :
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (J × Fin 2 × spin))).symm.toAlgEquiv
      |>.toLinearMap.continuous_of_finiteDimensional
  have hxy : Continuous fun p : (S → ℝ) × (S → ℝ) ↦
      (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
  have hkm (i i') : Measurable (Function.uncurry fun x y ↦ k x y i i') :=
    ((continuous_apply i').comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel t Q lam a δ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M)).comp hxy)))).measurable
  obtain ⟨C, ε, hε, hC⟩ := Lp.exists_norm_regularizedKernel_entry_le ht hQ lam a δ M
  have hkb (x y : S → ℝ) (i i') : ‖k x y i i'‖ ≤
      C * Real.exp (-(ε * ∑ σ, (x σ - y σ) ^ 2)) :=
    hC (WithLp.toLp 2 x) (WithLp.toLp 2 y) i i'
  exact memLp_transferKernel_sliceInsIntegrand_insLinkMatrix
    (e' := e') (r := r) (s := spin) (J := Kout) (Jloc := J)
    (S := S) (L := L) (k := k) (Ā := Ā) (N := N) hev cl hL
    hkm hε hkb hĀ bph β hN hNC b b'

end RegularizedBound

section RegularizedElectric

variable {X ι K S S' : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] [Fintype S] [Fintype S']
  [DecidableEq S] [DecidableEq S'] {e : ι → X} {r : ℝ} {k : ℕ}
  {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Gaussian decay supplies the projected kernel and L² gauge-averaged densities
before the magnetic multipliers enter. -/
theorem hasL2Kernel_sliceInsertionW_regularized (hr : 0 < r)
    (hg : Function.Bijective (Sum.elim (fun σ ↦
      (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ ξ : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t')
    (ξ' : EuclideanSpace ℝ S') (M : Matrix (Finset K) (Finset K) ℂ)
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    let H := sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ'
    HasL2Kernel (sliceInsertionW hr φ s δ M H ζ) (fun p ↦
      slicePhaseFun e (Finset K) φ s δ p.1 * M p.1.2 p.2.2 *
        gaugeAverage e r k (ζ p.2.2) (fun x ↦ cfibreDensity e r (k + 1) H (-x))
          (p.1.1 - p.2.1)) ∧
      ∀ i, MemLp (gaugeAverage e r k (ζ i)
        (fun x ↦ cfibreDensity e r (k + 1) H (-x))) 2 := by
  intro H
  obtain ⟨D, hD, hfd, hint⟩ := exists_fibreDensity_norm_sliceRegularizedDensity_le
    (e := e) (r := r) (k := k + 1) (φ := φ) (s := s) (s' := s')
    hr hg ht hQ lam a δ ξ ht' ξ'
  have hH : Measurable H := measurable_sliceRegularizedDensity _ _ _ _ _ _ _ _
  exact ⟨hasL2Kernel_sliceInsertionW (e := e) (r := r) (k := k) hr δ M ζ hH hint hD hfd,
    fun i ↦ memLp_gaugeAverage_cfibreDensity hr (ζ i) hH hint hD hfd⟩

end RegularizedElectric

section RegularizedSandwich

variable {X ι K S S' J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] [Fintype S] [Fintype S']
  [DecidableEq S] [DecidableEq S'] {e : ι → X} {r : ℝ} {k : ℕ}
  {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
/-- The explicit kernel of a regularized normal-form term between the translated magnetic
multipliers. Gaussian decay supplies the integrability needed for the sandwich. -/
theorem hasL2Kernel_sliceInsertionSandwich_regularized (hr : 0 < r)
    (hg : Function.Bijective (Sum.elim (fun σ ↦
      (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ ξ : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t')
    (ξ' : EuclideanSpace ℝ S') (M : Matrix (Finset K) (Finset K) ℂ)
    (ζ : Finset K → CubicalCell X ι k → ℤ)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix (Finset K) J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (η : Configuration e r (k + 1)) :
    let H := sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ'
    HasL2Kernel (sliceInsertionSandwich hr b b' hN hNC η
      (sliceInsertionW hr φ s δ M H ζ)) fun p ↦
      ∑ i, ∑ i', star (magneticWeight e r k b' N p.1.1 i p.1.2) *
        (slicePhaseFun e (Finset K) φ s δ (p.1.1 + η, i) * M i i' *
          gaugeAverage e r k (ζ i') (fun x ↦ cfibreDensity e r (k + 1) H (-x))
            (p.1.1 - p.2.1)) * magneticWeight e r k b N p.2.1 i' p.2.2 := by
  intro H
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  have := measurableAdd₂_configuration (e := e) (k := k + 1) hr
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have := isAddLeftInvariant_volume (e := e) (k := k + 1) hr
  have := isNegInvariant_volume (e := e) (k := k + 1) hr
  have h := hasL2Kernel_sliceInsertionW_regularized
    (e := e) (r := r) (k := k) (φ := φ) (s := s) (s' := s')
    hr hg ht hQ lam a δ ξ ht' ξ' M ζ
  have hrow (p : Configuration e r (k + 1) × Finset K) :
      MemLp (fun q : Configuration e r (k + 1) × Finset K ↦
        slicePhaseFun e (Finset K) φ s δ (p.1 + η, p.2) * M p.2 q.2 *
          gaugeAverage e r k (ζ q.2) (fun x ↦ cfibreDensity e r (k + 1) H (-x))
            ((p.1 + η) - (q.1 + η))) 2 (sliceMeasure e r (k + 1) (Finset K)) := by
    simp only [add_sub_add_right_eq_sub]
    refine memLp_prod_count_iff.mpr fun i ↦ ?_
    simpa only [Function.comp_apply] using
      ((h.2 i).comp_measurePreserving
        (Measure.measurePreserving_sub_left
          (volume : Measure (Configuration e r (k + 1))) p.1)).const_mul
        (slicePhaseFun e (Finset K) φ s δ (p.1 + η, p.2) * M p.2 i)
  simpa only [add_sub_add_right_eq_sub] using
    hasL2Kernel_sliceInsertionSandwich (e := e) (r := r) (k := k)
      hr b b' hN hNC η h.1 hrow

end RegularizedSandwich

section RegularizedOperator

open AffineSignedPerm

variable {n : ℕ} {J spin S S' Kout : Type*} [Fintype J] [Fintype spin] [Fintype S]
  [DecidableEq S] [LinearOrder (J × Fin 2 × spin)] [Fintype S'] [DecidableEq S']
  {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] {e' : Fin n → Y} {r q : ℝ}
  [Fact (0 < r)] [MeasurableSpace Kout] [MeasurableSingletonClass Kout] [Fintype Kout]
  [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]

/-- **One regularised normal-form term as a slice operator**, a reduction of LPM1
`eq:diag-mixed-trace` (LPM1.tex:3192–3216) to the source localisation: the transfer operator of
a regularised insertion term is the background translate of the gauge-projected normal-form
operator `sliceInsertionW` between the two magnetic multipliers. `M₀` keeps `r^v`,
`√(2π)^{#links}`, the temporal phase and the spin-conjugated Fock localisation; `H` keeps both
Bloch characters. The finite sum is `transferOp_sliceInsIntegrand_sum_regularizedKernel`.
The source localisation and its free-column instance remain owed (Divergences, row
`integral_exp_mul_berezin_liftRead_eq_trace`).

The slice space is written at degree `0 + 1`, the index of the gauge-projected operators. At the
numeral `1` the two operator types agree only after unfolding the quotient instances. -/
theorem transferOp_sliceInsIntegrand_regularizedKernel
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S)
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)
    {Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ} (hĀm : Measurable Ā)
    (η : Configuration e' r 1)
    (hĀ : ∀ c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ Ā c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    let k := fun x y : S → ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := sliceRegularizedDensity φ s s' t Q lam a δ
      (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let M₀ : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ :=
      (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
        cexp ((inner ℝ δ (linkRead 1 s fun b ↦
          coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
            ⟨φ b.site, b.dirs⟩) : ℝ) * I)) •
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
          (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M *
            fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ)))
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1)))
        (sliceInsIntegrand e' r N b b' (insLinkMatrix e' spin ev cl L k Ā bph β)) =
      sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (sliceInsertionW Fact.out φ s δ M₀ H (slabCharge spin)) := by
  intro φ s k H M₀
  have hr : 0 < r := Fact.out
  have hL : Function.Injective fun σ ↦
      (linkEquiv (φ (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1) := fun x y h ↦
    Sum.inl_injective (hg.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) h)
  have hT := hasL2Kernel_transferOp_of_memLp
    (ζ := (volume : Measure (Configuration e' r (0 + 1))))
    (memLp_transferKernel_sliceInsIntegrand_regularizedKernel (L := L) hev cl hL ht hQ lam a δ
      M hĀm bph β hN hNC b b')
  have hband := hasL2Kernel_sliceInsertionSandwich_regularized (k := 0) (φ := φ) (s := s)
    (s' := s') hr hg ht hQ lam a δ
    (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) one_half_pos
    (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    M₀ (slabCharge spin) b b' hN hNC η
  refine hT.unique (HasL2Kernel.congr_kernel ?_ hband)
  funext p
  rw [transferKernel_sliceInsIntegrand_regularizedKernel hev hrq cl yJ hcl L s' hg ht hQ
    lam a δ hδ M hM hs Ā η hĀ bph β N b b' p]
  simp only [sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [M₀, Matrix.smul_apply, smul_eq_mul]
  ring

end RegularizedOperator


section FiniteRegularizedOperator
open AffineSignedPerm
variable {n : ℕ} {J spin S : Type*} [Fintype J] [Fintype spin] [Fintype S]
  [LinearOrder (J × Fin 2 × spin)]
  {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] {e' : Fin n → Y} {r q : ℝ}
variable [DecidableEq S] [Fact (0 < r)]
    {S' Kout ι₀ : Type*} [Fintype S'] [DecidableEq S'] [Fintype ι₀]
    [MeasurableSpace Kout] [MeasurableSingletonClass Kout] [Fintype Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))

variable
    (L : S → (Fin n → ℤ) × Fin n) (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ ↦ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) :
        CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : ι₀ → Matrix S S ℝ} (hQ : ∀ j, (Q j).PosSemidef)
    (lam : ι₀ → S → ℂ) (a : ι₀ → ℂ) (δ : ι₀ → EuclideanSpace ℝ S)
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ j))
    (M : ι₀ → Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    {lo hi : Fin n → ℤ} (hs : ∀ σ, linkEquiv (L σ) ∈ boxCells coordFrame lo hi 1)

variable
    (Ā : Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ) (η : Configuration e' r (0 + 1))
    (hĀ : ∀ c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2)
      (fun b ↦ Ā c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hĀm : Measurable Ā) (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)

include hev hrq hcl hg ht hQ hδ hM hs hĀ hĀm hN hNC

/-- A finite regularized normal form has the sum of the translated quotient operators
between the two magnetic multipliers. This is a reduction of K4(c) to the source localisation
and free-column lifts. Both background and temporal phases, spin factors, `r^v` and
`√(2π)^{#links}` remain explicit. -/
theorem transferOp_sliceInsIntegrand_sum_regularizedKernel :
    have φ := Fintype.linearCombination ℤ e'
    have s : S → CubicalCell (Fin n → ℤ) (Fin n) 1 := fun σ ↦ linkEquiv (L σ)
    have k := fun (j : ι₀) (x y : S → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    have H := fun j ↦ sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s (fun b ↦ β ⟨φ b.site, b.dirs⟩)) (1 / 2)
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' (fun b ↦ β ⟨φ b.site, b.dirs⟩))
    have z := fun j ↦ cexp ((inner ℝ (δ j) (linkRead 1 s fun b ↦
      coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
        ⟨φ b.site, b.dirs⟩) : ℝ) * I)
    have M₀ : ι₀ → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := fun j ↦
      (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) * z j) •
        fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
          (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * M j *
            fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ)))
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1)))
        (sliceInsIntegrand e' r N b b'
          (insLinkMatrix e' spin ev cl L (fun x y ↦ ∑ j, k j x y) Ā bph β)) =
      ∑ j, sliceInsertionSandwich (k := 0) (Fact.out : 0 < r) b b' hN hNC η
        (sliceInsertionW (k := 0) (Fact.out : 0 < r) φ s (δ j) (M₀ j) (H j) (slabCharge spin)) := by
  intro φ s k H z M₀
  have hL : Function.Injective fun σ ↦
      (linkEquiv (φ (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1) := by
    intro x y h
    exact Sum.inl_injective (hg.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) h)
  have he : Continuous ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J × Fin 2 × spin))).symm :
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (J × Fin 2 × spin))).symm.toAlgEquiv
      |>.toLinearMap.continuous_of_finiteDimensional
  have hxy : Continuous fun p : (S → ℝ) × (S → ℝ) ↦
      (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
  have hkm (j : ι₀) (i i') : Measurable (Function.uncurry fun x y ↦ k j x y i i') :=
    ((continuous_apply i').comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel t (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))).comp hxy)))).measurable
  choose C ε hε hC using fun j ↦
    Lp.exists_norm_regularizedKernel_entry_le ht (hQ j) (lam j) (a j) (δ j) (M j)
  have hkb (j : ι₀) (x y : S → ℝ) (i i') : ‖k j x y i i'‖ ≤
      C j * Real.exp (-(ε j * ∑ σ, (x σ - y σ) ^ 2)) :=
    hC j (WithLp.toLp 2 x) (WithLp.toLp 2 y) i i'
  refine (transferOp_sliceInsIntegrand_insLinkMatrix_sum hev cl hL k hkm hε hkb
    hĀm bph β hN hNC b b').trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact transferOp_sliceInsIntegrand_regularizedKernel hev hrq cl yJ hcl L s' hg ht
    (hQ j) (lam j) (a j) (δ j) (hδ j) (M j) (hM j) hs hĀm η hĀ bph β hN hNC b b'

end FiniteRegularizedOperator

end AbelianGauge
