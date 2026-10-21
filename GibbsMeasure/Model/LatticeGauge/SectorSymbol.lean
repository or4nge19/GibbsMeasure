/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ConstantCurvature
public import GibbsMeasure.Model.LatticeGauge.GluonSymbol

/-!
# The symbol of a sector of the Wilson Hessian on a constant curvature background

By `neg_reTrace_plaquette_curvatureField`, `plaquetteAmplitude_eq_mono` and
`tsum_sectorForm_mono`, the plaquettes of the plane `(μ, ν)` contribute to the sector `(j, k)` of
the Hessian at `U_f` the real part `Re ⟪c, K c⟫` of the magnetic operator
`K = ρ ∑_{a,b} c_{ab} mono (v_a - v_b) (e^{iθ(-v_b, v_a)} A_bᴴ A_a)`, `θ` the phase of charge
`q = τ_j - τ_k` (`planeKernelSymbol` is its symbol). The Hermitian part of `K` is the operator of
this real quadratic form.

* `hermPart_planeKernelSymbol`: **the Hermitian part of the symbol of `K` is the plane block of
  `gluonSymbol`**: on the entries `(μ,μ)`, `(ν,ν)`, `(μ,ν)`, `(ν,μ)` it is
  `diagPlaneTerm q c f_{μν} κ_ν`, `diagPlaneTerm q c f_{νμ} κ_μ`,
  `offPlaneTerm q c f_{μν} κ_μ κ_ν`, `offPlaneTerm q c f_{νμ} κ_ν κ_μ`, and zero elsewhere,
  with `ρ = cos(c f_{μν}) e^{iq f_{μν}/2}` (`sectorPhase_eq`), `c = (τ_j + τ_k)/2`.
* `sum_planeBlock_add_gaugeBlock`: **the sum over the planes `μ < ν` of the plane blocks plus the
  gauge-fixing block `gaugeBlock` is `gluonSymbol`**.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Evaluations -/

theorem dotInt_unitVec (κ : ι → ℝ) (μ : ι) : MagneticKernel.dotInt κ (unitVec μ) = κ μ := by
  simp [MagneticKernel.dotInt, unitVec, Pi.single_apply]

omit [DecidableEq ι] in
theorem dotInt_add (κ : ι → ℝ) (v w : ι → ℤ) :
    MagneticKernel.dotInt κ (v + w) = MagneticKernel.dotInt κ v + MagneticKernel.dotInt κ w := by
  simp [MagneticKernel.dotInt, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem dotInt_neg (κ : ι → ℝ) (v : ι → ℤ) :
    MagneticKernel.dotInt κ (-v) = -MagneticKernel.dotInt κ v := by
  simp [MagneticKernel.dotInt]

omit [DecidableEq ι] in
theorem dotInt_zero (κ : ι → ℝ) : MagneticKernel.dotInt κ 0 = 0 := by
  simp [MagneticKernel.dotInt]

theorem chargePhase_unitVec (q : ℝ) (f : ι → ι → ℝ) (a b : ι) :
    chargePhase q f (unitVec a) (unitVec b) = q / 2 * f a b := by
  simp [chargePhase, MagneticKernel.intPhase_apply, unitVec, Pi.single_apply]

omit [Fintype ι] in
theorem rowVec_conjTranspose_mul_rowVec (μ ν : ι) (α β : ℂ) :
    (rowVec μ α)ᴴ * rowVec ν β = (conj α * β) • Matrix.single μ ν 1 := by
  ext r s
  simp only [Matrix.mul_apply, conjTranspose_apply, rowVec, Finset.univ_unique,
    Finset.sum_singleton, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hr : r = μ <;> by_cases hs : s = ν <;>
    simp [hr, hs, eq_comm (a := μ), eq_comm (a := ν)]

/-! ### The symbol of a plane -/

/-- **The symbol of the plane operator** `K = ρ ∑_{a,b} c_{ab} mono (v_a - v_b)
(e^{iθ(-v_b, v_a)} A_bᴴ A_a)`, whose real quadratic form is the sum over the sites of the sector
forms of the plaquettes of the plane (`tsum_sectorForm_mono`). -/
noncomputable def planeKernelSymbol (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ∑ a, ∑ b, (ρ * pairCoeff a b) • MagneticKernel.monoSymbol (v a - v b)
    (MagneticKernel.phase θ (-v b) (v a) • ((A b)ᴴ * A a)) κ

/-- The Hermitian part `½ (M + Mᴴ)` of a symbol. -/
noncomputable def hermPart (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- **The plane block of the symbol of the background Feynman operator**: the entries
`(μ,μ)`, `(ν,ν)`, `(μ,ν)`, `(ν,μ)` of the plaquette terms of the plane `(μ, ν)` in
`gluonSymbol`. -/
noncomputable def planeBlock (q c : ℝ) (f : ι → ι → ℝ) (μ ν : ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun r s ↦ if r = μ ∧ s = μ then (diagPlaneTerm q c (f μ ν) (κ ν) : ℂ)
    else if r = ν ∧ s = ν then (diagPlaneTerm q c (f ν μ) (κ μ) : ℂ)
    else if r = μ ∧ s = ν then offPlaneTerm q c (f μ ν) (κ μ) (κ ν)
    else if r = ν ∧ s = μ then offPlaneTerm q c (f ν μ) (κ ν) (κ μ)
    else 0

/-- **The Hermitian part of the symbol of the plane operator is the plane block of the symbol
of the background Feynman operator**, for `ρ = cos(c f_{μν}) e^{iq f_{μν}/2}`. -/
theorem hermPart_planeKernelSymbol (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {μ ν : ι} (hμν : μ ≠ ν) (κ : ι → ℝ) :
    hermPart (planeKernelSymbol (chargePhase q f)
        ((Real.cos (c * f μ ν) : ℂ) * exp (((q * f μ ν / 2 : ℝ) : ℂ) * I))
        (plaquetteShift μ ν) (plaquetteRow q f μ ν) κ) = planeBlock q c f μ ν κ := by
  have hμμ : f μ μ = 0 := by linarith [hf μ μ]
  have hνν : f ν ν = 0 := by linarith [hf ν ν]
  have h2 : ∀ x : ℝ, exp ((q : ℂ) * (x : ℂ) * I) = exp (((q * x / 2 : ℝ) : ℂ) * I) ^ 2 := by
    intro x; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2' : ∀ x : ℝ,
      exp (((q / 2 : ℝ) : ℂ) * (x : ℂ) * I) = exp (((q * x / 2 : ℝ) : ℂ) * I) := by
    intro x; congr 1; push_cast; ring
  have hcos : ∀ x : ℝ,
      ((Real.cos x : ℝ) : ℂ) = (exp ((x : ℂ) * I) + (exp ((x : ℂ) * I))⁻¹) / 2 := by
    intro x; rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  ext r s
  by_cases hr : r = μ <;> by_cases hs : s = μ <;> by_cases hr' : r = ν <;> by_cases hs' : s = ν
  all_goals first
    | exact absurd (hr.symm.trans hr') hμν
    | exact absurd (hs.symm.trans hs') hμν
    | skip
  all_goals simp only [hr, hs, hr', hs', @eq_comm _ μ r, @eq_comm _ μ s, @eq_comm _ ν r,
    @eq_comm _ ν s, hermPart, planeKernelSymbol, Fin.sum_univ_four, pairCoeff, plaquetteShift,
    plaquetteRow, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, Fin.reduceLT, ↓reduceIte, rowVec_conjTranspose_mul_rowVec,
    MagneticKernel.monoSymbol, MagneticKernel.phase, sub_zero, neg_neg, neg_zero, map_zero,
    map_neg, AddMonoidHom.zero_apply, AddMonoidHom.neg_apply, chargePhase_unitVec, dotInt_add,
    dotInt_neg, dotInt_zero, dotInt_unitVec, hμμ, hνν, mul_zero, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, smul_smul, Complex.ofReal_one, mul_one, one_mul,
    map_one, sub_neg_eq_add, hf μ ν, zero_smul, add_zero, zero_add, Matrix.smul_apply,
    Matrix.add_apply, conjTranspose_apply, Matrix.single_apply, smul_eq_mul, planeBlock,
    star_add, star_mul', RCLike.star_def, hμν, Ne.symm hμν, and_self, and_true, and_false,
    diagPlaneTerm, offPlaneTerm]
  all_goals simp only [← Complex.exp_conj, map_mul, map_add, map_pow,
    map_inv₀, map_div₀, map_ofNat, map_one, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_mul, neg_neg, neg_zero, Complex.exp_neg, mul_comm I,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, h2, h2', hcos,
    Real.cos_neg, neg_div, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    inv_inv]
  all_goals field_simp
  all_goals ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The sector phase is `ρ = cos(c f_{μν}) e^{iq f_{μν}/2}`**, `q = τ_j - τ_k`,
`c = (τ_j + τ_k)/2`. -/
theorem sectorPhase_eq {n : Type*} [LinearOrder ι] (τ : n → ℝ) (f : ι → ι → ℝ)
    (p : LatticePlaquette (ι → ℤ) ι) (j k : n) :
    sectorPhase τ f p j k = (Real.cos ((τ j + τ k) / 2 * f p.dir1 p.dir2) : ℂ) *
      exp ((((τ j - τ k) * f p.dir1 p.dir2 / 2 : ℝ) : ℂ) * I) := by
  set F := f p.dir1 p.dir2
  have h₁ : exp (I * ((τ j * F : ℝ) : ℂ)) = exp ((((τ j + τ k) / 2 * F : ℝ) : ℂ) * I) *
      exp ((((τ j - τ k) * F / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h₂ : exp (-(I * ((τ k * F : ℝ) : ℂ))) = exp (-(((τ j + τ k) / 2 * F : ℝ) : ℂ) * I) *
      exp ((((τ j - τ k) * F / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [sectorPhase, h₁, h₂, Complex.ofReal_cos, Complex.cos]
  ring

/-! ### The gauge-fixing block and the assembly of the symbol -/

/-- **The gauge-fixing block** of the symbol of the background Feynman operator:
`offGaugeTerm q f_{ρσ} κ_ρ κ_σ` at `(ρ, σ)` (`2 - 2 cos κ_ρ` on the diagonal,
`offGaugeTerm_self`). -/
noncomputable def gaugeBlock (q : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ offGaugeTerm q (f ρ σ) (κ ρ) (κ σ)

omit [Fintype ι] [DecidableEq ι] in
theorem offGaugeTerm_self (q κ' : ℝ) :
    offGaugeTerm q 0 κ' κ' = ((2 - 2 * Real.cos κ' : ℝ) : ℂ) := by
  simp only [offGaugeTerm, mul_zero, zero_div, sub_self, Complex.ofReal_zero, zero_mul,
    neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  ring

omit [Fintype ι] in
theorem planeBlock_apply_self (q c : ℝ) (f : ι → ι → ℝ) {μ ν : ι} (hμν : μ ≠ ν) (κ : ι → ℝ)
    (ρ : ι) : planeBlock q c f μ ν κ ρ ρ =
      (if ρ = μ then (diagPlaneTerm q c (f μ ν) (κ ν) : ℂ) else 0) +
        (if ρ = ν then (diagPlaneTerm q c (f ν μ) (κ μ) : ℂ) else 0) := by
  by_cases h₁ : ρ = μ
  · subst h₁; simp [planeBlock, hμν]
  · by_cases h₂ : ρ = ν
    · subst h₂; simp [planeBlock, h₁]
    · simp [planeBlock, h₁, h₂]

omit [Fintype ι] in
theorem planeBlock_apply_of_ne (q c : ℝ) (f : ι → ι → ℝ) {μ ν : ι} (hμν : μ ≠ ν) (κ : ι → ℝ)
    {ρ σ : ι} (hρσ : ρ ≠ σ) : planeBlock q c f μ ν κ ρ σ =
      (if ρ = μ ∧ σ = ν then offPlaneTerm q c (f μ ν) (κ μ) (κ ν) else 0) +
        (if ρ = ν ∧ σ = μ then offPlaneTerm q c (f ν μ) (κ ν) (κ μ) else 0) := by
  by_cases h₁ : ρ = μ ∧ σ = ν
  · obtain ⟨rfl, rfl⟩ := h₁; simp [planeBlock, hρσ, hρσ.symm]
  · by_cases h₂ : ρ = ν ∧ σ = μ
    · obtain ⟨rfl, rfl⟩ := h₂; simp [planeBlock, hρσ, hρσ.symm]
    · simp only [planeBlock, h₁, h₂, ↓reduceIte, add_zero]
      by_cases h₃ : ρ = μ ∧ σ = μ
      · exact absurd (h₃.1.trans h₃.2.symm) hρσ
      · by_cases h₄ : ρ = ν ∧ σ = ν
        · exact absurd (h₄.1.trans h₄.2.symm) hρσ
        · simp [h₃, h₄]

/-- **The symbol of the background Feynman operator is the sum over the planes `μ < ν` of the
plane blocks plus the gauge-fixing block.** -/
theorem sum_planeBlock_add_gaugeBlock [LinearOrder ι] (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    ∑ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeBlock q c f μ ν κ + gaugeBlock q f κ =
      gluonSymbol q c f κ := by
  ext ρ σ
  simp only [Matrix.add_apply, Matrix.sum_apply]
  by_cases hρσ : ρ = σ
  · subst hρσ
    have hρρ : f ρ ρ = 0 := by linarith [hf ρ ρ]
    have hsum : ∀ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeBlock q c f μ ν κ ρ ρ =
        (if ρ = μ then ∑ ν ∈ Finset.univ.filter (ρ < ·), (diagPlaneTerm q c (f ρ ν) (κ ν) : ℂ)
          else 0) + (if μ < ρ then (diagPlaneTerm q c (f ρ μ) (κ μ) : ℂ) else 0) := by
      intro μ
      rw [Finset.sum_congr rfl fun ν hν ↦ planeBlock_apply_self q c f
        (Finset.mem_filter.1 hν).2.ne κ ρ, Finset.sum_add_distrib]
      congr 1
      · by_cases h : ρ = μ
        · subst h; simp
        · simp [h]
      · rw [Finset.sum_ite_eq]
        simp
    rw [Finset.sum_congr rfl fun μ _ ↦ hsum μ, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ↓reduceIte, gaugeBlock, gluonSymbol, hρρ, offGaugeTerm_self,
      Complex.ofReal_add, Complex.ofReal_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ρ) (ρ < ·)]
    have h₁ : (Finset.univ.erase ρ).filter (ρ < ·) = Finset.univ.filter (ρ < ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        true_and, and_iff_right_iff_imp]; exact fun h ↦ h.ne'
    have h₂ : (Finset.univ.erase ρ).filter (fun x ↦ ¬ρ < x) = Finset.univ.filter (· < ρ) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        true_and, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h.2 h.1, fun h ↦ ⟨h.ne, h.le⟩⟩
    rw [h₁, h₂]
  · have hsum : ∀ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeBlock q c f μ ν κ ρ σ =
        (if ρ = μ ∧ μ < σ then offPlaneTerm q c (f ρ σ) (κ ρ) (κ σ) else 0) +
          (if σ = μ ∧ μ < ρ then offPlaneTerm q c (f ρ σ) (κ ρ) (κ σ) else 0) := by
      intro μ
      rw [Finset.sum_congr rfl fun ν hν ↦ planeBlock_apply_of_ne q c f
        (Finset.mem_filter.1 hν).2.ne κ hρσ, Finset.sum_add_distrib]
      congr 1
      · by_cases h : ρ = μ
        · subst h
          simp only [true_and]
          rw [Finset.sum_ite_eq]
          simp
        · simp [h]
      · by_cases h : σ = μ
        · subst h
          simp only [and_true, true_and]
          rw [Finset.sum_ite_eq]
          simp
        · simp [h]
    rw [Finset.sum_congr rfl fun μ _ ↦ hsum μ, Finset.sum_add_distrib]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, gaugeBlock,
      gluonSymbol, hρσ]
    rcases lt_or_gt_of_ne hρσ with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]

end LatticeGauge
