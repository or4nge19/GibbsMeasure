/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FeynmanOperator
public import GibbsMeasure.Model.LatticeGauge.OneLoopDeterminant
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticExpFamily

/-!
# The reference determinants as heat traces per cell of the sector operators

The sector operators of the Feynman-gauge form and of the Faddeev–Popov form at the constant
curvature background are finite sums of magnetic monomials; their reduced kernels are
`feynmanRKernel` and `ghostRKernel` (`op_feynmanRKernel`, `op_ghostRKernel`: the operators are
`feynmanKernel` and `ghostKernel`). The quadratic form of the Feynman operator is that of its
Hermitian part `hermK` (`re_pairing_op_hermK`), whose symbol is `gluonSymbol`
(`symb_hermK_feynmanRKernel`). Along `f ↦ s f` these are exponential families
(`isExpFamily_feynman`, `isExpFamily_ghost`).

* `exists_feynman_heatTrace`: **the heat trace per cell of the Hermitian Feynman operator of a
  sector, at the curvature `s f`, is `∑_j s^j a_j(σ) + O(|s|³)`**, and the logarithmic
  determinant coefficient of `sectorReference` is the proper-time transform of `a₂`:
  `logDetCoeff (q f/2) (gluonH1 q f) (gluonH2 q c f) m = -∫_0^∞ σ⁻¹ e^{-mσ} Re a₂(σ) dσ`.
* `exists_ghost_heatTrace`: the same for the Faddeev–Popov operator.
* `sectorReference_eq_properTime`: **the reference coefficient of a sector is the proper-time
  transform of the coefficients of `s²` of the heat traces per cell of its two operators**.
-/

@[expose] public section

open Complex MeasureTheory Set MagneticKernel
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-! ### Reduced kernels of the sector operators -/

/-- The reduced kernel of a plane operator (`planeKernel`). -/
noncomputable def planeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) : (ι → ℤ) →₀ Matrix ι ι ℂ :=
  ∑ a, ∑ b, Finsupp.single (v a - v b)
    ((ρ * pairCoeff a b) • (phase θ (-v b) (v a) • ((A b)ᴴ * A a)))

omit [LinearOrder ι] in
/-- The reduced kernel of the gauge-fixing operator (`gaugeKernel`). -/
noncomputable def gaugeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) : (ι → ℤ) →₀ Matrix ι ι ℂ :=
  ∑ a, ∑ b, Finsupp.single (gaugeShift b - gaugeShift a)
    (phase θ (-gaugeShift a) (gaugeShift b) • ((gaugeRow a)ᴴ * gaugeRow b))

/-- The reduced kernel of the Feynman operator of a sector (`feynmanKernel`). -/
noncomputable def feynmanRKernel (q c : ℝ) (f : ι → ι → ℝ) : (ι → ℤ) →₀ Matrix ι ι ℂ :=
  ∑ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeRKernel (chargePhase q f)
    (planePhase q c (f μ ν)) (plaquetteShift μ ν) (plaquetteRow q f μ ν) +
      gaugeRKernel (chargePhase q f)

omit [LinearOrder ι] in
/-- The reduced kernel of the Faddeev–Popov operator of a sector (`ghostKernel`). -/
noncomputable def ghostRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) :
    (ι → ℤ) →₀ Matrix Unit Unit ℂ :=
  ∑ μ, ∑ a, ∑ b, Finsupp.single (ghostShift μ b - ghostShift μ a)
    (phase θ (-ghostShift μ a) (ghostShift μ b) • ((ghostRow a)ᴴ * ghostRow b))

/-- The Hermitian part `(k + k*)/2` of a reduced kernel. -/
noncomputable def hermK {n : Type*} (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    (ι → ℤ) →₀ Matrix n n ℂ :=
  (1 / 2 : ℂ) • (k + adjK k)

/-! ### One object: the operators and the symbols of the reduced kernels -/

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem op_single_smul {n : Type*} [Fintype n] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (v : ι → ℤ)
    (z : ℂ) (X : Matrix n n ℂ) (C : (ι → ℤ) → n → ℂ) :
    op θ (Finsupp.single v (z • X)) C = z • mono θ v X C := by
  rw [op_single, mono_smul]

omit [DecidableEq ι] [LinearOrder ι] in
theorem op_planeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) (C : (ι → ℤ) → ι → ℂ) :
    op θ (planeRKernel θ ρ v A) C = planeKernel θ ρ v A C := by
  simp only [planeRKernel, planeKernel, op_finset_sum, op_single_smul]

omit [LinearOrder ι] in
theorem op_gaugeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (C : (ι → ℤ) → ι → ℂ) :
    op θ (gaugeRKernel θ) C = gaugeKernel θ C := by
  simp only [gaugeRKernel, gaugeKernel, op_finset_sum, op_single]

/-- **The operator of the reduced kernel is the Feynman operator of the sector.** -/
theorem op_feynmanRKernel (q c : ℝ) (f : ι → ι → ℝ) (C : (ι → ℤ) → ι → ℂ) :
    op (chargePhase q f) (feynmanRKernel q c f) C = feynmanKernel q c f C := by
  simp only [feynmanRKernel, feynmanKernel, op_add, op_finset_sum, op_planeRKernel,
    op_gaugeRKernel]

omit [LinearOrder ι] in
/-- **The operator of the reduced kernel is the Faddeev–Popov operator of the sector.** -/
theorem op_ghostRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (C : (ι → ℤ) → Unit → ℂ) :
    op θ (ghostRKernel θ) C = ghostKernel θ C := by
  simp only [ghostRKernel, ghostKernel, op_finset_sum, op_single]

omit [DecidableEq ι] [LinearOrder ι] in
theorem symb_planeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) (κ : ι → ℝ) :
    symb (planeRKernel θ ρ v A) κ = planeKernelSymbol θ ρ v A κ := by
  simp only [planeRKernel, planeKernelSymbol, symb_finset_sum, symb_single, monoSymbol_smul]

omit [LinearOrder ι] in
theorem symb_gaugeRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : ι → ℝ) :
    symb (gaugeRKernel θ) κ = gaugeKernelSymbol θ κ := by
  simp only [gaugeRKernel, gaugeKernelSymbol, symb_finset_sum, symb_single]

theorem symb_feynmanRKernel (q c : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) :
    symb (feynmanRKernel q c f) κ = feynmanKernelSymbol q c f κ := by
  simp only [feynmanRKernel, feynmanKernelSymbol, symb_add, symb_finset_sum,
    symb_planeRKernel, symb_gaugeRKernel]

omit [LinearOrder ι] in
theorem symb_ghostRKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : ι → ℝ) :
    symb (ghostRKernel θ) κ = ghostKernelSymbol θ κ := by
  simp only [ghostRKernel, ghostKernelSymbol, symb_finset_sum, symb_single]

omit [DecidableEq ι] [LinearOrder ι] in
theorem symb_adjK {n : Type*} (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (κ : ι → ℝ) : symb (adjK k) κ = (symb k κ)ᴴ := by
  rw [adjK, Finsupp.sum, symb_finset_sum, symb_eq_sum, Finsupp.sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [symb_single, monoSymbol, monoSymbol, Matrix.conjTranspose_smul, dotInt_neg, star_def,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] [LinearOrder ι] in
theorem symb_smul {n : Type*} (z : ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) : symb (z • k) κ = z • symb k κ := by
  rw [symb_eq_sum, symb_eq_sum, Finsupp.sum_smul_index' (h := fun v A ↦ monoSymbol v A κ)
    (fun v ↦ monoSymbol_zero_right v κ), Finsupp.smul_sum]
  simp only [monoSymbol_smul]

omit [DecidableEq ι] [LinearOrder ι] in
/-- **The symbol of the Hermitian part is the Hermitian part of the symbol.** -/
theorem symb_hermK {n : Type*} (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (κ : ι → ℝ) : symb (hermK k) κ = (1 / 2 : ℂ) • (symb k κ + (symb k κ)ᴴ) := by
  rw [hermK, symb_smul, symb_add, symb_adjK]

/-- **The symbol of the Hermitian Feynman operator of a sector is `gluonSymbol`.** -/
theorem symb_hermK_feynmanRKernel (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c f)) κ = gluonSymbol q c f κ := by
  rw [symb_hermK, symb_feynmanRKernel, ← hermPart_feynmanKernelSymbol q c hf κ]
  rfl

/-! ### The quadratic form of the Hermitian part -/

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem conj_pairing {n : Type*} [Fintype n] (c d : (ι → ℤ) → n → ℂ) :
    conj (pairing c d) = pairing d c := by
  unfold pairing
  rw [Complex.conj_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
    Complex.conj_conj]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem op_smul {n : Type*} [Fintype n] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (z : ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) (C : (ι → ℤ) → n → ℂ) : op θ (z • k) C = z • op θ k C := by
  rw [op, op, Finsupp.sum_smul_index' (h := fun v A ↦ mono θ v A C)
    (fun v ↦ mono_zero_left θ v C), Finsupp.smul_sum]
  simp only [mono_smul]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem pairing_op_adjK {n : Type*} [Fintype n]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hθ : ∀ x, θ x x = 0) (k : (ι → ℤ) →₀ Matrix n n ℂ)
    {C : (ι → ℤ) → n → ℂ} (hC : (Function.support C).Finite) :
    pairing C (op θ (adjK k) C) = conj (pairing C (op θ k C)) := by
  classical
  rw [adjK, Finsupp.sum, op_finset_sum, op, Finsupp.sum, pairing_sum hC, pairing_sum hC,
    map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [op_single, conj_pairing]
  have h1 : C = mono θ 0 (1 : Matrix n n ℂ) C := by
    funext x
    rw [mono_zero hθ, Matrix.one_mulVec]
  conv_rhs => rw [show pairing (mono θ v (k v) C) C =
    pairing (mono θ v (k v) C) (mono θ 0 (1 : Matrix n n ℂ) C) by rw [← h1]]
  rw [pairing_mono_mono hθ, zero_sub, Matrix.mul_one]
  congr 2
  simp [phase]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- **The quadratic form of a reduced kernel is that of its Hermitian part**:
`Re ⟪c, op k c⟫ = Re ⟪c, op (hermK k) c⟫`. -/
theorem re_pairing_op_hermK {n : Type*} [Fintype n]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hθ : ∀ x, θ x x = 0) (k : (ι → ℤ) →₀ Matrix n n ℂ)
    {C : (ι → ℤ) → n → ℂ} (hC : (Function.support C).Finite) :
    (pairing C (op θ (hermK k) C)).re = (pairing C (op θ k C)).re := by
  rw [hermK, op_smul, pairing_smul, op_add, pairing_add hC, pairing_op_adjK hθ k hC]
  simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.add_im, Complex.conj_im]
  norm_num
  ring

/-! ### Exponential families along `f ↦ s f` -/

omit [DecidableEq ι] [LinearOrder ι] in
theorem chargePhase_smul (q s : ℝ) (f : ι → ι → ℝ) :
    chargePhase q (s • f) = s • chargePhase q f := by
  ext x y
  simp only [chargePhase, MagneticKernel.intPhase_apply, AddMonoidHom.smul_apply, smul_eq_mul,
    Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem isExpPoly_phase (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (x y : ι → ℤ) :
    IsExpPoly fun s ↦ phase (s • θ) x y :=
  (IsExpPoly.exp_mul (θ x y)).congr fun s ↦ by
    simp only [phase, AddMonoidHom.smul_apply, smul_eq_mul]
    congr 1
    push_cast
    ring

/-- The directions `μ, ν, μ, ν` of the four links of a plaquette. -/
def plaquetteDir (μ ν : ι) : Fin 4 → ι :=
  ![μ, ν, μ, ν]

/-- The coefficients `1, 1, -e^{iqF}, -e^{iqF}` of the rows of a plaquette. -/
noncomputable def plaquetteCoef (q F : ℝ) : Fin 4 → ℂ :=
  ![1, 1, -exp (I * ((q * F : ℝ) : ℂ)), -exp (I * ((q * F : ℝ) : ℂ))]

omit [Fintype ι] [LinearOrder ι] in
theorem plaquetteRow_eq (q : ℝ) (f : ι → ι → ℝ) (μ ν : ι) (a : Fin 4) :
    plaquetteRow q f μ ν a = rowVec (plaquetteDir μ ν a) (plaquetteCoef q (f μ ν) a) := by
  fin_cases a <;> rfl

theorem isExpPoly_plaquetteCoef (q F : ℝ) (a : Fin 4) :
    IsExpPoly fun s ↦ plaquetteCoef q (s * F) a := by
  have he : IsExpPoly fun s ↦ -exp (I * ((q * (s * F) : ℝ) : ℂ)) :=
    ((IsExpPoly.const (-1)).mul (IsExpPoly.exp_mul (q * F))).congr fun s ↦ by
      rw [show q * (s * F) = q * F * s by ring]
      ring
  fin_cases a
  · exact IsExpPoly.const 1
  · exact IsExpPoly.const 1
  · exact he
  · exact he

theorem isExpPoly_planePhase (q c F : ℝ) : IsExpPoly fun s ↦ planePhase q c (s * F) :=
  ((IsExpPoly.cos_mul (c * F)).mul (IsExpPoly.exp_mul (q * F / 2))).congr fun s ↦ by
    rw [planePhase, show c * (s * F) = c * F * s by ring,
      show (((q * (s * F) / 2 : ℝ) : ℂ) * I) = I * ((q * F / 2 * s : ℝ) : ℂ) by push_cast; ring]

omit [LinearOrder ι] in
theorem isExpFamily_planeRKernel (q c : ℝ) (f : ι → ι → ℝ) (μ ν : ι) :
    IsExpFamily fun s ↦ planeRKernel (chargePhase q (s • f)) (planePhase q c ((s • f) μ ν))
      (plaquetteShift μ ν) (plaquetteRow q (s • f) μ ν) := by
  refine IsExpFamily.finset_sum _ fun a _ ↦ IsExpFamily.finset_sum _ fun b _ ↦ ?_
  have hcoef : IsExpPoly fun s ↦ planePhase q c (s * f μ ν) * pairCoeff a b *
      phase (s • chargePhase q f) (-plaquetteShift μ ν b) (plaquetteShift μ ν a) *
        (conj (plaquetteCoef q (s * f μ ν) b) * plaquetteCoef q (s * f μ ν) a) :=
    ((((isExpPoly_planePhase q c (f μ ν)).mul (IsExpPoly.const _)).mul
      (isExpPoly_phase _ _ _)).mul (((isExpPoly_plaquetteCoef q (f μ ν) b).conjugate).mul
        (isExpPoly_plaquetteCoef q (f μ ν) a)))
  refine (IsExpFamily.single_smul hcoef (plaquetteShift μ ν a - plaquetteShift μ ν b)
    (Matrix.single (plaquetteDir μ ν b) (plaquetteDir μ ν a) 1)).congr fun s ↦ ?_
  rw [chargePhase_smul, plaquetteRow_eq, plaquetteRow_eq, rowVec_conjTranspose_mul_rowVec]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 2
  ring

omit [LinearOrder ι] in
theorem isExpFamily_gaugeRKernel (q : ℝ) (f : ι → ι → ℝ) :
    IsExpFamily fun s ↦ gaugeRKernel (chargePhase q (s • f)) := by
  refine IsExpFamily.finset_sum _ fun a _ ↦ IsExpFamily.finset_sum _ fun b _ ↦ ?_
  refine (IsExpFamily.single_smul (isExpPoly_phase (chargePhase q f) (-gaugeShift a)
    (gaugeShift b)) (gaugeShift b - gaugeShift a) ((gaugeRow a)ᴴ * gaugeRow b)).congr
      fun s ↦ ?_
  rw [chargePhase_smul]

/-- **The Hermitian Feynman operator of a sector at the curvature `s f` is an exponential
family.** -/
theorem isExpFamily_feynman (q c : ℝ) (f : ι → ι → ℝ) :
    IsExpFamily fun s ↦ hermK (feynmanRKernel q c (s • f)) := by
  have h : IsExpFamily fun s ↦ feynmanRKernel q c (s • f) :=
    (IsExpFamily.finset_sum _ fun μ _ ↦ IsExpFamily.finset_sum _ fun ν _ ↦
      isExpFamily_planeRKernel q c f μ ν).add (isExpFamily_gaugeRKernel q f)
  exact (h.add h.adjoint).const_smul (1 / 2)

omit [LinearOrder ι] in
/-- **The Faddeev–Popov operator of a sector at the curvature `s f` is an exponential family.** -/
theorem isExpFamily_ghost (q : ℝ) (f : ι → ι → ℝ) :
    IsExpFamily fun s ↦ ghostRKernel (chargePhase q (s • f)) := by
  refine IsExpFamily.finset_sum _ fun μ _ ↦ IsExpFamily.finset_sum _ fun a _ ↦
    IsExpFamily.finset_sum _ fun b _ ↦ ?_
  refine (IsExpFamily.single_smul (isExpPoly_phase (chargePhase q f) (-ghostShift μ a)
    (ghostShift μ b)) (ghostShift μ b - ghostShift μ a) ((ghostRow a)ᴴ * ghostRow b)).congr
      fun s ↦ ?_
  rw [chargePhase_smul]

/-! ### The reference determinants from the heat traces per cell -/

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem smul_antisymm {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (s : ℝ) :
    ∀ a b, (s • f) b a = -(s • f) a b := fun a b ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hf a b, mul_neg]

/-- **The heat trace per cell of the Hermitian Feynman operator of a sector to second order in the
curvature, and its proper-time transform**: there is a kernel jet `J` with symbols
`ε, gluonH1, gluonH2` such that the heat trace per cell of the Hermitian Feynman operator of the
sector `(q, c)` at the curvature `s f` is `∑_j s^j heatCoeff (q f/2) J σ j + O(|s|³)`, and the
gluon logarithmic determinant coefficient of `sectorReference` is
`-∫_0^∞ σ⁻¹ e^{-mσ} Re heatCoeff (q f/2) J σ 2 dσ`. -/
theorem exists_feynman_heatTrace (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι ι, (∀ κ, symb J.k₁ κ = gluonH1 q f κ) ∧ (∀ κ, symb J.k₂ κ = gluonH2 q c f κ) ∧
      (∀ σ : ℝ, ∃ C, ∀ s : ℝ, |s| ≤ 1 →
        ‖heatTrace (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f))) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff (fun a b ↦ q / 2 * f a b) J σ j‖ ≤
            C * |s| ^ 3) ∧
      ∀ m : ℝ, 0 < m → MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f)
        (gluonH2 q c f) m = -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
          (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  obtain ⟨J, D, h0, hD, hD0, hD2, hheat, hlog⟩ :=
    (isExpFamily_feynman q c f).exists_heatTrace (fun a b ↦ q / 2 * f a b) hΘ
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c (s • f))) κ =
      gluonSymbol q c (s • f) κ := symb_hermK_feynmanRKernel q c (smul_antisymm hf s) κ
  have hDeq (s : ℝ) (κ : ι → ℝ) (ρ σ : ι) : D s κ ρ σ = gluonSymbolDeriv q c f s κ ρ σ := by
    have h1 := hD s κ ρ σ
    have e : (fun t ↦ symb (hermK (feynmanRKernel q c (t • f))) κ ρ σ) =
        fun t ↦ gluonSymbol q c (t • f) κ ρ σ := funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_gluonSymbol_apply q c f κ ρ σ s)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = gluonH1 q f κ := by
    ext ρ σ
    rw [← hD0 κ, hDeq 0 κ ρ σ, gluonSymbolDeriv_zero]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = gluonH2 q c f κ := by
    ext ρ σ
    have h1 := hD2 κ ρ σ
    have e : (fun t ↦ D t κ ρ σ) = fun t ↦ gluonSymbolDeriv q c f t κ ρ σ :=
      funext fun t ↦ hDeq t κ ρ σ
    rw [e] at h1
    have := h1.unique (hasDerivAt_gluonSymbolDeriv_apply q c f κ ρ σ)
    linear_combination this / 2
  refine ⟨J, hJ1, hJ2, hheat, fun m hm ↦ ?_⟩
  have h00 (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c ((0 : ℝ) • f))) κ =
      (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [hsymb, zero_smul, gluonSymbol_zero]
  have := hlog h00 m hm
  rwa [show symb J.k₁ = gluonH1 q f from funext hJ1,
    show symb J.k₂ = gluonH2 q c f from funext hJ2] at this

omit [LinearOrder ι] in
/-- **The heat trace per cell of the Faddeev–Popov operator of a sector, and its proper-time
transform**: the symbols of the kernel jet are `ε, 0, 0`, and the ghost logarithmic determinant
coefficient of `sectorReference` is `-∫_0^∞ σ⁻¹ e^{-mσ} Re heatCoeff (q f/2) J σ 2 dσ`. -/
theorem exists_ghost_heatTrace (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι Unit, (∀ κ, symb J.k₁ κ = 0) ∧ (∀ κ, symb J.k₂ κ = 0) ∧
      (∀ σ : ℝ, ∃ C, ∀ s : ℝ, |s| ≤ 1 →
        ‖heatTrace (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f))) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff (fun a b ↦ q / 2 * f a b) J σ j‖ ≤
            C * |s| ^ 3) ∧
      ∀ m : ℝ, 0 < m → MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b)
        (fun _ ↦ 0) (fun _ ↦ 0) m = -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
          (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  obtain ⟨J, D, h0, hD, hD0, hD2, hheat, hlog⟩ :=
    (isExpFamily_ghost q f).exists_heatTrace (fun a b ↦ q / 2 * f a b) hΘ
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (ghostRKernel (chargePhase q (s • f))) κ =
      (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [symb_ghostRKernel, ghostKernelSymbol_chargePhase q (smul_antisymm hf s)]
  have hDeq (s : ℝ) (κ : ι → ℝ) (ρ σ : Unit) : D s κ ρ σ = 0 := by
    have h1 := hD s κ ρ σ
    have e : (fun t ↦ symb (ghostRKernel (chargePhase q (t • f))) κ ρ σ) =
        fun _ ↦ ((latticeLaplaceSymbol κ : ℂ) • (1 : Matrix Unit Unit ℂ)) ρ σ :=
      funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = 0 := by
    ext ρ σ
    rw [← hD0 κ, hDeq 0 κ ρ σ, Matrix.zero_apply]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = 0 := by
    ext ρ σ
    have h1 := hD2 κ ρ σ
    have e : (fun t ↦ D t κ ρ σ) = fun _ ↦ (0 : ℂ) := funext fun t ↦ hDeq t κ ρ σ
    rw [e] at h1
    have := h1.unique (hasDerivAt_const _ _)
    rw [Matrix.zero_apply]
    linear_combination this / 2
  refine ⟨J, hJ1, hJ2, hheat, fun m hm ↦ ?_⟩
  have := hlog (hsymb 0) m hm
  rwa [show symb J.k₁ = fun _ ↦ 0 from funext hJ1, show symb J.k₂ = fun _ ↦ 0 from funext hJ2]
    at this

/-- **The reference coefficient of a sector is the proper-time transform of the coefficients of
`s²` of the heat traces per cell of its two operators**: with the kernel jets of
`exists_feynman_heatTrace` and `exists_ghost_heatTrace`,
`sectorReference q c f η = ½ ∫_0^∞ σ⁻¹ e^{-η²σ} Re a₂^{gl}(σ) dσ -
∫_0^∞ σ⁻¹ e^{-η²σ} Re a₂^{gh}(σ) dσ`. -/
theorem sectorReference_eq_properTime (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    ∃ (Jgl : KJet ι ι) (Jgh : KJet ι Unit),
      (∀ σ : ℝ, ∃ C, ∀ s : ℝ, |s| ≤ 1 →
        ‖heatTrace (s • chargePhase q f) (hermK (feynmanRKernel q c (s • f))) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff (fun a b ↦ q / 2 * f a b) Jgl σ j‖ ≤
            C * |s| ^ 3) ∧
      (∀ σ : ℝ, ∃ C, ∀ s : ℝ, |s| ≤ 1 →
        ‖heatTrace (s • chargePhase q f) (ghostRKernel (chargePhase q (s • f))) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff (fun a b ↦ q / 2 * f a b) Jgh σ j‖ ≤
            C * |s| ^ 3) ∧
      ∀ η : ℝ, 0 < η → sectorReference q c f η =
        (1 / 2) * (∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          (heatCoeff (fun a b ↦ q / 2 * f a b) Jgl σ 2).re) -
        ∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          (heatCoeff (fun a b ↦ q / 2 * f a b) Jgh σ 2).re := by
  obtain ⟨Jgl, -, -, hgl, hlgl⟩ := exists_feynman_heatTrace q c hf
  obtain ⟨Jgh, -, -, hgh, hlgh⟩ := exists_ghost_heatTrace (ι := ι) q hf
  refine ⟨Jgl, Jgh, hgl, hgh, fun η hη ↦ ?_⟩
  rw [sectorReference, hlgl _ (by positivity), hlgh _ (by positivity)]
  simp only [neg_mul, mul_neg, neg_neg, sub_eq_add_neg]

end LatticeGauge
