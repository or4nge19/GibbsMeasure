/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorSymbol
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant

/-!
# The background Feynman gauge and the Faddeev–Popov form

At a background `W`, in the carrier's chart `t ↦ exp (i t Y) W` (`twistField`), a tangent vector
`Y(x, μ)` lives at the site `x`. The **background covariant divergence** and **difference**

  `(D_W^* Y)(x) = ∑_μ (W(x - e_μ, μ)^* Y(x - e_μ, μ) W(x - e_μ, μ) - Y(x,μ))`,
  `(D_{W,μ} C)(x) = W(x,μ) C(x + e_μ) W(x,μ)^* - C(x)`

give the **gauge-fixing form** `∑_x τ ((D_W^* Y)(x)²)` (`gaugeFixingForm`) and the
**Faddeev–Popov form** `∑_x ∑_μ τ ((D_{W,μ} C)(x)²)` (`ghostForm`). The **Feynman-gauge form**
`feynmanForm` is the carrier's Hessian `backgroundHessian` (the second derivative of
`plaquetteAction` along `twistField`) plus the gauge-fixing form.

* `feynmanForm_one`: at `W = 1` the Feynman-gauge form is the flat Hessian `∑_p τ (F_p²)`
  (`backgroundHessian_one`, minimised by `isLeast_hessian_wilsonAction`) plus the flat
  gauge-fixing form.
* `gaugeFixingForm_curvatureField`: at the constant curvature background `U_f` the gauge-fixing
  form is `∑_{j,k} Re ⟪c_{jk}, G_{jk} c_{jk}⟫` for the sector fields `c_{jk}` (`sectorField`) and
  the magnetic operator `G_{jk}` (`gaugeKernel`) of charge `τ_j - τ_k`;
  `gaugeKernelSymbol_chargePhase`: **its symbol is `gaugeBlock`**.
* `ghostForm_curvatureField`, `ghostKernelSymbol_chargePhase`: the same for the Faddeev–Popov
  form; **its symbol is the lattice Laplacian `ε(κ) = ∑_μ 4 sin²(κ_μ/2)`, for every charge**.

Searched: the carrier (`flatCurl`, `deriv_deriv_plaquetteAction`, `isLeast_hessian_wilsonAction`;
no gauge-fixing, divergence or Faddeev–Popov form), Mathlib at the pin (none).
-/

@[expose] public section

open Complex Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge

/-! ### The background covariant divergence and difference -/

section Carrier

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] [Fintype ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- The adjoint `δ_W` of `D_W`, with incoming transport on each link:
`δ_W Y(x) = ∑_μ (W(x - e_μ, μ)^* Y(x - e_μ, μ) W(x - e_μ, μ) - Y(x,μ))`. -/
noncomputable def backgroundDivergence (Y : LatticeLink X ι → selfAdjoint A) (x : X) : A :=
  ∑ μ, CubicalCochain.covariantBwdDiff (e μ)
    (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, μ⟩)).toAlgEquiv.toLinearEquiv)
    (fun x ↦ (Y ⟨x, μ⟩ : A)) x

theorem backgroundDivergence_apply (Y : LatticeLink X ι → selfAdjoint A) (x : X) :
    backgroundDivergence e W Y x =
      ∑ μ, (unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (Y ⟨x - e μ, μ⟩ : A) - (Y ⟨x, μ⟩ : A)) := by
  unfold backgroundDivergence
  simp only [CubicalCochain.covariantBwdDiff_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  change (Unitary.conjStarAlgAut ℂ A (W ⟨x - e μ, μ⟩)).symm _ = _
  rw [Unitary.conjStarAlgAut_symm, Unitary.star_eq_inv]
  rfl

/-- **The gauge-fixing form** `∑_{x ∈ S} τ ((δ_W Y)(x)²)`. -/
noncomputable def gaugeFixingForm (τ : A →L[ℝ] ℝ) (S : Finset X)
    (Y : LatticeLink X ι → selfAdjoint A) : ℝ :=
  ∑ x ∈ S, τ (backgroundDivergence e W Y x * backgroundDivergence e W Y x)

/-- **The background covariant difference** `(D_{W,μ} C)(x) = W(x,μ) C(x + e_μ) W(x,μ)^* - C(x)`
of a field `C` on the sites. -/
noncomputable def backgroundDifference (C : X → selfAdjoint A) (x : X) (μ : ι) : A :=
  CubicalCochain.covariantFwdDiff (e μ)
    (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, μ⟩)).toAlgEquiv.toLinearEquiv)
    (fun x ↦ (C x : A)) x

omit [Fintype ι] in
theorem backgroundDifference_apply (C : X → selfAdjoint A) (x : X) (μ : ι) :
    backgroundDifference e W C x μ =
      unitaryConj (W ⟨x, μ⟩) (C (x + e μ) : A) - (C x : A) := rfl

/-- **The Faddeev–Popov form** `∑_{x ∈ S} ∑_μ τ ((D_{W,μ} C)(x)²)`. -/
noncomputable def ghostForm (τ : A →L[ℝ] ℝ) (S : Finset X) (C : X → selfAdjoint A) : ℝ :=
  ∑ x ∈ S, ∑ μ, τ (backgroundDifference e W C x μ * backgroundDifference e W C x μ)

theorem backgroundDivergence_one (Y : LatticeLink X ι → selfAdjoint A) (x : X) :
    backgroundDivergence e 1 Y x = ∑ μ, ((Y ⟨x - e μ, μ⟩ : A) - (Y ⟨x, μ⟩ : A)) := by
  simp [backgroundDivergence_apply, unitaryConj_apply]

omit [Fintype ι] in
theorem backgroundDifference_one (C : X → selfAdjoint A) (x : X) (μ : ι) :
    backgroundDifference e 1 C x μ = (C (x + e μ) : A) - (C x : A) := by
  simp [backgroundDifference_apply, unitaryConj_apply]

theorem isSelfAdjoint_backgroundDivergence (Y : LatticeLink X ι → selfAdjoint A) (x : X) :
    IsSelfAdjoint (backgroundDivergence e W Y x) := by
  rw [backgroundDivergence_apply]
  exact isSelfAdjoint_sum _ fun μ _ ↦ (isSelfAdjoint_unitaryConj _ (Y _).2).sub (Y _).2

omit [Fintype ι] in
theorem isSelfAdjoint_backgroundDifference (C : X → selfAdjoint A) (x : X) (μ : ι) :
    IsSelfAdjoint (backgroundDifference e W C x μ) :=
  (isSelfAdjoint_unitaryConj _ (C _).2).sub (C x).2

end Carrier

section Feynman

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The Feynman-gauge form at the background `W`**: the carrier's Hessian of the plaquette
action at `W` along `twistField` plus the gauge-fixing form. -/
noncomputable def feynmanForm (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (S : Finset X) (Y : LatticeLink X ι → selfAdjoint A) : ℝ :=
  backgroundHessian e W τ P Y + gaugeFixingForm e W τ S Y

/-- **At the trivial background the Feynman-gauge form is the flat Hessian plus the flat
gauge-fixing form.** -/
theorem feynmanForm_one (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (S : Finset X) (Y : LatticeLink X ι → selfAdjoint A) :
    feynmanForm e 1 τ P S Y = ∑ p ∈ P, τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) +
      ∑ x ∈ S, τ ((∑ μ, ((Y ⟨x, μ⟩ : A) - (Y ⟨x - e μ, μ⟩ : A))) *
        ∑ μ, ((Y ⟨x, μ⟩ : A) - (Y ⟨x - e μ, μ⟩ : A))) := by
  have hdiv (x : X) : backgroundDivergence e 1 Y x =
      -(∑ μ, ((Y ⟨x, μ⟩ : A) - (Y ⟨x - e μ, μ⟩ : A))) := by
    simp only [backgroundDivergence_one, ← Finset.sum_neg_distrib, neg_sub]
  simp only [feynmanForm, backgroundHessian_one e τ hτ, gaugeFixingForm, hdiv, neg_mul_neg]

end Feynman

/-! ### The sectors at the constant curvature background -/

section Sectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
theorem chargePhase_swap {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q : ℝ) (x y : ι → ℤ) :
    chargePhase q f y x = -chargePhase q f x y := by
  have h := chargePhase_self hf q (x + y)
  simp only [map_add, AddMonoidHom.add_apply, chargePhase_self hf] at h
  linarith

theorem phase_chargePhase_sub_unitVec {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q : ℝ)
    (x : ι → ℤ) (μ : ι) :
    MagneticKernel.phase (chargePhase q f) x (x - unitVec μ) =
      exp (((-(q * symGauge f ⟨x - unitVec μ, μ⟩) : ℝ) : ℂ) * I) := by
  have h := chargePhase_add_unitVec hf q (x - unitVec μ) μ
  rw [sub_add_cancel] at h
  rw [MagneticKernel.phase, chargePhase_swap hf q (x - unitVec μ) x, h]

theorem phase_chargePhase_add_unitVec {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q : ℝ)
    (x : ι → ℤ) (μ : ι) :
    MagneticKernel.phase (chargePhase q f) x (x + unitVec μ) =
      exp (((q * symGauge f ⟨x, μ⟩ : ℝ) : ℂ) * I) := by
  rw [MagneticKernel.phase, chargePhase_add_unitVec hf]

omit [DecidableEq n] in
theorem reTrace_mul_self_of_isSelfAdjoint {Z : Matrix n n ℂ} (hZ : IsSelfAdjoint Z) :
    reTrace n (Z * Z) = ∑ j, ∑ k, (star (Z j k) * Z j k).re := by
  have hH : Z.IsHermitian := hZ
  rw [reTrace_apply, trace, re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hH.apply k j, mul_comm]

/-! #### The gauge-fixing form -/

/-- The shifts `0` and `e_μ` of the two terms of the divergence in the direction `μ`. -/
def gaugeShift (a : ι × Bool) : ι → ℤ :=
  if a.2 then unitVec a.1 else 0

/-- The rows `e_μ` and `-e_μ` of the negative adjoint in direction `μ`. -/
def gaugeRow (a : ι × Bool) : Matrix Unit ι ℂ :=
  rowVec a.1 (if a.2 then -1 else 1)

/-- **The gauge-fixing operator of a sector**:
`G c = ∑_{a,b} mono (v_b - v_a) (e^{iθ(-v_a, v_b)} A_aᴴ A_b) c` for the shifts `gaugeShift`
and rows `gaugeRow`. -/
noncomputable def gaugeKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : (ι → ℤ) → ι → ℂ) :
    (ι → ℤ) → ι → ℂ :=
  ∑ a, ∑ b, MagneticKernel.mono θ (gaugeShift b - gaugeShift a)
    (MagneticKernel.phase θ (-gaugeShift a) (gaugeShift b) • ((gaugeRow a)ᴴ * gaugeRow b)) c

/-- **The symbol of the gauge-fixing operator of a sector** (`MagneticKernel.monoSymbol` of each
monomial of `gaugeKernel`). -/
noncomputable def gaugeKernelSymbol (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : ι → ℝ) :
    Matrix ι ι ℂ :=
  ∑ a, ∑ b, MagneticKernel.monoSymbol (gaugeShift b - gaugeShift a)
    (MagneticKernel.phase θ (-gaugeShift a) (gaugeShift b) • ((gaugeRow a)ᴴ * gaugeRow b)) κ

/-- The incoming adjoint at `U_f` is the negative of the magnetic monomial sum
with rows `gaugeRow`, for the phase of charge `τ_j - τ_k`. -/
theorem backgroundDivergence_curvatureField_apply (τ : n → ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ))
    (x : ι → ℤ) (j k : n) :
    (backgroundDivergence unitVec (curvatureField τ f) Y x : Matrix n n ℂ) j k =
      -((∑ a, MagneticKernel.mono (chargePhase (τ j - τ k) f) (gaugeShift a) (gaugeRow a)
        (sectorField Y j k)) x ()) := by
  have hp (y : ι → ℤ) : MagneticKernel.phase (chargePhase (τ j - τ k) f) y y = 1 := by
    simp [MagneticKernel.phase, chargePhase_self hf]
  simp only [backgroundDivergence_apply, Matrix.sum_apply, Matrix.sub_apply, curvatureField,
    diagPhase_inv, unitaryConj_diagPhase_apply, Finset.sum_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, gaugeShift, gaugeRow, ↓reduceIte, MagneticKernel.mono, Pi.smul_apply,
    smul_eq_mul, rowVec_mulVec, sub_zero, phase_chargePhase_sub_unitVec hf, Pi.neg_apply,
    sectorField, hp, one_mul, Bool.false_eq_true, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  push_cast
  ring_nf

/-- **The gauge-fixing form at the constant curvature background is a sum over the charged
sectors of the quadratic forms of the gauge-fixing operators**, for a finitely supported `Y` and
`S` containing the support of the divergence. -/
theorem gaugeFixingForm_curvatureField (τ : n → ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)}
    (hY : (Function.support Y).Finite) (S : Finset (ι → ℤ))
    (hS : ∀ x ∉ S, backgroundDivergence unitVec (curvatureField τ f) Y x = 0) :
    gaugeFixingForm unitVec (curvatureField τ f) (reTrace n) S Y =
      ∑ j, ∑ k, (MagneticKernel.pairing (sectorField Y j k)
        (gaugeKernel (chargePhase (τ j - τ k) f) (sectorField Y j k))).re := by
  set D : (ι → ℤ) → Matrix n n ℂ := backgroundDivergence unitVec (curvatureField τ f) Y
  have hpair (j k : n) : MagneticKernel.pairing (sectorField Y j k)
      (gaugeKernel (chargePhase (τ j - τ k) f) (sectorField Y j k)) =
        ∑ x ∈ S, star (D x j k) * D x j k := by
    have hc := finite_support_sectorField hY j k
    rw [gaugeKernel, MagneticKernel.pairing_sum hc]
    simp_rw [MagneticKernel.pairing_sum hc]
    rw [← MagneticKernel.pairing_sum_mono (chargePhase_self hf _) _ _ _ hc,
      MagneticKernel.pairing, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [D, backgroundDivergence_curvatureField_apply τ hf, dotProduct,
        Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, star_neg, neg_mul_neg]
    · intro x hx
      have h := backgroundDivergence_curvatureField_apply τ hf Y x j k
      have h0 : (backgroundDivergence unitVec (curvatureField τ f) Y x : Matrix n n ℂ) = 0 :=
        hS x hx
      rw [h0] at h
      have hz := congrArg Neg.neg h
      simp only [Matrix.zero_apply, neg_zero, neg_neg] at hz
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, ← hz,
         star_zero, zero_mul]
  have hsa (x : ι → ℤ) : IsSelfAdjoint (D x) :=
    isSelfAdjoint_backgroundDivergence (A := Matrix n n ℂ) unitVec (curvatureField τ f) Y x
  rw [gaugeFixingForm, Finset.sum_congr rfl fun x _ ↦ reTrace_mul_self_of_isSelfAdjoint (hsa x)]
  simp only [hpair, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- **The symbol of the gauge-fixing operator of charge `q` is the gauge-fixing block** of the
symbol of the background Feynman operator. -/
theorem gaugeKernelSymbol_chargePhase (q : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) :
    gaugeKernelSymbol (chargePhase q f) κ = gaugeBlock q f κ := by
  ext ρ σ
  obtain ⟨T, hT⟩ : ∃ T : Bool → Bool → ℂ, T = fun s t ↦
      MagneticKernel.monoSymbol (gaugeShift (σ, t) - gaugeShift (ρ, s))
        (MagneticKernel.phase (chargePhase q f) (-gaugeShift (ρ, s)) (gaugeShift (σ, t)) •
          ((gaugeRow (ρ, s))ᴴ * gaugeRow (σ, t))) κ ρ σ := ⟨_, rfl⟩
  have hterm (a b : ι × Bool) : MagneticKernel.monoSymbol (gaugeShift b - gaugeShift a)
      (MagneticKernel.phase (chargePhase q f) (-gaugeShift a) (gaugeShift b) •
        ((gaugeRow a)ᴴ * gaugeRow b)) κ ρ σ =
      if a.1 = ρ then (if b.1 = σ then T a.2 b.2 else 0) else 0 := by
    obtain ⟨μ, s⟩ := a
    obtain ⟨ν, t⟩ := b
    by_cases hμ : μ = ρ
    · subst hμ
      by_cases hν : ν = σ
      · subst hν; simp [hT]
      · simp only [↓reduceIte, hν]
        cases s <;> cases t <;> simp [MagneticKernel.monoSymbol, gaugeRow,
          rowVec_conjTranspose_mul_rowVec, hν]
    · simp only [hμ, ↓reduceIte]
      cases s <;> cases t <;> simp [MagneticKernel.monoSymbol, gaugeRow,
        rowVec_conjTranspose_mul_rowVec, hμ]
  simp only [gaugeKernelSymbol, Matrix.sum_apply, hterm, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  subst hT
  have hqf : q / 2 * f ρ σ = q * f ρ σ / 2 := by ring
  simp only [Fintype.sum_bool, gaugeShift, gaugeRow, ↓reduceIte, Bool.false_eq_true,
    rowVec_conjTranspose_mul_rowVec, MagneticKernel.monoSymbol, MagneticKernel.phase,
    Matrix.smul_apply, Matrix.single_apply, and_self, smul_eq_mul, mul_one, neg_zero, map_zero,
    AddMonoidHom.zero_apply, map_neg, AddMonoidHom.neg_apply,
    chargePhase_unitVec, hqf, sub_eq_add_neg, dotInt_add, dotInt_neg, dotInt_zero,
    dotInt_unitVec, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, map_one,
    gaugeBlock, offGaugeTerm]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul, mul_neg, neg_neg,
    Complex.exp_add, Complex.exp_neg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, inv_one,
    mul_one, one_mul]
  field_simp
  ring

/-! #### The Faddeev–Popov form -/

/-- The scalar field of the sector `(j, k)` of a field on the sites: `c(x) = C(x)_{jk}`. -/
def sectorScalar (C : (ι → ℤ) → selfAdjoint (Matrix n n ℂ)) (j k : n) :
    (ι → ℤ) → Unit → ℂ :=
  fun x _ ↦ (C x : Matrix n n ℂ) j k

/-- The shifts `0` and `-e_μ` of the two terms of the difference in the direction `μ`. -/
def ghostShift (μ : ι) (b : Bool) : ι → ℤ :=
  if b then -unitVec μ else 0

/-- The coefficients `-1` and `1` of the two terms of the difference. -/
def ghostRow (b : Bool) : Matrix Unit Unit ℂ :=
  fun _ _ ↦ if b then 1 else -1

/-- **The Faddeev–Popov operator of a sector**: `∑_μ ∑_{a,b} mono (v_b - v_a)
(e^{iθ(-v_a, v_b)} A_aᴴ A_b)` for the shifts `ghostShift μ` and rows `ghostRow`. -/
noncomputable def ghostKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : (ι → ℤ) → Unit → ℂ) :
    (ι → ℤ) → Unit → ℂ :=
  ∑ μ, ∑ a, ∑ b, MagneticKernel.mono θ (ghostShift μ b - ghostShift μ a)
    (MagneticKernel.phase θ (-ghostShift μ a) (ghostShift μ b) • ((ghostRow a)ᴴ * ghostRow b)) c

/-- **The symbol of the Faddeev–Popov operator of a sector.** -/
noncomputable def ghostKernelSymbol (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : ι → ℝ) :
    Matrix Unit Unit ℂ :=
  ∑ μ, ∑ a, ∑ b, MagneticKernel.monoSymbol (ghostShift μ b - ghostShift μ a)
    (MagneticKernel.phase θ (-ghostShift μ a) (ghostShift μ b) • ((ghostRow a)ᴴ * ghostRow b)) κ

/-- **The sector entries of the difference at `U_f` are sums of magnetic monomials** of the
sector scalar field. -/
theorem backgroundDifference_curvatureField_apply (τ : n → ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (C : (ι → ℤ) → selfAdjoint (Matrix n n ℂ)) (x : ι → ℤ)
    (μ : ι) (j k : n) :
    (backgroundDifference unitVec (curvatureField τ f) C x μ : Matrix n n ℂ) j k =
      (∑ b, MagneticKernel.mono (chargePhase (τ j - τ k) f) (ghostShift μ b) (ghostRow b)
        (sectorScalar C j k)) x () := by
  have hp (y : ι → ℤ) : MagneticKernel.phase (chargePhase (τ j - τ k) f) y y = 1 := by
    simp [MagneticKernel.phase, chargePhase_self hf]
  simp only [backgroundDifference_apply, Matrix.sub_apply, curvatureField,
    unitaryConj_diagPhase_apply, Finset.sum_apply, Fintype.sum_bool, ghostShift, ghostRow,
    ↓reduceIte, MagneticKernel.mono, Pi.smul_apply, smul_eq_mul, sub_zero, sub_neg_eq_add,
    phase_chargePhase_add_unitVec hf, sectorScalar, hp, one_mul, Bool.false_eq_true,
    Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  ring_nf

/-- **The Faddeev–Popov form at the constant curvature background is a sum over the charged
sectors of the quadratic forms of the Faddeev–Popov operators**, for a finitely supported `C` and
`S` containing the support of the differences. -/
theorem ghostForm_curvatureField (τ : n → ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {C : (ι → ℤ) → selfAdjoint (Matrix n n ℂ)} (hC : (Function.support C).Finite)
    (S : Finset (ι → ℤ))
    (hS : ∀ x ∉ S, ∀ μ, backgroundDifference unitVec (curvatureField τ f) C x μ = 0) :
    ghostForm unitVec (curvatureField τ f) (reTrace n) S C =
      ∑ j, ∑ k, (MagneticKernel.pairing (sectorScalar C j k)
        (ghostKernel (chargePhase (τ j - τ k) f) (sectorScalar C j k))).re := by
  set D : (ι → ℤ) → ι → Matrix n n ℂ := backgroundDifference unitVec (curvatureField τ f) C
  have hc (j k : n) : (Function.support (sectorScalar C j k)).Finite := by
    refine hC.subset fun x hx ↦ ?_
    intro h
    apply hx
    funext u
    simp [sectorScalar, h]
  have hpair (j k : n) : MagneticKernel.pairing (sectorScalar C j k)
      (ghostKernel (chargePhase (τ j - τ k) f) (sectorScalar C j k)) =
        ∑ x ∈ S, ∑ μ, star (D x μ j k) * D x μ j k := by
    rw [ghostKernel, MagneticKernel.pairing_sum (hc j k)]
    simp_rw [MagneticKernel.pairing_sum (hc j k)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← MagneticKernel.pairing_sum_mono (chargePhase_self hf _) _ _ _ (hc j k),
      MagneticKernel.pairing, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [D, backgroundDifference_curvatureField_apply τ hf, dotProduct,
        Finset.univ_unique, Finset.sum_singleton, Pi.star_apply]
    · intro x hx
      have h := backgroundDifference_curvatureField_apply τ hf C x μ j k
      have h0 : (backgroundDifference unitVec (curvatureField τ f) C x μ : Matrix n n ℂ) = 0 :=
        hS x hx μ
      rw [h0] at h
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, ← h,
        Matrix.zero_apply, star_zero, zero_mul]
  have hsa (x : ι → ℤ) (μ : ι) : IsSelfAdjoint (D x μ) :=
    isSelfAdjoint_backgroundDifference (A := Matrix n n ℂ) unitVec (curvatureField τ f) C x μ
  have hre (x : ι → ℤ) (μ : ι) : reTrace n (D x μ * D x μ) =
      ∑ j, ∑ k, (star (D x μ j k) * D x μ j k).re :=
    reTrace_mul_self_of_isSelfAdjoint (hsa x μ)
  have hcomm (g : (ι → ℤ) → ι → n → n → ℝ) :
      ∑ x ∈ S, ∑ μ, ∑ j, ∑ k, g x μ j k = ∑ j, ∑ k, ∑ x ∈ S, ∑ μ, g x μ j k :=
    calc ∑ x ∈ S, ∑ μ, ∑ j, ∑ k, g x μ j k = ∑ x ∈ S, ∑ j, ∑ μ, ∑ k, g x μ j k :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x ∈ S, ∑ j, ∑ k, ∑ μ, g x μ j k :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ x ∈ S, ∑ k, ∑ μ, g x μ j k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ x ∈ S, ∑ μ, g x μ j k := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [ghostForm]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ hre x μ]
  simp only [hpair, re_sum]
  exact hcomm fun x μ j k ↦ (star (D x μ j k) * D x μ j k).re

/-- **The symbol of the Faddeev–Popov operator is the lattice Laplacian, for every charge**:
`ε(κ) = ∑_μ 4 sin²(κ_μ/2)`. -/
theorem ghostKernelSymbol_chargePhase (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (κ : ι → ℝ) :
    ghostKernelSymbol (chargePhase q f) κ = (latticeLaplaceSymbol κ : ℂ) • 1 := by
  ext u v
  have hdiag (μ : ι) : f μ μ = 0 := by linarith [hf μ μ]
  simp only [ghostKernelSymbol, Matrix.sum_apply, Fintype.sum_bool, ghostShift, ghostRow,
    ↓reduceIte, Bool.false_eq_true, MagneticKernel.monoSymbol, MagneticKernel.phase,
    Matrix.smul_apply, smul_eq_mul, sub_zero, zero_sub, neg_neg, neg_zero, sub_self, map_zero,
    AddMonoidHom.zero_apply, map_neg, AddMonoidHom.neg_apply, dotInt_neg, dotInt_zero,
    dotInt_unitVec, Complex.ofReal_zero, zero_mul, neg_mul, Complex.exp_zero, one_mul,
    Matrix.mul_apply, conjTranspose_apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.one_apply, Subsingleton.elim u v, mul_one, star_neg, star_one, chargePhase_unitVec,
    hdiag, mul_zero, latticeLaplaceSymbol_eq_sum_cos, Complex.ofReal_sum, Matrix.add_apply,
    one_smul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
    Complex.cos, neg_mul, Complex.exp_neg, Complex.ofReal_neg, mul_neg, inv_inv]
  ring

end Sectors

end LatticeGauge
