/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbelianGluon
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSymbolSymmetry

/-!
# Hypercubic symmetry of the sector heat Hessian kernels

The heat Hessian kernels `K^gl_σ = Re hessHeat (feynmanFamily q c).herm σ` and
`K^gh_σ = Re hessHeat (ghostFamily ι) σ` of the sector operators at abelian backgrounds have
isotropic second moments, so the reference coefficient of a sector is the proper-time transform
of their coupling-increment coefficients.

* `trace_gluonH2_signedConj`, `trace_gluonH1_mul_self_signedConj`: `tr H₂` and `tr H₁²` of the
  gluon symbols are invariant under `(f, κ) ↦ (r f rᵀ, r κ)`, `r` a signed permutation; hence
  (`MagneticKernel.heatCoeff_two_signedConj`) `cfCoeffD_feynman_signedConj`,
  `cfCoeffD_ghost_signedConj`: the coefficients along the constant curvature field are
  invariant under the signed permutations of the curvature.
* `eq_zero_of_forall_antisymm_sum_eq_zero`: polarisation on antisymmetric arrays;
  `secondMomentD_signedConj`, `secondMomentD_perm`, `secondMomentD_reflect`: for a symmetric
  gauge-invariant kernel, invariance of `cf` under the signed permutations is invariance of the
  second moments.
* `LinkFamily.IsCovariant.cfCoeffD_eq_quarter_of_signedConj`, `cfCoeffD_feynman_eq_quarter`,
  `cfCoeffD_ghost_eq_quarter`: **`cf(K_σ, f) = ¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²`, unconditionally,
  for the gluon and ghost kernels.**
* `sectorReference_eq_incrementCoeffD`: **`sectorReference q c f η = ¼ ∑ f² (½ ∫ σ⁻¹ e^{-η²σ}
  β^gl(σ) - q² ∫ σ⁻¹ e^{-η²σ} β^gh(σ))`**, `β(σ)` the coupling-increment coefficients; and
  `referenceCoeff_eq_incrementCoeffD`: **the reference coefficient does not depend on the
  curvature.**
-/

@[expose] public section

open Complex Finset MagneticKernel MagneticSymbol SignedPerm

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The traces of the gluon symbols -/

section Symbols

variable (q c : ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem signedConj_half_mul (r : SignedPerm ι) (f : ι → ι → ℝ) :
    signedConj r (fun a b ↦ q / 2 * f a b) = fun a b ↦ q / 2 * signedConj r f a b := by
  funext a b
  simp only [signedConj]
  ring

theorem trace_gluonH2 {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    (gluonH2 q c f κ).trace = ((∑ ρ, ∑ σ', -((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 *
      (1 - Real.cos (κ σ'))) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hρ : f ρ ρ = 0 := by linarith [hf ρ ρ]
  simp only [Matrix.diag, gluonH2, ↓reduceIte]
  rw [Finset.sum_erase _ (by simp [hρ])]
  push_cast
  rfl

theorem trace_gluonH2_signedConj (r : SignedPerm ι) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    (gluonH2 q c (signedConj r f) (r • κ)).trace = (gluonH2 q c f κ).trace := by
  rw [trace_gluonH2 q c (signedConj_antisymm r hf), trace_gluonH2 q c hf]
  congr 1
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [signedConj_apply_apply, SignedPerm.smul_apply_apply, cos_units_mul]
  have h1 := units_cast_mul_self (r.left (r.right ρ))
  have h2 := units_cast_mul_self (r.left (r.right σ'))
  linear_combination (-(c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 * (1 - Real.cos (κ σ'))) *
    (((r.left (r.right σ') : ℤ) : ℝ) ^ 2 * h1 + h2)

theorem gluonH1_apply_self {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) (ρ : ι) :
    gluonH1 q f κ ρ ρ = ((∑ σ', q * f ρ σ' * Real.sin (κ σ') : ℝ) : ℂ) := by
  have hρ : f ρ ρ = 0 := by linarith [hf ρ ρ]
  simp only [gluonH1, ↓reduceIte]
  rw [Finset.sum_erase _ (by simp [hρ])]

theorem two_add_two_cos (x : ℝ) :
    ((2 + 2 * Real.cos x : ℝ) : ℂ) = (1 + exp ((x : ℂ) * I)) * (1 + exp (-(x : ℂ) * I)) := by
  have h1 : exp ((x : ℂ) * I) * exp (-(x : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have h2 : Complex.cos (x : ℂ) = (exp ((x : ℂ) * I) + exp (-(x : ℂ) * I)) / 2 := by
    rw [Complex.cos]
  push_cast
  rw [h2]
  linear_combination -h1

theorem gluonH1_mul_gluonH1_of_ne {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (κ : ι → ℝ) {ρ σ : ι} (h : ρ ≠ σ) :
    gluonH1 q f κ ρ σ * gluonH1 q f κ σ ρ = (((q * f ρ σ / 2) ^ 2 *
      ((2 + 2 * Real.cos (κ ρ)) * (2 + 2 * Real.cos (κ σ))) : ℝ) : ℂ) := by
  simp only [gluonH1, h, Ne.symm h, ↓reduceIte, hf ρ σ]
  have e1 : exp (((κ ρ - κ σ : ℝ) : ℂ) * I) =
      exp ((κ ρ : ℂ) * I) * exp (-(κ σ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : exp (((κ σ - κ ρ : ℝ) : ℂ) * I) =
      exp ((κ σ : ℂ) * I) * exp (-(κ ρ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : ((((q * f ρ σ / 2) ^ 2 *
      ((2 + 2 * Real.cos (κ ρ)) * (2 + 2 * Real.cos (κ σ)))) : ℝ) : ℂ) =
      ((q * f ρ σ / 2 : ℝ) : ℂ) ^ 2 * (((2 + 2 * Real.cos (κ ρ) : ℝ) : ℂ) *
        ((2 + 2 * Real.cos (κ σ) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [e1, e2, hR, two_add_two_cos, two_add_two_cos]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The terms of `tr H₁²`: the squares of the diagonal entries and the products of the
off-diagonal ones. -/
noncomputable def gluonH1SqTerm (f : ι → ι → ℝ) (κ : ι → ℝ) (ρ σ : ι) : ℝ :=
  if ρ = σ then (∑ σ', q * f ρ σ' * Real.sin (κ σ')) ^ 2
  else (q * f ρ σ / 2) ^ 2 * ((2 + 2 * Real.cos (κ ρ)) * (2 + 2 * Real.cos (κ σ)))

theorem trace_gluonH1_mul_self {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    (gluonH1 q f κ * gluonH1 q f κ).trace =
      ((∑ ρ, ∑ σ, gluonH1SqTerm q f κ ρ σ : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : ρ = σ
  · subst h
    rw [gluonH1_apply_self q hf, gluonH1SqTerm, ite_eq_left rfl]
    push_cast
    ring
  · rw [gluonH1_mul_gluonH1_of_ne q hf κ h, gluonH1SqTerm, ite_eq_right h]

theorem gluonH1SqTerm_signedConj (r : SignedPerm ι) (f : ι → ι → ℝ) (κ : ι → ℝ) (ρ σ : ι) :
    gluonH1SqTerm q (signedConj r f) (r • κ) (r.right ρ) (r.right σ) =
      gluonH1SqTerm q f κ ρ σ := by
  simp only [gluonH1SqTerm, r.right.injective.eq_iff]
  split_ifs with h
  · have e : ∑ σ', q * signedConj r f (r.right ρ) σ' * Real.sin ((r • κ) σ') =
        ((r.left (r.right ρ) : ℤ) : ℝ) * ∑ σ', q * f ρ σ' * Real.sin (κ σ') := by
      rw [← Equiv.sum_comp r.right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [signedConj_apply_apply, SignedPerm.smul_apply_apply, sin_units_mul]
      have h2 := units_cast_mul_self (r.left (r.right σ'))
      linear_combination q * ((r.left (r.right ρ) : ℤ) : ℝ) * f ρ σ' * Real.sin (κ σ') * h2
    rw [e, mul_pow, sq (((r.left (r.right ρ) : ℤ) : ℝ)), units_cast_mul_self, one_mul]
  · rw [signedConj_apply_apply, SignedPerm.smul_apply_apply, SignedPerm.smul_apply_apply,
      cos_units_mul, cos_units_mul]
    have h1 := units_cast_mul_self (r.left (r.right ρ))
    have h2 := units_cast_mul_self (r.left (r.right σ))
    set t1 := ((r.left (r.right ρ) : ℤ) : ℝ)
    set t2 := ((r.left (r.right σ) : ℤ) : ℝ)
    linear_combination (q * f ρ σ / 2) ^ 2 *
      ((2 + 2 * Real.cos (κ ρ)) * (2 + 2 * Real.cos (κ σ))) * (t2 * t2 * h1 + h2)

theorem trace_gluonH1_mul_self_signedConj (r : SignedPerm ι) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    (gluonH1 q (signedConj r f) (r • κ) * gluonH1 q (signedConj r f) (r • κ)).trace =
      (gluonH1 q f κ * gluonH1 q f κ).trace := by
  rw [trace_gluonH1_mul_self q (signedConj_antisymm r hf), trace_gluonH1_mul_self q hf]
  congr 1
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  exact Finset.sum_congr rfl fun σ _ ↦ gluonH1SqTerm_signedConj q r f κ ρ σ

end Symbols

/-! ### Polarisation on antisymmetric arrays -/

section Polarisation

/-- The elementary matrix `E_{ab}`. -/
def elemUnit (a b : ι) : ι → ι → ℝ := fun κ μ ↦ if κ = a ∧ μ = b then 1 else 0

/-- The antisymmetric elementary matrix `E_{ab} - E_{ba}`. -/
def antisymmUnit (a b : ι) : ι → ι → ℝ := fun κ μ ↦ elemUnit a b κ μ - elemUnit a b μ κ

omit [Fintype ι] in
theorem antisymmUnit_antisymm (a b κ μ : ι) :
    antisymmUnit a b μ κ = -antisymmUnit a b κ μ := by
  simp only [antisymmUnit]
  ring

theorem sum_elemUnit_mul (a b : ι) (g : ι → ι → ℝ) :
    ∑ κ, ∑ μ, elemUnit a b κ μ * g κ μ = g a b := by
  rw [Finset.sum_eq_single a (fun κ _ hκ ↦ by simp [elemUnit, hκ]) (by simp)]
  rw [Finset.sum_eq_single b (fun μ _ hμ ↦ by simp [elemUnit, hμ]) (by simp)]
  simp [elemUnit]

theorem sum_elemUnit_swap_mul (a b : ι) (g : ι → ι → ℝ) :
    ∑ κ, ∑ μ, elemUnit a b μ κ * g κ μ = g b a := by
  rw [Finset.sum_eq_single b (fun κ _ hκ ↦ Finset.sum_eq_zero fun μ _ ↦ by
    simp [elemUnit, hκ]) (by simp)]
  rw [Finset.sum_eq_single a (fun μ _ hμ ↦ by simp [elemUnit, hμ]) (by simp)]
  simp [elemUnit]

theorem sum_antisymmUnit_mul (a b : ι) (g : ι → ι → ℝ) :
    ∑ κ, ∑ μ, antisymmUnit a b κ μ * g κ μ = g a b - g b a := by
  simp only [antisymmUnit, sub_mul, Finset.sum_sub_distrib, sum_elemUnit_mul,
    sum_elemUnit_swap_mul]

/-- **An antisymmetric, pair-symmetric array is determined by its quadratic form on the
antisymmetric matrices**: if `∑ f_{κμ} f_{λν} D_{μκ,νλ} = 0` for every antisymmetric `f`, then
`D = 0`. -/
theorem eq_zero_of_forall_antisymm_sum_eq_zero {D : ι → ι → ι → ι → ℝ}
    (h12 : ∀ μ κ ν l, D μ κ ν l = -D κ μ ν l) (h34 : ∀ μ κ ν l, D μ κ ν l = -D μ κ l ν)
    (hc : ∀ μ κ ν l, D μ κ ν l = D ν l μ κ)
    (h : ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) →
      ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν * D μ κ ν l = 0) (μ κ ν l : ι) :
    D μ κ ν l = 0 := by
  set Bil : (ι → ι → ℝ) → (ι → ι → ℝ) → ℝ := fun f g ↦
    ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * g l ν * D μ κ ν l
  have hbil (a b c d : ι) : Bil (antisymmUnit a b) (antisymmUnit c d) = 4 * D b a d c := by
    simp only [Bil]
    have e : ∀ κ' μ', ∑ l', ∑ ν', antisymmUnit a b κ' μ' * antisymmUnit c d l' ν' *
        D μ' κ' ν' l' = antisymmUnit a b κ' μ' * (2 * D μ' κ' d c) := by
      intro κ' μ'
      have := sum_antisymmUnit_mul c d (fun l' ν' ↦ D μ' κ' ν' l')
      rw [h34 μ' κ' c d] at this
      rw [show 2 * D μ' κ' d c = D μ' κ' d c - -D μ' κ' d c by ring, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l' _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν' _ ↦ by ring
    simp only [e]
    rw [sum_antisymmUnit_mul a b (fun κ' μ' ↦ 2 * D μ' κ' d c), h12 a b d c]
    ring
  have hA := h (antisymmUnit κ μ) (antisymmUnit_antisymm κ μ)
  have hB := h (antisymmUnit l ν) (antisymmUnit_antisymm l ν)
  have hAB := h (fun x y ↦ antisymmUnit κ μ x y + antisymmUnit l ν x y) fun x y ↦ by
    simp only [antisymmUnit_antisymm κ μ x y, antisymmUnit_antisymm l ν x y]
    ring
  have hexp : ∑ κ', ∑ μ', ∑ l', ∑ ν', (antisymmUnit κ μ κ' μ' + antisymmUnit l ν κ' μ') *
      (antisymmUnit κ μ l' ν' + antisymmUnit l ν l' ν') * D μ' κ' ν' l' =
      (∑ κ', ∑ μ', ∑ l', ∑ ν', antisymmUnit κ μ κ' μ' * antisymmUnit κ μ l' ν' * D μ' κ' ν' l') +
      Bil (antisymmUnit κ μ) (antisymmUnit l ν) + Bil (antisymmUnit l ν) (antisymmUnit κ μ) +
      ∑ κ', ∑ μ', ∑ l', ∑ ν', antisymmUnit l ν κ' μ' * antisymmUnit l ν l' ν' *
        D μ' κ' ν' l' := by
    simp only [Bil, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hA, hB, hbil, hbil, hc ν l μ κ] at hAB
  linarith

end Polarisation

/-! ### Hypercubic invariance of the second moments -/

section Moments

variable {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}

/-- The sign `t_a` of a signed permutation as a real number. -/
noncomputable abbrev signR (r : SignedPerm ι) (a : ι) : ℝ := ((r.left a : ℤ) : ℝ)

theorem cfCoeffD_signedConj_eq (hK : MomentSummable K) (r : SignedPerm ι) (f : ι → ι → ℝ) :
    cfCoeffD K (signedConj r f) = 1 / 8 * ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν *
      (signR r (r.right μ) * signR r (r.right κ) * signR r (r.right ν) * signR r (r.right l) *
        secondMomentD K (r.right μ) (r.right κ) (r.right ν) (r.right l)) := by
  rw [cfCoeffD_eq hK]
  congr 1
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [signedConj_apply_apply, signedConj_apply_apply]
  ring

/-- **The second moments of a symmetric gauge-invariant kernel are invariant under a signed
permutation `r` as soon as its coefficient along the constant curvature fields is**:
`t_{σμ} t_{σκ} t_{σν} t_{σλ} m_{σμ σκ, σν σλ} = m_{μκ,νλ}` if `cf(K, r f rᵀ) = cf(K, f)` for every
antisymmetric `f`. -/
theorem secondMomentD_signedConj (hK : MomentSummable K) (hsymm : ∀ b b', K b b' = K b' b)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (hq : ∀ b ν l, ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' = 0)
    (r : SignedPerm ι)
    (hcf : ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) → cfCoeffD K (signedConj r f) = cfCoeffD K f)
    (μ κ ν l : ι) :
    signR r (r.right μ) * signR r (r.right κ) * signR r (r.right ν) * signR r (r.right l) *
      secondMomentD K (r.right μ) (r.right κ) (r.right ν) (r.right l) =
        secondMomentD K μ κ ν l := by
  have h34 := secondMomentD_eq_neg_swap hK h₁ hq
  have hc := secondMomentD_comm (ι := ι) hsymm
  have h12 (μ κ ν l : ι) : secondMomentD K μ κ ν l = -secondMomentD K κ μ ν l := by
    rw [hc, h34, hc ν l κ μ]
  set D : ι → ι → ι → ι → ℝ := fun μ κ ν l ↦
    signR r (r.right μ) * signR r (r.right κ) * signR r (r.right ν) * signR r (r.right l) *
      secondMomentD K (r.right μ) (r.right κ) (r.right ν) (r.right l) -
        secondMomentD K μ κ ν l with hD
  have hD0 := eq_zero_of_forall_antisymm_sum_eq_zero (D := D)
    (fun μ κ ν l ↦ by simp only [hD]; rw [h12 (r.right μ), h12 μ]; ring)
    (fun μ κ ν l ↦ by simp only [hD]; rw [h34 (r.right μ), h34 μ]; ring)
    (fun μ κ ν l ↦ by simp only [hD]; rw [hc (r.right μ), hc μ]; ring)
    (fun f hf ↦ by
      have e1 := cfCoeffD_signedConj_eq hK r f
      have e2 := cfCoeffD_eq hK f
      have e3 := hcf f hf
      simp only [hD, mul_sub, Finset.sum_sub_distrib]
      rw [e1, e2] at e3
      linarith)
    μ κ ν l
  simp only [hD] at hD0
  linarith

theorem secondMomentD_perm (hK : MomentSummable K) (hsymm : ∀ b b', K b b' = K b' b)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (hq : ∀ b ν l, ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' = 0)
    (hcf : ∀ (r : SignedPerm ι) (f : ι → ι → ℝ), (∀ a b, f b a = -f a b) →
      cfCoeffD K (signedConj r f) = cfCoeffD K f)
    (π : Equiv.Perm ι) (μ κ ν l : ι) :
    secondMomentD K (π μ) (π κ) (π ν) (π l) = secondMomentD K μ κ ν l := by
  have := secondMomentD_signedConj hK hsymm h₁ hq (SemidirectProduct.inr π) (hcf _) μ κ ν l
  simpa [signR, SemidirectProduct.left_inr, SemidirectProduct.right_inr] using this

theorem secondMomentD_reflect (hK : MomentSummable K) (hsymm : ∀ b b', K b b' = K b' b)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (hq : ∀ b ν l, ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' = 0)
    (hcf : ∀ (r : SignedPerm ι) (f : ι → ι → ℝ), (∀ a b, f b a = -f a b) →
      cfCoeffD K (signedConj r f) = cfCoeffD K f)
    (ρ μ κ ν l : ι) :
    secondMomentD K μ κ ν l = (if μ = ρ then -1 else 1) * (if κ = ρ then -1 else 1) *
      (if ν = ρ then -1 else 1) * (if l = ρ then -1 else 1) * secondMomentD K μ κ ν l := by
  have := secondMomentD_signedConj hK hsymm h₁ hq
    (SemidirectProduct.inl (Pi.mulSingle ρ (-1))) (hcf _) μ κ ν l
  have ht (a : ι) : signR (SemidirectProduct.inl (Pi.mulSingle ρ (-1)) : SignedPerm ι) a =
      if a = ρ then -1 else 1 := by
    simp only [signR, SemidirectProduct.left_inl, Pi.mulSingle_apply]
    split_ifs <;> simp
  simp only [SemidirectProduct.right_inl, Equiv.Perm.one_apply, ht] at this
  exact this.symm

end Moments

/-! ### The sector kernels -/

section Sectors

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

/-- **The coefficient along the constant curvature field of the heat Hessian kernel of a covariant
family is `¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²` when it is invariant under the signed permutations of
the curvature.** -/
theorem LinkFamily.IsCovariant.cfCoeffD_eq_quarter_of_signedConj {q : ℝ} (hF : F.IsCovariant q)
    (σ : ℝ) (hcf : ∀ (r : SignedPerm ι) (f : ι → ι → ℝ), (∀ a b, f b a = -f a b) →
      cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) (signedConj r f) =
        cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) f)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) {μ ν : ι} (hμν : μ ≠ ν) :
    cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) f =
      1 / 4 * incrementCoeffD (fun b b' ↦ (hessHeat F σ b b').re) μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  have hK := momentSummable_re_hessHeat hR hv hγ hΓ0 hΓ σ
  have hsymm (b b' : LatticeLink (ι → ℤ) ι) :
      (hessHeat F σ b b').re = (hessHeat F σ b' b).re := by
    rw [hessHeat, hessHeat]
    exact congrArg Complex.re (tsum_congr fun N ↦ by rw [hessN_comm])
  have h₁ (b : LatticeLink (ι → ℤ) ι) (ν' : ι) :
      ∑' b', (if b'.dir = ν' then (hessHeat F σ b b').re else 0) = 0 := by
    have := hF.tsum_re_hessHeat_mul_linkGrad (A := 1) (k := 0)
      (fun x ↦ (x ν' : ℝ)) (fun l ↦ by rw [linkGrad_coord]; split_ifs <;> simp) σ b
    refine (tsum_congr fun b' ↦ ?_).trans this
    rw [linkGrad_coord]
    split_ifs <;> simp
  have hq (b : LatticeLink (ι → ℤ) ι) (ν' l : ι) :
      ∑' b', (hessHeat F σ b b').re * linkGrad (fun x : ι → ℤ ↦ (x ν' : ℝ) * x l) b' = 0 := by
    refine hF.tsum_re_hessHeat_mul_linkGrad (A := 2) (k := 1) _ (fun b' ↦ ?_) σ b
    rw [linkGrad_quadratic]
    have h1 := abs_le_oneNorm b'.site l
    have h2 := abs_le_oneNorm b'.site ν'
    refine (abs_add_three _ _ _).trans ?_
    have e1 : |(if b'.dir = ν' then (b'.site l : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h1, oneNorm_nonneg]
    have e2 : |(if b'.dir = l then (b'.site ν' : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h2, oneNorm_nonneg]
    have e3 : |(if b'.dir = ν' ∧ b'.dir = l then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    linarith
  exact cfCoeffD_eq_quarter_incrementCoeffD_mul_of_invariant hK hf hsymm h₁ hq
    (secondMomentD_perm hK hsymm h₁ hq hcf) (secondMomentD_reflect hK hsymm h₁ hq hcf) hμν

end Sectors

/-! ### The gluon and ghost kernels -/

section Reference

variable [LinearOrder ι]

/-- **The coefficient along the constant curvature field of the gluon heat Hessian kernel is
invariant under the signed permutations of the curvature**: both sides are the heat coefficient
of order two of the Hermitian Feynman operator, a Brillouin-zone integral of a trace invariant
under `(f, κ) ↦ (r f rᵀ, r κ)`. -/
theorem cfCoeffD_feynman_signedConj (q c : ℝ) (σ : ℝ) (r : SignedPerm ι) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) :
    cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) (signedConj r f) =
      cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f := by
  obtain ⟨J, h₀, ⟨r₁, hJ⟩, hJ1, hJ2, hcf, -⟩ := exists_feynman_hessHeat q c hf
  obtain ⟨J', h₀', ⟨r₂, hJ'⟩, hJ1', hJ2', hcf', -⟩ :=
    exists_feynman_hessHeat q c (signedConj_antisymm r hf)
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  rw [← hcf σ, ← hcf' σ, ← signedConj_half_mul,
    heatCoeff_two_signedConj r _ hΘ J J' h₀ h₀' hJ hJ' (fun κ ↦ by
      rw [hJ2', hJ2]; exact trace_gluonH2_signedConj q c r hf κ) (fun κ ↦ by
      rw [hJ1', hJ1]; exact trace_gluonH1_mul_self_signedConj q r hf κ) σ]

omit [LinearOrder ι] in
/-- **The coefficient along the constant curvature field of the Faddeev–Popov heat Hessian kernel
is invariant under the signed permutations of the curvature.** -/
theorem cfCoeffD_ghost_signedConj (σ : ℝ) (r : SignedPerm ι) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) :
    cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) (signedConj r f) =
      cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) f := by
  obtain ⟨J, h₀, ⟨r₁, hJ⟩, hJ1, hJ2, hcf, -⟩ := exists_ghost_hessHeat (ι := ι) 1 hf
  obtain ⟨J', h₀', ⟨r₂, hJ'⟩, hJ1', hJ2', hcf', -⟩ :=
    exists_ghost_hessHeat (ι := ι) 1 (signedConj_antisymm r hf)
  have hΘ : ∀ a b, (fun a b ↦ 1 / 2 * f a b) b a = -(fun a b ↦ 1 / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  rw [one_smul] at hcf hcf'
  rw [← hcf σ, ← hcf' σ, ← signedConj_half_mul,
    heatCoeff_two_signedConj r _ hΘ J J' h₀ h₀' hJ hJ' (fun κ ↦ by
      rw [hJ2', hJ2]) (fun κ ↦ by rw [hJ1', hJ1]) σ]

/-- **The gluon heat Hessian kernel**: its coefficient along the constant curvature field is
`¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²`, for every `μ ≠ ν` and antisymmetric `f`. -/
theorem cfCoeffD_feynman_eq_quarter (q c σ : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {μ ν : ι} (hμν : μ ≠ ν) :
    cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f =
      1 / 4 * incrementCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) μ ν *
        ∑ κ, ∑ l, f κ l ^ 2 :=
  (isCovariant_feynmanFamily q c).herm.cfCoeffD_eq_quarter_of_signedConj σ
    (fun r _ hf ↦ cfCoeffD_feynman_signedConj q c σ r hf) hf hμν

omit [LinearOrder ι] in
/-- **The Faddeev–Popov heat Hessian kernel**: its coefficient along the constant curvature field
is `¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²`. -/
theorem cfCoeffD_ghost_eq_quarter (σ : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {μ ν : ι} (hμν : μ ≠ ν) :
    cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) f =
      1 / 4 * incrementCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) μ ν *
        ∑ κ, ∑ l, f κ l ^ 2 :=
  isCovariant_ghostFamily.cfCoeffD_eq_quarter_of_signedConj σ
    (fun r _ hf ↦ cfCoeffD_ghost_signedConj σ r hf) hf hμν

/-- **The reference coefficient of a sector is `¼ ∑ f²` times the proper-time transform of the
coupling-increment coefficients of the gluon and ghost heat Hessian kernels**:
`sectorReference q c f η = ¼ ∑ f² (½ ∫ σ⁻¹ e^{-η²σ} β^gl(σ) dσ - q² ∫ σ⁻¹ e^{-η²σ} β^gh(σ) dσ)`,
`β(σ) = ∑_u Π_{μν}(u) u_μ u_ν` for any `μ ≠ ν`. -/
theorem sectorReference_eq_incrementCoeffD (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {η : ℝ} (hη : 0 < η) {μ ν : ι} (hμν : μ ≠ ν) :
    sectorReference q c f η = 1 / 4 * (∑ κ, ∑ l, f κ l ^ 2) *
      (1 / 2 * (∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          incrementCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) μ ν) -
        q ^ 2 * ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          incrementCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) μ ν) := by
  rw [sectorReference_eq_hessHeat q c hf hη]
  simp_rw [cfCoeffD_feynman_eq_quarter q c _ hf hμν, cfCoeffD_ghost_eq_quarter _ hf hμν]
  set S := ∑ κ, ∑ l, f κ l ^ 2
  have e (g : ℝ → ℝ) : ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) * (1 / 4 * g σ * S) =
      1 / 4 * S * ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) * g σ := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext σ
    ring
  rw [e, e]
  ring

/-- **The reference coefficient does not depend on the curvature**: for every nonzero
antisymmetric `f`, `referenceCoeff τ f η` is the sum over the sectors of the proper-time
transforms of the coupling-increment coefficients of the gluon and ghost heat Hessian kernels. -/
theorem referenceCoeff_eq_incrementCoeffD {N : Type*} [Fintype N] [DecidableEq N] (τ : N → ℝ)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (hf0 : ∑ κ, ∑ l, f κ l ^ 2 ≠ 0) {η : ℝ}
    (hη : 0 < η) {μ ν : ι} (hμν : μ ≠ ν) :
    referenceCoeff τ f η = ∑ j, ∑ k,
      (1 / 2 * (∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          incrementCoeffD (fun b b' ↦
            (hessHeat (feynmanFamily (τ j - τ k) ((τ j + τ k) / 2)).herm σ b b').re) μ ν) -
        (τ j - τ k) ^ 2 * ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          incrementCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) μ ν) := by
  rw [referenceCoeff]
  simp_rw [sectorReference_eq_incrementCoeffD _ _ hf hη hμν]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, show 4 / (∑ κ, ∑ l, f κ l ^ 2) * (1 / 4 * ∑ κ, ∑ l, f κ l ^ 2) = 1 by
    field_simp, one_mul]

end Reference

end LatticeGauge
