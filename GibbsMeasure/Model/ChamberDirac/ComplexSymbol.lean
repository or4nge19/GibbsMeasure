/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Symbol
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.RingInverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The free chamber symbol at complex momenta

The free chamber symbol `𝒟_m(q)` (`chamberSymbol`, FBM1 §2.2) depends on the momentum only through
the external phases `e^{i σ q_μ}`, `g e₀ = σ e_μ`. Replacing `q` by `z ∈ ℂ^(n+1)` and the mass by
`m ∈ ℂ` gives an entire function of `(m, z)` (`complexChamberSymbol`); the lattice link field stays
`U(1)`-valued, only the momentum is complexified. This file owns the extension, its heavy block on
the strip `|Im z_μ| ≤ θ₀`, its heavy inverse and Schur complement there, and the bounds of the
inverse Schur symbol and its derivatives.

## Main results (FBM1 Proposition 2.2, complex momenta)

* `complexChamberSymbol_ofReal`: at real `(m, q)` it is `chamberSymbol`;
  `complexChamberSymbol_add_two_pi_mul`: it is `2π ℤ^(n+1)`-periodic in `z`;
  `contDiff_complexChamberSymbol`: it is entire in `(m, z)`.
* `norm_complexChamberSymbol_sub_le`: the strip bound (FBM1 L555–565),
  `‖𝒟_m(q + i y) - 𝒟_m(q)‖ ≤ (|w_{n+1}|/2)(|ρ| + 1)(e^θ - 1)` if `|y_μ| ≤ θ`
  (`3 (1 + ρ) (e^θ - 1)` for FBM1's weights).
* `isUnit_det_complexChamberSymbol_heavy`: on the closed strip `|Im z_μ| ≤ θ₀`
  (`heavyStripWidth`, `(|w_{n+1}|/2)(|ρ| + 1)(e^{θ₀} - 1) = g_h/2`) and for `m ≥ 0` the heavy
  block is invertible with `‖H_m(z)‖ ≤ (m + g_h/2)⁻¹`.
* `contDiffOn_complexHeavySymbol`, `contDiffOn_complexSchurSymbol`: `H_m(z)` and `B_m(z)` are
  holomorphic in `(m, z)` on the open set `complexHeavyDomain`, which contains the closed strip
  (`mem_complexHeavyDomain`, `isOpen_complexHeavyDomain`).
* `exists_strip_mul_le_sum_norm_complexSchurSymbol_mulVec_sq`: ellipticity on
  `|Im z_μ| ≤ κ_strip m`, `|B_m(z) v|² ≥ c (|Re z|² + m²) |v|²`, `|Re z_μ| ≤ 3π/2`.
* `exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le` (schur-inverse-derivatives):
  `‖Dᵏ (B⁻¹)(m, z)‖ ≤ C_N (|Re z|² + m²)^{-(1+k)/2}` there, `k ≤ N`.

The derivative bounds of `B` on the strip come from compactness
(`exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain`) rather than from FBM1's Cauchy
estimate (L614–626); the constants exist but are not explicit. The bounds hold on `|Re z_μ| ≤ 3π/2`
(not only the cube `[-π, π]`), by periodicity, as the Fourier decay estimate of Prop 2.3 needs.

-/

@[expose] public section

open Finset Function Matrix SemidirectProduct CubicalCell
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-! ### The symbol at complex momenta -/

/-- The **external phase** `e^{i σ z_μ}` at the linear part `r`, `r e₀ = σ e_μ`, of the constant
complex momentum `z`. -/
noncomputable def momentumPhase (z : Fin (n + 1) → ℂ) (r : SignedPerm (Fin (n + 1))) : ℂ :=
  Complex.exp ((((r.left (r.right 0) : ℤ) : ℂ) * z (r.right 0)) * Complex.I)

/-- The **hopping matrix of the bonds of type `i`** of the one-site quotient, without phases. -/
noncomputable def symbolHopping (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (i : Fin (n + 2)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  hoppingMatrix (chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) · i) fun x ↦
    bondHopping γ w ρ x.2 i

/-- **The free chamber symbol at complex mass `m` and momentum `z`**: the mass term minus the
internal hops minus the external hop with phase `e^{i σ z_μ}` (`momentumPhase`). At real `(m, q)`
it is `chamberSymbol` (`complexChamberSymbol_ofReal`). -/
noncomputable def complexChamberSymbol (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (m : ℂ) (z : Fin (n + 1) → ℂ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (m + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)) • 1 - ∑ j : Fin (n + 1), symbolHopping γ w ρ j.castSucc -
    diagonal (fun a ↦ momentumPhase z a.1.2) * symbolHopping γ w ρ (Fin.last (n + 1))

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

theorem diagonal_mul_symbolHopping (c : SignedPerm (Fin (n + 1)) → ℂ) (i : Fin (n + 2)) :
    diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦ c a.1.2) * symbolHopping γ w ρ i =
      hoppingMatrix (chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) · i) fun x ↦
        c x.2 • bondHopping γ w ρ x.2 i := by
  have h := diagonal_mul_hoppingMatrix_mul_diagonal
    (fun x : Unit × SignedPerm (Fin (n + 1)) ↦ c x.2) (fun _ ↦ (1 : ℂ))
    (chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) · i)
    (fun x ↦ bondHopping γ w ρ x.2 i)
  simp only [mul_one] at h
  rw [show diagonal (fun _ : (Unit × SignedPerm (Fin (n + 1))) × s ↦ (1 : ℂ)) = 1 from
    diagonal_one, Matrix.mul_one] at h
  exact h

/-- **The complex symbol at real mass and momentum is the free chamber symbol.** -/
theorem complexChamberSymbol_ofReal (m : ℝ) (q : Fin (n + 1) → ℝ) :
    complexChamberSymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) = chamberSymbol γ w ρ m q := by
  have h1 : ∀ j : Fin (n + 1), (hoppingMatrix (chamberNeighbor 0 · j.castSucc) fun x ↦
      (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) x j.castSucc : ℂ) •
        bondHopping γ w ρ x.2 j.castSucc) = symbolHopping γ w ρ j.castSucc := fun j ↦ by
    rw [symbolHopping]
    congr 1
    funext x
    rw [bondPhase, ite_eq_right (Fin.castSucc_lt_last j).ne, Circle.coe_one, one_smul]
  have h2 : (hoppingMatrix (chamberNeighbor 0 · (Fin.last (n + 1))) fun x ↦
      (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) x (Fin.last (n + 1)) : ℂ) •
        bondHopping γ w ρ x.2 (Fin.last (n + 1))) =
      diagonal (fun a ↦ momentumPhase (fun μ ↦ (q μ : ℂ)) a.1.2) *
        symbolHopping γ w ρ (Fin.last (n + 1)) := by
    rw [diagonal_mul_symbolHopping]
    congr 1
    funext x
    rw [coe_bondPhase_momentumLink, momentumPhase]
    push_cast
    rfl
  rw [chamberSymbol, chamberDirac]
  conv_rhs => arg 2; rw [Fin.sum_univ_castSucc]
  simp only [h1, h2, complexChamberSymbol, Complex.ofReal_add, sub_add_eq_sub_sub]

/-- The mass enters additively: `𝒟_m(z) = 𝒟_0(z) + m`. -/
theorem complexChamberSymbol_eq_add (m : ℂ) (z : Fin (n + 1) → ℂ) :
    complexChamberSymbol γ w ρ m z = complexChamberSymbol γ w ρ 0 z + m • 1 := by
  simp only [complexChamberSymbol, zero_add, add_smul]
  abel

theorem momentumPhase_add_two_pi_mul (z : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ)
    (r : SignedPerm (Fin (n + 1))) :
    momentumPhase (z + fun μ ↦ 2 * Real.pi * (k μ : ℂ)) r = momentumPhase z r := by
  rw [momentumPhase, momentumPhase, Pi.add_apply, mul_add, add_mul, Complex.exp_add]
  convert mul_one _
  rw [show (((r.left (r.right 0) : ℤ) : ℂ) * (2 * Real.pi * (k (r.right 0) : ℂ))) * Complex.I =
    (((r.left (r.right 0) : ℤ) * k (r.right 0) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- **The symbol is `2π ℤ^(n+1)`-periodic** in the momentum. -/
theorem complexChamberSymbol_add_two_pi_mul (m : ℂ) (z : Fin (n + 1) → ℂ)
    (k : Fin (n + 1) → ℤ) :
    complexChamberSymbol γ w ρ m (z + fun μ ↦ 2 * Real.pi * (k μ : ℂ)) =
      complexChamberSymbol γ w ρ m z := by
  simp only [complexChamberSymbol, momentumPhase_add_two_pi_mul]

theorem contDiff_momentumPhase (r : SignedPerm (Fin (n + 1))) {N : WithTop ℕ∞} :
    ContDiff ℂ N fun z : Fin (n + 1) → ℂ ↦ momentumPhase z r := by
  unfold momentumPhase
  fun_prop

/-- **The complex symbol is entire** in the mass and the momentum. -/
theorem contDiff_complexChamberSymbol {N : WithTop ℕ∞} :
    ContDiff ℂ N fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexChamberSymbol γ w ρ p.1 p.2 := by
  have hd : ContDiff ℂ N fun z : Fin (n + 1) → ℂ ↦
      diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦ momentumPhase z a.1.2) := by
    have : (fun z : Fin (n + 1) → ℂ ↦
        diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦ momentumPhase z a.1.2)) =
        fun z ↦ ∑ a : (Unit × SignedPerm (Fin (n + 1))) × s,
          momentumPhase z a.1.2 • diagonal (Pi.single a 1) := by
      funext z
      ext i j
      simp only [diagonal_apply, Matrix.sum_apply]
      split_ifs with h
      · subst h
        simp [Pi.single_apply]
      · simp [h]
    rw [this]
    exact ContDiff.sum fun a _ ↦ (contDiff_momentumPhase a.1.2).smul contDiff_const
  unfold complexChamberSymbol
  exact ((contDiff_fst.add contDiff_const).smul contDiff_const).sub contDiff_const |>.sub
    ((hd.comp contDiff_snd).mul contDiff_const)

/-! ### The strip -/

theorem complexChamberSymbol_sub_complexChamberSymbol (m : ℂ) (z z' : Fin (n + 1) → ℂ) :
    complexChamberSymbol γ w ρ m z - complexChamberSymbol γ w ρ m z' =
      -(diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦
        momentumPhase z a.1.2 - momentumPhase z' a.1.2) *
          symbolHopping γ w ρ (Fin.last (n + 1))) := by
  rw [← diagonal_sub, Matrix.sub_mul]
  simp only [complexChamberSymbol]
  abel

/-- `|e^{iσ(q + iy)} - e^{iσq}| = |e^{-σy} - 1| ≤ e^{|y|} - 1` for real `q`, `y`. -/
theorem norm_momentumPhase_sub_le (q y : Fin (n + 1) → ℝ) (r : SignedPerm (Fin (n + 1))) :
    ‖momentumPhase (fun μ ↦ q μ + y μ * Complex.I) r - momentumPhase (fun μ ↦ (q μ : ℂ)) r‖ ≤
      Real.exp |y (r.right 0)| - 1 := by
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ : ℤ, |(σ : ℝ)| = 1 ∧ ((r.left (r.right 0) : ℤˣ) : ℤ) = σ := by
    refine ⟨_, ?_, rfl⟩
    rcases Int.units_eq_one_or (r.left (r.right 0)) with h | h <;> simp [h]
  have h1 : momentumPhase (fun μ ↦ q μ + y μ * Complex.I) r =
      momentumPhase (fun μ ↦ (q μ : ℂ)) r * ((Real.exp (-(σ * y (r.right 0))) : ℝ) : ℂ) := by
    rw [momentumPhase, momentumPhase, Complex.ofReal_exp, ← Complex.exp_add, hσr]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : ‖momentumPhase (fun μ ↦ (q μ : ℂ)) r‖ = 1 := by
    rw [momentumPhase, hσr, show ((σ : ℂ) * (q (r.right 0) : ℂ)) * Complex.I =
      ((σ * q (r.right 0) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have habs : ∀ t : ℝ, |Real.exp t - 1| ≤ Real.exp |t| - 1 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
    · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
      have hab : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos t, Real.exp_pos (-t)]
  rw [h1, ← mul_sub_one, norm_mul, h2, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  refine (habs _).trans ?_
  rw [abs_neg, abs_mul, hσ, one_mul]

/-- The hopping matrices of the one-site quotient have norm at most `(|wᵢ|/2)(|ρ| + 1)`. -/
theorem l2_opNorm_symbolHopping_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (i : Fin (n + 2)) :
    ‖symbolHopping γ w ρ i‖ ≤ |w i| / 2 * (|ρ| + 1) :=
  l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive _ i).bijective _ (by positivity)
    fun x ↦ l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 i

/-- **The strip bound** (FBM1 L555–565): only the external hop depends on the momentum, so
`‖𝒟_m(q + iy) - 𝒟_m(q)‖ ≤ (|w_{n+1}|/2)(|ρ| + 1)(e^θ - 1)` if `|y_μ| ≤ θ`. -/
theorem norm_complexChamberSymbol_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (m : ℂ)
    (q y : Fin (n + 1) → ℝ) {θ : ℝ} (hy : ∀ μ, |y μ| ≤ θ) :
    ‖complexChamberSymbol γ w ρ m (fun μ ↦ q μ + y μ * Complex.I) -
        complexChamberSymbol γ w ρ m (fun μ ↦ (q μ : ℂ))‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp θ - 1) := by
  have hθ : 0 ≤ Real.exp θ - 1 := by
    linarith [Real.one_le_exp ((abs_nonneg (y 0)).trans (hy 0))]
  rw [complexChamberSymbol_sub_complexChamberSymbol, norm_neg]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_diagonal, mul_comm]
  gcongr
  · exact l2_opNorm_symbolHopping_le γ w ρ hγ hγγ _
  · refine (pi_norm_le_iff_of_nonneg hθ).2 fun a ↦ (norm_momentumPhase_sub_le q y a.1.2).trans ?_
    gcongr
    exact hy _

/-! ### The heavy block on the strip -/

/-- **The heavy block is coercive on the strip**: for `h ∈ ran Q` and `|y_μ| ≤ θ`,
`(m + g_h - δ) ‖h‖ ≤ ‖Q 𝒟_m(q + iy) h‖`, `δ = (|w_{n+1}|/2)(|ρ| + 1)(e^θ - 1) ≤ m + g_h`. -/
theorem sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_complexChamberSymbol_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (m : ℝ) (q y : Fin (n + 1) → ℝ) {θ : ℝ} (hy : ∀ μ, |y μ| ≤ θ)
    (hθ : |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp θ - 1) ≤ m + ρ * internalGap w / 2)
    {h : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ} (hh : clusterMean h = 0) :
    (m + ρ * internalGap w / 2 - |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp θ - 1)) ^ 2 *
        ∑ a, ‖h a‖ ^ 2 ≤
      ∑ a, ‖clusterRemainder
        (complexChamberSymbol γ w ρ m (fun μ ↦ q μ + y μ * Complex.I) *ᵥ h) a‖ ^ 2 := by
  set δ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp θ - 1)
  have hδ : 0 ≤ δ := by
    have := Real.one_le_exp ((abs_nonneg (y 0)).trans (hy 0))
    have : 0 ≤ Real.exp θ - 1 := by linarith
    positivity
  have hm : 0 ≤ m + ρ * internalGap w / 2 := hδ.trans hθ
  have hreal := sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_chamberSymbol_sq hγ hρ hw0 hm q hh
  rw [← complexChamberSymbol_ofReal] at hreal
  refine sq_sub_mul_sum_norm_sq_le hδ hθ hreal ?_
  have hsub : ∀ a, clusterRemainder
      (complexChamberSymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) *ᵥ h) a - clusterRemainder
        (complexChamberSymbol γ w ρ m (fun μ ↦ q μ + y μ * Complex.I) *ᵥ h) a =
      clusterRemainder ((complexChamberSymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) -
        complexChamberSymbol γ w ρ m (fun μ ↦ q μ + y μ * Complex.I)) *ᵥ h) a := fun a ↦ by
    rw [sub_mulVec, clusterRemainder_sub, Pi.sub_apply]
  simp_rw [hsub]
  refine (sum_norm_clusterRemainder_sq_le _).trans ((sum_norm_mulVec_sq_le _ _).trans ?_)
  gcongr
  rw [norm_sub_rev]
  exact norm_complexChamberSymbol_sub_le γ w ρ hγ hγγ _ q y hy

/-- **FBM1's strip width** `θ₀`: `(|w_{n+1}|/2)(|ρ| + 1)(e^{θ₀} - 1) = g_h / 2`
(`mul_exp_heavyStripWidth_sub_one`). -/
noncomputable def heavyStripWidth (w : Fin (n + 2) → ℝ) (ρ : ℝ) : ℝ :=
  Real.log (1 + ρ * internalGap w / 2 / (|w (Fin.last (n + 1))| * (|ρ| + 1)))

theorem mul_exp_heavyStripWidth_sub_one (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 < w i) :
    |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp (heavyStripWidth w ρ) - 1) =
      ρ * internalGap w / 4 := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hw : 0 < |w (Fin.last (n + 1))| := abs_pos.2 (hw0 _).ne'
  rw [heavyStripWidth, Real.exp_log (by positivity)]
  field_simp
  ring

theorem heavyStripWidth_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < heavyStripWidth w ρ := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  exact Real.log_pos (by
    have : 0 < ρ * internalGap w / 2 / (|w (Fin.last (n + 1))| * (|ρ| + 1)) := by
      have := abs_pos.2 (hw0 (Fin.last (n + 1))).ne'
      positivity
    linarith)

/-- The **heavy inverse** `H_m(z)` at complex mass and momentum. -/
noncomputable def complexHeavySymbol (m : ℂ) (z : Fin (n + 1) → ℂ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  splitHeavyInverse (clusterLiftMatrix (n := n)) clusterMeanMatrix (complexChamberSymbol γ w ρ m z)

/-- The **Schur symbol** `B_m(z)` at complex mass and momentum. -/
noncomputable def complexSchurSymbol (m : ℂ) (z : Fin (n + 1) → ℂ) :
    Matrix (Unit × s) (Unit × s) ℂ :=
  splitSchur (clusterLiftMatrix (n := n)) clusterMeanMatrix (complexChamberSymbol γ w ρ m z)

theorem complexHeavySymbol_ofReal (m : ℝ) (q : Fin (n + 1) → ℝ) :
    complexHeavySymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) = chamberHeavySymbol γ w ρ m q := by
  rw [complexHeavySymbol, complexChamberSymbol_ofReal, chamberHeavySymbol]

theorem complexSchurSymbol_ofReal (m : ℝ) (q : Fin (n + 1) → ℝ) :
    complexSchurSymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) = chamberSchurSymbol γ w ρ m q := by
  rw [complexSchurSymbol, complexChamberSymbol_ofReal, chamberSchurSymbol]

/-- **FBM1 Proposition 2.2, the heavy block on the strip**: for `m ≥ 0` and `|Im z_μ| ≤ θ₀`
(`heavyStripWidth`), `Q 𝒟_m(z) Q + P` is invertible and `‖H_m(z)‖ ≤ (m + g_h/2)⁻¹`,
`g_h = ρ λ_int / 2`. -/
theorem isUnit_det_complexChamberSymbol_heavy (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {m : ℝ} (hm : 0 ≤ m) {z : Fin (n + 1) → ℂ}
    (hz : ∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) :
    IsUnit ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) * complexChamberSymbol γ w ρ m z *
      (1 - clusterLiftMatrix * clusterMeanMatrix) + clusterLiftMatrix * clusterMeanMatrix).det ∧
      ‖complexHeavySymbol γ w ρ m z‖ ≤ (m + ρ * internalGap w / 4)⁻¹ := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hzre : z = fun μ ↦ ((z μ).re : ℂ) + ((z μ).im : ℝ) * Complex.I := funext fun μ ↦
    (Complex.re_add_im (z μ)).symm
  have hθ := mul_exp_heavyStripWidth_sub_one w ρ hρ.le hw0
  have hc : 0 < m + ρ * internalGap w / 4 := by positivity
  have hco : ∀ h : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ, clusterMean h = 0 →
      (m + ρ * internalGap w / 4) ^ 2 * ∑ a, ‖h a‖ ^ 2 ≤
        ∑ a, ‖clusterRemainder (complexChamberSymbol γ w ρ m z *ᵥ h) a‖ ^ 2 := by
    intro h hh
    have key := sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_complexChamberSymbol_sq γ w ρ
      hγ hγγ hρ.le (fun i ↦ (hw0 i).le) m (fun μ ↦ (z μ).re) (fun μ ↦ (z μ).im) hz
      (by rw [hθ]; nlinarith) hh
    rw [hθ, ← hzre] at key
    convert key using 2
    ring
  exact ⟨isUnit_det_heavy_of_coercive hc hco, l2_opNorm_splitHeavyInverse_le hc hco⟩

/-! ### Holomorphy -/

/-- The set of `(m, z)` at which the heavy block `Q 𝒟_m(z) Q + P` is invertible: an open
neighbourhood of the closed strip `{m ≥ 0, |Im z_μ| ≤ θ₀}` (`mem_complexHeavyDomain`). -/
def complexHeavyDomain : Set (ℂ × (Fin (n + 1) → ℂ)) :=
  {p | IsUnit ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) *
    complexChamberSymbol γ w ρ p.1 p.2 * (1 - clusterLiftMatrix * clusterMeanMatrix) +
      clusterLiftMatrix * clusterMeanMatrix).det}

theorem mem_complexHeavyDomain (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {m : ℝ} (hm : 0 ≤ m) {z : Fin (n + 1) → ℂ}
    (hz : ∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) :
    ((m : ℂ), z) ∈ complexHeavyDomain γ w ρ :=
  (isUnit_det_complexChamberSymbol_heavy γ w ρ hγ hγγ hρ hw0 hm hz).1

theorem contDiff_complexHeavyBlock {N : WithTop ℕ∞} :
    ContDiff ℂ N fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      (1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) * complexChamberSymbol γ w ρ p.1 p.2 *
        (1 - clusterLiftMatrix * clusterMeanMatrix) + clusterLiftMatrix * clusterMeanMatrix :=
  ((contDiff_const.mul (contDiff_complexChamberSymbol γ w ρ)).mul contDiff_const).add
    contDiff_const

theorem isOpen_complexHeavyDomain : IsOpen (complexHeavyDomain γ w ρ) :=
  Units.isOpen.preimage (contDiff_complexHeavyBlock γ w ρ (N := 0)).continuous.matrix_det

/-- `H_m(z)` is holomorphic in `(m, z)` on the heavy domain. -/
theorem contDiffOn_complexHeavySymbol {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexHeavySymbol γ w ρ p.1 p.2)
      (complexHeavyDomain γ w ρ) := by
  have h : (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexHeavySymbol γ w ρ p.1 p.2) = fun p ↦
      (1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) * Ring.inverse
        ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) *
          complexChamberSymbol γ w ρ p.1 p.2 * (1 - clusterLiftMatrix * clusterMeanMatrix) +
            clusterLiftMatrix * clusterMeanMatrix) * (1 - clusterLiftMatrix * clusterMeanMatrix) :=
    funext fun p ↦ by rw [complexHeavySymbol, splitHeavyInverse, nonsing_inv_eq_ringInverse]
  rw [h]
  exact (contDiffOn_const.mul ((contDiff_complexHeavyBlock γ w ρ).contDiffOn.ringInverse
    fun p hp ↦ (isUnit_iff_isUnit_det _).2 hp)).mul contDiffOn_const

/-- The compression `X ↦ J* X J` to the light space. -/
noncomputable def lightCompression :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ →L[ℂ]
      Matrix (Unit × s) (Unit × s) ℂ :=
  LinearMap.toContinuousLinearMap ((mulRightLinearMap _ ℂ (clusterLiftMatrix (n := n))).comp
    (mulLeftLinearMap _ ℂ clusterMeanMatrix))

theorem lightCompression_apply
    (X : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ) :
    lightCompression X = clusterMeanMatrix * X * clusterLiftMatrix (n := n) :=
  rfl

theorem complexSchurSymbol_eq (m : ℂ) (z : Fin (n + 1) → ℂ) :
    complexSchurSymbol γ w ρ m z = lightCompression (complexChamberSymbol γ w ρ m z -
      complexChamberSymbol γ w ρ m z * complexHeavySymbol γ w ρ m z *
        complexChamberSymbol γ w ρ m z) := by
  rw [lightCompression_apply, complexSchurSymbol, splitSchur, complexHeavySymbol]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **FBM1 Proposition 2.2, holomorphy**: `B_m(z)` is holomorphic in `(m, z)` on the heavy
domain, an open neighbourhood of the closed strip. -/
theorem contDiffOn_complexSchurSymbol {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexSchurSymbol γ w ρ p.1 p.2)
      (complexHeavyDomain γ w ρ) := by
  simp_rw [complexSchurSymbol_eq]
  have hD := (contDiff_complexChamberSymbol γ w ρ (N := N)).contDiffOn
    (s := complexHeavyDomain γ w ρ)
  exact lightCompression.contDiff.comp_contDiffOn
    (hD.sub ((hD.mul (contDiffOn_complexHeavySymbol γ w ρ)).mul hD))

/-! ### Uniform bounds on the strip -/

/-- **Derivatives of functions holomorphic on the heavy domain are bounded on the box**
`0 ≤ m ≤ 1`, `|Re z_μ| ≤ 2π`, `|Im z_μ| ≤ θ₀`, a compact subset of the heavy domain. -/
theorem exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × (Fin (n + 1) → ℂ) → G} (N : ℕ) (hF : ContDiffOn ℂ N F (complexHeavyDomain γ w ρ)) :
    ∃ K, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 2 * Real.pi) →
      (∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) → ∀ i ≤ N,
        ‖iteratedFDeriv ℂ i F ((m : ℂ), z)‖ ≤ K := by
  set θ := heavyStripWidth w ρ
  set box : Set (ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    Set.Icc 0 1 ×ˢ (Set.univ.pi fun _ ↦ Set.Icc (-(2 * Real.pi)) (2 * Real.pi)) ×ˢ
      (Set.univ.pi fun _ ↦ Set.Icc (-θ) θ)
  set f : ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℂ × (Fin (n + 1) → ℂ) :=
    fun t ↦ ((t.1 : ℂ), fun μ ↦ (t.2.1 μ : ℂ) + (t.2.2 μ : ℂ) * Complex.I)
  have hK : IsCompact (f '' box) :=
    (isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))).image (by fun_prop)
  have hKW : f '' box ⊆ complexHeavyDomain γ w ρ := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 ht.1.1 fun μ ↦ ?_
    have := (ht.2.2 μ (Set.mem_univ μ))
    simpa [abs_le] using this
  obtain ⟨K, hKb⟩ := hK.exists_bound_iteratedFDeriv (isOpen_complexHeavyDomain γ w ρ) hF hKW
  refine ⟨K, fun m hm0 hm1 z hre him i hi ↦ hKb i hi _ ⟨(m, fun μ ↦ (z μ).re,
    fun μ ↦ (z μ).im), ⟨⟨hm0, hm1⟩, fun μ _ ↦ abs_le.1 (hre μ), fun μ _ ↦ abs_le.1 (him μ)⟩, ?_⟩⟩
  simp only [f, Prod.mk.injEq, true_and]
  funext μ
  exact Complex.re_add_im (z μ)

theorem complexSchurSymbol_add_two_pi_mul (m : ℂ) (z : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ) :
    complexSchurSymbol γ w ρ m (z + fun μ ↦ 2 * Real.pi * (k μ : ℂ)) =
      complexSchurSymbol γ w ρ m z := by
  rw [complexSchurSymbol, complexChamberSymbol_add_two_pi_mul, complexSchurSymbol]

/-- Every `x` with `|x| ≤ 3π/2` has a translate `x - 2πk` in `[-π, π]` with `x² ≤ 9 (x - 2πk)²`. -/
theorem exists_abs_sub_two_pi_mul_le (x : ℝ) (hx : |x| ≤ 3 * Real.pi / 2) :
    ∃ k : ℤ, |x - 2 * Real.pi * k| ≤ Real.pi ∧ x ^ 2 ≤ 9 * (x - 2 * Real.pi * k) ^ 2 := by
  have hπ := Real.pi_pos
  rw [abs_le] at hx
  by_cases h1 : Real.pi < x
  · refine ⟨1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    push_cast
    nlinarith
  by_cases h2 : x < -Real.pi
  · refine ⟨-1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    push_cast
    nlinarith
  · refine ⟨0, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    push_cast
    nlinarith [sq_nonneg x]

/-- **Ellipticity on the box `|q_μ| ≤ 3π/2`** (FBM1 (schur-ellipticity), extended by
periodicity): `|B_m(q) v|² ≥ C (|q|² + m²) |v|²`. -/
theorem exists_pos_mul_le_sum_norm_complexSchurSymbol_mulVec_sq_of_real
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C > 0, ∀ m : ℝ, 0 ≤ m → ∀ q : Fin (n + 1) → ℝ, (∀ μ, |q μ| ≤ 3 * Real.pi / 2) →
      ∀ v : Unit × s → ℂ, C * (∑ μ, q μ ^ 2 + m ^ 2) * ∑ b, ‖v b‖ ^ 2 ≤
        ∑ b, ‖(complexSchurSymbol γ w ρ m (fun μ ↦ (q μ : ℂ)) *ᵥ v) b‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_pos_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq hγ hγγ hw hρ hw0
  refine ⟨C / 9, by positivity, fun m hm q hq v ↦ ?_⟩
  choose k hk using fun μ ↦ exists_abs_sub_two_pi_mul_le (q μ) (hq μ)
  set q' : Fin (n + 1) → ℝ := fun μ ↦ q μ - 2 * Real.pi * k μ
  have hz : (fun μ ↦ (q μ : ℂ)) = (fun μ ↦ (q' μ : ℂ)) + fun μ ↦ 2 * Real.pi * (k μ : ℂ) := by
    funext μ
    simp [q']
  rw [hz, complexSchurSymbol_add_two_pi_mul, complexSchurSymbol_ofReal]
  refine le_trans ?_ (h m hm q' (fun μ ↦ (hk μ).1) v)
  have hv : 0 ≤ ∑ b, ‖v b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hq9 : ∑ μ, q μ ^ 2 ≤ 9 * ∑ μ, q' μ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun μ _ ↦ (hk μ).2
  have : C / 9 * (∑ μ, q μ ^ 2 + m ^ 2) ≤ C * (∑ μ, q' μ ^ 2 + m ^ 2) := by
    nlinarith [sq_nonneg m]
  exact mul_le_mul_of_nonneg_right this hv

/-- **FBM1 Proposition 2.2, ellipticity on the strip `|Im z_μ| ≤ κ_strip m`**: there are
`κ_strip > 0` and `c > 0` with `|B_m(z) v|² ≥ c (|Re z|² + m²) |v|²` for `0 ≤ m ≤ 1`,
`|Re z_μ| ≤ 3π/2`, `|Im z_μ| ≤ κ_strip m`. With `L` a bound of `‖DB‖` on the box
(`exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain`), the mean value theorem along
`Re z + [0, 1] i Im z` moves `B` by at most `L κ_strip m`; FBM1 takes `L = 2 K_s / θ₀` from a
Cauchy estimate. -/
theorem exists_strip_mul_le_sum_norm_complexSchurSymbol_mulVec_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∃ c > 0, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) → (∀ μ, |(z μ).im| ≤ κ * m) →
      ∀ v : Unit × s → ℂ, c * (∑ μ, (z μ).re ^ 2 + m ^ 2) * ∑ b, ‖v b‖ ^ 2 ≤
        ∑ b, ‖(complexSchurSymbol γ w ρ m z *ᵥ v) b‖ ^ 2 := by
  obtain ⟨C, hC, hreal⟩ :=
    exists_pos_mul_le_sum_norm_complexSchurSymbol_mulVec_sq_of_real γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨K1, hK1⟩ := exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ hρ
    hw0 1 (contDiffOn_complexSchurSymbol γ w ρ)
  set θ := heavyStripWidth w ρ
  have hθ : 0 < θ := heavyStripWidth_pos w ρ hρ hw0
  set L := max K1 1
  have hL : 0 < L := lt_max_of_lt_right one_pos
  set κ := min θ (√C / (2 * L))
  have hκ : 0 < κ := lt_min hθ (by positivity)
  refine ⟨κ, hκ, min_le_left _ _, C / 4, by positivity, fun m hm0 hm1 z hre him v ↦ ?_⟩
  have hπ := Real.pi_pos
  set q : Fin (n + 1) → ℝ := fun μ ↦ (z μ).re
  set y : Fin (n + 1) → ℝ := fun μ ↦ (z μ).im
  set B := fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexSchurSymbol γ w ρ p.1 p.2
  set P0 : ℂ × (Fin (n + 1) → ℂ) := ((m : ℂ), fun μ ↦ (q μ : ℂ))
  set P : ℂ × (Fin (n + 1) → ℂ) := ((m : ℂ), z)
  have hseg : ∀ x ∈ segment ℝ P0 P, x.1 = m ∧ (∀ μ, |(x.2 μ).re| ≤ 2 * Real.pi) ∧
      ∀ μ, |(x.2 μ).im| ≤ θ := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨by simp [P0, P], fun μ ↦ ?_, fun μ ↦ ?_⟩
    · have : ((P0 + t • (P - P0)).2 μ).re = q μ := by simp [P0, P, q]
      rw [this]
      linarith [hre μ]
    · have : ((P0 + t • (P - P0)).2 μ).im = t * y μ := by simp [P0, P, q, y]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      calc t * |y μ| ≤ 1 * |y μ| := by gcongr; exact ht.2
        _ ≤ κ * m := by rw [one_mul]; exact him μ
        _ ≤ θ * 1 := mul_le_mul (min_le_left _ _) hm1 hm0 hθ.le
        _ = θ := mul_one θ
  have hdiff : ∀ x ∈ segment ℝ P0 P, DifferentiableAt ℂ B x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hseg x hx
    have hxW : x ∈ complexHeavyDomain γ w ρ := by
      have := mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 h3
      rwa [← h1] at this
    exact ((contDiffOn_complexSchurSymbol γ w ρ (N := 1)).contDiffAt
      ((isOpen_complexHeavyDomain γ w ρ).mem_nhds hxW)).differentiableAt (by norm_num)
  have hbound : ∀ x ∈ segment ℝ P0 P, ‖fderiv ℂ B x‖ ≤ L := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hseg x hx
    have hx : x = ((m : ℂ), x.2) := Prod.ext h1 rfl
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℂ) (f := fderiv ℂ B), norm_iteratedFDeriv_fderiv, hx]
    exact (hK1 m hm0 hm1 x.2 h2 h3 1 le_rfl).trans (le_max_left _ _)
  have hmv := (convex_segment P0 P).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ P0 P) (right_mem_segment ℝ P0 P)
  have hPP : ‖P - P0‖ ≤ κ * m := by
    have h0 : P - P0 = (0, fun μ ↦ (y μ : ℂ) * Complex.I) := by
      refine Prod.ext (by simp [P, P0]) ?_
      funext μ
      apply Complex.ext <;> simp [P, P0, y, q]
    rw [h0, Prod.norm_mk, norm_zero]
    refine max_le (by positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact him μ
  set t := √(∑ μ, q μ ^ 2 + m ^ 2)
  have ht2 : t ^ 2 = ∑ μ, q μ ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ ∑ μ, q μ ^ 2 := sum_nonneg fun μ _ ↦ sq_nonneg (q μ)
  have hmt : m ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  set δ := L * (κ * m)
  have hδ : 0 ≤ δ := by positivity
  have hδc : δ ≤ √C * t / 2 := by
    calc δ ≤ L * (√C / (2 * L) * m) := by
          change L * (κ * m) ≤ _
          gcongr
          exact min_le_right _ _
      _ = √C * m / 2 := by field_simp
      _ ≤ √C * t / 2 := by gcongr
  have hu : (√C * t) ^ 2 * ∑ b, ‖v b‖ ^ 2 ≤
      ∑ b, ‖(B P0 *ᵥ v) b‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le, ht2]
    exact hreal m hm0 q (fun μ ↦ (hre μ)) v
  have huv : ∑ b, ‖(B P0 *ᵥ v) b - (B P *ᵥ v) b‖ ^ 2 ≤ δ ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
    have hsub : ∀ b, (B P0 *ᵥ v) b - (B P *ᵥ v) b = ((B P0 - B P) *ᵥ v) b := fun b ↦ by
      rw [sub_mulVec, Pi.sub_apply]
    simp_rw [hsub]
    refine (sum_norm_mulVec_sq_le _ _).trans ?_
    gcongr
    rw [norm_sub_rev]
    exact hmv.trans (mul_le_mul_of_nonneg_left hPP hL.le)
  have hct : 0 ≤ √C * t := by positivity
  have key := sq_sub_mul_sum_norm_sq_le hδ (by linarith) hu huv
  refine le_trans ?_ key
  have hv : 0 ≤ ∑ b, ‖v b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have h1 : C / 4 * (∑ μ, q μ ^ 2 + m ^ 2) = (√C * t / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le, ht2]
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hv
  linarith

/-- **FBM1 Proposition 2.2 (schur-inverse-derivatives), on the strip**: there is `κ_strip > 0`
and, for every order `N`, a constant `C` with
`‖Dᵏ (B⁻¹)(m, z)‖ ≤ C (|Re z|² + m²)^{-(1+k)/2}`, `k ≤ N`, for `0 ≤ m ≤ 1`, `|Re z_μ| ≤ 3π/2`,
`|Im z_μ| ≤ κ_strip m` and `(Re z, m) ≠ 0`, where `B_m(z)` is invertible. The derivative is in
`(m, z)` jointly, so it bounds every `∂_z^ν`; at `m = 0` the points are real and `Re z ≠ 0`.
Proof: Faà di Bruno for the inverse (`norm_iteratedFDeriv_ringInverse_comp_le`), with the
derivatives of `B` bounded on the box and `‖B⁻¹‖ ≤ (c (|Re z|² + m²))^{-1/2}`
(`exists_strip_mul_le_sum_norm_complexSchurSymbol_mulVec_sq`). -/
theorem exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∀ N : ℕ, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ,
      (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) → (∀ μ, |(z μ).im| ≤ κ * m) →
      0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 →
      IsUnit (complexSchurSymbol γ w ρ m z) ∧ ∀ k ≤ N,
        ‖iteratedFDeriv ℂ k (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
          Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) ((m : ℂ), z)‖ ≤
            C * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((-1 : ℤ) - k) := by
  obtain ⟨κ, hκ, hκθ, c, hc, hell⟩ :=
    exists_strip_mul_le_sum_norm_complexSchurSymbol_mulVec_sq γ w ρ hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, hκθ, fun N ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ hρ
    hw0 N (contDiffOn_complexSchurSymbol γ w ρ)
  set K' := max K 1
  set T₀ := √((n + 1) * (3 * Real.pi / 2) ^ 2 + 1)
  have hT₀ : 1 ≤ T₀ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (3 * Real.pi / 2)])
  set M := max T₀ (1 / √c)
  have hM : 1 ≤ M := hT₀.trans (le_max_left _ _)
  refine ⟨(N.factorial : ℝ) ^ 2 * K' ^ N * M ^ (N + 1), fun m hm0 hm1 z hre him ht ↦ ?_⟩
  set B := fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexSchurSymbol γ w ρ p.1 p.2
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 ht
  have ht2 : t ^ 2 = ∑ μ, (z μ).re ^ 2 + m ^ 2 := Real.sq_sqrt ht.le
  have hell' : ∀ v : Unit × s → ℂ,
      c * t ^ 2 * ∑ b, ‖v b‖ ^ 2 ≤ ∑ b, ‖(B ((m : ℂ), z) *ᵥ v) b‖ ^ 2 :=
    fun v ↦ by rw [ht2]; exact hell m hm0 hm1 z hre him v
  have hunit : IsUnit (B ((m : ℂ), z)) := by
    rw [← mulVec_injective_iff_isUnit]
    intro u u' huu
    rw [← sub_eq_zero]
    have h0 : B ((m : ℂ), z) *ᵥ (u - u') = 0 := by rw [mulVec_sub, huu, sub_self]
    have key := hell' (u - u')
    rw [h0] at key
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero] at key
    have hS : ∑ b, ‖(u - u') b‖ ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ b, ‖(u - u') b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
      have : 0 < c * t ^ 2 := by positivity
      nlinarith
    funext b
    have := (sum_eq_zero_iff_of_nonneg fun b _ ↦ by positivity).1 hS b (mem_univ b)
    simpa using this
  refine ⟨hunit, fun k hk ↦ ?_⟩
  have hinv : ‖Ring.inverse (B ((m : ℂ), z))‖ ≤ 1 / (√c * t) := by
    refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun u ↦ ?_
    have key := hell' (Ring.inverse (B ((m : ℂ), z)) *ᵥ u)
    rw [mulVec_mulVec, Ring.mul_inverse_cancel _ hunit, one_mulVec] at key
    rw [div_pow, mul_pow, Real.sq_sqrt hc.le, one_pow, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  have hmax : max 1 ‖Ring.inverse (B ((m : ℂ), z))‖ ≤ M / t := by
    have htT : t ≤ T₀ := by
      refine Real.sqrt_le_sqrt ?_
      have : ∑ μ, (z μ).re ^ 2 ≤ (n + 1) * (3 * Real.pi / 2) ^ 2 := by
        calc ∑ μ, (z μ).re ^ 2 ≤ ∑ _μ : Fin (n + 1), (3 * Real.pi / 2) ^ 2 :=
              sum_le_sum fun μ _ ↦ sq_le_sq' (abs_le.1 (hre μ)).1 (abs_le.1 (hre μ)).2
          _ = (n + 1) * (3 * Real.pi / 2) ^ 2 := by simp
      nlinarith
    refine max_le ?_ (hinv.trans ?_)
    · rw [le_div_iff₀ htpos, one_mul]
      exact htT.trans (le_max_left _ _)
    · rw [one_div, mul_inv, div_eq_mul_inv]
      gcongr
      rw [← one_div]
      exact le_max_right _ _
  set s' := complexHeavyDomain γ w ρ ∩ B ⁻¹' {X | IsUnit X}
  have hs' : IsOpen s' :=
    (contDiffOn_complexSchurSymbol γ w ρ (N := 0)).continuousOn.isOpen_inter_preimage
      (isOpen_complexHeavyDomain γ w ρ) Units.isOpen
  have hP : ((m : ℂ), z) ∈ s' := ⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 fun μ ↦
    (him μ).trans (by nlinarith), hunit⟩
  have hG := norm_iteratedFDeriv_ringInverse_comp_le hs'
    ((contDiffOn_complexSchurSymbol γ w ρ (N := k)).mono Set.inter_subset_left)
    (fun p hp ↦ hp.2) hP (K := K') fun i hi1 hik ↦ (hK m hm0 hm1 z
      (fun μ ↦ (hre μ).trans (by linarith [Real.pi_pos])) (fun μ ↦ (him μ).trans
        (by nlinarith)) i (hik.trans hk)).trans
      ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by omega)))
  refine hG.trans ?_
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hz : t ^ ((-1 : ℤ) - k) = (t ^ (k + 1))⁻¹ := by
    rw [show ((-1 : ℤ) - k) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
  rw [hz]
  calc (k.factorial : ℝ) * (k.factorial * max 1 ‖Ring.inverse (B ((m : ℂ), z))‖ ^ (k + 1)) *
        K' ^ k ≤ N.factorial * (N.factorial * (M / t) ^ (k + 1)) * K' ^ N := by
        have hf : (k.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hk
        gcongr
    _ = N.factorial ^ 2 * K' ^ N * M ^ (k + 1) * (t ^ (k + 1))⁻¹ := by
        rw [div_pow]
        ring
    _ ≤ N.factorial ^ 2 * K' ^ N * M ^ (N + 1) * (t ^ (k + 1))⁻¹ := by
        gcongr

end AffineSignedPerm
