/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas

/-!
# The coarse twisted operator on the complex strip: periodicity and invertibility

BASE POINT: `twistCoarseOperatorC 0` is the PERIODIC operator; the print's D_k is antiperiodic
(l.949, l.9056–9058, l.14568–14570); READING, not compiled: the print's D_k(c_θ) is this operator at
θ+π𝟙; this statement bounds the print's R^tw_{θ−π𝟙}/R^tw_{−π𝟙}; the print's ratio is
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` (2C_D).

QED3.tex 31a47c5, proof of `prop:term-block-twist` (L14742–14775), at the coarse twisted operator
`D_k(c_θ) = twistCoarseOperatorC` of `CoarseTwist`:

* `det_twistCoarseOperatorC_add_two_pi` (L14768–14775): `det D_k(c_{θ + 2π e_ν}) = det D_k(c_θ)`
  for every complex `θ`, by conjugation with the periodic gauge factor
  `c(x) = e^{2πi x_ν / (L^k J)}` on the fine sites and `κ(y) = e^{2πi centre_ν(y) / (L^k J)}` on the
  coarse sites (`coarseOperatorC_gauge`); the block phases telescope to the endpoint factors
  (`twistBlockPhase_add_two_pi`), the link phases to the site factors
  (`bondPhaseC_twist_add_two_pi`).
* `l2_opNorm_fineOperatorC_twist_sub_le`: on `|Im θ_ν| ≤ t` the fine operator
  `R(z) = η⁻¹ ∑ᵢ Δᵢ(z) + μ` moves from that of the real connection `Re θ` by at most
  `η⁻¹ (e^{t/N} - 1) √(h h')` (`h`, `h'` the hopping row sums; the source's
  `‖D_A - D_{A_r}‖_op ≤ 12 e_* |A₁|_∞`, L14749 with TPM1), via `l2_opNorm_fineOperatorC_sub_le`.
* `l2_opNorm_blockMeanUnits_sub_le`: a change `δ` of the phase ratios within the blocks moves a
  block mean by at most `δ` in `L²` (Schur test); `norm_twistBlockPhase_ratio_sub_le`: on the strip
  the twisted ratios move by at most `e^{(n+1)t/J} - 1`.
* `isUnit_det_blockedOperatorC_twist` (the fine inverse on the strip,
  eq:interacting-enlarged-inverse in `L²`): if
  `η⁻¹ (e^{t/N} - 1) √(h h') + b (e^{(n+1)t/J} - 1) < μ`, the fine block operator of the twist
  `θ` with `|Im θ_ν| ≤ t` is invertible (accretivity at the real twist `Re θ`,
  `isUnit_det_blockedOperatorC`).
* `abs_log_det_twistCoarseOperatorC_div_le_twistDetConst`: the coarse twist bound
  `|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}` at the printed `C_D` AT `D_k(c_θ)` (`ℓ = J`, `d = 3`, doubled
  Hermitian Clifford spins, running penalty), as a REDUCTION to the derivative bound
  `‖∂_{θ_ν} D_k(c_θ)‖ ≤ 2C_K'/ℓ` on the strip (eq:interacting-enlarged-derivative; proved as a
  reduction to the terminal input in `CoarseTwistDeriv`, `norm_deriv_twistCoarseOperatorC_le`) and
  to the scalar smallness of `c_τ` against the hopping row sums `h, h'` (the source's
  `c_τ ≤ μ₋ / 48` with `‖D_A - D_{A_r}‖_op ≤ 12 e_*|A₁|_∞`); NOT the source statement. The
  smallness conditions are satisfiable (`twistSmallness_of_le`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac LatticeGauge Complex Real AbelianGauge CubicalCell

namespace AffineSignedPerm

section Periodic

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

/-- `e^{2πi / N} = toCircle 1` on `ZMod N`. -/
theorem coe_toCircle_one {N : ℕ} [NeZero N] :
    ((ZMod.toCircle (1 : ZMod N) : Circle) : ℂ) = Complex.exp (2 * π * I / N) := by
  have h := ZMod.toCircle_intCast (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [h]

/-- **The link phases of the shifted twist**: on the link `(y, ν)`, the twist `θ + 2π e_{ν₀}`
multiplies the phase `e^{i θ_ν / N}` by `toCircle((e_ν)_{ν₀}) = e^{2πi δ_{ν ν₀} / N}`. -/
theorem constantLinkC_twist_add_two_pi (θ : Fin (n + 1) → ℂ)
    (ν₀ : Fin (n + 1)) (y : Fin (n + 1) → ZMod (L ^ k * J)) (ν : Fin (n + 1)) :
    constantLinkC (fun μ ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) μ /
        ((L ^ k * J : ℕ) : ℂ)) (linkEquiv (y, ν)) =
      constantLinkC (fun μ ↦ θ μ / ((L ^ k * J : ℕ) : ℂ)) (linkEquiv (y, ν)) *
        ((ZMod.toCircle ((Pi.single ν (1 : ZMod (L ^ k * J)) :
          Fin (n + 1) → ZMod (L ^ k * J)) ν₀) : Circle) : ℂ) := by
  rw [constantLinkC_linkEquiv, constantLinkC_linkEquiv]
  have hN : ((L ^ k * J : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  by_cases h : ν = ν₀
  · subst h
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, coe_toCircle_one, ← Complex.exp_add]
    congr 1
    field_simp
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), add_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, mul_one]

/-- **The bond phases of the shifted twist are gauge conjugate**: for `p` sending unit vectors to
unit vectors, `z_{θ + 2πe_{ν₀}}(x → x') = c(x)⁻¹ z_θ(x → x') c(x')` with `c = toCircle(· ν₀)`. -/
theorem bondPhaseC_twist_add_two_pi
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) (θ : Fin (n + 1) → ℂ) (ν₀ : Fin (n + 1))
    (x : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (constantLinkC fun μ ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) μ /
        ((L ^ k * J : ℕ) : ℂ)) x i =
      (((Circle.toUnits (ZMod.toCircle (x.1 ν₀)))⁻¹ : ℂˣ) : ℂ) *
        bondPhaseC p (constantLinkC fun μ ↦ θ μ / ((L ^ k * J : ℕ) : ℂ)) x i *
        (Circle.toUnits (ZMod.toCircle ((chamberNeighbor p x i).1 ν₀)) : ℂ) := by
  have hc : ∀ y : Fin (n + 1) → ZMod (L ^ k * J),
      (((Circle.toUnits (ZMod.toCircle (y ν₀)))⁻¹ : ℂˣ) : ℂ) *
        (Circle.toUnits (ZMod.toCircle (y ν₀)) : ℂ) = 1 := fun y ↦ by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hne := Circle.coe_ne_zero (ZMod.toCircle (x.1 ν₀))
    by_cases hs : x.2.left (x.2.right 0) = 1
    · rw [chamberNeighbor_last_fst_of_eq_one p hs, hp]
      simp only [bondPhaseC, ↓reduceIte, hs, Units.val_inv_eq_inv_val, Circle.toUnits_apply,
        Units.val_mk0]
      rw [constantLinkC_twist_add_two_pi θ ν₀ x.1 (x.2.right 0), Pi.add_apply,
        AddChar.map_add_eq_mul, Circle.coe_mul]
      field_simp
    · rw [chamberNeighbor_last_fst_of_ne_one p hs, hp]
      simp only [bondPhaseC, ↓reduceIte, hs, Units.val_inv_eq_inv_val, Circle.toUnits_apply,
        Units.val_mk0, hp]
      rw [constantLinkC_twist_add_two_pi θ ν₀ _ (x.2.right 0), Pi.sub_apply,
        AddChar.map_sub_eq_div, Circle.coe_div]
      have hne' := Circle.coe_ne_zero (ZMod.toCircle ((Pi.single (x.2.right 0)
        (1 : ZMod (L ^ k * J)) : Fin (n + 1) → ZMod (L ^ k * J)) ν₀))
      have hz : constantLinkC (fun μ ↦ θ μ / ((L ^ k * J : ℕ) : ℂ))
          (linkEquiv (x.1 - Pi.single (x.2.right 0) 1, x.2.right 0)) ≠ 0 := by
        rw [constantLinkC_linkEquiv]
        exact Complex.exp_ne_zero _
      field_simp
  · simp only [bondPhaseC, hi, ↓reduceIte, mul_one, chamberNeighbor_fst_of_ne p x hi]
    exact (hc x.1).symm

/-- **The block phases of the shifted twist telescope to the endpoint factors**: the added
constant-field phase of the nested block average of `x` is `e^{2πi off_{ν₀}(x) / N}`, and
`off(x) = x - centre(block(x))`, so it is `c(x) κ(block(x))⁻¹` with
`c = toCircle(· ν₀)` and `κ = toCircle(centre(·) ν₀)`. -/
theorem twistBlockPhase_add_two_pi (θ : Fin (n + 1) → ℂ) (ν₀ : Fin (n + 1))
    (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    twistBlockPhase L k J (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) x =
      twistBlockPhase L k J θ x * Circle.toUnits (ZMod.toCircle (x ν₀)) *
        (Circle.toUnits (ZMod.toCircle (torusBlockCenter (L ^ k) J
          (torusBlockIndex (L ^ k) J x) ν₀)))⁻¹ := by
  refine Units.ext ?_
  have hN : ((L ^ k * J : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hlt : (x ν₀).val / L ^ k < J :=
    Nat.div_lt_of_lt_mul (by simpa using ZMod.val_lt (x ν₀))
  have hidx : (torusBlockIndex (L ^ k) J x ν₀).val = (x ν₀).val / L ^ k := by
    simp only [torusBlockIndex]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h3 : ((((x ν₀).val : ℤ) % ((L ^ k : ℕ) : ℤ) : ℤ) : ℂ) =
      ((x ν₀).val : ℂ) - ((L ^ k * ((x ν₀).val / L ^ k) : ℕ) : ℂ) := by
    rw [← Int.natCast_mod, Int.cast_natCast, eq_sub_iff_add_eq, ← Nat.cast_add, Nat.mod_add_div]
  have hoff : (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν₀ : ℂ) =
      ((x ν₀).val : ℂ) - ((L ^ k * ((x ν₀).val / L ^ k) + L ^ k / 2 : ℕ) : ℂ) := by
    simp only [blockOffset]
    rw [Int.cast_sub, h3, Int.cast_natCast]
    push_cast
    ring
  simp only [twistBlockPhase, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
    Circle.toUnits_apply, torusBlockCenter]
  rw [ZMod.toCircle_apply, ZMod.toCircle_natCast, hidx, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_div, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_div,
    zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hoff]
  field_simp
  push_cast
  ring

/-- **Periodicity of the coarse twisted determinant** (QED3.tex 31a47c5 L14768–14775, "Periodicity
follows by conjugation with the periodic gauge factor"): for balanced weights, `η ≠ 0` and `p`
sending unit vectors to unit vectors, `det D_k(c_{θ + 2π e_{ν₀}}) = det D_k(c_θ)` for every
complex twist `θ` (`coarseOperatorC_gauge` with `twistBlockPhase_add_two_pi` and
`bondPhaseC_twist_add_two_pi`). -/
theorem det_twistCoarseOperatorC_add_two_pi (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : η ≠ 0) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) (θ : Fin (n + 1) → ℂ)
    (ν₀ : Fin (n + 1)) :
    (twistCoarseOperatorC p γ w ρ η b μ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ)).det =
      (twistCoarseOperatorC p γ w ρ η b μ θ).det := by
  set c : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ :=
    fun x ↦ Circle.toUnits (ZMod.toCircle (x ν₀)) with hc
  set κ : (Fin (n + 1) → ZMod J) → ℂˣ :=
    fun y ↦ Circle.toUnits (ZMod.toCircle (torusBlockCenter (L ^ k) J y ν₀)) with hκ
  have hψ : twistBlockPhase L k J (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) =
      fun x ↦ twistBlockPhase L k J θ x * c x * (κ (torusBlockIndex (L ^ k) J x))⁻¹ :=
    funext fun x ↦ twistBlockPhase_add_two_pi θ ν₀ x
  have hg := coarseOperatorC_gauge p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hw
    (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ))
    (constantLinkC fun ν ↦ (θ + Pi.single ν₀ (2 * π : ℂ) : Fin (n + 1) → ℂ) ν /
      ((L ^ k * J : ℕ) : ℂ))
    (twistBlockPhase L k J θ) c κ hη (fun x i ↦ bondPhaseC_twist_add_two_pi p hp θ ν₀ x i)
  unfold twistCoarseOperatorC
  rw [hψ, hg, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp

end Periodic

/-! ### The fine operator on the strip -/

/-- `‖e^{iz} - e^{i Re z}‖ ≤ e^{|Im z|} - 1`. -/
theorem _root_.Complex.norm_exp_mul_I_sub_exp_re_mul_I_le (z : ℂ) :
    ‖Complex.exp (z * I) - Complex.exp ((z.re : ℂ) * I)‖ ≤ Real.exp |z.im| - 1 := by
  have hz : z * I = (z.re : ℂ) * I + ((-z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hz, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h, Real.exp_neg]
    have ha := Real.exp_pos z.im
    have h1 := Real.one_le_exp h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1)), ← sub_nonneg]
    have : Real.exp z.im - 1 - (1 - (Real.exp z.im)⁻¹) =
        (Real.exp z.im - 1) ^ 2 / Real.exp z.im := by
      field_simp
    rw [this]
    positivity
  · rw [abs_of_nonpos h, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by linarith)))]

/-- `‖e^{-iz} - e^{-i Re z}‖ ≤ e^{|Im z|} - 1`, in the form `‖(e^{iz})⁻¹ - (e^{i Re z})⁻¹‖`. -/
theorem _root_.Complex.norm_inv_exp_mul_I_sub_inv_exp_re_mul_I_le (z : ℂ) :
    ‖(Complex.exp (z * I))⁻¹ - (Complex.exp ((z.re : ℂ) * I))⁻¹‖ ≤ Real.exp |z.im| - 1 := by
  have h := Complex.norm_exp_mul_I_sub_exp_re_mul_I_le (-z)
  rw [Complex.neg_im, abs_neg] at h
  have e1 : (Complex.exp (z * I))⁻¹ = Complex.exp ((-z) * I) := by
    rw [← Complex.exp_neg, neg_mul]
  have e2 : (Complex.exp ((z.re : ℂ) * I))⁻¹ = Complex.exp (((-z).re : ℂ) * I) := by
    rw [Complex.neg_re, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  rw [e1, e2]
  exact h

section Strip

open scoped Matrix.Norms.L2Operator

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

/-- **The twisted link phases near the real twist**: for `|Im θ_ν| ≤ t`, every link phase
`e^{i θ_ν / N}` and its inverse are within `e^{t/N} - 1` of those of `Re θ`. -/
theorem norm_constantLinkC_twist_sub_le {θ : Fin (n + 1) → ℂ} {t : ℝ}
    (ht : ∀ ν, |(θ ν).im| ≤ t) (l : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1) :
    ‖constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l -
        (constantLink (fun ν ↦ (θ ν).re / (L ^ k * J : ℕ)) l : ℂ)‖ ≤
        Real.exp (t / (L ^ k * J : ℕ)) - 1 ∧
      ‖(constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l)⁻¹ -
        (constantLink (fun ν ↦ (θ ν).re / (L ^ k * J : ℕ)) l : ℂ)⁻¹‖ ≤
        Real.exp (t / (L ^ k * J : ℕ)) - 1 := by
  obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [constantLinkC_linkEquiv, constantLink_linkEquiv, Circle.coe_exp]
  have hN : (0 : ℝ) < ((L ^ k * J : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hre : (((θ ν).re / (L ^ k * J : ℕ) : ℝ) : ℂ) = ((θ ν / ((L ^ k * J : ℕ) : ℂ)).re : ℂ) := by
    rw [Complex.div_natCast_re]
  have him : Real.exp |(θ ν / ((L ^ k * J : ℕ) : ℂ)).im| - 1 ≤
      Real.exp (t / (L ^ k * J : ℕ)) - 1 := by
    rw [Complex.div_natCast_im, abs_div, abs_of_pos hN]
    exact sub_le_sub_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (ht ν) hN.le)) _
  rw [hre]
  exact ⟨(Complex.norm_exp_mul_I_sub_exp_re_mul_I_le _).trans him,
    (Complex.norm_inv_exp_mul_I_sub_inv_exp_re_mul_I_le _).trans him⟩

/-- **The fine operator on the strip** (the source's `‖D_A - D_{A_r}‖_op ≤ 12 e_* |A₁|_∞`,
QED3.tex 31a47c5 L14742–14753 with TPM1 eq:interacting-complex-covariance): for balanced weights,
`η > 0`, `|Im θ_ν| ≤ t` and hopping row sums `h`, `h'` of the last bond blocks of `γ` and `-γᵀ`,
`‖R(z_θ) - R(u_{Re θ})‖ ≤ η⁻¹ (e^{t/N} - 1) √(h h')`, `N = L^k J`. -/
theorem l2_opNorm_fineOperatorC_twist_sub_le (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) {θ : Fin (n + 1) → ℂ} {t : ℝ} (ht : ∀ ν, |(θ ν).im| ≤ t) {h h' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h') :
    ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
        (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
        (fun l ↦ (constantLink (fun ν ↦ (θ ν).re / (L ^ k * J : ℕ)) l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
      η⁻¹ * ((Real.exp (t / (L ^ k * J : ℕ)) - 1) * √(h * h')) := by
  have h0 : 0 ≤ |(θ 0).im| := abs_nonneg _
  have hε : 0 ≤ Real.exp (t / (L ^ k * J : ℕ)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (div_nonneg (h0.trans (ht 0)) (Nat.cast_nonneg _)))
  have key := fun l ↦ norm_constantLinkC_twist_sub_le (L := L) (k := k) (J := J) ht l
  have hz : ∀ x, ‖bondPhaseC p (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) x
      (Fin.last (n + 1)) - bondPhaseC p (fun l ↦ (constantLink (fun ν ↦ (θ ν).re /
        (L ^ k * J : ℕ)) l : ℂ)) x (Fin.last (n + 1))‖ ≤
        Real.exp (t / (L ^ k * J : ℕ)) - 1 := fun x ↦ by
    unfold bondPhaseC
    split_ifs
    · exact (key _).1
    · exact (key _).2
    · exact absurd rfl ‹_›
  have hz' : ∀ x, ‖bondPhaseC p (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ))⁻¹ x
      (Fin.last (n + 1)) - bondPhaseC p (fun l ↦ (constantLink (fun ν ↦ (θ ν).re /
        (L ^ k * J : ℕ)) l : ℂ))⁻¹ x (Fin.last (n + 1))‖ ≤
        Real.exp (t / (L ^ k * J : ℕ)) - 1 := fun x ↦ by
    unfold bondPhaseC
    split_ifs
    · exact (key _).2
    · simp only [Pi.inv_apply, inv_inv]
      exact (key _).1
    · exact absurd rfl ‹_›
  refine (l2_opNorm_fineOperatorC_sub_le p γ w ρ η μ hwb hη hε hε hh hh' hz hz' hhop
    hhop').trans_eq ?_
  rw [show (Real.exp (t / (L ^ k * J : ℕ)) - 1) * h * ((Real.exp (t / (L ^ k * J : ℕ)) - 1) * h')
    = (Real.exp (t / (L ^ k * J : ℕ)) - 1) ^ 2 * (h * h') by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε]

/-- **The `L²` change of a block mean**: if the phase ratios `ψ(v)⁻¹ ψ(v')` within each block
change by at most `δ`, then `‖Π(ψ') - Π(ψ)‖ ≤ δ` (rows by
`coe_weightedRowNorm_blockMeanUnits_sub_le`, columns through `transpose_blockMeanUnits`; Schur
test). -/
theorem l2_opNorm_blockMeanUnits_sub_le {V B : Type*} [Fintype V] [DecidableEq V] [DecidableEq B]
    (β : V → B) (ψ ψ' : V → ℂˣ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hψ : ∀ v v', β v = β v' →
      ‖(((ψ' v)⁻¹ : ℂˣ) : ℂ) * ψ' v' - (((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v'‖ ≤ δ) :
    ‖blockMeanUnits (s := s) β ψ' - blockMeanUnits (s := s) β ψ‖ ≤ δ := by
  have hrow : ∀ φ φ' : V → ℂˣ, (∀ v v', β v = β v' →
      ‖(((φ' v)⁻¹ : ℂˣ) : ℂ) * φ' v' - (((φ v)⁻¹ : ℂˣ) : ℂ) * φ v'‖ ≤ δ) →
      ∀ i, ∑ j, ‖(blockMeanUnits (s := s) β φ' - blockMeanUnits (s := s) β φ) i j‖ ≤ δ := by
    intro φ φ' h i
    have hw := coe_weightedRowNorm_blockMeanUnits_sub_le (s := s) β φ φ' hδ h
      (fun _ _ ↦ 1) zero_le_one (fun _ _ _ ↦ le_rfl)
    have hs := Matrix.sum_le_weightedRowNorm (w := fun _ _ ↦ (1 : NNReal))
      (A := blockMeanUnits (s := s) β φ' - blockMeanUnits (s := s) β φ) i
    have hs' : ∑ j, ‖(blockMeanUnits (s := s) β φ' - blockMeanUnits (s := s) β φ) i j‖ ≤
        (Matrix.weightedRowNorm (fun _ _ ↦ (1 : NNReal))
          (blockMeanUnits (s := s) β φ' - blockMeanUnits (s := s) β φ) : ℝ) := by
      have := NNReal.coe_le_coe.2 hs
      simpa only [one_mul, NNReal.coe_sum, coe_nnnorm] using this
    linarith
  have hcol : ∀ j, ∑ i, ‖(blockMeanUnits (s := s) β ψ' - blockMeanUnits (s := s) β ψ) i j‖ ≤ δ := by
    intro j
    have h := hrow (fun v ↦ (ψ v)⁻¹) (fun v ↦ (ψ' v)⁻¹) (fun v v' hvv' ↦ by
      have h1 := hψ v' v hvv'.symm
      simp only [inv_inv]
      rwa [mul_comm (ψ' v : ℂ), mul_comm (ψ v : ℂ)]) j
    rw [← transpose_blockMeanUnits, ← transpose_blockMeanUnits, ← transpose_sub] at h
    simpa only [transpose_apply] using h
  refine (Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le hδ hδ (hrow ψ ψ' hψ) hcol).trans_eq ?_
  exact Real.sqrt_mul_self hδ

omit [NeZero L] [NeZero J] in
/-- The imaginary part of the twisted block phase is at most `(n+1) ε / (2J)` on `|Im θ| ≤ ε`
(odd `L`), from `norm_twistBlockPhase_le`. -/
theorem abs_im_twistBlockPhase_arg_le [NeZero J] (hL : Odd L) {θ : Fin (n + 1) → ℂ} {ε : ℝ}
    (hθ : ∀ ν, |(θ ν).im| ≤ ε) (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    |(∑ ν, θ ν / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)).im| ≤ (n + 1) * ε / (2 * J) := by
  obtain ⟨h1, h2⟩ := norm_twistBlockPhase_le (k := k) (J := J) hL hθ x
  simp only [twistBlockPhase, Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv,
    Complex.norm_exp, Complex.mul_I_re] at h1 h2
  rw [← Real.exp_neg, neg_neg] at h2
  rw [abs_le]
  constructor
  · have := Real.exp_le_exp.1 h1
    linarith
  · exact Real.exp_le_exp.1 h2

omit [NeZero L] in
/-- **The twisted phase ratios near the real twist**: on `|Im θ_ν| ≤ t` (odd `L`), the ratio
`ψ_θ(v)⁻¹ ψ_θ(v')` is within `e^{(n+1)t/J} - 1` of that of `Re θ`. -/
theorem norm_twistBlockPhase_ratio_sub_le (hL : Odd L) {θ : Fin (n + 1) → ℂ} {t : ℝ}
    (ht : ∀ ν, |(θ ν).im| ≤ t) (v v' : Fin (n + 1) → ZMod (L ^ k * J)) :
    ‖(((twistBlockPhase L k J θ v)⁻¹ : ℂˣ) : ℂ) * twistBlockPhase L k J θ v' -
      (((twistBlockPhase L k J (fun ν ↦ ((θ ν).re : ℂ)) v)⁻¹ : ℂˣ) : ℂ) *
        twistBlockPhase L k J (fun ν ↦ ((θ ν).re : ℂ)) v'‖ ≤
      Real.exp ((n + 1) * t / J) - 1 := by
  set A : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂ := fun x ↦ ∑ ν, θ ν / ((L ^ k * J : ℕ) : ℂ) *
    (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ) with hAdef
  have hAre : ∀ x, (∑ ν, ((θ ν).re : ℂ) / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) = ((A x).re : ℂ) := fun x ↦ by
    simp only [hAdef, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [show θ ν / ((L ^ k * J : ℕ) : ℂ) *
        (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ) =
      θ ν * (((blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℝ) /
        ((L ^ k * J : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
    push_cast
    ring
  have hratio : ∀ φ : Fin (n + 1) → ℂ, (((twistBlockPhase L k J φ v)⁻¹ : ℂˣ) : ℂ) *
      twistBlockPhase L k J φ v' = Complex.exp (((∑ ν, φ ν / ((L ^ k * J : ℕ) : ℂ) *
        (blockOffset (L ^ k) (fun ν ↦ ((v' ν).val : ℤ)) ν : ℂ)) - ∑ ν, φ ν /
          ((L ^ k * J : ℕ) : ℂ) * (blockOffset (L ^ k) (fun ν ↦ ((v ν).val : ℤ)) ν : ℂ)) * I) :=
    fun φ ↦ by
      simp only [twistBlockPhase, Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1
      ring
  rw [hratio, hratio, hAre, hAre, ← Complex.ofReal_sub, ← Complex.sub_re]
  refine (Complex.norm_exp_mul_I_sub_exp_re_mul_I_le _).trans (sub_le_sub_right
    (Real.exp_le_exp.2 ?_) _)
  rw [Complex.sub_im]
  have h1 := abs_im_twistBlockPhase_arg_le (k := k) (J := J) hL ht v'
  have h2 := abs_im_twistBlockPhase_arg_le (k := k) (J := J) hL ht v
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  calc |(A v').im - (A v).im| ≤ |(A v').im| + |(A v).im| := abs_sub _ _
    _ ≤ (n + 1) * t / (2 * J) + (n + 1) * t / (2 * J) := add_le_add h1 h2
    _ = (n + 1) * t / J := by field_simp; ring

/-- **The fine block operator of the twist is invertible on the strip** (QED3.tex 31a47c5
L14742–14753, "the fine inverse persists on `𝒲⁺`", eq:interacting-enlarged-inverse, here in `L²`):
for Hermitian `γ`, `ρ ≥ 0`, nonnegative balanced weights, `η > 0`, `b ≥ 0`, odd `L`, a twist with
`|Im θ_ν| ≤ t` and hopping row sums `h`, `h'`, if
`η⁻¹ (e^{t/N} - 1) √(h h') + b (e^{(n+1)t/J} - 1) < μ` then `F_∞(z_θ, ψ_θ)` is invertible: its
distance to the accretive operator of the real twist `Re θ` is below `μ`
(`l2_opNorm_fineOperatorC_twist_sub_le`, `l2_opNorm_blockMeanUnits_sub_le`,
`isUnit_det_blockedOperatorC`). -/
theorem isUnit_det_blockedOperatorC_twist (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η)
    (hb : 0 ≤ b) (hL : Odd L) {θ : Fin (n + 1) → ℂ} {t : ℝ} (ht : ∀ ν, |(θ ν).im| ≤ t)
    {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h')
    (hsmall : η⁻¹ * ((Real.exp (t / (L ^ k * J : ℕ)) - 1) * √(h * h')) +
      b * (Real.exp ((n + 1) * t / J) - 1) < μ) :
    IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det := by
  set u := constantLink (X := Fin (n + 1) → ZMod (L ^ k * J))
    (fun ν ↦ (θ ν).re / (L ^ k * J : ℕ)) with hu
  set φ : (Fin (n + 1) → ZMod (L ^ k * J)) → Circle := fun x ↦ Circle.exp (∑ ν,
    (θ ν).re / (L ^ k * J : ℕ) * (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℝ)) with hφd
  have hφ : (fun x ↦ Circle.toUnits (φ x)) = twistBlockPhase L k J (fun ν ↦ ((θ ν).re : ℂ)) := by
    funext x
    refine Units.ext ?_
    simp only [hφd, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, twistBlockPhase]
    push_cast
    rfl
  set ε := η⁻¹ * ((Real.exp (t / (L ^ k * J : ℕ)) - 1) * √(h * h')) +
    b * (Real.exp ((n + 1) * t / J) - 1) with hε
  have hR := l2_opNorm_fineOperatorC_twist_sub_le p γ w ρ η μ hwb hη ht hh hh' hhop hhop'
  have hPi := l2_opNorm_blockMeanUnits_sub_le (s := s)
    (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦
      torusBlockIndex (L ^ k) J v.1)
    (fun v ↦ twistBlockPhase L k J (fun ν ↦ ((θ ν).re : ℂ)) v.1)
    (fun v ↦ twistBlockPhase L k J θ v.1)
    (sub_nonneg.2 (Real.one_le_exp (by
      have h0 := (abs_nonneg _).trans (ht 0)
      positivity)))
    (fun v v' _ ↦ norm_twistBlockPhase_ratio_sub_le hL ht v.1 v'.1)
  have hV : ‖blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ) -
      blockedOperator p γ w ρ u (torusBlockIndex (L ^ k) J) φ η b μ‖ ≤ ε := by
    rw [blockedOperator, hφ]
    simp only [blockedOperatorC, ChamberDirac.terminalFineMaps,
      blockLiftUnits_mul_blockAverageUnits]
    rw [add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans (add_le_add hR ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left hPi hb
  refine isUnit_det_blockedOperatorC p γ w ρ u (torusBlockIndex (L ^ k) J) φ η b μ hγ hρ hw0 hwb
    hη hb _ _ hsmall fun v ↦ ?_
  refine (Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm _ v).trans ?_
  have hv : (star v ⬝ᵥ v).re = ∑ a, ‖v a‖ ^ 2 := Matrix.re_star_dotProduct_self v
  rw [hv]
  exact mul_le_mul_of_nonneg_right hV (Finset.sum_nonneg fun a _ ↦ by positivity)

end Strip

/-- **The partial derivative of an analytic matrix family**: if the entries of `D` are analytic on
`S ∋ w`, then `t ↦ D(update w ν t)` has the entrywise derivative at `w ν`. -/
theorem _root_.Matrix.hasDerivAt_update_of_analyticOnNhd {ι m : Type*} [Fintype ι]
    [DecidableEq ι] [Finite m] {D : (ι → ℂ) → Matrix m m ℂ} {S : Set (ι → ℂ)}
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) S) {w : ι → ℂ} (hw : w ∈ S) (ν : ι) :
    HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t))
      (Matrix.of fun a c ↦ deriv (fun z ↦ D (Function.update w ν z) a c) (w ν)) (w ν) := by
  have := Fintype.ofFinite m
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun c ↦ ?_
  have h1 : DifferentiableAt ℂ (fun w ↦ D w a c) (Function.update w ν (w ν)) := by
    rw [Function.update_eq_self]
    exact (hD a c w hw).differentiableAt
  exact (h1.comp (w ν) (hasDerivAt_update w ν (w ν)).differentiableAt).hasDerivAt

section Instance

open scoped Matrix.Norms.L2Operator

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- BASE POINT: `twistCoarseOperatorC 0` is the PERIODIC operator; the print's D_k is antiperiodic
(l.949, l.9056–9058, l.14568–14570); READING, not compiled: the print's D_k(c_θ) is this operator at
θ+π𝟙; this statement bounds the print's R^tw_{θ−π𝟙}/R^tw_{−π𝟙}; the print's ratio is
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` (2C_D).
**The coarse twist bound at `D_k(c_θ)`, as a reduction to the derivative bound** (QED3.tex
31a47c5 `prop:term-block-twist`, L14742–14794, at the printed `C_D = 128 g₁ C_K'/(1 - e^{-c_τ})³`,
`ℓ = J`): for doubled Hermitian Clifford spins `Γ_ν = σ_ν ⊕ (-σ_ν)` on `4` components, positive
balanced weights, `ρ > 0`, odd `L > 1`, `k ≥ 1`, `p` sending unit vectors to unit vectors, the
running penalty `b = (1 - L⁻¹)/(1 - L⁻ᵏ)`, mesh `L⁻ᵏ`, `0 < μ ≤ 1`, `c_τ > 0`, hopping row sums
`h, h'` of the last bond blocks with
`L^k (e^{c_τ/L^k} - 1) √(h h') ≤ μ/2`, `L^k (e^{c_τ/L^k} - 1) √(h h') + b (e^{3c_τ} - 1) < μ`,
`e^{3c_τ/2} ≤ √2`, `b⁻¹ + 4/μ ≤ g₁`, and the derivative bound `‖∂_{θ_ν} D_k(c_θ)‖ ≤ 2C_K'/J` on
`|Im θ_μ| < c_τ J`: for real `θ`, `|log (det D_k(c_θ) / det D_k(0))| ≤ C_D J² e^{-c_τ J}`.
Proved here: analyticity, `det ≠ 0` and `‖D⁻¹‖ ≤ g₁` on the strip, positivity, periodicity, the
`4ℓ³` components. NOT the source statement: the derivative bound
(eq:interacting-enlarged-derivative at the printed `C_K' = 1328 𝒮²`) is a hypothesis here, and the
smallness conditions replace the source's `c_τ = min{1/8, μ₋ / 48, (292𝒮)⁻¹}`; both are
discharged at the source's chamber data in
`abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput` (`CoarseTwistDeriv`, the derivative bound
`norm_deriv_twistCoarseOperatorC_le`), whose remaining input is eq:interacting-terminal-input. -/
theorem abs_log_det_twistCoarseOperatorC_div_le_twistDetConst {σ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hL : 1 < L) (hLodd : Odd L) (hk : 1 ≤ k) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hs : Fintype.card s = 2) {cτ g1 CK' h h' : ℝ}
    (hc : 0 < cτ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (a : s ⊕ s), ∑ τ,
      ‖bondHopping (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ r (Fin.last 3) a τ‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (a : s ⊕ s), ∑ τ,
      ‖bondHopping (fun ν ↦ -(fromBlocks (σ ν) 0 0 (-σ ν))ᵀ) w ρ r (Fin.last 3) a τ‖ ≤ h')
    (hsmallR : ((L ^ k : ℕ) : ℝ) * ((Real.exp (cτ / (L ^ k : ℕ)) - 1) * √(h * h')) ≤ μ / 2)
    (hsmall : ((L ^ k : ℕ) : ℝ) * ((Real.exp (cτ / (L ^ k : ℕ)) - 1) * √(h * h')) +
      (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) * (Real.exp (3 * cτ) - 1) < μ)
    (hphase : Real.exp (3 * cτ / 2) ≤ √2)
    (hg1 : ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k))⁻¹ + 4 / μ ≤ g1)
    (hderiv : ∀ ν (θ : Fin 3 → ℂ), (∀ μ', |(θ μ').im| < cτ * J) →
      ‖Matrix.of fun a c ↦ deriv (fun z ↦ twistCoarseOperatorC p
        (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (Function.update θ ν z) a c) (θ ν)‖ ≤
        2 * CK' / J)
    (θ : Fin 3 → ℝ) :
    |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ (θ i : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ 0).det.re)| ≤
      twistDetConst g1 CK' cτ * (J : ℝ) ^ 2 * Real.exp (-(cτ * J)) := by
  set Γ : Fin 3 → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν) with hΓ
  set b : ℝ := (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) with hbdef
  set η : ℝ := ((L ^ k : ℕ) : ℝ)⁻¹ with hηdef
  set D := twistCoarseOperatorC p Γ w ρ η b μ with hD
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (by omega) k)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne J)
  have hJ0 : (0 : ℝ) < J := by linarith
  have hη : 0 < η := inv_pos.2 hLk
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hb : 0 < b := by
    have hpow : ((L : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hinv.le hinv1 (by omega)
    exact div_pos (by linarith) (by linarith)
  have hΓh : ∀ ν, (Γ ν).IsHermitian := fun ν ↦
    (hσ ν).fromBlocks (by simp) (hσ ν).neg
  have hρ0 : 0 ≤ ρ := hρ.le
  have hw00 : ∀ i, 0 ≤ w i := fun i ↦ (hw0 i).le
  -- the strip data at `t = c_τ J`
  have hstrip : ∀ θ' : Fin 3 → ℂ, (∀ μ', |(θ' μ').im| < cτ * J) →
      ∀ ν, |(θ' ν).im| ≤ cτ * J := fun θ' h' ν ↦ (h' ν).le
  have ht1 : cτ * J / ((L ^ k * J : ℕ) : ℝ) = cτ / (L ^ k : ℕ) := by
    push_cast
    field_simp
  have ht2 : ((2 : ℕ) + 1 : ℝ) * (cτ * J) / J = 3 * cτ := by
    field_simp
    norm_num
  have ht3 : ((2 : ℕ) + 1 : ℝ) * (cτ * J) / (2 * J) = 3 * cτ / 2 := by
    field_simp
    norm_num
  have hηinv : η⁻¹ = ((L ^ k : ℕ) : ℝ) := inv_inv _
  have hF : ∀ θ' : Fin 3 → ℂ, (∀ μ', |(θ' μ').im| < cτ * J) →
      IsUnit (blockedOperatorC p Γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (constantLinkC fun ν ↦ θ' ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ')).det :=
    fun θ' h' ↦ isUnit_det_blockedOperatorC_twist p Γ w ρ η b μ hΓh hρ0 hw00 hw hη hb.le hLodd
      (hstrip θ' h') hh hh' hhop hhop' (by rw [hηinv, ht1, ht2]; exact hsmall)
  have hG : ∀ θ' : Fin 3 → ℂ, (∀ μ', |(θ' μ').im| < cτ * J) →
      IsUnit (D θ').det ∧ ‖(D θ')⁻¹‖ ≤ b⁻¹ + 4 / μ := fun θ' h' ↦ by
    have hph : Real.exp (((2 : ℕ) + 1 : ℝ) * (cτ * J) / (2 * J)) ≤ √2 := by
      rw [ht3]
      exact hphase
    refine isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le p Γ w ρ η b μ hΓh hρ0 hw00 hw
      hη hb hμ θ' (fun x ↦ (norm_twistBlockPhase_le hLodd (hstrip θ' h') x).1.trans hph)
      (fun x ↦ (norm_twistBlockPhase_le hLodd (hstrip θ' h') x).2.trans hph) (hF θ' h')
      (constantLink fun ν ↦ (θ' ν).re / (L ^ k * J : ℕ)) ?_
    refine (l2_opNorm_fineOperatorC_twist_sub_le p Γ w ρ η μ hw hη (hstrip θ' h') hh hh' hhop
      hhop').trans ?_
    rw [hηinv, ht1]
    exact hsmallR
  have hAn : ∀ a c, AnalyticOnNhd ℂ (fun θ' ↦ D θ' a c) {θ' | ∀ μ', |(θ' μ').im| < cτ * J} :=
    fun a c ↦ analyticOnNhd_twistCoarseOperatorC_apply p Γ w ρ η b μ
      (fun θ' h' ↦ ((hF θ' h').ne_zero)) a c
  have hcard : (Fintype.card ((Fin 3 → ZMod J) × (s ⊕ s)) : ℝ) = 4 * (J : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_sum, hs, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  refine abs_log_det_div_le_twistDetConst (D := D)
    (D' := fun ν θ' ↦ Matrix.of fun a c ↦ deriv (fun z ↦ D (Function.update θ' ν z) a c) (θ' ν))
    hc hJ hcard hAn (fun θ' h' ↦ (hG θ' h').1.ne_zero)
    (fun θ' ↦ det_twistCoarseOperatorC_ofReal_pos p hσ hσσ hw hρ hw0 (by norm_num) le_rfl hL hk
      hp hμ hμ1 θ')
    (fun ν₀ θ' ↦ det_twistCoarseOperatorC_add_two_pi p Γ w ρ η b μ hw hη.ne' hp θ' ν₀)
    (fun ν θ' h' ↦ Matrix.hasDerivAt_update_of_analyticOnNhd hAn h' ν)
    (fun θ' h' ↦ (hG θ' h').2.trans hg1) (fun ν θ' h' ↦ hderiv ν θ' h') θ

/-- **The smallness conditions of `abs_log_det_twistCoarseOperatorC_div_le_twistDetConst` are
satisfiable** (witness): for `M ≥ 1` (`M = L^k`), `0 ≤ b ≤ 1`, `H = √(h h') ≥ 0` and `μ > 0`, every
`0 < c ≤ 1/8` with `c (2H + 6) ≤ μ / 2` gives `M (e^{c/M} - 1) H ≤ μ/2`,
`M (e^{c/M} - 1) H + b (e^{3c} - 1) < μ` and `e^{3c/2} ≤ √2` (from `|e^x - 1| ≤ 2|x|`, `|x| ≤ 1`);
such `c` exist, e.g. `c = min (1/8) (μ / (2 (2H + 6)))`. -/
theorem twistSmallness_of_le {M b H μ c : ℝ} (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hH : 0 ≤ H) (hμ : 0 < μ) (hc : 0 < c) (hc8 : c ≤ 1 / 8) (hcμ : c * (2 * H + 6) ≤ μ / 2) :
    M * ((Real.exp (c / M) - 1) * H) ≤ μ / 2 ∧
      M * ((Real.exp (c / M) - 1) * H) + b * (Real.exp (3 * c) - 1) < μ ∧
      Real.exp (3 * c / 2) ≤ √2 := by
  have hM0 : 0 < M := by linarith
  have hcM : c / M ≤ c := div_le_self hc.le hM
  have h1 : Real.exp (c / M) - 1 ≤ 2 * (c / M) := by
    have h := Real.abs_exp_sub_one_le (x := c / M) (by
      rw [abs_of_nonneg (div_nonneg hc.le hM0.le)]
      linarith)
    rw [abs_of_nonneg (div_nonneg hc.le hM0.le)] at h
    exact (le_abs_self _).trans h
  have hA : M * ((Real.exp (c / M) - 1) * H) ≤ 2 * c * H := by
    calc M * ((Real.exp (c / M) - 1) * H) ≤ M * (2 * (c / M) * H) := by gcongr
      _ = 2 * c * H := by field_simp
  have h3 : Real.exp (3 * c) - 1 ≤ 6 * c := by
    have h := Real.abs_exp_sub_one_le (x := 3 * c) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : (0 : ℝ) < 3 * c)] at h
    linarith [le_abs_self (Real.exp (3 * c) - 1)]
  have h3' : 0 ≤ Real.exp (3 * c) - 1 := sub_nonneg.2 (Real.one_le_exp (by linarith))
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hB : b * (Real.exp (3 * c) - 1) ≤ 6 * c := by nlinarith
    nlinarith
  · rw [Real.exp_half]
    refine Real.sqrt_le_sqrt ?_
    linarith

end Instance



end AffineSignedPerm
