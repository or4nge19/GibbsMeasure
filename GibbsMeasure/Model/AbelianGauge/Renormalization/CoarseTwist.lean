/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrefactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants
public import GibbsMeasure.Model.ChamberDirac.CellOperator
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripLogDeriv

/-!
# The coarse twisted operator at complex twists and the Fourier bound of its determinant

BASE POINT: `twistCoarseOperatorC 0` is the PERIODIC operator; the print's D_k is antiperiodic
(l.949, l.9056–9058, l.14568–14570); READING, not compiled: the print's D_k(c_θ) is this operator at
θ+π𝟙; this statement bounds the print's R^tw_{θ−π𝟙}/R^tw_{−π𝟙}; the print's ratio is
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` (2C_D).

QED3.tex 31a47c5, `prop:term-block-twist` (L14730–14794). At the stop `k`, on the coarse torus of
side `ℓ = J` with fine mesh `L^{-k}`, the twist `θ ∈ ℂ³` enters through the constant connection
`c_θ = θ / (e ℓ)`: every fine link of direction `ν` carries `e^{i θ_ν / (L^k J)}` and the nested
block averages carry `e^{i ∑_ν θ_ν off_ν(x) / (L^k J)}` (`twistBlockPhase`; at real `θ` these are
`constantLink` and the nested contour phases, `twistCoarseOperatorC_ofReal`).

* `twistCoarseOperatorC`: `D_k(c_θ)`, the coarse block operator `coarseOperatorC` of these data
  (one object: the existing complex coarse operator, twisted);
* `analyticOnNhd_twistCoarseOperatorC_apply`: its entries are analytic in `θ ∈ ℂ^{n+1}` wherever
  the fine block operator is invertible (the source's "its derivative extends holomorphically");
* `det_twistCoarseOperatorC_ofReal_pos`: `det D_k(c_θ) > 0` for real `θ` (doubled Hermitian
  Clifford spins, `d ≤ 3`, the running penalty), from `exists_twistPrefactor_bounds`;
* `norm_twistBlockPhase_le`: the twisted phases are at most `e^{(n+1)ε/(2J)}` on `|Im θ| ≤ ε`;
* `isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le`: TPM1's `g₁`, as a reduction: with
  averaging phases bounded by `√2` and inverses, an invertible fine block operator and the fine
  operator within `μ/2` of a `U(1)` one, `‖D_k(c_θ)⁻¹‖ ≤ b⁻¹ + 4/μ`;
* `norm_mFourierCoeff_log_det_le_twist` (the coefficient bound of L14776–14779) and
  `abs_log_det_div_le_twistDetConst` (`|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}`, L14791–14794, at the
  printed `C_D = 128 g₁ C_K' / (1 - e^{-c_τ})³`): for every matrix family with the source's
  operator inputs on the strip `|Im θ_μ| < c_τ ℓ` — `4ℓ³` components, entries analytic,
  `det ≠ 0`, `det > 0` at real `θ`, `det` `2π`-periodic, `‖D⁻¹‖ ≤ g₁`, `‖∂_{θ_ν} D‖ ≤ 2C_K'/ℓ`.
  These are REDUCTIONS of the source bound to those inputs, NOT the source statement at
  `D_k(c_θ)`: at `twistCoarseOperatorC` the analyticity, positivity, phase bound and the `g₁`
  reduction are proved here; the invertibility of the fine block operator on the strip, the
  closeness `‖R(z) - R(u)‖ ≤ μ/2` there and the periodicity by the gauge factor `e^{-2πi c_ν/ℓ}`
  are proved in `CoarseTwistStrip`; the derivative bound `‖∂_θ D_k‖ ≤ 2C_K'/ℓ`
  (eq:interacting-enlarged-derivative with eq:interacting-matrix-norms) is
  `norm_deriv_twistCoarseOperatorC_le` (`CoarseTwistDeriv`), a reduction to the reference bound at
  the real twists; at the source's chamber data the remaining input is eq:interacting-terminal-input
  (`abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput`; Divergences
  QED3-ORDERED-CALIBRATION).
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac LatticeGauge Complex Real AbelianGauge
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AffineSignedPerm

/-! ### The printed coefficient and twist bounds from the operator inputs -/

section Printed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The coefficient bound of `prop:term-block-twist`, as a reduction to the operator inputs**
(QED3.tex 31a47c5 L14761–14779): if a family `D` of `4ℓ³ × 4ℓ³` matrices (`ℓ ≥ 1`) has entries
analytic on the strip `|Im θ_μ| < c_τ ℓ`, `det D ≠ 0` there, `det D > 0` at real `θ`, `det D`
`2π`-periodic, and on the strip `‖D⁻¹‖ ≤ g₁` and `‖∂_{θ_ν} D‖ ≤ 2C_K'/ℓ`, then for
`F(θ) = log det D(θ)` and `m ≠ 0`, `|F̂(m)| ≤ 8 g₁ C_K' ℓ² e^{-c_τ ℓ |m|₁}`. NOT the source
statement at `D_k(c_θ)`: see the module docstring for the inputs proved and owed there. -/
theorem norm_mFourierCoeff_log_det_le_twist {D : (Fin 3 → ℂ) → Matrix ι ι ℂ}
    {D' : Fin 3 → (Fin 3 → ℂ) → Matrix ι ι ℂ} {g1 CK' cτ ℓ : ℝ} (hc : 0 < cτ) (hℓ : 1 ≤ ℓ)
    (hcard : (Fintype.card ι : ℝ) = 4 * ℓ ^ 3)
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) {w | ∀ μ, |(w μ).im| < cτ * ℓ})
    (hdet : ∀ w, (∀ μ, |(w μ).im| < cτ * ℓ) → (D w).det ≠ 0)
    (hpos : ∀ θ : Fin 3 → ℝ, 0 < (D fun i ↦ θ i).det)
    (hper : ∀ μ w, (D (w + Pi.single μ (2 * π : ℂ))).det = (D w).det)
    (hD' : ∀ ν w, (∀ μ, |(w μ).im| < cτ * ℓ) →
      HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) (D' ν w) (w ν))
    (hg : ∀ w, (∀ μ, |(w μ).im| < cτ * ℓ) → ‖(D w)⁻¹‖ ≤ g1)
    (hδ : ∀ ν w, (∀ μ, |(w μ).im| < cτ * ℓ) → ‖D' ν w‖ ≤ 2 * CK' / ℓ)
    {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff
        (UnitAddTorus.descend fun x ↦ log (D fun i ↦ ((2 * π * x i : ℝ) : ℂ)).det) m‖ ≤
      8 * g1 * CK' * ℓ ^ 2 * Real.exp (-(cτ * ℓ * ∑ ν, ((m ν).natAbs : ℝ))) := by
  obtain ⟨ν, hν⟩ := Function.ne_iff.1 hm
  have hℓ0 : 0 < ℓ := by linarith
  have h0 : ∀ μ, |((0 : Fin 3 → ℂ) μ).im| < cτ * ℓ := fun μ ↦ by simpa using mul_pos hc hℓ0
  have hg0 : 0 ≤ g1 := (norm_nonneg _).trans (hg 0 h0)
  have hK0 : 0 ≤ 2 * CK' / ℓ := (norm_nonneg _).trans (hδ ν 0 h0)
  have h := Matrix.norm_mFourierCoeff_log_det_le_of_two_pi_polystrip (mul_pos hc hℓ0) hD hdet
    (fun θ ↦ Or.inl (Complex.pos_iff.1 (hpos θ)).1) hper hD' hg hδ ν hν
  refine h.trans ?_
  have hsum : ∑ i, |(m i : ℝ)| = ∑ i, ((m i).natAbs : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hsum, hcard]
  have h1 : (1 : ℝ) ≤ |(m ν : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hν
  have hE : 0 ≤ Real.exp (-(cτ * ℓ * ∑ i, ((m i).natAbs : ℝ))) := (Real.exp_pos _).le
  have hval : 4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ) = 8 * g1 * CK' * ℓ ^ 2 := by
    field_simp
    ring
  have hA : 0 ≤ 4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ) := by positivity
  calc 4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ) / |(m ν : ℝ)| *
        Real.exp (-(cτ * ℓ * ∑ i, ((m i).natAbs : ℝ)))
      ≤ 4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ) * Real.exp (-(cτ * ℓ * ∑ i, ((m i).natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_right (div_le_self hA h1) hE
    _ = _ := by rw [hval]

/-- **The coarse twist bound `|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}` at the printed `C_D`, as a
reduction to the operator inputs** (QED3.tex 31a47c5 L14761–14794,
`C_D = 128 g₁ C_K' / (1 - e^{-c_τ})³`, `twistDetConst`): under the hypotheses of
`norm_mFourierCoeff_log_det_le_twist`, for real `θ`,
`|log (det D(θ) / det D(0))| ≤ C_D ℓ² e^{-c_τ ℓ}`. NOT the source statement at `D_k(c_θ)`: see the
module docstring for the inputs proved and owed there. -/
theorem abs_log_det_div_le_twistDetConst {D : (Fin 3 → ℂ) → Matrix ι ι ℂ}
    {D' : Fin 3 → (Fin 3 → ℂ) → Matrix ι ι ℂ} {g1 CK' cτ ℓ : ℝ} (hc : 0 < cτ) (hℓ : 1 ≤ ℓ)
    (hcard : (Fintype.card ι : ℝ) = 4 * ℓ ^ 3)
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) {w | ∀ μ, |(w μ).im| < cτ * ℓ})
    (hdet : ∀ w, (∀ μ, |(w μ).im| < cτ * ℓ) → (D w).det ≠ 0)
    (hpos : ∀ θ : Fin 3 → ℝ, 0 < (D fun i ↦ θ i).det)
    (hper : ∀ μ w, (D (w + Pi.single μ (2 * π : ℂ))).det = (D w).det)
    (hD' : ∀ ν w, (∀ μ, |(w μ).im| < cτ * ℓ) →
      HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) (D' ν w) (w ν))
    (hg : ∀ w, (∀ μ, |(w μ).im| < cτ * ℓ) → ‖(D w)⁻¹‖ ≤ g1)
    (hδ : ∀ ν w, (∀ μ, |(w μ).im| < cτ * ℓ) → ‖D' ν w‖ ≤ 2 * CK' / ℓ) (θ : Fin 3 → ℝ) :
    |Real.log ((D fun i ↦ θ i).det.re / (D 0).det.re)| ≤
      twistDetConst g1 CK' cτ * ℓ ^ 2 * Real.exp (-(cτ * ℓ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h0 : ∀ μ, |((0 : Fin 3 → ℂ) μ).im| < cτ * ℓ := fun μ ↦ by simpa using mul_pos hc hℓ0
  have hg0 : 0 ≤ g1 := (norm_nonneg _).trans (hg 0 h0)
  have hK0 : 0 ≤ 2 * CK' / ℓ := (norm_nonneg _).trans (hδ 0 0 h0)
  have hCK : 0 ≤ CK' := by
    have := mul_nonneg hK0 hℓ0.le
    rw [div_mul_cancel₀ _ hℓ0.ne'] at this
    linarith
  have h := Matrix.norm_log_det_sub_le_of_two_pi_polystrip (mul_pos hc hℓ0) hD hdet
    (fun θ ↦ Or.inl (Complex.pos_iff.1 (hpos θ)).1) hper hD' hg hδ θ 0
  have hz : (fun i ↦ (((0 : Fin 3 → ℝ) i : ℝ) : ℂ)) = 0 := by
    funext i
    simp
  rw [hz] at h
  have hlog : ∀ z : ℂ, 0 < z → log z = ((Real.log z.re : ℝ) : ℂ) := fun z hz ↦ by
    obtain ⟨hre, him⟩ := Complex.pos_iff.1 hz
    conv_lhs => rw [← Complex.re_add_im z, ← him]
    simp [Complex.ofReal_log hre.le]
  have hp0 : 0 < (D 0).det := by
    have h := hpos 0
    rw [hz] at h
    exact h
  rw [hlog _ (hpos θ), hlog _ hp0, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Real.log_div (Complex.pos_iff.1 (hpos θ)).1.ne'
      (Complex.pos_iff.1 hp0).1.ne'] at h
  refine h.trans ?_
  obtain ⟨-, hle⟩ := tsum_exp_neg_mul_sum_natAbs_ne_zero_le hc
    (le_mul_of_one_le_right hc.le hℓ)
  rw [hcard]
  have hd : 0 < 1 - Real.exp (-cτ) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc)
    linarith
  have hA : 0 ≤ 2 * (4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ)) := by positivity
  calc 2 * (4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ)) *
        (((1 + Real.exp (-(cτ * ℓ))) / (1 - Real.exp (-(cτ * ℓ)))) ^ (2 + 1) - 1)
      ≤ 2 * (4 * ℓ ^ 3 * g1 * (2 * CK' / ℓ)) *
        (8 * Real.exp (-(cτ * ℓ)) / (1 - Real.exp (-cτ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hle hA
    _ = twistDetConst g1 CK' cτ * ℓ ^ 2 * Real.exp (-(cτ * ℓ)) := by
        unfold twistDetConst
        field_simp
        ring

end Printed

/-! ### The coarse twisted operator -/

section Twist

/-- **The nested block phase of a constant complex twist** `θ`:
`e^{i ∑_ν θ_ν off_ν(x) / (L^k J)}`, with `off(x)` the position of `x` relative to the centre of
its `L^k`-block (`blockOffset`); at real `θ` it is the nested contour phase of the constant
connection `θ / (L^k J)` (`Abelian.nestedContourSumₗ_const`). -/
def twistBlockPhase {n : ℕ} (L k J : ℕ) (θ : Fin (n + 1) → ℂ)
    (x : Fin (n + 1) → ZMod (L ^ k * J)) : ℂˣ :=
  Units.mk0 (Complex.exp ((∑ ν, θ ν / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * I)) (Complex.exp_ne_zero _)

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

/-- BASE POINT: `twistCoarseOperatorC 0` is the PERIODIC operator; the print's D_k is antiperiodic
(l.949, l.9056–9058, l.14568–14570); READING, not compiled: the print's D_k(c_θ) is this operator at
θ+π𝟙; this statement bounds the print's R^tw_{θ−π𝟙}/R^tw_{−π𝟙}; the print's ratio is
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` (2C_D).
**The coarse twisted operator** `D_k(c_θ)` (QED3.tex 31a47c5 L14732–14734, the operator of
`R^tw_θ = det D_k(c_θ) / det D_k(0)`): the coarse block operator `coarseOperatorC` of the constant
complex link field `e^{i θ_ν / (L^k J)}` (`constantLinkC`) and the nested block phases
`twistBlockPhase`, on the coarse torus `(ℤ/J)^{n+1}` blocked from `(ℤ/L^k J)^{n+1}`. -/
def twistCoarseOperatorC (θ : Fin (n + 1) → ℂ) :
    Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ :=
  coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
    (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)

/-- At real `θ` the twisted operator is the coarse operator of the constant `U(1)` connection
`θ / (J L^k)` with the nested contour block phases (the form of `exists_twistPrefactor_bounds` at
the twist `θ / J`). -/
theorem twistCoarseOperatorC_ofReal (θ : Fin (n + 1) → ℝ) :
    twistCoarseOperatorC p γ w ρ η b μ (fun ν ↦ (θ ν : ℂ)) =
      coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ (constantLink (fun ν ↦ θ ν / J / (L ^ k : ℕ)) l : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (Abelian.nestedContourSumₗ p L k
          (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / J / (L ^ k : ℕ))))) := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have hL : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  unfold twistCoarseOperatorC
  congr 1
  · rw [← constantLinkC_ofReal]
    congr 1
    funext ν
    push_cast
    field_simp
  · funext x
    refine Units.ext ?_
    rw [Abelian.nestedContourSumₗ_const p L k _ (fun ν ↦ θ ν / J / (L ^ k : ℕ))]
    simp only [twistBlockPhase, Units.val_mk0, Circle.toUnits_apply, Circle.coe_exp]
    congr 2
    push_cast
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    field_simp

/-- The constant complex link field of `θ / (L^k J)` is analytic in `θ` and nowhere zero. -/
theorem analyticOnNhd_constantLinkC_twist (S : Set (Fin (n + 1) → ℂ))
    (l : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1) :
    AnalyticOnNhd ℂ (fun θ : Fin (n + 1) → ℂ ↦
      constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l) S := by
  simp only [constantLinkC]
  exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ)
    _).analyticOnNhd S).div analyticOnNhd_const fun _ _ ↦ by
      simp [NeZero.ne J, NeZero.ne L]).mul analyticOnNhd_const).cexp

/-- The nested block phases of the twist are analytic in `θ`. -/
theorem analyticOnNhd_twistBlockPhase (S : Set (Fin (n + 1) → ℂ))
    (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    AnalyticOnNhd ℂ (fun θ : Fin (n + 1) → ℂ ↦ (twistBlockPhase L k J θ x : ℂ)) S := by
  simp only [twistBlockPhase, Units.val_mk0]
  refine (AnalyticOnNhd.mul (Finset.analyticOnNhd_fun_sum _ fun ν _ ↦ ?_)
    analyticOnNhd_const).cexp
  exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) ν).analyticOnNhd
    S).div analyticOnNhd_const fun _ _ ↦ by simp [NeZero.ne J, NeZero.ne L]).mul
      analyticOnNhd_const

/-- **The entries of `D_k(c_θ)` are analytic in the twist** `θ ∈ ℂ^{n+1}` on every set where the
fine block operator is invertible (`analyticOnNhd_coarseOperatorC_apply`). -/
theorem analyticOnNhd_twistCoarseOperatorC_apply {S : Set (Fin (n + 1) → ℂ)}
    (hF : ∀ θ ∈ S, (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det ≠ 0)
    (a c : (Fin (n + 1) → ZMod J) × s) :
    AnalyticOnNhd ℂ (fun θ ↦ twistCoarseOperatorC p γ w ρ η b μ θ a c) S := by
  have hz : ∀ l, AnalyticOnNhd ℂ (fun θ : Fin (n + 1) → ℂ ↦
      constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l) S := fun l ↦
    analyticOnNhd_constantLinkC_twist S l
  have hψ : ∀ v, AnalyticOnNhd ℂ (fun θ : Fin (n + 1) → ℂ ↦
      (twistBlockPhase L k J θ v : ℂ)) S := fun v ↦ analyticOnNhd_twistBlockPhase S v
  unfold twistCoarseOperatorC
  exact analyticOnNhd_coarseOperatorC_apply p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hz
    (fun _ _ l ↦ Complex.exp_ne_zero _) hψ hF a c

omit [NeZero L] in
/-- **The twisted block phases are bounded on the strip** (QED3.tex 31a47c5 L14749–14751 with the
nested-centre phase bound eq:interacting-phase-bounds, L17327): for odd `L` and
`|Im θ_ν| ≤ ε`, the twisted phase `e^{iφ}` and its inverse have modulus at most
`e^{(n+1) ε / (2J)}`, since `|off_ν| ≤ ⌊L^k/2⌋` (`abs_blockOffset_le`). At `ε = c_τ J`,
`n + 1 = 3` and `c_τ ≤ 1/8` this is `e^{3/16} ≤ √2`. -/
theorem norm_twistBlockPhase_le (hL : Odd L) {θ : Fin (n + 1) → ℂ} {ε : ℝ}
    (hθ : ∀ ν, |(θ ν).im| ≤ ε) (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    ‖(twistBlockPhase L k J θ x : ℂ)‖ ≤ Real.exp ((n + 1) * ε / (2 * J)) ∧
      ‖(((twistBlockPhase L k J θ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp ((n + 1) * ε / (2 * J)) := by
  set off : Fin (n + 1) → ℤ := blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) with hoff
  have hN : (0 : ℝ) < ((L ^ k * J : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (pow_pos (Odd.pos hL) k) (NeZero.pos J))
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hθ 0)
  have hLk' : (L : ℝ) ^ k ≠ 0 := by exact_mod_cast hLk.ne'
  have him : (∑ ν, θ ν / ((L ^ k * J : ℕ) : ℂ) * (off ν : ℂ)).im =
      ∑ ν, (θ ν).im * ((off ν : ℝ) / ((L ^ k * J : ℕ) : ℝ)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [show θ ν / ((L ^ k * J : ℕ) : ℂ) * (off ν : ℂ) =
      θ ν * (((off ν : ℝ) / ((L ^ k * J : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.im_mul_ofReal]
  have hbd : |(∑ ν, θ ν / ((L ^ k * J : ℕ) : ℂ) * (off ν : ℂ)).im| ≤ (n + 1) * ε / (2 * J) := by
    rw [him]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ ν, |(θ ν).im * ((off ν : ℝ) / ((L ^ k * J : ℕ) : ℝ))| ≤ ε / (2 * J) := by
      intro ν
      have ho : |(off ν : ℝ)| ≤ ((L ^ k : ℕ) : ℝ) / 2 := by
        have h := abs_blockOffset_le (hL.pow (n := k)) (fun ν ↦ ((x ν).val : ℤ)) ν
        have h2 : ((L ^ k / 2 : ℕ) : ℝ) ≤ ((L ^ k : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ two_pos]
          exact_mod_cast Nat.div_mul_le_self _ 2
        rw [← Int.cast_abs]
        exact (Int.cast_le.2 h).trans (by exact_mod_cast h2)
      rw [abs_mul, abs_div, abs_of_pos hN]
      calc |(θ ν).im| * (|(off ν : ℝ)| / ((L ^ k * J : ℕ) : ℝ))
          ≤ ε * (((L ^ k : ℕ) : ℝ) / 2 / ((L ^ k * J : ℕ) : ℝ)) := by
            gcongr
            exact hθ ν
        _ = ε / (2 * J) := by
            push_cast
            field_simp
    calc ∑ ν, |(θ ν).im * ((off ν : ℝ) / ((L ^ k * J : ℕ) : ℝ))|
        ≤ ∑ _ν : Fin (n + 1), ε / (2 * J) := Finset.sum_le_sum fun ν _ ↦ hterm ν
      _ = (n + 1) * ε / (2 * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hre : ∀ z : ℂ, (z * I).re = -z.im := fun z ↦ by simp
  constructor
  · simp only [twistBlockPhase, Units.val_mk0, Complex.norm_exp, hre]
    exact Real.exp_le_exp.2 ((neg_le_abs _).trans hbd)
  · simp only [twistBlockPhase, Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv,
      Complex.norm_exp, hre, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans hbd)

/-- **TPM1's `g₁` at the coarse twisted operator, as a reduction** of QED3.tex 31a47c5
L14721–14725 (eq:interacting-complex-covariance at `D_k(c_θ)`) to the invertibility of the fine
block operator and the closeness `‖R(z) - R(u)‖ ≤ μ/2` (both owed on the strip, Divergences
QED3-ORDERED-CALIBRATION); `inv_coarseOperatorC_and_l2_opNorm_le` with `c₀ = c₁ = √2`: if the
twisted averaging phases and their inverses have modulus at most `√2` (`norm_twistBlockPhase_le`),
then `D_k(c_θ)` is invertible and `‖D_k(c_θ)⁻¹‖ ≤ b⁻¹ + 4/μ` (`≤ g₁ = b_-⁻¹ + 4/μ_-` for
`b ≥ b_-`, `μ ≥ μ_-`). -/
theorem isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) (θ : Fin (n + 1) → ℂ)
    (hψ : ∀ x, ‖(twistBlockPhase L k J θ x : ℂ)‖ ≤ √2)
    (hψ' : ∀ x, ‖(((twistBlockPhase L k J θ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ √2)
    (hF : IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det)
    (u : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → Circle)
    (hzu : ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
        (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
        μ / 2) :
    IsUnit (twistCoarseOperatorC p γ w ρ η b μ θ).det ∧
      ‖(twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹‖ ≤ b⁻¹ + 4 / μ := by
  have hN : ∀ e : Fin (n + 1) → ZMod J,
      #{x | torusBlockIndex (L ^ k) J x = e} = (L ^ k) ^ (n + 1) := fun e ↦ by
    simpa using card_filter_torusBlockIndex_eq (L := L ^ k) (N := J) e
  obtain ⟨h1, -, h3⟩ := inv_coarseOperatorC_and_l2_opNorm_le p γ w ρ
    (torusBlockIndex (L ^ k) J) η b μ hγ hρ hw0 hwb hη hb hμ
    (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L))) hN _ _ (Real.sqrt_nonneg 2)
    (Real.sqrt_nonneg 2) hψ hψ' hF u hzu
  refine ⟨h1, h3.trans_eq ?_⟩
  rw [mul_assoc 2, Real.mul_self_sqrt (by norm_num)]
  ring

/-- **`det D_k(c_θ) > 0` at real twists** (QED3.tex 31a47c5 L14754–14756: "For real fields the two
coarse spin blocks are adjoints [...] so their determinant is positive"), for doubled Hermitian
Clifford spins in dimensions two and three, the running penalty `b_k = (1 - L⁻¹)/(1 - L⁻ᵏ)`, mesh
`L⁻ᵏ`, `k ≥ 1` and `0 < μ ≤ 1` (`exists_twistPrefactor_bounds` at the twist `θ / J`). -/
theorem det_twistCoarseOperatorC_ofReal_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hn : 1 ≤ n) (hn' : n ≤ 2) (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (θ : Fin (n + 1) → ℝ) :
    0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ (L ^ k : ℕ)⁻¹
      ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (fun ν ↦ (θ ν : ℂ))).det := by
  obtain ⟨κ, -, C, -, K, -, g, -, -, hbound⟩ :=
    exists_twistPrefactor_bounds hσ hσσ hw hρ hw0 hn hn' hL
  have h := hbound k J hk p hp μ hμ hμ1 (fun ν ↦ θ ν / J)
  dsimp only at h
  rw [twistCoarseOperatorC_ofReal]
  exact h.2.1

end Twist

end AffineSignedPerm
