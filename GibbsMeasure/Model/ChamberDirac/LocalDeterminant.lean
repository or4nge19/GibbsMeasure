/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseResolvent
public import GibbsMeasure.Mathlib.Analysis.Matrix.DetResolvent
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasurableMul
public import Mathlib.Analysis.Complex.Schwarz

/-!
# The local determinant

FBM1 §6 (`sec:local-determinant`): the determinant `δZ_k` of the block integration as an
integrated resolvent trace, its local terms `Ẽ_k(X)` and their bounds (Proposition 6.1), and the
Cauchy step of the small-field gain (Proposition 6.2), on the operators of `Model/ChamberDirac`.

## Positive levels

With `𝓑_y = coarsePenaltyInverse` (FBM1's `𝓑_{k,y}`), `𝒬`, `𝒬♯` and the fine operators
`F_∞`, `F_y` of `coarseResolvent`:

* `det_coarse_eq_mul_exp_integral` (determinant-integral-positive-level):
  `δZ = det (b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯) =
    det (b + b_L P_L) · exp (-i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 F_y⁻¹ 𝒬♯ 𝓑_y] dy)`
  whenever `F_∞` and every `F_y`, `y ≥ 0`, are invertible. Neither reality of the connection nor
  a spectral hypothesis is used (`Matrix.exp_neg_I_mul_integral_trace_mul_inv_sub`), so FBM1's
  analytic continuation from real connections is not needed for this identity, which holds at
  complex connections (`det_coarse_eq_mul_exp_integralC`).
  `Matrix.IsHermitian.det_smul_one_add_smul_of_mul_self` gives
  `det (b + b_L P_L) = b^(N - r) (b + b_L)^r`, `r` the rank of `P_L` (FBM1's `exp (c_k^d n_k)`).
* `localDeterminant` (local-determinant-definition): `Ẽ = -i a b² ∫₀^∞ Tr [γ₅ 𝓑 𝒬 G_y 𝒬♯ 𝓑] dy`
  for a family `G_y` (a polymer propagator `S_{k,y}(X)`).
* `coarsePenaltyInverse_mul_mul_coarsePenaltyInverse`: `𝓑 γ₅ 𝓑 = ∑ σ_x μ_x⁻² Q_x`, with
  `|μ_x|² ≥ b² + y²`; hence `norm_trace_localDeterminant_integrand_le`
  (polymer-determinant-trace-bound): `|Tr [γ₅ 𝓑 𝒬 G 𝒬♯ 𝓑]| ≤ (∑ᵢⱼ |Gᵢⱼ|) · 4 q (b² + y²)⁻¹`, `q`
  bounding the entries of the compressed pieces `𝒬♯ Q_x 𝒬`.
* `localDeterminant_congr`: `Ẽ` reads `𝒬`, `𝒬♯` only at the spinors where `G_y ≠ 0` (the trace
  step of the locality of Proposition 6.1).
* `integrableOn_localDeterminant_integrand`, `norm_localDeterminant_le` (local-determinant-bound):
  with `∑ᵢⱼ |G_y(i, j)| ≤ T` for `y > 0`, the integral converges absolutely and
  `|Ẽ| ≤ 2π a b² q T / b` (`∫₀^∞ (b² + y²)⁻¹ dy = π / (2 b)`). FBM1's `T` is
  `8 e C_w M³ |X|_M e^{-κ_w d_M(X)}` (the sites of `X` times the kernel bound);
  `|X|_M ≤ c_X e^{d_M}` turns it into `C_d M³ e^{-(κ+1) d_M(X)}`.
* `sum_localDeterminant`, `det_coarse_eq_mul_exp_sum_localDeterminant` (local-determinant-quotient,
  first identity): for polymer propagators adding up to `F_y⁻¹`,
  `δZ = det (b + b_L P_L) · exp (∑_X Ẽ(X))`. The instance with the polymer propagators of
  `Model/ChamberDirac/BlockedPolymer` is `Model/ChamberDirac/LocalDeterminantPolymer`.

## The first level

* `localDeterminantZero`: `Ẽ₀ = ∫₁^∞ (dy / y) Tr [F₀ G_y] - i ∫₀¹ Tr [γ₅ G_y] dy`;
  `norm_localDeterminantZero_le`: with `∑ᵢⱼ |G_y(i, j)| ≤ T (1 + y)⁻¹` and the entries of `F₀`,
  `γ₅` at most `R`, `g`, `|Ẽ₀| ≤ (R + g) T log 2` (both integrals are `log 2`).
* `exp_sum_localDeterminantZero` (determinant-integral-level-zero): for polymer propagators adding
  up to `(F₀ + i y γ₅)⁻¹`, `exp (∑_X Ẽ₀(X)) = (-i)^N det F₀ det γ₅`;
  `exp_sum_localDeterminantZero_eq_det`: on four-component spinors with `det γ₅ = 1` the phase is
  `1` (`N = 4 · #(chamber sites)`, `192 n₀` in three dimensions), so `exp (∑_X Ẽ₀(X)) = det F₀`.

**The constants at the first level.** The matrices here are unnormalized: `T` counts all
components of the chamber spinors (192 per photon site in three dimensions), where FBM1's
normalized chamber trace absorbs the factor 48 of the chamber measure. FBM1's bound at `k = 0`
is `(R + 1) T log 2` with `R = R_F = 58 e + 1 + b e` a row bound of `F₀` and `T` the level-zero
analogue of the trace bound, giving the second entry `2 + 58 e + b e` of FBM1's `C_d`. The
level-zero polymer family `S_{0,y}(X, A)` at nonzero connection is
`Model/ChamberDirac/LevelZeroPolymer` (`exists_levelZeroPolymerKernel_spec`: the bound
`2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}` in the row norm weighted by `e^{α d}`, decaying in the
number of cubes of `Z`), and the identity and the activity bound of its terms are
`exists_levelZero_localDeterminantZero`.

## The symmetrized terms

`fourTermMean` is FBM1's `E^d = ¼ (Ẽ(A) + Ẽ(-A) + conj Ẽ(Ā) + conj Ẽ(-Ā))`;
`norm_fourTermMean_le` keeps the bound; at real connections it is real
(`fourTermMean_self_self`) and `exp_two_mul_sum_fourTermMean` gives
`exp (2 ∑_X E^d(X)) = |δZ(A)| |δZ(-A)| / |det (b + b_L P_L)|²`.

**Complex connections.** The determinant identities hold at a complex link field `z`
(`det_coarse_eq_mul_exp_integralC`, `det_coarse_eq_mul_exp_sum_localDeterminantC`, for the
blocked operator `blockedChamberDiracC` of `Model/ChamberDirac/CoarseResolvent`); the real
statements are their case `z = u`. The analyticity of `Ẽ` along curves of complex connections near
a real one is `Model/ChamberDirac/BlockedComplex`; the evenness and reality of `E^d`, its
analyticity along curves, FBM1's signed quotient `δZ(A)/δZ(0) = exp ∑ E^det` from the
determinant symmetries `δZ(-A) = δZ(A) = conj δZ(Ā)`, and Proposition 6.2 for `E^d` are
`Model/ChamberDirac/SymmetrizedDeterminant`. Those determinant symmetries of the blocked operator
at complex connections (charge conjugation of the whole coarse operator; `Model/ChamberDirac`
has it for `𝒟` alone, `det_chamberDirac_inv`) are not proved here.

## The small-field gain

`norm_sub_le_eight_mul_rpow_quarter` (the Cauchy step of Proposition 6.2): a function holomorphic
and bounded by `S` on `|t| < e^{-1/4}/4` has `|f 1 - f 0| ≤ 8 e^{1/4} S`;
`norm_sub_le_eight_mul_rpow_quarter_mul_exp` is Proposition 6.2 for any `f` with FBM1's bounds
(`|E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e_k^{1/4} e^{-κ d_M(X)}` is its case
`f(t) = E^d(X, t B + 𝒞)`, `norm_symmetrizedTerm_add_sub_le` of
`Model/ChamberDirac/SymmetrizedDeterminant`).

## References

* FBM1: *Chamber fermion locality and local integration* (`QED3/Submanuscripts/Chamber fermion
  block analysis (FB1)/FBM1.tex`), §6, Propositions 6.1 (`prop:local-determinant-expansion`) and 6.2
  (`prop:determinant-small-field-gain`).
* RRM1: *Reference response*, §6 (the determinant activities along the flow, L2016–2061).
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex MeasureTheory Set Filter
open scoped Kronecker

namespace AffineSignedPerm

/-! ### The coarse penalty inverse sandwiching the spin involution -/

section Unit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S P : Matrix ι ι ℂ}

/-- The sign `σ = ±1` of the spin eigenspace `E_σ` of the penalty piece `x`. -/
def penaltySign (x : Bool × Bool) : ℂ :=
  if x.1 then 1 else -1

theorem norm_penaltySign (x : Bool × Bool) : ‖penaltySign x‖ = 1 := by
  unfold penaltySign
  split_ifs <;> simp

/-- The spin involution acts on the penalty piece `x` by its sign: `Q_x S = σ_x Q_x`. -/
theorem penaltyPiece_one_mul_self (hSS : S * S = 1) (hSP : S * P = P * S) (x : Bool × Bool) :
    penaltyPiece S 1 P x * S = penaltySign x • penaltyPiece S 1 P x := by
  have hY : (if x.2 then P else 1 - P) * S = S * (if x.2 then P else 1 - P) := by
    split_ifs
    · exact hSP.symm
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSP]
  have hE : ((1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • S)) * S =
      penaltySign x • ((1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • S)) := by
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hSS]
    unfold penaltySign
    split_ifs <;> module
  unfold penaltyPiece
  rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hE, Matrix.smul_mul]

/-- **`𝓑 S 𝓑 = ∑ σ_x μ_x⁻² Q_x`**: the coarse penalty inverse sandwiching the spin involution,
FBM1's `G_y = 𝓑_{k,y} γ₅ 𝓑_{k,y} = γ₅ ((b + i γ₅ y)⁻² (1 - P_L) + (b + b_L + i γ₅ y)⁻² P_L)`. -/
theorem coarsePenaltyInverse_mul_mul_coarsePenaltyInverse (hSS : S * S = 1)
    (hPP : P * P = P) (hSP : S * P = P * S) (b c y : ℝ) :
    coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y =
      ∑ x, (penaltySign x * (coarsePenaltyCoeff b c y x)⁻¹ ^ 2) • penaltyPiece S 1 P x := by
  have hBS : coarsePenaltyInverse S P b c y * S =
      ∑ x, ((coarsePenaltyCoeff b c y x)⁻¹ * penaltySign x) • penaltyPiece S 1 P x := by
    rw [coarsePenaltyInverse, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.smul_mul, penaltyPiece_one_mul_self hSS hSP, smul_smul]
  rw [hBS, coarsePenaltyInverse, sum_smul_mul_sum_smul (penaltyPiece_one_spec hSS hPP hSP)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ring

/-- `|μ_x|² ≥ b² + y²` for the eigenvalues `μ_x = b + [c] ± i y` of the coarse penalty. -/
theorem sq_add_sq_le_normSq_coarsePenaltyCoeff {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (y : ℝ)
    (x : Bool × Bool) : b ^ 2 + y ^ 2 ≤ normSq (coarsePenaltyCoeff b c y x) := by
  simp only [coarsePenaltyCoeff, normSq_apply, add_re, ofReal_re, mul_re, ofReal_im, I_re,
    I_im, mul_zero, sub_zero, add_im, mul_im, zero_add, mul_one]
  split_ifs <;> simp <;> nlinarith

theorem norm_inv_pow_two_coarsePenaltyCoeff_le {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (y : ℝ)
    (x : Bool × Bool) : ‖(coarsePenaltyCoeff b c y x)⁻¹ ^ 2‖ ≤ (b ^ 2 + y ^ 2)⁻¹ := by
  rw [norm_pow, norm_inv, inv_pow, ← normSq_eq_norm_sq]
  exact inv_anti₀ (by positivity) (sq_add_sq_le_normSq_coarsePenaltyCoeff hb.le hc y x)

/-- The coarse penalty inverse is continuous in `y`. -/
theorem continuous_coarsePenaltyInverse {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Continuous fun y ↦ coarsePenaltyInverse S P b c y := by
  unfold coarsePenaltyInverse
  refine continuous_finsetSum _ fun x _ ↦ ?_
  have h1 : Continuous fun y ↦ coarsePenaltyCoeff b c y x := by
    unfold coarsePenaltyCoeff
    refine continuous_const.add (Continuous.mul ?_ continuous_const)
    split_ifs
    · exact continuous_ofReal
    · exact continuous_ofReal.comp continuous_neg
  exact (h1.inv₀ fun y ↦ coarsePenaltyCoeff_ne_zero hb hc y x).smul continuous_const

/-- **The entries of the compressed sandwich decay like `(b² + y²)⁻¹`**: if the compressed pieces
`𝒬♯ Q_x 𝒬` have entries at most `q`, those of `𝒬♯ 𝓑 S 𝓑 𝒬` are at most `4 q (b² + y²)⁻¹`. -/
theorem norm_mul_coarsePenaltyInverse_mul_mul_apply_le {V : Type*}
    (hSS : S * S = 1) (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (y : ℝ) {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {q : ℝ}
    (hq : ∀ x i j, ‖(Q' * penaltyPiece S 1 P x * Q) i j‖ ≤ q) (i j : V) :
    ‖(Q' * (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y) * Q) i j‖ ≤
      4 * q * (b ^ 2 + y ^ 2)⁻¹ := by
  rw [coarsePenaltyInverse_mul_mul_coarsePenaltyInverse hSS hPP hSP, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply]
  calc ‖∑ x, (Q' * ((penaltySign x * (coarsePenaltyCoeff b c y x)⁻¹ ^ 2) •
        penaltyPiece S 1 P x) * Q) i j‖
      ≤ ∑ x : Bool × Bool, (b ^ 2 + y ^ 2)⁻¹ * q := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul,
          norm_penaltySign, one_mul]
        exact mul_le_mul (norm_inv_pow_two_coarsePenaltyCoeff_le hb hc y x) (hq x i j)
          (norm_nonneg _) (by positivity)
    _ = 4 * q * (b ^ 2 + y ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        ring

/-! ### The local determinant terms -/

variable {V : Type*} [Fintype V]

/-- **FBM1's local determinant term** (local-determinant-definition), `k ≥ 1`:
`Ẽ = -i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 G_y 𝒬♯ 𝓑_y] dy` for a family `G_y` of fine matrices (a polymer
propagator `S_{k,y}(X)` in FBM1), with `𝓑_y` the coarse penalty inverse and `ab2 = a b²` at
mesh `a`. -/
def localDeterminant (S P : Matrix ι ι ℂ) (b c ab2 : ℝ) (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ)
    (G : ℝ → Matrix V V ℂ) : ℂ :=
  -I * ab2 * ∫ y in Ioi (0 : ℝ),
    (S * (coarsePenaltyInverse S P b c y * Q * G y * Q' * coarsePenaltyInverse S P b c y)).trace

/-- **The trace bound of the local determinant integrand** (FBM1
(polymer-determinant-trace-bound)): `|Tr [S 𝓑 𝒬 G 𝒬♯ 𝓑]| ≤ (∑ᵢⱼ |Gᵢⱼ|) · 4 q (b² + y²)⁻¹`. -/
theorem norm_trace_localDeterminant_integrand_le (hSS : S * S = 1)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (y : ℝ) {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {q : ℝ}
    (hq : ∀ x i j, ‖(Q' * penaltyPiece S 1 P x * Q) i j‖ ≤ q) (G : Matrix V V ℂ) :
    ‖(S * (coarsePenaltyInverse S P b c y * Q * G * Q' * coarsePenaltyInverse S P b c y)).trace‖ ≤
      (∑ i, ∑ j, ‖G i j‖) * (4 * q * (b ^ 2 + y ^ 2)⁻¹) := by
  set 𝓑 := coarsePenaltyInverse S P b c y
  have hcyc : (S * (𝓑 * Q * G * Q' * 𝓑)).trace = (G * (Q' * (𝓑 * S * 𝓑) * Q)).trace := by
    calc (S * (𝓑 * Q * G * Q' * 𝓑)).trace = ((S * 𝓑 * Q) * (G * Q' * 𝓑)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((G * Q' * 𝓑) * (S * 𝓑 * Q)).trace := trace_mul_comm _ _
      _ = (G * (Q' * (𝓑 * S * 𝓑) * Q)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  exact norm_trace_mul_le _ _ (norm_mul_coarsePenaltyInverse_mul_mul_apply_le hSS hPP hSP
    hb hc y hq)

theorem measurable_localDeterminant_integrand {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ) {G : ℝ → Matrix V V ℂ} (hG : Measurable G) :
    Measurable fun y ↦ (S * (coarsePenaltyInverse S P b c y * Q * G y * Q' *
      coarsePenaltyInverse S P b c y)).trace := by
  have h𝓑 : Measurable fun y ↦ coarsePenaltyInverse S P b c y :=
    (continuous_coarsePenaltyInverse hb hc).measurable
  exact (measurable_const.matrix_mul ((((h𝓑.matrix_mul measurable_const).matrix_mul hG).matrix_mul
    measurable_const).matrix_mul h𝓑)).matrix_trace

/-- **The local determinant integral converges absolutely** (FBM1, proof of Proposition 6.1): if
`∑ᵢⱼ |G_y(i, j)| ≤ T` for `y > 0` and the compressed pieces have entries at most `q`, the
integrand is dominated by `4 q T (b² + y²)⁻¹`. -/
theorem integrableOn_localDeterminant_integrand (hSS : S * S = 1)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ x i j, ‖(Q' * penaltyPiece S 1 P x * Q) i j‖ ≤ q) {G : ℝ → Matrix V V ℂ}
    (hG : Measurable G) {T : ℝ} (hT : ∀ y, 0 < y → ∑ i, ∑ j, ‖G y i j‖ ≤ T) :
    IntegrableOn (fun y ↦ (S * (coarsePenaltyInverse S P b c y * Q * G y * Q' *
      coarsePenaltyInverse S P b c y)).trace) (Ioi 0) := by
  refine Integrable.mono' (((integrableOn_Ioi_inv_sq_add_sq hb).const_mul (4 * q)).const_mul T)
    (measurable_localDeterminant_integrand hb hc Q Q' hG).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  exact (norm_trace_localDeterminant_integrand_le hSS hPP hSP hb hc y hq (G y)).trans
    (mul_le_mul_of_nonneg_right (hT y hy) (by positivity))

/-- **FBM1 (local-determinant-bound), `k ≥ 1`**: if `∑ᵢⱼ |G_y(i, j)| ≤ T` for `y > 0` and the
compressed pieces `𝒬♯ Q_x 𝒬` have entries at most `q`, then `|Ẽ| ≤ 2π a b² q T / b`. -/
theorem norm_localDeterminant_le (hSS : S * S = 1)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c ab2 : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (hab2 : 0 ≤ ab2) {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ x i j, ‖(Q' * penaltyPiece S 1 P x * Q) i j‖ ≤ q) (G : ℝ → Matrix V V ℂ) {T : ℝ}
    (hT : ∀ y, 0 < y → ∑ i, ∑ j, ‖G y i j‖ ≤ T) :
    ‖localDeterminant S P b c ab2 Q Q' G‖ ≤ 2 * Real.pi * ab2 * q * T / b := by
  have hg := ((integrableOn_Ioi_inv_sq_add_sq hb).const_mul (4 * q)).const_mul T
  have hint := norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun y hy ↦
      (norm_trace_localDeterminant_integrand_le hSS hPP hSP hb hc y hq (G y)).trans
        (mul_le_mul_of_nonneg_right (hT y hy) (by positivity))))
  rw [integral_const_mul, integral_const_mul, integral_Ioi_inv_sq_add_sq hb] at hint
  rw [localDeterminant, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real,
    Real.norm_of_nonneg hab2]
  calc ab2 * ‖∫ y in Ioi (0 : ℝ), (S * (coarsePenaltyInverse S P b c y * Q * G y * Q' *
        coarsePenaltyInverse S P b c y)).trace‖
      ≤ ab2 * (T * (4 * q * (Real.pi / (2 * b)))) := mul_le_mul_of_nonneg_left hint hab2
    _ = 2 * Real.pi * ab2 * q * T / b := by field_simp; ring

/-- **The local determinant terms add up** (FBM1, proof of Proposition 6.1): for families `G_Z`
dominated as in `norm_localDeterminant_le`,
`∑_Z Ẽ(G_Z) = -i a b² ∫₀^∞ Tr [S 𝓑 𝒬 (∑_Z G_Z) 𝒬♯ 𝓑] dy`. -/
theorem sum_localDeterminant {κ : Type*} (hSS : S * S = 1)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ} (ab2 : ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ x i j, ‖(Q' * penaltyPiece S 1 P x * Q) i j‖ ≤ q) (Zs : Finset κ)
    {G : κ → ℝ → Matrix V V ℂ} (hG : ∀ Z ∈ Zs, Measurable (G Z)) (T : κ → ℝ)
    (hT : ∀ Z ∈ Zs, ∀ y, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z) :
    ∑ Z ∈ Zs, localDeterminant S P b c ab2 Q Q' (G Z) =
      -I * ab2 * ∫ y in Ioi (0 : ℝ), (S * (coarsePenaltyInverse S P b c y * Q *
        (∑ Z ∈ Zs, G Z y) * Q' * coarsePenaltyInverse S P b c y)).trace := by
  simp only [localDeterminant]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun Z hZ ↦
    integrableOn_localDeterminant_integrand hSS hPP hSP hb hc hq0 hq (hG Z hZ) (hT Z hZ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]

/-- **The local determinant term reads `𝒬` and `𝒬♯` only at the spinors of `G`** (the trace step
of the locality in FBM1 Proposition 6.1): if `G_y(a, a') ≠ 0` forces the columns `a` of `𝒬₁`, `𝒬₂`
and the rows `a'` of `𝒬₁♯`, `𝒬₂♯` to agree, the two terms agree. -/
theorem localDeterminant_congr (b c ab2 : ℝ) {Q₁ Q₂ : Matrix ι V ℂ} {Q₁' Q₂' : Matrix V ι ℂ}
    {G : ℝ → Matrix V V ℂ}
    (h : ∀ y a a', G y a a' ≠ 0 → (∀ e, Q₁ e a = Q₂ e a) ∧ ∀ e, Q₁' a' e = Q₂' a' e) :
    localDeterminant S P b c ab2 Q₁ Q₁' G = localDeterminant S P b c ab2 Q₂ Q₂' G := by
  have hm : ∀ y, Q₁ * G y * Q₁' = Q₂ * G y * Q₂' := fun y ↦ by
    ext e e'
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : G y a a' = 0
    · simp [ha]
    · rw [(h y a a' ha).1 e, (h y a a' ha).2 e']
  have hB : ∀ y, coarsePenaltyInverse S P b c y * Q₁ * G y * Q₁' * coarsePenaltyInverse S P b c y =
      coarsePenaltyInverse S P b c y * Q₂ * G y * Q₂' * coarsePenaltyInverse S P b c y := fun y ↦ by
    calc coarsePenaltyInverse S P b c y * Q₁ * G y * Q₁' * coarsePenaltyInverse S P b c y =
        coarsePenaltyInverse S P b c y * (Q₁ * G y * Q₁') * coarsePenaltyInverse S P b c y := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm y]; simp only [Matrix.mul_assoc]
  simp only [localDeterminant, hB]

end Unit

/-! ### The symmetrized terms -/

/-- **FBM1's four-term mean** `E^d = ¼ (Ẽ(A) + Ẽ(-A) + conj Ẽ(Ā) + conj Ẽ(-Ā))` of the four values
`e₁ = Ẽ(A)`, `e₂ = Ẽ(-A)`, `e₃ = Ẽ(Ā)`, `e₄ = Ẽ(-Ā)`. -/
def fourTermMean (e₁ e₂ e₃ e₄ : ℂ) : ℂ :=
  (e₁ + e₂ + starRingEnd ℂ e₃ + starRingEnd ℂ e₄) / 4

/-- **The mean keeps the bound** (FBM1 (local-determinant-bound) for `E^d`). -/
theorem norm_fourTermMean_le {e₁ e₂ e₃ e₄ : ℂ} {C : ℝ} (h₁ : ‖e₁‖ ≤ C) (h₂ : ‖e₂‖ ≤ C)
    (h₃ : ‖e₃‖ ≤ C) (h₄ : ‖e₄‖ ≤ C) : ‖fourTermMean e₁ e₂ e₃ e₄‖ ≤ C := by
  unfold fourTermMean
  rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ (by norm_num)]
  calc ‖e₁ + e₂ + starRingEnd ℂ e₃ + starRingEnd ℂ e₄‖
      ≤ ‖e₁‖ + ‖e₂‖ + ‖starRingEnd ℂ e₃‖ + ‖starRingEnd ℂ e₄‖ := norm_add₄_le
    _ ≤ C * 4 := by rw [Complex.norm_conj, Complex.norm_conj]; linarith

/-- At a real connection (`Ā = A`) the mean is the real number `(Re Ẽ(A) + Re Ẽ(-A)) / 2`. -/
theorem fourTermMean_self_self (e₁ e₂ : ℂ) :
    fourTermMean e₁ e₂ e₁ e₂ = (((e₁.re + e₂.re) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [fourTermMean]; ring

/-- **FBM1 (local-determinant-quotient), the symmetrized form at real connections**: if
`exp (∑_Z e₁(Z)) = z₁` and `exp (∑_Z e₂(Z)) = z₂` (the identity `δZ(±A) / det (b + b_L P_L)`
of `det_coarse_eq_mul_exp_sum_localDeterminant` at `A` and `-A`), the four-term means satisfy
`exp (2 ∑_Z E^d(Z)) = |z₁| |z₂|`; no branch of the logarithm is chosen. -/
theorem exp_two_mul_sum_fourTermMean {κ : Type*} (Zs : Finset κ) {e₁ e₂ : κ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : exp (∑ Z ∈ Zs, e₁ Z) = z₁) (h₂ : exp (∑ Z ∈ Zs, e₂ Z) = z₂) :
    exp (2 * ∑ Z ∈ Zs, fourTermMean (e₁ Z) (e₂ Z) (e₁ Z) (e₂ Z)) = ‖z₁‖ * ‖z₂‖ := by
  simp only [fourTermMean_self_self]
  have hsum : (2 : ℂ) * ∑ Z ∈ Zs, ((((e₁ Z).re + (e₂ Z).re) / 2 : ℝ) : ℂ) =
      ((∑ Z ∈ Zs, (e₁ Z).re + ∑ Z ∈ Zs, (e₂ Z).re : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Z _ ↦ by ring
  rw [hsum, ← ofReal_exp, Real.exp_add, ← h₁, ← h₂, Complex.norm_exp, Complex.norm_exp, re_sum,
    re_sum, ofReal_mul]

/-! ### The first level -/

section LevelZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **FBM1's level-zero local determinant term** (local-determinant-definition, `k = 0`):
`Ẽ₀ = ∫₁^∞ (dy / y) Tr [F₀ G_y] - i ∫₀¹ Tr [γ₅ G_y] dy` for a family `G_y` (FBM1's
`S_{0,y}(X)`). -/
def localDeterminantZero (F₀ S : Matrix V V ℂ) (G : ℝ → Matrix V V ℂ) : ℂ :=
  (∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (F₀ * G y).trace) - I * ∫ y in (0 : ℝ)..1, (S * G y).trace

omit [DecidableEq V] in
/-- The first level-zero integrand is dominated by `R T y⁻¹ (1 + y)⁻¹` and integrable. -/
theorem integrableOn_localDeterminantZero_integrand {F₀ : Matrix V V ℂ} {R : ℝ}
    (hF : ∀ i j, ‖F₀ i j‖ ≤ R) {G : ℝ → Matrix V V ℂ} (hG : Measurable G) {T : ℝ}
    (hT : ∀ y, 0 < y → ∑ i, ∑ j, ‖G y i j‖ ≤ T * (1 + y)⁻¹) (hR : 0 ≤ R) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * (F₀ * G y).trace) (Ioi 1) ∧
      ∀ y ∈ Ioi (1 : ℝ), ‖(y : ℂ)⁻¹ * (F₀ * G y).trace‖ ≤ R * T * (y⁻¹ * (1 + y)⁻¹) := by
  have hb : ∀ y ∈ Ioi (1 : ℝ), ‖(y : ℂ)⁻¹ * (F₀ * G y).trace‖ ≤ R * T * (y⁻¹ * (1 + y)⁻¹) := by
    intro y hy
    have hy0 : 0 < y := one_pos.trans hy
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy0.le, trace_mul_comm]
    calc y⁻¹ * ‖(G y * F₀).trace‖ ≤ y⁻¹ * ((∑ i, ∑ j, ‖G y i j‖) * R) :=
          mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _ hF) (by positivity)
      _ ≤ y⁻¹ * (T * (1 + y)⁻¹ * R) := by
          gcongr
          exact hT y hy0
      _ = R * T * (y⁻¹ * (1 + y)⁻¹) := by ring
  refine ⟨Integrable.mono' (integrableOn_Ioi_one_inv_mul_inv_one_add.const_mul (R * T)) ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb)), hb⟩
  exact (measurable_ofReal.inv.mul (measurable_const.matrix_mul hG).matrix_trace)
    |>.aestronglyMeasurable

omit [DecidableEq V] in
/-- The second level-zero integrand is dominated by `g T (1 + y)⁻¹` on `(0, 1]`. -/
theorem norm_trace_mul_le_of_sum_le {S : Matrix V V ℂ} {g : ℝ} (hS : ∀ i j, ‖S i j‖ ≤ g)
    (hg : 0 ≤ g) {G : ℝ → Matrix V V ℂ} {T : ℝ}
    (hT : ∀ y, 0 < y → ∑ i, ∑ j, ‖G y i j‖ ≤ T * (1 + y)⁻¹) {y : ℝ} (hy : 0 < y) :
    ‖(S * G y).trace‖ ≤ g * T * (1 + y)⁻¹ := by
  rw [trace_mul_comm]
  calc ‖(G y * S).trace‖ ≤ (∑ i, ∑ j, ‖G y i j‖) * g := norm_trace_mul_le _ _ hS
    _ ≤ T * (1 + y)⁻¹ * g := mul_le_mul_of_nonneg_right (hT y hy) hg
    _ = g * T * (1 + y)⁻¹ := by ring

omit [DecidableEq V] in
/-- **FBM1 (local-determinant-bound), `k = 0`**: if `∑ᵢⱼ |G_y(i, j)| ≤ T (1 + y)⁻¹`, the entries of
`F₀` are at most `R` and those of `γ₅` at most `g`, then `|Ẽ₀| ≤ (R + g) T log 2`: the two
integrals `∫₁^∞ dy / (y (1 + y))` and `∫₀¹ dy / (1 + y)` are both `log 2`. -/
theorem norm_localDeterminantZero_le {F₀ S : Matrix V V ℂ} {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hF : ∀ i j, ‖F₀ i j‖ ≤ R) (hS : ∀ i j, ‖S i j‖ ≤ g) {G : ℝ → Matrix V V ℂ}
    (hG : Measurable G) {T : ℝ} (hT : ∀ y, 0 < y → ∑ i, ∑ j, ‖G y i j‖ ≤ T * (1 + y)⁻¹) :
    ‖localDeterminantZero F₀ S G‖ ≤ (R + g) * T * Real.log 2 := by
  obtain ⟨-, hb⟩ := integrableOn_localDeterminantZero_integrand hF hG hT hR
  have h1 := norm_integral_le_of_norm_le (integrableOn_Ioi_one_inv_mul_inv_one_add.const_mul
    (R * T)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  rw [integral_const_mul, integral_Ioi_one_inv_mul_inv_one_add] at h1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun y (hy : y ∈ Ioc (0 : ℝ) 1) ↦
      norm_trace_mul_le_of_sum_le hS hg hT hy.1)
    ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hy
      change (1 : ℝ) + y ≠ 0
      linarith [hy.1])).intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_const_mul, integral_zero_one_inv_one_add] at h2
  unfold localDeterminantZero
  calc ‖(∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (F₀ * G y).trace) -
        I * ∫ y in (0 : ℝ)..1, (S * G y).trace‖
      ≤ ‖∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (F₀ * G y).trace‖ +
          ‖I * ∫ y in (0 : ℝ)..1, (S * G y).trace‖ := norm_sub_le _ _
    _ ≤ R * T * Real.log 2 + g * T * Real.log 2 := by
        rw [norm_mul, norm_I, one_mul]
        exact add_le_add h1 h2
    _ = (R + g) * T * Real.log 2 := by ring

/-- **FBM1 (local-determinant-quotient), first identity, `k = 0`** (with
(determinant-integral-level-zero)): for polymer propagators `G_Z` adding up to `(F₀ + i y γ₅)⁻¹`
for `y > 0`, measurable in `y`, with `∑ᵢⱼ |G_Z(y)(i, j)| ≤ T_Z (1 + y)⁻¹`, and `F₀ + i y γ₅`
invertible for `y ≥ 0`, `exp (∑_Z Ẽ₀(Z)) = (-i)^N det F₀ det γ₅`, `N` the number of components. -/
theorem exp_sum_localDeterminantZero {F₀ S : Matrix V V ℂ} (hSS : S * S = 1)
    (hF₀ : ∀ y : ℝ, 0 ≤ y → (F₀ + ((y : ℂ) * I) • S).det ≠ 0) {R g : ℝ} (hR : 0 ≤ R)
    (hg : 0 ≤ g) (hF : ∀ i j, ‖F₀ i j‖ ≤ R) (hS : ∀ i j, ‖S i j‖ ≤ g) {κ : Type*}
    (Zs : Finset κ) {G : κ → ℝ → Matrix V V ℂ}
    (hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ Zs, G Z y = (F₀ + ((y : ℂ) * I) • S)⁻¹)
    (hG : ∀ Z ∈ Zs, Measurable (G Z)) (T : κ → ℝ)
    (hT : ∀ Z ∈ Zs, ∀ y, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z * (1 + y)⁻¹) :
    exp (∑ Z ∈ Zs, localDeterminantZero F₀ S (G Z)) =
      (-I) ^ Fintype.card V * (F₀.det * S.det) := by
  have hA : ∀ Z ∈ Zs, IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * (F₀ * G Z y).trace) (Ioi 1) :=
    fun Z hZ ↦ (integrableOn_localDeterminantZero_integrand hF (hG Z hZ) (hT Z hZ) hR).1
  have hB : ∀ Z ∈ Zs, IntervalIntegrable (fun y : ℝ ↦ (S * G Z y).trace) volume 0 1 := by
    intro Z hZ
    refine IntervalIntegrable.mono_fun' (g := fun y ↦ g * T Z * (1 + y)⁻¹)
      ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun y hy ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hy
        change (1 : ℝ) + y ≠ 0
        linarith [hy.1])).intervalIntegrable)
      (measurable_const.matrix_mul (hG Z hZ)).matrix_trace.aestronglyMeasurable ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy ↦
      norm_trace_mul_le_of_sum_le hS hg (hT Z hZ) hy.1)
  have hsplit : ∑ Z ∈ Zs, localDeterminantZero F₀ S (G Z) =
      (∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (F₀ * (F₀ + ((y : ℂ) * I) • S)⁻¹).trace) -
        I * ∫ y in (0 : ℝ)..1, (S * (F₀ + ((y : ℂ) * I) • S)⁻¹).trace := by
    simp only [localDeterminantZero]
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _ hA, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum hB]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [← Finset.mul_sum, ← trace_sum, ← Matrix.mul_sum, hsum y (one_pos.trans hy)]
    · congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [← trace_sum, ← Matrix.mul_sum, hsum y hy.1]
  rw [hsplit]
  exact (Matrix.exp_integral_inv_mul_trace_mul_inv_sub_of_mul_self hSS hF₀).2

omit [DecidableEq V] in
/-- `(-i)^N = 1` when `4 ∣ N`. -/
theorem neg_I_pow_eq_one_of_four_dvd {N : ℕ} (h : 4 ∣ N) : (-I) ^ N = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, show (-I) ^ 4 = (1 : ℂ) by ring_nf; rw [I_pow_four], one_pow]

/-- **FBM1 (determinant-integral-level-zero) on chamber spinors**: for four-component spinors
(`card s = 4`) and `det γ₅ = 1`, the level-zero terms satisfy `exp (∑_Z Ẽ₀(Z)) = det F₀`: the
constant phase `(-i)^N`, `N = 4 · #(chamber sites)` (`192 n₀` in three dimensions), is `1`. -/
theorem exp_sum_localDeterminantZero_eq_det {W s : Type*} [Fintype W] [DecidableEq W]
    [Fintype s] [DecidableEq s] (hs : Fintype.card s = 4) {Γ : Matrix s s ℂ} (hΓΓ : Γ * Γ = 1)
    (hΓ : Γ.det = 1) {F₀ : Matrix (W × s) (W × s) ℂ}
    (hF₀ : ∀ y : ℝ, 0 ≤ y → (F₀ + ((y : ℂ) * I) • ((1 : Matrix W W ℂ) ⊗ₖ Γ)).det ≠ 0)
    {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) (hF : ∀ i j, ‖F₀ i j‖ ≤ R)
    (hS : ∀ i j, ‖((1 : Matrix W W ℂ) ⊗ₖ Γ) i j‖ ≤ g) {κ : Type*} (Zs : Finset κ)
    {G : κ → ℝ → Matrix (W × s) (W × s) ℂ}
    (hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ Zs, G Z y = (F₀ + ((y : ℂ) * I) • ((1 : Matrix W W ℂ) ⊗ₖ Γ))⁻¹)
    (hG : ∀ Z ∈ Zs, Measurable (G Z)) (T : κ → ℝ)
    (hT : ∀ Z ∈ Zs, ∀ y, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z * (1 + y)⁻¹) :
    exp (∑ Z ∈ Zs, localDeterminantZero F₀ ((1 : Matrix W W ℂ) ⊗ₖ Γ) (G Z)) = F₀.det := by
  have hSS : ((1 : Matrix W W ℂ) ⊗ₖ Γ) * ((1 : Matrix W W ℂ) ⊗ₖ Γ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  rw [exp_sum_localDeterminantZero hSS hF₀ hR hg hF hS Zs hsum hG T hT, det_kronecker, hΓ,
    one_pow, det_one, one_pow, mul_one, mul_one,
    neg_I_pow_eq_one_of_four_dvd (by rw [Fintype.card_prod, hs]; exact dvd_mul_left 4 _),
    one_mul]

end LevelZero

/-! ### The determinant of the coarse operator -/

section Coarse

variable {n : ℕ} {X B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B]
  [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)

/-- **FBM1 (determinant-integral-positive-level)**: the determinant of the coarse operator
`K = b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯` (FBM1's `δZ_k = det (D_k + b_L P_L)`) is

  `det K = det (b + b_L P_L) · exp (-i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 F_y⁻¹ 𝒬♯ 𝓑_y] dy)`,

whenever the fine operators `F_∞` and `F_y`, `y ≥ 0`, are invertible, at any complex connection
`z`; no reality of the connection and no spectral hypothesis is used
(`Matrix.exp_neg_I_mul_integral_trace_mul_inv_sub` through `coarseResolventC`). -/
theorem det_coarse_eq_mul_exp_integralC {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det) :
    ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P).det * exp (-I * ((a * b ^ 2 : ℝ) : ℂ) *
        ∫ y in Ioi (0 : ℝ), (Su * (coarsePenaltyInverse Su P b c y * Q *
          (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
            (blockPenaltyCoeffs a b c y))⁻¹ * Q' * coarsePenaltyInverse Su P b c y)).trace) := by
  set Finf := blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
    (fun _ ↦ ((a * b : ℝ) : ℂ))
  set F : ℝ → Matrix _ _ ℂ := fun y ↦ blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
    (blockPenaltyCoeffs a b c y) with hFdef
  set K := (b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P -
    Q * Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')
  set K₀ := (b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P
  set 𝓑 : ℝ → Matrix (B × s) (B × s) ℂ := fun y ↦ coarsePenaltyInverse Su P b c y
  have hcr : ∀ y : ℝ, 0 ≤ y → (K + ((y : ℂ) * I) • Su) *
      (𝓑 y + 𝓑 y * Q * (F y)⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') * 𝓑 y) = 1 := by
    intro y hy
    have h := (coarseResolventC γ w ρ p M z hb hc a y hS hSuSu hPP hSP hFinf (hFy y hy)).1
    have hD : K + ((y : ℂ) * I) • Su = (b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • Su -
        Q * Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') := by
      simp only [K]
      abel
    rw [hD]
    exact h
  have hK₀ : ∀ y : ℝ, (K₀ + ((y : ℂ) * I) • Su) * 𝓑 y = 1 := fun y ↦
    mul_coarsePenaltyInverse hSuSu hPP hSP hb hc y
  have hdet : ∀ {A A' : Matrix (B × s) (B × s) ℂ}, A * A' = 1 → A.det ≠ 0 := fun h h0 ↦ by
    have := congrArg det h
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  obtain ⟨-, he⟩ := Matrix.exp_neg_I_mul_integral_trace_mul_inv_sub hSuSu
    (K := K) (K₀ := K₀) (fun y hy ↦ hdet (hcr y hy)) (fun y _ ↦ hdet (hK₀ y))
  have hcongr : ∫ y in Ioi (0 : ℝ), (Su * ((K + ((y : ℂ) * I) • Su)⁻¹ -
      (K₀ + ((y : ℂ) * I) • Su)⁻¹)).trace = ((a * b ^ 2 : ℝ) : ℂ) * ∫ y in Ioi (0 : ℝ),
        (Su * (𝓑 y * Q * (F y)⁻¹ * Q' * 𝓑 y)).trace := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [inv_eq_right_inv (hcr y (le_of_lt hy)), inv_eq_right_inv (hK₀ y), add_sub_cancel_left,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [hcongr, ← mul_assoc] at he
  have h0 : K₀.det ≠ 0 := by simpa using hdet (hK₀ 0)
  rw [he, mul_div_cancel₀ _ h0]

/-- **FBM1 (determinant-integral-positive-level)**: the determinant of the coarse operator
`K = b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯` (FBM1's `δZ_k = det (D_k + b_L P_L)`) is

  `det K = det (b + b_L P_L) · exp (-i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 F_y⁻¹ 𝒬♯ 𝓑_y] dy)`,

whenever the fine operators `F_∞` and `F_y`, `y ≥ 0`, are invertible (the case of a `U(1)` link
field of `det_coarse_eq_mul_exp_integralC`). -/
theorem det_coarse_eq_mul_exp_integral {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det) :
    ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P).det * exp (-I * ((a * b ^ 2 : ℝ) : ℂ) *
        ∫ y in Ioi (0 : ℝ), (Su * (coarsePenaltyInverse Su P b c y * Q *
          (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
            (blockPenaltyCoeffs a b c y))⁻¹ * Q' * coarsePenaltyInverse Su P b c y)).trace) := by
  have h := det_coarse_eq_mul_exp_integralC γ w ρ p M (fun b ↦ (u b : ℂ)) hb hc a hS hSuSu
    hPP hSP (by rwa [blockedChamberDiracC_coe])
    (fun y hy ↦ by rw [blockedChamberDiracC_coe]; exact hFy y hy)
  simp only [blockedChamberDiracC_coe] at h
  exact h

/-- **FBM1 (local-determinant-quotient), first identity, `k ≥ 1`**: for polymer propagators
`G_Z` adding up to `F_y⁻¹` for `y > 0`, measurable in `y`, with `∑ᵢⱼ |G_Z(y)(i, j)| ≤ T_Z` and the
compressed penalty pieces bounded by `q`, at any complex connection `z`,

  `δZ = det (b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯) = det (b + b_L P_L) · exp (∑_Z Ẽ(Z))`. -/
theorem det_coarse_eq_mul_exp_sum_localDeterminantC {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (a : ℝ) {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x i j, ‖(Q' * penaltyPiece Su 1 P x * Q) i j‖ ≤ q)
    {κ : Type*} (Zs : Finset κ)
    {G : κ → ℝ → Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ Zs, G Z y = (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q)
      (Q' * P * Q) (blockPenaltyCoeffs a b c y))⁻¹)
    (hG : ∀ Z ∈ Zs, Measurable (G Z)) (T : κ → ℝ)
    (hT : ∀ Z ∈ Zs, ∀ y, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z) :
    ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P).det *
        exp (∑ Z ∈ Zs, localDeterminant Su P b c (a * b ^ 2) Q Q' (G Z)) := by
  rw [det_coarse_eq_mul_exp_integralC γ w ρ p M z hb hc a hS hSuSu hPP hSP hFinf hFy,
    sum_localDeterminant hSuSu hPP hSP _ hb hc hq0 hq Zs hG T hT]
  congr 3
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [hsum y hy]

/-- **FBM1 (local-determinant-quotient), first identity, `k ≥ 1`**: for polymer propagators
`G_Z` adding up to `F_y⁻¹` for `y > 0`, measurable in `y`, with `∑ᵢⱼ |G_Z(y)(i, j)| ≤ T_Z` and the
compressed penalty pieces bounded by `q`,

  `δZ = det (b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯) = det (b + b_L P_L) · exp (∑_Z Ẽ(Z))`

(the case of a `U(1)` link field of `det_coarse_eq_mul_exp_sum_localDeterminantC`). -/
theorem det_coarse_eq_mul_exp_sum_localDeterminant {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (a : ℝ) {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x i j, ‖(Q' * penaltyPiece Su 1 P x * Q) i j‖ ≤ q)
    {κ : Type*} (Zs : Finset κ)
    {G : κ → ℝ → Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ Zs, G Z y = (blockedChamberDirac γ w ρ p M u Sf (Q' * Q)
      (Q' * P * Q) (blockPenaltyCoeffs a b c y))⁻¹)
    (hG : ∀ Z ∈ Zs, Measurable (G Z)) (T : κ → ℝ)
    (hT : ∀ Z ∈ Zs, ∀ y, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z) :
    ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P).det *
        exp (∑ Z ∈ Zs, localDeterminant Su P b c (a * b ^ 2) Q Q' (G Z)) := by
  have h := det_coarse_eq_mul_exp_sum_localDeterminantC γ w ρ p M (fun b ↦ (u b : ℂ)) hb hc a hS
    hSuSu hPP hSP (by rwa [blockedChamberDiracC_coe])
    (fun y hy ↦ by rw [blockedChamberDiracC_coe]; exact hFy y hy) hq0 hq Zs
    (fun y hy ↦ by rw [blockedChamberDiracC_coe]; exact hsum y hy) hG T hT
  rw [blockedChamberDiracC_coe] at h
  exact h

end Coarse

/-! ### The small-field gain -/

section Gain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- `4 e^{1/4} < 1` for `256 e < 1`: the disk of radius `e^{-1/4} / 4` contains `1`. -/
theorem four_mul_rpow_quarter_lt_one {e : ℝ} (he : 0 ≤ e) (he1 : 256 * e < 1) :
    4 * e ^ (1 / 4 : ℝ) < 1 := by
  have h : e ^ (1 / 4 : ℝ) < (1 / 256 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow he (by linarith) (by norm_num)
  have h4 : (1 / 256 : ℝ) ^ (1 / 4 : ℝ) = 1 / 4 := by
    rw [show (1 / 256 : ℝ) = (1 / 4) ^ (4 : ℕ) by norm_num,
      show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by norm_num)
        (by norm_num)]
  linarith

/-- **FBM1 Proposition 6.2, the Cauchy step**: a function holomorphic on the disk
`|t| < e^{-1/4} / 4` (which contains `1` when `256 e < 1`) and bounded there by `S` satisfies
`|f 1 - f 0| ≤ 8 e^{1/4} S` (the Schwarz lemma `Complex.dist_le_div_mul_dist_of_mapsTo_ball`
with radius `R = e^{-1/4} / 4`, `2 S / R = 8 e^{1/4} S`). -/
theorem norm_sub_le_eight_mul_rpow_quarter {e S : ℝ} (he : 0 < e) (he1 : 256 * e < 1)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (4 * e ^ (1 / 4 : ℝ))⁻¹))
    (hS : ∀ t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹, ‖f t‖ ≤ S) :
    ‖f 1 - f 0‖ ≤ 8 * e ^ (1 / 4 : ℝ) * S := by
  have hq : 0 < 4 * e ^ (1 / 4 : ℝ) := by positivity
  have hR : 1 < (4 * e ^ (1 / 4 : ℝ))⁻¹ :=
    (one_lt_inv₀ hq).2 (four_mul_rpow_quarter_lt_one he.le he1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹ :=
    Metric.mem_ball_self (one_pos.trans hR)
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hR
  have hmaps : Set.MapsTo f (Metric.ball 0 (4 * e ^ (1 / 4 : ℝ))⁻¹)
      (Metric.closedBall (f 0) (2 * S)) := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f t) (f 0), hS t ht, hS 0 h0]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmaps h1
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one, div_inv_eq_mul] at h
  linarith

/-- **FBM1 Proposition 6.2** (determinant-small-field-gain), abstractly: let `0 ≤ d` and
`|f 0|, |f 1| ≤ C e^{-(κ+1) d}`. If, when `d ≤ v/4` (`v = -log e`), `f` is holomorphic and
bounded by `C e^{-(κ+1) d}` on the disk `|t| < e^{-1/4}/4`, then
`|f 1 - f 0| ≤ 8 C e^{1/4} e^{-κ d}`. In FBM1, `f(t) = E^d(X, t B + 𝒞)` with `d = d_M(X)`. -/
theorem norm_sub_le_eight_mul_rpow_quarter_mul_exp {e C κ d : ℝ} (he : 0 < e)
    (he1 : 256 * e < 1) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (h0 : ‖f 0‖ ≤ C * Real.exp (-((κ + 1) * d))) (h1 : ‖f 1‖ ≤ C * Real.exp (-((κ + 1) * d)))
    (hsmall : d ≤ -Real.log e / 4 →
      DifferentiableOn ℂ f (Metric.ball 0 (4 * e ^ (1 / 4 : ℝ))⁻¹) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹, ‖f t‖ ≤ C * Real.exp (-((κ + 1) * d))) :
    ‖f 1 - f 0‖ ≤ 8 * C * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) := by
  have hsplit : Real.exp (-((κ + 1) * d)) = Real.exp (-(κ * d)) * Real.exp (-d) := by
    rw [← Real.exp_add]
    ring_nf
  have he4 : 0 ≤ e ^ (1 / 4 : ℝ) := by positivity
  have hEk : 0 ≤ Real.exp (-(κ * d)) := (Real.exp_pos _).le
  by_cases hdv : d ≤ -Real.log e / 4
  · obtain ⟨hf, hS⟩ := hsmall hdv
    have h := norm_sub_le_eight_mul_rpow_quarter he he1 hf hS
    have hed : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc ‖f 1 - f 0‖ ≤ 8 * e ^ (1 / 4 : ℝ) * (C * Real.exp (-((κ + 1) * d))) := h
      _ = 8 * C * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) * Real.exp (-d) := by rw [hsplit]; ring
      _ ≤ 8 * C * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) * 1 := by gcongr
      _ = _ := mul_one _
  · push Not at hdv
    have hed : Real.exp (-d) ≤ e ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos he]
      exact Real.exp_le_exp.2 (by linarith)
    calc ‖f 1 - f 0‖ ≤ ‖f 1‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ 2 * C * Real.exp (-(κ * d)) * Real.exp (-d) := by rw [hsplit] at h0 h1; linarith
      _ ≤ 2 * C * Real.exp (-(κ * d)) * e ^ (1 / 4 : ℝ) := by gcongr
      _ ≤ 8 * C * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) := by
          nlinarith [mul_nonneg (mul_nonneg hC hEk) he4]

end Gain

end AffineSignedPerm
