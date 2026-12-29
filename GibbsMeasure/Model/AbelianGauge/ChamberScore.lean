/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Model.AbelianGauge.FibreDensity
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxConfiguration
public import GibbsMeasure.Model.ChamberDirac.DeterminantBound
public import GibbsMeasure.Mathlib.MeasureTheory.Group.IntegrationByPartsIntegrable
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The score of the field shift and integration by parts for the chamber law

On a finite quotient `X` of `ℤ^{n+1}` the chamber law `chamberLaw p σ w ρ M τ r` has density
`ϱ / Z` with respect to the configuration measure `d(A, z)`, where
`ϱ = e^{-‖F‖²/2} |det 𝒟̄_A|²` (`photonFermionWeight`; it is `e^{-‖F‖²/2} det D_A` for
`γ_μ = diag(σ_μ, -σ_μ)`, `ofReal_photonFermionWeight`). The real translations
`c ↦ c + [t u, 0]` (`realShift`) preserve `d(A, z)` and move the field strength by `t d u`. For a
real one-cochain `u` this file owns:

* the derivative of `ϱ` along the translations: `t ↦ ϱ(c + [t u, 0])` is differentiable, with
  `|∂_u ϱ| ≤ K (2 + |⟨F, d u⟩|) e^{-‖F‖²/2}` uniformly in `c`
  (`exists_hasDerivAt_photonFermionWeight_add_realShift`). The determinant factor is the
  restriction to the real line of an entire function of the translation parameter, bounded on
  the unit disc uniformly in `c` (`norm_det_chamberDiracC_mul_expLinkC_le`), and the Cauchy
  estimate bounds its derivative: [QCM1, Proposition 5.6, proof Step 1]
  (`QED3/QED3_supplement.tex` L2669–2670, "`det Ď` and `∂_u det Ď` are bounded");
* **the score** `s_u = ∂_u ϱ / ϱ`, `0` where `ϱ = 0` (`chamberScore`, [QCM1, Proposition 5.6]
  L2612), and `ϱ s_u = ∂_u ϱ` everywhere (`photonFermionWeight_mul_chamberScore`, L2671: at a
  zero of `ϱ ≥ 0` the derivative vanishes);
* **integration by parts**, `E[∂_u Φ] = -E[Φ s_u]` ([QCM1, Proposition 5.6, proof Step 2]
  L2679–2683): for integrable `Φ ϱ`, `(∂_u Φ) ϱ` and `Φ ∂_u ϱ`
  (`integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_integrable`), for `Φ` and
  `∂_u Φ` of Gaussian growth `C e^{(1/2 - ε) ‖F‖²}`
  (`integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore`) and, as printed, of polynomial
  growth in `F` (`integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly`);
* `E[s_u] = 0` (`integral_chamberScore_chamberLaw`, L2684) and, for a probability law,
  `E[⟨d u, F⟩ s_u] = -‖d u‖²` (`integral_pairing_mul_chamberScore_chamberLaw`, L2685).

The print states the identity on the antiperiodic cubic torus `C(n)`, `n ≥ 4`, for
`-1 ≤ ρ ≤ 1`, positive weights, `q > 0` and every real `M` (L2605–2606), for `Φ` smooth in `A`
with `Φ` and `∂_u Φ` of polynomial growth in `F` (L2683). Here it holds on every finite torus,
for every background `τ`, every family `σ`, all real `w`, `ρ`, `M` and every `r = 2π/q > 0`,
for `Φ` measurable and differentiable along `u` only, and without positivity of the
normalization `Z` (both sides vanish when `Z = 0`). The last identity uses `Z > 0`, which the
carrier proves for `ρ² ≠ 1` (`isProbabilityMeasure_chamberLaw`).

The integration by parts is the generator identity of the measure-preserving flow
`t ↦ (· + [t u, 0])` (`MeasureTheory.integral_deriv_mul_eq_neg_of_hasDerivAt_flow_of_integrable`):
the configuration measure is infinite, so the bounded finite-measure form
(`MeasureTheory.integral_deriv_mul_eq_neg_of_hasDerivAt_flow`) does not apply.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm Set Real Filter Topology

namespace AbelianGauge

/-! ### The real translations of the field strength -/

section Shift

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

omit [Fintype X] in
/-- A real translation by `t u` moves the field strength by `t d u`. -/
theorem fieldStrength_add_realShift_smul (c : Configuration e r k) (t : ℝ)
    (u : CubicalCell X ι k → ℝ) (σ : CubicalCell X ι (k + 1)) :
    fieldStrength e r k (c + realShift e r k (t • u)) σ =
      fieldStrength e r k c σ + t * coboundary e k u σ := by
  rw [map_add, fieldStrength_realShift, coboundary_smul]
  rfl

omit [Fintype X] in
/-- The real translations along `u` form a jointly measurable flow. -/
theorem measurable_add_realShift_smul [Finite X] (hr : r ≠ 0) (u : CubicalCell X ι k → ℝ) :
    Measurable fun q : ℝ × Configuration e r k ↦ q.2 + realShift e r k (q.1 • u) := by
  have h : (fun q : ℝ × Configuration e r k ↦ q.2 + realShift e r k (q.1 • u)) =
      (fun q : Configuration e r k × Configuration e r k ↦ q.1 - q.2) ∘
        fun q ↦ (q.2, realShift e r k ((-q.1) • u)) := by
    funext q
    simp [neg_smul, sub_neg_eq_add]
  rw [h]
  refine (measurable_sub_configuration hr).comp (measurable_snd.prodMk
    (measurable_realShift.comp ?_))
  exact measurable_pi_iff.2 fun b ↦ measurable_fst.neg.mul_const (u b)

end Shift

/-! ### Two auxiliary estimates -/

/-- The Gaussian derivative bound of a squared modulus: for an entire `D` bounded by `K` on the
unit disc, `t ↦ e^{-∑ (F + t d)²/2} |D(t)|²` has at `0` a derivative bounded by
`K² (2 + |⟨F, d⟩|) e^{-∑ F²/2}` (Cauchy estimate `‖D'(0)‖ ≤ K`). -/
theorem exists_hasDerivAt_exp_neg_sum_sq_mul_norm_sq {ι : Type*} [Fintype ι] (F du : ι → ℝ)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) {K : ℝ} (hK : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖D ζ‖ ≤ K) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ exp (-(∑ b, (F b + t * du b) ^ 2) / 2) * ‖D t‖ ^ 2) d 0 ∧
      |d| ≤ K ^ 2 * (2 + |∑ b, F b * du b|) * exp (-(∑ b, F b ^ 2) / 2) := by
  have hP : HasDerivAt (fun t : ℝ ↦ ∑ b, (F b + t * du b) ^ 2) (∑ b, 2 * F b * du b) 0 := by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    convert ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (du b)).const_add (F b) |>.pow 2 using 1
    norm_num
  have h1 : HasDerivAt (fun t : ℝ ↦ D t) (deriv D 0) 0 := by
    simpa using (hD ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
  have hW := (hP.neg.div_const 2).exp.mul h1.norm_sq
  refine ⟨_, hW, ?_⟩
  have hD0 : ‖D 0‖ ≤ K := hK 0 (by simp)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hD0
  have hD' : ‖deriv D 0‖ ≤ K := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) one_pos
      hD.diffContOnCl fun z hz ↦ hK z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
    simpa using h
  have hsum : ∑ b, 2 * F b * du b = 2 * ∑ b, F b * du b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hin : |2 * inner ℝ (D 0) (deriv D 0)| ≤ 2 * (K * K) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hD0 hD' (norm_nonneg _) hK0)) zero_le_two
  have hN : ‖D 0‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD0 2
  have key : ∀ {E X N I : ℝ}, 0 < E → 0 ≤ N → N ≤ K ^ 2 → |2 * I| ≤ 2 * (K * K) →
      |E * (-(2 * X) / 2) * N + E * (2 * I)| ≤ K ^ 2 * (2 + |X|) * E := by
    intro E X N I hE hN0 hNK hI
    have e1 : E * (-(2 * X) / 2) * N + E * (2 * I) = E * (-(X * N) + 2 * I) := by ring
    rw [e1, abs_mul, abs_of_pos hE, mul_comm (K ^ 2 * _) E]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    calc |-(X * N) + 2 * I| ≤ |-(X * N)| + |2 * I| := abs_add_le _ _
      _ ≤ |X| * K ^ 2 + 2 * (K * K) := by
          rw [abs_neg, abs_mul, abs_of_nonneg hN0]
          exact add_le_add (mul_le_mul_of_nonneg_left hNK (abs_nonneg _)) hI
      _ = K ^ 2 * (2 + |X|) := by ring
  simp only [Pi.neg_apply, zero_mul, add_zero, Complex.ofReal_zero, hsum]
  exact key (exp_pos _) (sq_nonneg _) hN hin

/-- `2 + |⟨F, d⟩| ≤ (2 + ‖d‖²/2 + 1/ε) e^{ε ‖F‖²/2}`: a linear factor is absorbed by an
arbitrarily small Gaussian growth. -/
theorem two_add_abs_sum_mul_le_mul_exp {ι : Type*} [Fintype ι] (F du : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    2 + |∑ b, F b * du b| ≤
      (2 + (∑ b, du b ^ 2) / 2 + 1 / ε) * exp (ε / 2 * ∑ b, F b ^ 2) := by
  have hS0 : 0 ≤ ∑ b, F b ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ ∑ b, du b ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have h1 : |∑ b, F b * du b| ≤ ((∑ b, F b ^ 2) + ∑ b, du b ^ 2) / 2 := by
    calc |∑ b, F b * du b| ≤ ∑ b, |F b * du b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (F b ^ 2 + du b ^ 2) / 2 := Finset.sum_le_sum fun b _ ↦ by
          have h := two_mul_le_add_sq |F b| |du b|
          rw [sq_abs, sq_abs] at h
          rw [abs_mul]
          linarith
      _ = ((∑ b, F b ^ 2) + ∑ b, du b ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hE1 : 1 ≤ exp (ε / 2 * ∑ b, F b ^ 2) := Real.one_le_exp (by positivity)
  have hS : (∑ b, F b ^ 2) / 2 ≤ 1 / ε * exp (ε / 2 * ∑ b, F b ^ 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith [Real.add_one_le_exp (ε / 2 * ∑ b, F b ^ 2)]
  have h3 : (2 + (∑ b, du b ^ 2) / 2) * 1 ≤
      (2 + (∑ b, du b ^ 2) / 2) * exp (ε / 2 * ∑ b, F b ^ 2) :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  linarith

/-! ### The weight along a translation and the score -/

section Weight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The weight along a real translation**: `ϱ(c + [t u, 0])` is the Gaussian of the translated
field strength `F + t d u` times the squared modulus of the entire function
`ζ ↦ det 𝒟̄(τ · u(c) · e^{i q ζ u})`, `q = 2π/r`, at `ζ = t`. -/
theorem photonFermionWeight_add_realShift_smul (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) (t : ℝ) :
    photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u)) =
      exp (-(∑ b, (fieldStrength _ r 1 c b +
        t * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2) / 2) *
      ‖(chamberDiracC p σ w ρ M (fun b ↦ ((τ * linkField c) b : ℂ) *
        expLinkC (2 * π / r) (fun b ↦ (t : ℂ) * (u b : ℂ)) b)).det‖ ^ 2 := by
  have hL : τ * linkField (c + realShift (fun μ ↦ p (Pi.single μ 1)) r 1 (t • u)) =
      (τ * linkField c) * fun b ↦ Circle.exp (2 * π / r * (t • u) b) := by
    rw [linkField_add, realShift_apply, linkField_mk, mul_assoc]
  have hC : (fun b ↦ ((t • u) b : ℂ)) = fun b ↦ (t : ℂ) * (u b : ℂ) := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [photonFermionWeight, hL, ← chamberDiracC_mul_expLinkC_ofReal, hC,
    Complex.normSq_eq_norm_sq]
  simp only [fieldStrength_add_realShift_smul]

/-- **The weight is differentiable along the real translations, with a bound uniform in the
configuration** ([QCM1, Proposition 5.6, proof Step 1], `QED3/QED3_supplement.tex`
L2669–2670): there is `K ≥ 0` such that at every `c` the derivative `d` of `t ↦ ϱ(c + [t u, 0])`
at `0` satisfies `|d| ≤ K (2 + |⟨F, d u⟩|) e^{-‖F‖²/2}`. -/
theorem exists_hasDerivAt_photonFermionWeight_add_realShift
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u)))
        d 0 ∧
      |d| ≤ K * (2 + |∑ b, fieldStrength _ r 1 c b *
        coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)).factorial *
      (|M| + exp (|2 * π / r| * ‖u‖) * hoppingMass σ w ρ) ^
        Fintype.card ((X × SignedPerm (Fin (n + 1))) × s) := ⟨_, rfl⟩
  have hDle (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
      ‖(chamberDiracC p σ w ρ M (fun b ↦ ((τ * linkField c) b : ℂ) *
        expLinkC (2 * π / r) (fun b ↦ ζ * (u b : ℂ)) b)).det‖ ≤ K₀ := by
    rw [hK₀]
    refine norm_det_chamberDiracC_mul_expLinkC_le p σ w ρ M (2 * π / r) (norm_nonneg u)
      (τ * linkField c) fun b ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, abs_mul]
    calc |ζ.im| * |u b| ≤ 1 * ‖u‖ :=
          mul_le_mul ((Complex.abs_im_le_norm ζ).trans hζ)
            ((Real.norm_eq_abs (u b)).symm.le.trans (norm_le_pi_norm u b)) (abs_nonneg _)
            zero_le_one
      _ = ‖u‖ := one_mul _
  have hK₀0 : 0 ≤ K₀ := (norm_nonneg _).trans (hDle 0 0 (by simp))
  refine ⟨K₀ ^ 2, sq_nonneg _, fun c ↦ ?_⟩
  have hlin : Differentiable ℂ fun ζ : ℂ ↦ fun b : CubicalCell X (Fin (n + 1)) 1 ↦ ζ * (u b : ℂ) :=
    differentiable_pi.2 fun b ↦ differentiable_id.mul_const _
  have hD : Differentiable ℂ fun ζ : ℂ ↦ (chamberDiracC p σ w ρ M
      (fun b ↦ ((τ * linkField c) b : ℂ) * expLinkC (2 * π / r) (fun b ↦ ζ * (u b : ℂ)) b)).det :=
    (differentiable_det_chamberDiracC_mul_expLinkC p σ w ρ M (2 * π / r) (τ * linkField c)).comp
      hlin
  obtain ⟨d, hd, hdle⟩ := exists_hasDerivAt_exp_neg_sum_sq_mul_norm_sq (fieldStrength _ r 1 c)
    (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u) hD (hDle c)
  refine ⟨d, ?_, hdle⟩
  have hfun : (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) =
      fun t : ℝ ↦ exp (-(∑ b, (fieldStrength _ r 1 c b +
        t * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2) / 2) *
      ‖(chamberDiracC p σ w ρ M (fun b ↦ ((τ * linkField c) b : ℂ) *
        expLinkC (2 * π / r) (fun b ↦ (t : ℂ) * (u b : ℂ)) b)).det‖ ^ 2 :=
    funext fun t ↦ photonFermionWeight_add_realShift_smul p σ w ρ M τ u c t
  rw [hfun]
  exact hd

/-- The weight is differentiable along the real translations. -/
theorem hasDerivAt_photonFermionWeight_add_realShift (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    HasDerivAt (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u)))
      (deriv (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) 0) 0 := by
  obtain ⟨K, -, h⟩ := exists_hasDerivAt_photonFermionWeight_add_realShift p σ w ρ M τ (r := r) u
  obtain ⟨d, hd, -⟩ := h c
  exact hd.differentiableAt.hasDerivAt

/-- **The score of the field shift along `u`** [QCM1, Proposition 5.6, `QED3/QED3_supplement.tex`
L2612]: `s_u = ∂_u ϱ / ϱ`, where `ϱ = e^{-‖F‖²/2} |det 𝒟̄|²` is the density of the chamber law
(`photonFermionWeight`) and `∂_u` the derivative at `t = 0` along the real translations
`c ↦ c + [t u, 0]` (`realShift`), which exists everywhere
(`hasDerivAt_photonFermionWeight_add_realShift`); where `ϱ = 0` the value is `0`, as printed.

Label RV115-e. "AS PRINTED; GENERALISATION. QCM1 (QED3_supplement.tex) Proposition 5.6,
L2609–2612: s_u = ∂_uϱ/ϱ where ϱ > 0 and 0 where ϱ = 0, ϱ = e^{−‖F‖²/2}|det 𝒟̄|² the
unnormalised density of the chamber law, ∂_u the derivative at t = 0 along A ↦ A + tu.
GENERALISATION: every finite quotient of ℤ^{n+1}, background τ, family σ, real w, ρ, M; the print's
C(n) is the instance (ℤ/2N)³, Pauli, cubicBackground — even sides only." -/
noncomputable def chamberScore (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : ℝ :=
  deriv (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) 0 /
    photonFermionWeight p σ w ρ M τ c

/-- **`∂_u ϱ = ϱ s_u` everywhere** ([QCM1, Proposition 5.6, proof Step 1], L2671): where
`ϱ = 0`, the nonnegative function `t ↦ ϱ(c + [t u, 0])` has a minimum at `0`. -/
theorem photonFermionWeight_mul_chamberScore (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c =
      deriv (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) 0 := by
  rcases eq_or_ne (photonFermionWeight p σ w ρ M τ c) 0 with h0 | h0
  · have hmin : IsLocalMin
        (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) 0 :=
      Eventually.of_forall fun t ↦ by
        simpa only [zero_smul, map_zero, add_zero, h0] using
          photonFermionWeight_nonneg p σ w ρ M τ (c + realShift _ r 1 (t • u))
    rw [h0, zero_mul]
    exact (hmin.hasDerivAt_eq_zero
      (hasDerivAt_photonFermionWeight_add_realShift p σ w ρ M τ u c)).symm
  · rw [chamberScore, mul_div_cancel₀ _ h0]

/-- The derivative of the weight along `u` is `ϱ s_u`. -/
theorem hasDerivAt_photonFermionWeight_add_realShift_chamberScore
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    HasDerivAt (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u)))
      (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c) 0 := by
  rw [photonFermionWeight_mul_chamberScore]
  exact hasDerivAt_photonFermionWeight_add_realShift p σ w ρ M τ u c

/-- **The bound of `ϱ s_u`** ([QCM1, Proposition 5.6, proof Step 1], L2670–2672):
`|ϱ s_u| ≤ K (2 + |⟨F, d u⟩|) e^{-‖F‖²/2}` with `K` independent of the configuration. -/
theorem exists_abs_photonFermionWeight_mul_chamberScore_le
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      |photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c| ≤
        K * (2 + |∑ b, fieldStrength _ r 1 c b *
          coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) *
            exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := by
  obtain ⟨K, hK, h⟩ := exists_hasDerivAt_photonFermionWeight_add_realShift p σ w ρ M τ (r := r) u
  refine ⟨K, hK, fun c ↦ ?_⟩
  obtain ⟨d, hd, hdle⟩ := h c
  rw [photonFermionWeight_mul_chamberScore, hd.deriv]
  exact hdle

/-! ### Integration by parts -/

/-- **Integration by parts against the chamber weight** along the real translations, for the
configuration measure: if `t ↦ Φ(c + [t u, 0])` has derivative `Φ' c` at `0` and `Φ ϱ`, `Φ' ϱ`,
`Φ ϱ s_u` are integrable, then `∫ Φ' ϱ = -∫ Φ ϱ s_u`. -/
theorem integral_deriv_mul_photonFermionWeight_eq_neg (hr : 0 < r)
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {Φ Φ' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    (hΦ : ∀ c, HasDerivAt (fun t : ℝ ↦ Φ (c + realShift _ r 1 (t • u))) (Φ' c) 0)
    (h1 : Integrable fun c ↦ Φ c * photonFermionWeight p σ w ρ M τ c)
    (h2 : Integrable fun c ↦ Φ' c * photonFermionWeight p σ w ρ M τ c)
    (h3 : Integrable fun c ↦
      Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c)) :
    ∫ c, Φ' c * photonFermionWeight p σ w ρ M τ c =
      -∫ c, Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c) := by
  have : SFinite (volume : Measure (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)) := by
    rw [volume_eq]
    infer_instance
  exact integral_deriv_mul_eq_neg_of_hasDerivAt_flow_of_integrable
    (ϕ := fun t c ↦ c + realShift _ r 1 (t • u))
    (fun s t c ↦ by simp only [add_smul, map_add]; abel) (fun c ↦ by simp)
    (fun t ↦ measurePreserving_add_right hr _) (measurable_add_realShift_smul hr.ne' u) hΦ
    (hasDerivAt_photonFermionWeight_add_realShift_chamberScore p σ w ρ M τ u) h1 h2 h3

/-- **[QCM1, Proposition 5.6, proof Step 2] (L2679–2683), integrable form**:
`E[∂_u Φ] = -E[Φ s_u]` for the chamber law, whenever `Φ ϱ`, `(∂_u Φ) ϱ` and `Φ ϱ s_u` are
integrable for the configuration measure. No positivity of `Z` is used. -/
theorem integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_integrable (hr : 0 < r)
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {Φ Φ' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    (hΦ : ∀ c, HasDerivAt (fun t : ℝ ↦ Φ (c + realShift _ r 1 (t • u))) (Φ' c) 0)
    (h1 : Integrable fun c ↦ Φ c * photonFermionWeight p σ w ρ M τ c)
    (h2 : Integrable fun c ↦ Φ' c * photonFermionWeight p σ w ρ M τ c)
    (h3 : Integrable fun c ↦
      Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c)) :
    ∫ c, Φ' c ∂chamberLaw p σ w ρ M τ r =
      -∫ c, Φ c * chamberScore p σ w ρ M τ u c ∂chamberLaw p σ w ρ M τ r := by
  have key := integral_deriv_mul_photonFermionWeight_eq_neg p σ w ρ M τ hr u hΦ h1 h2 h3
  have e1 : ∫ c, photonFermionWeight p σ w ρ M τ c • Φ' c =
      ∫ c, Φ' c * photonFermionWeight p σ w ρ M τ c := by
    congr 1
    funext c
    rw [smul_eq_mul, mul_comm]
  have e2 : ∫ c, photonFermionWeight p σ w ρ M τ c • (Φ c * chamberScore p σ w ρ M τ u c) =
      ∫ c, Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c) := by
    congr 1
    funext c
    rw [smul_eq_mul]
    ring
  rw [integral_chamberLaw, integral_chamberLaw, e1, e2, key, smul_neg]

/-- **[QCM1, Proposition 5.6, proof Step 2], Gaussian growth**: `E[∂_u Φ] = -E[Φ s_u]` for the
chamber law, for every measurable `Φ` differentiable along `u` with `|Φ|, |∂_u Φ| ≤
C e^{(1/2 - ε) ‖F‖²}`, `ε > 0`. This contains the printed polynomial growth
(`integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly`). -/
theorem integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore (hr : 0 < r)
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {Φ Φ' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ} (hΦm : AEStronglyMeasurable Φ)
    (hΦ : ∀ c, HasDerivAt (fun t : ℝ ↦ Φ (c + realShift _ r 1 (t • u))) (Φ' c) 0)
    {C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c, |Φ c| ≤ C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2))
    (hC' : ∀ c, |Φ' c| ≤ C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2)) :
    ∫ c, Φ' c ∂chamberLaw p σ w ρ M τ r =
      -∫ c, Φ c * chamberScore p σ w ρ M τ u c ∂chamberLaw p σ w ρ M τ r := by
  have hμ : ∀ t : ℝ, MeasurePreserving
      (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦ c + realShift _ r 1 (t • u))
      volume volume := fun t ↦ measurePreserving_add_right hr _
  have hΦ'm : AEStronglyMeasurable Φ' :=
    aestronglyMeasurable_of_hasDerivAt_flow (ϕ := fun t c ↦ c + realShift _ r 1 (t • u)) hμ hΦm
      hΦ
  have hsm : AEStronglyMeasurable fun c ↦
      photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c :=
    aestronglyMeasurable_of_hasDerivAt_flow (ϕ := fun t c ↦ c + realShift _ r 1 (t • u)) hμ
      (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable
      (hasDerivAt_photonFermionWeight_add_realShift_chamberScore p σ w ρ M τ u)
  have hϱm : AEStronglyMeasurable (photonFermionWeight p σ w ρ M τ (r := r)) volume :=
    (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable
  obtain ⟨K₂, hK₂⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  have hϱle (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      photonFermionWeight p σ w ρ M τ c ≤
        K₂ * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := by
    rw [photonFermionWeight, mul_comm K₂]
    exact mul_le_mul_of_nonneg_left (hK₂ _) (exp_pos _).le
  obtain ⟨K₁, hK₁, hs⟩ := exists_abs_photonFermionWeight_mul_chamberScore_le p σ w ρ M τ
    (r := r) u
  have hexp (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2) *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) =
        exp (-(ε * ∑ b, fieldStrength _ r 1 c b ^ 2)) := by
    rw [← exp_add]
    congr 1
    ring
  have hweight {Ψ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
      (hΨm : AEStronglyMeasurable Ψ)
      (hΨ : ∀ c, |Ψ c| ≤ C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2)) :
      Integrable fun c ↦ Ψ c * photonFermionWeight p σ w ρ M τ c := by
    refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength
      (Ψ := fun c ↦ Ψ c * photonFermionWeight p σ w ρ M τ c) (hΨm.mul hϱm) (C := C * K₂)
      hε hr fun c ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c),
      ← hexp c]
    calc |Ψ c| * photonFermionWeight p σ w ρ M τ c ≤
        (C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2)) *
          (K₂ * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) :=
          mul_le_mul (hΨ c) (hϱle c) (photonFermionWeight_nonneg p σ w ρ M τ c)
            ((abs_nonneg _).trans (hΨ c))
      _ = C * K₂ * (exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2) *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) := by ring
  have h3 : Integrable fun c ↦
      Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c) := by
    refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength
      (Ψ := fun c ↦ Φ c * (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c))
      (hΦm.mul hsm) (C := C * K₁ *
        (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / ε))
      (half_pos hε) hr fun c ↦ ?_
    have hlin := two_add_abs_sum_mul_le_mul_exp (fieldStrength _ r 1 c)
      (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u) hε
    have hC0 : 0 ≤ C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2) :=
      (abs_nonneg _).trans (hC c)
    have hexp' : exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2) *
        exp (ε / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) =
        exp (-(ε / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have hmono : K₁ * (2 + |∑ b, fieldStrength _ r 1 c b *
          coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) *
            exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) ≤
        K₁ * ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / ε) *
          exp (ε / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) *
            exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hK₁) (exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, ← hexp']
    calc |Φ c| * |photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c| ≤
        (C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2)) *
          (K₁ * (2 + |∑ b, fieldStrength _ r 1 c b *
            coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) *
              exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) :=
          mul_le_mul (hC c) (hs c) (abs_nonneg _) hC0
      _ ≤ (C * exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2)) *
          (K₁ * ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / ε) *
            exp (ε / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) *
              exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left hmono hC0
      _ = C * K₁ * (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / ε) *
          (exp ((1 / 2 - ε) * ∑ b, fieldStrength _ r 1 c b ^ 2) *
            exp (ε / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) *
              exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) := by ring
  exact integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_integrable p σ w ρ M τ hr u
    hΦ (hweight hΦm hC) (hweight hΦ'm hC') h3

/-- **[QCM1, Proposition 5.6, proof Step 2] as printed** (`QED3/QED3_supplement.tex` L2679–2683):
`E[∂_u Φ] = -E[Φ s_u]` for every `Φ` (measurable, differentiable along `u`) such that `Φ` and
`∂_u Φ` grow at most polynomially in `F`, `|Φ|, |∂_u Φ| ≤ C (1 + ‖F‖²)^k`. -/
theorem integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly (hr : 0 < r)
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {Φ Φ' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ} (hΦm : AEStronglyMeasurable Φ)
    (hΦ : ∀ c, HasDerivAt (fun t : ℝ ↦ Φ (c + realShift _ r 1 (t • u))) (Φ' c) 0)
    {C : ℝ} {k : ℕ}
    (hC : ∀ c, |Φ c| ≤ C * (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ k)
    (hC' : ∀ c, |Φ' c| ≤ C * (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ k) :
    ∫ c, Φ' c ∂chamberLaw p σ w ρ M τ r =
      -∫ c, Φ c * chamberScore p σ w ρ M τ u c ∂chamberLaw p σ w ρ M τ r := by
  have hS0 (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      0 ≤ ∑ b, fieldStrength _ r 1 c b ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 0)
    have hpos : 0 < (1 + ∑ b, fieldStrength _ r 1 (0 : Configuration
        (fun μ ↦ p (Pi.single μ 1)) r 1) b ^ 2) ^ k := pow_pos (by linarith [hS0 0]) k
    exact nonneg_of_mul_nonneg_left h hpos
  have hpoly (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      C * (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ k ≤
        C * k.factorial * 4 ^ k * exp (1 / 4) *
          exp ((1 / 2 - 1 / 4) * ∑ b, fieldStrength _ r 1 c b ^ 2) := by
    have hx : 0 ≤ (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) / 4 := by linarith [hS0 c]
    have h := Real.pow_div_factorial_le_exp _ hx k
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k) : (0 : ℝ) < k.factorial)] at h
    have e1 : (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ k =
        4 ^ k * ((1 + ∑ b, fieldStrength _ r 1 c b ^ 2) / 4) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    have e2 : exp ((1 + ∑ b, fieldStrength _ r 1 c b ^ 2) / 4) =
        exp (1 / 4) * exp ((1 / 2 - 1 / 4) * ∑ b, fieldStrength _ r 1 c b ^ 2) := by
      rw [← exp_add]
      congr 1
      ring
    calc C * (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ k =
        C * (4 ^ k * ((1 + ∑ b, fieldStrength _ r 1 c b ^ 2) / 4) ^ k) := by rw [e1]
      _ ≤ C * (4 ^ k * (exp ((1 + ∑ b, fieldStrength _ r 1 c b ^ 2) / 4) * k.factorial)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) hC0
      _ = C * k.factorial * 4 ^ k * exp (1 / 4) *
          exp ((1 / 2 - 1 / 4) * ∑ b, fieldStrength _ r 1 c b ^ 2) := by rw [e2]; ring
  exact integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore p σ w ρ M τ hr u hΦm hΦ
    (by norm_num : (0 : ℝ) < 1 / 4) (fun c ↦ (hC c).trans (hpoly c))
    fun c ↦ (hC' c).trans (hpoly c)

/-- **`E[s_u] = 0`** ([QCM1, Proposition 5.6 (a)], `QED3/QED3_supplement.tex` L2619, proved at
L2684 by `Φ = 1`), for the chamber law of every torus and every real mass. -/
theorem integral_chamberScore_chamberLaw (hr : 0 < r) (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∫ c, chamberScore p σ w ρ M τ u c ∂chamberLaw p σ w ρ M τ r = 0 := by
  have h := integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly p σ w ρ M τ hr u
    (Φ := fun _ ↦ (1 : ℝ)) (Φ' := fun _ ↦ 0) aestronglyMeasurable_const
    (fun c ↦ hasDerivAt_const _ _) (C := 1) (k := 0) (fun c ↦ by simp) fun c ↦ by simp
  simpa using h.symm

/-- **`E[⟨d u, F⟩ s_u] = -‖d u‖²`** ([QCM1, Proposition 5.6, proof Step 2],
`QED3/QED3_supplement.tex` L2685, `Φ = ⟨d u, F⟩`), for the chamber law as a probability measure
(`ρ² ≠ 1`, nonzero weights, a Clifford family `σ`). Both sides are nonzero exactly when
`d u ≠ 0`. -/
theorem integral_pairing_mul_chamberScore_chamberLaw (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∫ c, (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b) *
        chamberScore p σ w ρ M τ u c ∂chamberLaw p σ w ρ M τ r =
      -∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2 := by
  have := isProbabilityMeasure_chamberLaw p σ w ρ M τ hr hσσ hw hρ
  have hQ0 : 0 ≤ ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2 :=
    Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hΦ (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      HasDerivAt (fun t : ℝ ↦ ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b *
          fieldStrength _ r 1 (c + realShift _ r 1 (t • u)) b)
        (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) 0 := by
    simp only [fieldStrength_add_realShift_smul]
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    convert (((hasDerivAt_id' (x := (0 : ℝ))).mul_const
      (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b)).const_add
        (fieldStrength _ r 1 c b)).const_mul
          (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) using 1
    ring
  have hm : AEStronglyMeasurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b :=
    (Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
      ((measurable_pi_apply b).comp measurable_fieldStrength)).aestronglyMeasurable
  have hbd (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      |∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b| ≤
        (1 + ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) *
          (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 1 := by
    have hS0 : 0 ≤ ∑ b, fieldStrength _ r 1 c b ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    calc |∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b| ≤
        ∑ b, |coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2 +
          fieldStrength _ r 1 c b ^ 2) / 2 := Finset.sum_le_sum fun b _ ↦ by
          have h2 := two_mul_le_add_sq |coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|
            |fieldStrength _ r 1 c b|
          rw [sq_abs, sq_abs] at h2
          rw [abs_mul]
          linarith
      _ = ((∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) +
          ∑ b, fieldStrength _ r 1 c b ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) *
          (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 1 := by
          nlinarith
  have hbd' (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      |∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2| ≤
        (1 + ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) *
          (1 + ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 1 := by
    have hS0 : 0 ≤ ∑ b, fieldStrength _ r 1 c b ^ 2 := Finset.sum_nonneg fun b _ ↦ sq_nonneg _
    rw [abs_of_nonneg hQ0]
    nlinarith
  have h := integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly p σ w ρ M τ hr u
    hm hΦ hbd hbd'
  rw [integral_const, probReal_univ, one_smul] at h
  linarith

end Weight

end AbelianGauge
