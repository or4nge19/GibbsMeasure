/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogGauge
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.TorusGreen
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogTaylor
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic

/-!
# The gauge chart and the plaquette logarithm: nonlinear estimates without a curvature derivative

The estimates of the nonlinear Coulomb gauge (rs17 solution §51.2, the step of the local Landau
gauge of O-3 / N1.2) for a complexified field `exp (i Z)` and a gauge transformation `exp (i ω)` on
the torus `(ℤ/N)^ι`, at the scale `m ≥ 1` of the curl-aware norms
`‖Z‖_X = max (m ‖Z‖_∞, m² ‖curl Z‖_∞)` (`curlScaling` at the constant scale `1 / m`) and
`‖ω‖_Y = max (‖ω‖_∞, m ‖d₀ ω‖_∞)` (`gaugeScaling` at `U = 1`, spacing `1 / m`).

**Objects.** The gauge chart `B(Z, ω) = coarseGaugeChart ω Z`,
`B(Z, ω)_l = -i log (e^{i ω(l₋)} e^{i Z_l} e^{-i ω(l₊)})` (rs17 (51.5)), and the gauge defect
`N(Z, ω) = B(Z, ω) - Z + d₀ ω`; the **plaquette logarithm** `F(Z)_p = -i log (exp (i Z))(∂p)`
(`plaquetteLogC`) and its remainder `R(Z) = F(Z) - curl Z`.

**Results.**
* `exists_norm_linkChart_sub_add_sub_le`: the gauge defect of one link, value and Lipschitz
  bound in the gauge function (rs17 (51.6), value part, for one link);
* `exists_norm_coarseGaugeChart_sub_le`: on the torus, for `‖Z‖_X ≤ r` and `‖ω‖_Y, ‖ν‖_Y ≤ t`,
  `‖N(Z, ω) - N(Z, ν)‖_∞ ≤ C (r + t) ‖ω - ν‖_Y / m`, `‖B(Z, ω)‖_∞ ≤ (r + 2 t) / m` and
  `‖B(Z, ω) - B(Z, ν)‖_∞ ≤ (1 + C (r + t)) ‖ω - ν‖_Y / m` (rs17 (51.6) value part, (51.7));
* `exists_norm_plaquetteLogC_sub_curlC_le`: `‖R(Z)‖_∞ ≤ C s²` and
  `‖R(Z) - R(Z′)‖_∞ ≤ C s ‖Z - Z′‖_∞` for `‖Z‖_∞, ‖Z′‖_∞ ≤ s` (rs17 (51.8));
* `exists_plaquetteLogC_coarseGaugeChart`: `F(B(Z, ω))_p = e^{i ω(p)} F(Z)_p e^{-i ω(p)}`
  (rs17 (51.9)); `curlC_target_sub_site`: `d₁ d₀ = 0`;
* `exists_norm_gaugeDefect_sub_le`: **rs17 (51.6)**,
  `‖N(Z, ω) - N(Z, ν)‖_X ≤ C (r + t) ‖ω - ν‖_Y` for `‖Z‖_X ≤ r`, `‖ω‖_Y, ‖ν‖_Y ≤ t`, through the
  exact identity (51.10); the curvature `F(Z)` itself is used, never a derivative of it;
* `exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse`: the contraction of rs17 §51.3
  for an abstract flat inverse `L₀` with `‖L₀‖_{X→Y} ≤ H` and `d₀* d₀ L₀ = d₀*`: every `Z` with
  `‖Z‖_X ≤ r ≤ r₀(A, H)`, on every torus, has a gauge function `ω`, `‖ω‖_Y ≤ 2 H r`, with
  `d₀* B(Z, ω) = 0` and `‖B(Z, ω)‖_∞ ≤ (2 H + 2) r / m` (a contraction on the `Y`-ball,
  `gaugeScaling`; `exists_divergence_coarseGaugeChart_eq_zero_of_isClosed` keeps the fixed point in
  any closed class preserved by the contraction); the self-adjoint form
  `exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero_of_flatInverse` (`e^{i ω}` unitary,
  rs17 §51.3, last paragraph), through `exists_isSelfAdjoint_linkChart`;
* `norm_hodgeGreen_codiff_le_of_curlC`, `divergence_hodgeGreen_codiff`,
  `isSelfAdjoint_hodgeGreen_codiff`: **rs17 (51.2)** for `L₀ = Δ₀⁻¹ d₀* = G₀ d₀*` on link fields
  (`G₀ = CubicalCochain.hodgeGreen ℝ e 0`, `CubicalCochain.norm_hodgeGreen_codiff_le_torus`,
  `CubicalCochain.norm_coboundary_hodgeGreen_codiff_le_torus`): `‖L₀ W‖_Y ≤ H ‖W‖_X` with
  `H = 2 + 32 d² c` on a torus of side `N ≤ c m`, `d₀* d₀ L₀ = d₀*`, `L₀` preserves self-adjoint
  fields;
* `exists_divergence_coarseGaugeChart_eq_zero`,
  `exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero`:
  **rs17 (51.11)–(51.12)**, the nonlinear Coulomb gauge with the flat inverse discharged: for
  `c ≥ 0` there is `r₀ > 0` (depending on `A`, `d`, `c`) such that on every torus of side
  `N ≤ c m`, every `Z` with `‖Z‖_X ≤ r ≤ r₀` has `ω`, `‖ω‖_Y ≤ 2 H r`, with `d₀* B(Z, ω) = 0` and
  `‖B(Z, ω)‖_∞ ≤ (2 H + 2) r / m`, `H = 2 + 32 d² c`; `ω` self-adjoint for self-adjoint `Z`.
* `norm_divergence_exp_le_of_divergence_eq_zero`: **rs17 (51.16)**, a field `exp (i B)` whose
  logarithm is in the Coulomb gauge, `d₀* B = 0`, `‖B‖_∞ ≤ b ≤ 1`, has `‖d₀* exp (i B)‖ ≤ 2 d b²`.

Not here: the box-to-torus step §51.4.

The constants depend on the algebra only (Cauchy estimates on balls of the local logarithm,
`NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le`,
`NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_mul_exp_sub_le`), not on `N`, `m` or the
fields; rs17 prints the illustrative values `256`, `2048`, `4096` for the matrix operator norm.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The gauge defect of a link -/

section Link

variable (A) in
/-- **The gauge defect of the link chart** (rs17 (51.5)–(51.6), one link): there are `ρ > 0` and
`C ≥ 0`, depending on `A` only, such that for `‖a‖, ‖z‖, ‖a′ - a‖ ≤ ρ` the link chart
`B = -i log (e^{i a} e^{i z} e^{-i a′})` obeys `exp (i B) = e^{i a} e^{i z} e^{-i a′}`, its defect
`N(a, z, a′) = B - z + (a′ - a)` obeys `‖N‖ ≤ C ((‖z‖ + ‖a′ - a‖) ‖a‖ + ‖z‖ ‖a′ - a‖)`, and, for
`‖b‖, ‖b′ - b‖ ≤ ρ`,
`‖N(a, z, a′) - N(b, z, b′)‖ ≤ C ((‖z‖ + ‖a‖) ‖(a′ - a) - (b′ - b)‖ + (‖z‖ + ‖b′ - b‖) ‖a - b‖)`
(`NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le` at `(i z, i a, i (a′ - a))`). -/
theorem exists_norm_linkChart_sub_add_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ a z a' : A, ‖a‖ ≤ ρ → ‖z‖ ≤ ρ →
    ‖a' - a‖ ≤ ρ →
      exp (I • linkChart a z a') = conjExp a z a' ∧
      ‖linkChart a z a' - z + (a' - a)‖ ≤ C * ((‖z‖ + ‖a' - a‖) * ‖a‖ + ‖z‖ * ‖a' - a‖) ∧
      ∀ b b' : A, ‖b‖ ≤ ρ → ‖b' - b‖ ≤ ρ →
        ‖(linkChart a z a' - z + (a' - a)) - (linkChart b z b' - z + (b' - b))‖ ≤
          C * ((‖z‖ + ‖a‖) * ‖(a' - a) - (b' - b)‖ + (‖z‖ + ‖b' - b‖) * ‖a - b‖) := by
  obtain ⟨ρ, hρ, C, hC, ρ₁, -, -, h⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le A
  have hn (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hP (a z a' : A) : exp (I • a) * exp (I • z) * exp (-(I • a + I • (a' - a))) =
      conjExp a z a' := by
    rw [conjExp, ← smul_add, add_sub_cancel]
  have hN (a z a' : A) : linkChart a z a' - z + (a' - a) =
      -(I • (localLog ℂ A (conjExp a z a') - I • z + I • (a' - a))) := by
    simp only [linkChart, smul_add, smul_sub, smul_smul, I_mul_I, neg_one_smul]
    abel
  refine ⟨ρ, hρ, C, hC, fun a z a' ha hz ha' ↦ ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := h (I • z) (I • a) (I • (a' - a)) (by rwa [hn]) (by rwa [hn])
    (by rwa [hn])
  rw [hP] at h2 h3 h4
  refine ⟨?_, ?_, fun b b' hb hb' ↦ ?_⟩
  · rw [linkChart, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, h2]
  · rw [hN, norm_neg, hn]
    simpa only [hn] using h3
  · have h5 := h4 (I • b) (I • (b' - b)) (by rwa [hn]) (by rwa [hn])
    rw [hP] at h5
    have hsub (x y : A) : -(I • x) - -(I • y) = -(I • (x - y)) := by rw [smul_sub]; abel
    rw [hN, hN, hsub, norm_neg, hn]
    simpa only [← smul_sub, hn] using h5

end Link

/-! ### The gauge chart on the torus -/

section Torus

variable [LinearOrder ι]

variable (A) in
/-- **The gauge chart in the curl-aware norms, value part** (rs17 (51.6) value part, (51.7)): there
are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that for `m ≥ 1`, `r, t ≤ ρ`, a link `l`
with `‖Z_l‖ ≤ r / m`, gauge functions `ω`, `ν` with `‖ω(l₋)‖, ‖ν(l₋)‖ ≤ t`,
`‖(d₀ ω)_l‖, ‖(d₀ ν)_l‖ ≤ t / m`, `‖ω(l₋) - ν(l₋)‖ ≤ δ` and `‖(d₀ (ω - ν))_l‖ ≤ δ / m`:
* the gauge defects `N = B + d₀ ω - Z` differ by `‖N(Z, ω)_l - N(Z, ν)_l‖ ≤ C (r + t) δ / m`;
* `‖B(Z, ω)_l‖ ≤ (r + 2 t) / m`;
* `‖B(Z, ω)_l - B(Z, ν)_l‖ ≤ (1 + C (r + t)) δ / m`;
* `exp (i B(Z, ω)_l) = e^{i ω(l₋)} e^{i Z_l} e^{-i ω(l₊)}`. -/
theorem exists_norm_coarseGaugeChart_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ (N : ℕ) (m r t δ : ℝ), 1 ≤ m →
    r ≤ ρ → t ≤ ρ → ∀ (Z : LatticeLink (ι → ZMod N) ι → A) (ω ν : (ι → ZMod N) → A)
      (l : LatticeLink (ι → ZMod N) ι), ‖Z l‖ ≤ r / m → ‖ω l.site‖ ≤ t → ‖ν l.site‖ ≤ t →
      ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ t / m →
      ‖ν (l.target (Pi.single · 1)) - ν l.site‖ ≤ t / m → ‖ω l.site - ν l.site‖ ≤ δ →
      ‖(ω (l.target (Pi.single · 1)) - ω l.site) - (ν (l.target (Pi.single · 1)) - ν l.site)‖ ≤
        δ / m →
      ‖(coarseGaugeChart ω Z l + (ω (l.target (Pi.single · 1)) - ω l.site)) -
          (coarseGaugeChart ν Z l + (ν (l.target (Pi.single · 1)) - ν l.site))‖ ≤
        C * (r + t) * δ / m ∧
      ‖coarseGaugeChart ω Z l‖ ≤ (r + 2 * t) / m ∧
      ‖coarseGaugeChart ω Z l - coarseGaugeChart ν Z l‖ ≤ (1 + C * (r + t)) * δ / m ∧
      exp (I • coarseGaugeChart ω Z l) = conjExp (ω l.site) (Z l) (ω (l.target (Pi.single · 1)))
      := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_norm_linkChart_sub_add_sub_le A
  have hρ' : 0 < min ρ (1 / (4 * C + 1)) := lt_min hρ (by positivity)
  refine ⟨min ρ (1 / (4 * C + 1)), hρ', 2 * C, by positivity,
    fun N m r t δ hm hr ht Z ω ν l hZ hω hν hdω hdν hδ hdδ ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have hrρ : r ≤ ρ := hr.trans (min_le_left _ _)
  have htρ : t ≤ ρ := ht.trans (min_le_left _ _)
  have hr0 : 0 ≤ r := by
    have h0 := (norm_nonneg _).trans hZ
    rwa [le_div_iff₀ hm0, zero_mul] at h0
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hω
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hrm : r / m ≤ r := div_le_self hr0 hm
  have htm : t / m ≤ t := div_le_self ht0 hm
  have hCrt : 2 * C * (r + t) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C + 1)).1
      (hr.trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C + 1)).1
      (ht.trans (min_le_right _ _))
    nlinarith
  obtain ⟨hexp, hval, hlip⟩ := h (ω l.site) (Z l) (ω (l.target (Pi.single · 1)))
    (hω.trans htρ) (hZ.trans (hrm.trans hrρ)) (hdω.trans (htm.trans htρ))
  have hlip' := hlip (ν l.site) (ν (l.target (Pi.single · 1))) (hν.trans htρ)
    (hdν.trans (htm.trans htρ))
  have e0 (u : (ι → ZMod N) → A) : coarseGaugeChart u Z l =
      linkChart (u l.site) (Z l) (u (l.target (Pi.single · 1))) := rfl
  -- the defects
  have hN : ‖(linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) - Z l +
      (ω (l.target (Pi.single · 1)) - ω l.site)) -
      (linkChart (ν l.site) (Z l) (ν (l.target (Pi.single · 1))) - Z l +
        (ν (l.target (Pi.single · 1)) - ν l.site))‖ ≤ 2 * C * (r + t) * δ / m := by
    refine hlip'.trans ?_
    calc _ ≤ C * ((r / m + t) * (δ / m) + (r / m + t / m) * δ) := by gcongr
      _ ≤ C * ((r + t) * (δ / m) + (r / m + t / m) * δ) := by gcongr
      _ = 2 * C * (r + t) * δ / m := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, e0]
    convert hN using 2
    abel
  · rw [e0]
    have hNa : ‖linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) - Z l +
        (ω (l.target (Pi.single · 1)) - ω l.site)‖ ≤ t / m := by
      refine hval.trans ?_
      calc _ ≤ C * ((r / m + t / m) * t + r / m * (t / m)) := by gcongr
        _ ≤ C * ((r / m + t / m) * t + r / m * t) := by gcongr
        _ = 2 * C * (r + t) * (t / m) - C * (t / m) * t := by ring
        _ ≤ 1 * (t / m) - 0 := by
            gcongr
            · positivity
        _ = t / m := by ring
    calc ‖linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1)))‖
        = ‖Z l - (ω (l.target (Pi.single · 1)) - ω l.site) +
            (linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) - Z l +
              (ω (l.target (Pi.single · 1)) - ω l.site))‖ := by congr 1; abel
      _ ≤ ‖Z l‖ + ‖ω (l.target (Pi.single · 1)) - ω l.site‖ +
            ‖linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) - Z l +
              (ω (l.target (Pi.single · 1)) - ω l.site)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _) |>.trans_eq (by ring)
      _ ≤ r / m + t / m + t / m := add_le_add (add_le_add hZ hdω) hNa
      _ = (r + 2 * t) / m := by ring
  · rw [e0, e0]
    calc _ = ‖((linkChart (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) - Z l +
            (ω (l.target (Pi.single · 1)) - ω l.site)) -
          (linkChart (ν l.site) (Z l) (ν (l.target (Pi.single · 1))) - Z l +
            (ν (l.target (Pi.single · 1)) - ν l.site))) -
          ((ω (l.target (Pi.single · 1)) - ω l.site) -
            (ν (l.target (Pi.single · 1)) - ν l.site))‖ := by congr 1; abel
      _ ≤ 2 * C * (r + t) * δ / m + δ / m := (norm_sub_le _ _).trans (add_le_add hN hdδ)
      _ = (1 + 2 * C * (r + t)) * δ / m := by ring
  · exact hexp

end Torus

/-! ### The plaquette logarithm -/

section Plaquette

variable [LinearOrder ι] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The plaquette logarithm** `F(Z)_p = -i log (exp (i Z))(∂p)` of a field (rs17 §51.2, the
actual plaquette logarithm): `-i` times the analytic local logarithm of the plaquette of the
exponential field. It is the curl to second order (`exists_norm_plaquetteLogC_sub_curlC_le`) and
gauge covariant (`exists_plaquetteLogC_coarseGaugeChart`). -/
noncomputable def plaquetteLogC (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) : A :=
  -(I • localLog ℂ A ((plaquetteHolonomy e (expField Z) p : Aˣ) : A))

variable (A) in
/-- **The plaquette logarithm is the curl to second order, with its Lipschitz bound** (rs17
(51.8)): there are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that for `s ≤ ρ` and fields
with `‖Z‖_∞, ‖Z′‖_∞ ≤ s`, the remainder `R(Z) = F(Z) - curl Z` obeys `‖R(Z)_p‖ ≤ C s²` and
`‖R(Z)_p - R(Z′)_p‖ ≤ C s δ` if `‖Z - Z′‖_∞ ≤ δ`; moreover `exp (i F(Z)_p) = exp (i Z)(∂p)`
(`NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_mul_exp_sub_le` at the four generators). -/
theorem exists_norm_plaquetteLogC_sub_curlC_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {X : Type*} [AddCommGroup X] (e : ι → X), ∀ s ≤ ρ, ∀ Z : LatticeLink X ι → A,
      (∀ l, ‖Z l‖ ≤ s) → ∀ p : LatticePlaquette X ι,
      exp (I • plaquetteLogC e Z p) = ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) ∧
      ‖plaquetteLogC e Z p - curlC e Z p‖ ≤ C * s ^ 2 ∧
      ∀ (Z' : LatticeLink X ι → A) (δ : ℝ), (∀ l, ‖Z' l‖ ≤ s) → (∀ l, ‖Z l - Z' l‖ ≤ δ) →
        ‖(plaquetteLogC e Z p - curlC e Z p) - (plaquetteLogC e Z' p - curlC e Z' p)‖ ≤
          C * s * δ := by
  obtain ⟨ρ, hρ, C, hC, ρ₁, -, -, h⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_mul_exp_sub_le A
  refine ⟨ρ, hρ, 4 * C, by positivity, @fun X _ e s hs Z hZ p ↦ ?_⟩
  have hn (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hn' (x : A) : ‖-(I • x)‖ = ‖x‖ := by rw [norm_neg, hn]
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hZ ⟨p.site, p.dir1⟩)
  have hR (W : LatticeLink X ι → A) : plaquetteLogC e W p - curlC e W p =
      -(I • (localLog ℂ A (exp (I • W ⟨p.site, p.dir1⟩) *
          exp (I • W ⟨p.site + e p.dir1, p.dir2⟩) * exp (-(I • W ⟨p.site + e p.dir2, p.dir1⟩)) *
          exp (-(I • W ⟨p.site, p.dir2⟩))) -
        (I • W ⟨p.site, p.dir1⟩ + I • W ⟨p.site + e p.dir1, p.dir2⟩ +
          -(I • W ⟨p.site + e p.dir2, p.dir1⟩) + -(I • W ⟨p.site, p.dir2⟩)))) := by
    rw [plaquetteLogC, coe_plaquetteHolonomy_expField, curlC, curl_apply]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    abel
  obtain ⟨-, h2, h3, h4⟩ := h s hs (I • Z ⟨p.site, p.dir1⟩) (I • Z ⟨p.site + e p.dir1, p.dir2⟩)
    (-(I • Z ⟨p.site + e p.dir2, p.dir1⟩)) (-(I • Z ⟨p.site, p.dir2⟩))
    ((hn _).trans_le (hZ _)) ((hn _).trans_le (hZ _)) ((hn' _).trans_le (hZ _))
    ((hn' _).trans_le (hZ _))
  refine ⟨?_, ?_, fun Z' δ hZ' hδ ↦ ?_⟩
  · rw [plaquetteLogC, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg,
      coe_plaquetteHolonomy_expField, h2]
  · rw [hR, hn']
    have : 0 ≤ C * s ^ 2 := by positivity
    linarith
  · have h5 := h4 (I • Z' ⟨p.site, p.dir1⟩) (I • Z' ⟨p.site + e p.dir1, p.dir2⟩)
      (-(I • Z' ⟨p.site + e p.dir2, p.dir1⟩)) (-(I • Z' ⟨p.site, p.dir2⟩))
      ((hn _).trans_le (hZ' _)) ((hn _).trans_le (hZ' _)) ((hn' _).trans_le (hZ' _))
      ((hn' _).trans_le (hZ' _))
    have hsub (x y : A) : -(I • x) - -(I • y) = -(I • (x - y)) := by rw [smul_sub]; abel
    rw [hR, hR, hsub, hn']
    have hd (l : LatticeLink X ι) : ‖I • Z l - I • Z' l‖ ≤ δ := by
      rw [← smul_sub, hn]; exact hδ l
    have hd' (l : LatticeLink X ι) : ‖-(I • Z l) - -(I • Z' l)‖ ≤ δ := by
      rw [neg_sub_neg, ← smul_sub, hn, norm_sub_rev]; exact hδ l
    refine h5.trans ?_
    calc C * s * (‖I • Z ⟨p.site, p.dir1⟩ - I • Z' ⟨p.site, p.dir1⟩‖ +
          ‖I • Z ⟨p.site + e p.dir1, p.dir2⟩ - I • Z' ⟨p.site + e p.dir1, p.dir2⟩‖ +
          ‖-(I • Z ⟨p.site + e p.dir2, p.dir1⟩) - -(I • Z' ⟨p.site + e p.dir2, p.dir1⟩)‖ +
          ‖-(I • Z ⟨p.site, p.dir2⟩) - -(I • Z' ⟨p.site, p.dir2⟩)‖)
        ≤ C * s * (δ + δ + δ + δ) := by
          gcongr
          exacts [hd _, hd _, hd' _, hd' _]
      _ = 4 * C * s * δ := by ring

/-- **The curl of a gradient vanishes** (`d₁ d₀ = 0`). -/
theorem curlC_target_sub_site (ω : X → A) (p : LatticePlaquette X ι) :
    curlC e (fun l ↦ ω (l.target e) - ω l.site) p = 0 := by
  simp only [curlC, curl_apply, LatticeLink.target_mk]
  rw [add_right_comm p.site (e p.dir2) (e p.dir1)]
  abel

end Plaquette

/-! ### Gauge covariance of the plaquette logarithm -/

section Covariance

variable [LinearOrder ι]

variable (A) in
/-- **Gauge covariance of the plaquette logarithm** (rs17 (51.9)): there is `ρ > 0`, depending on
`A` only, such that if `‖Z‖_∞, ‖ω‖_∞, ‖d₀ ω‖_∞ ≤ ρ`, the plaquette logarithm of the gauge chart is
that of `Z` conjugated by the frame at the base of the plaquette,
`F(B(Z, ω))_p = e^{i ω(p)} F(Z)_p e^{-i ω(p)}`: the exponential of the gauge chart is the gauge
transform (`exists_norm_linkChart_sub_add_sub_le`), whose plaquette is the conjugate of the
plaquette (`plaquetteHolonomy_gaugeTransform`), and the local logarithm is equivariant
(`exists_localLog_conj`). -/
theorem exists_plaquetteLogC_coarseGaugeChart : ∃ ρ > 0,
    ∀ (N : ℕ) (Z : LatticeLink (ι → ZMod N) ι → A) (ω : (ι → ZMod N) → A),
      (∀ l, ‖Z l‖ ≤ ρ) → (∀ x, ‖ω x‖ ≤ ρ) →
      (∀ l : LatticeLink (ι → ZMod N) ι, ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ ρ) →
      ∀ p, plaquetteLogC (Pi.single · 1) (coarseGaugeChart ω Z) p =
        exp (I • ω p.site) * plaquetteLogC (Pi.single · 1) Z p * exp (-(I • ω p.site)) := by
  obtain ⟨ρL, hρL, CL, -, hL⟩ := exists_norm_linkChart_sub_add_sub_le A
  obtain ⟨ρc, hρc, Cc, -, hc⟩ := exists_localLog_conj A
  have hρ : 0 < min (min ρL (1 / 8)) (ρc / 32) := by positivity
  refine ⟨min (min ρL (1 / 8)) (ρc / 32), hρ, fun N Z ω hZ hω hdω p ↦ ?_⟩
  have hρL' : min (min ρL (1 / 8)) (ρc / 32) ≤ ρL :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hρ8 : min (min ρL (1 / 8)) (ρc / 32) ≤ 1 / 8 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hρc' : min (min ρL (1 / 8)) (ρc / 32) ≤ ρc / 32 := min_le_right _ _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (min ρL (1 / 8)) (ρc / 32) := ⟨_, rfl⟩
  rw [← hρdef] at hρ hρL' hρ8 hρc' hZ hω hdω
  -- the exponential of the gauge chart is the gauge transform
  have hfield : expField (coarseGaugeChart ω Z) = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (coarseFrames ω) (expField Z) := by
    funext l
    apply Units.ext
    have h1 := (hL (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) ((hω _).trans hρL')
      ((hZ _).trans hρL') ((hdω _).trans hρL')).1
    change exp (I • coarseGaugeChart ω Z l) = _ at h1
    rw [coe_expField, h1, gaugeTransform_apply, Units.val_mul, Units.val_mul]
    simp [coarseFrames, conjExp]
  have hhol : plaquetteHolonomy (Pi.single · 1) (expField (coarseGaugeChart ω Z)) p =
      coarseFrames ω p.site * plaquetteHolonomy (Pi.single · 1) (expField Z) p *
        (coarseFrames ω p.site)⁻¹ := by
    rw [hfield]
    exact plaquetteHolonomy_gaugeTransform _ _ _ _
  -- the plaquette and the frame are near `1`
  have ha := norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1) hZ hρ.le
    (by linarith) p
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu : ‖((coarseFrames ω p.site : Aˣ) : A)‖ ≤ Real.exp ρ := by
    rw [coarseFrames, coe_expUnit]
    refine (NormedSpace.norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hω _
  have hu' : ‖(((coarseFrames ω p.site)⁻¹ : Aˣ) : A)‖ ≤ Real.exp ρ := by
    rw [coarseFrames, coe_expUnit_inv]
    refine (NormedSpace.norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact hω _
  have he2 : Real.exp ρ * Real.exp ρ ≤ 2 := by
    rw [← Real.exp_add]
    linarith [Real.exp_sub_one_le_two_mul (x := ρ + ρ) (by linarith) (by linarith)]
  have hlt : ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ < ρc := by
    linarith
  have hconj : ‖((coarseFrames ω p.site : Aˣ) : A)‖ *
      ‖(((coarseFrames ω p.site)⁻¹ : Aˣ) : A)‖ *
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ < ρc := by
    have h1 : ‖((coarseFrames ω p.site : Aˣ) : A)‖ * ‖(((coarseFrames ω p.site)⁻¹ : Aˣ) : A)‖ ≤ 2 :=
      (mul_le_mul hu hu' (norm_nonneg _) (Real.exp_pos _).le).trans he2
    calc _ ≤ 2 * (8 * ρ) := mul_le_mul h1 ha (norm_nonneg _) (by norm_num)
      _ < ρc := by linarith
  have hlog := (hc _ hlt).2.2 (coarseFrames ω p.site) hconj
  rw [plaquetteLogC, hhol, Units.val_mul, Units.val_mul, hlog, plaquetteLogC, coarseFrames,
    coe_expUnit, coe_expUnit_inv]
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]

variable (A) in
/-- **The gauge defect in the curl-aware norm** (rs17 (51.6), through (51.10)): there are `ρ > 0`
and `C ≥ 0`, depending on `A` only, such that for `m ≥ 1`, `r, t ≤ ρ`, a field with
`‖Z‖_∞ ≤ r / m`, `‖curl Z‖_∞ ≤ r / m²` (`‖Z‖_X ≤ r`), gauge functions with
`‖ω‖_∞, ‖ν‖_∞ ≤ t`, `‖d₀ ω‖_∞, ‖d₀ ν‖_∞ ≤ t / m` (`‖ω‖_Y, ‖ν‖_Y ≤ t`), and `‖ω - ν‖_∞ ≤ δ`,
`‖d₀ (ω - ν)‖_∞ ≤ δ / m` (`‖ω - ν‖_Y ≤ δ`), the gauge defects `N(Z, ω) = B(Z, ω) - Z + d₀ ω`
obey `‖N(Z, ω) - N(Z, ν)‖_X ≤ C (r + t) δ`: on the links `≤ C (r + t) δ / m`
(`exists_norm_coarseGaugeChart_sub_le`), and on the plaquettes `≤ C (r + t) δ / m²`. The curl
uses the exact identity (51.10) `d₁ (N(Z, ω) - N(Z, ν)) = (Ad_{e^{i ω}} - Ad_{e^{i ν}}) F(Z) -
R(B(Z, ω)) + R(B(Z, ν))` (`d₁ d₀ = 0`, `exists_plaquetteLogC_coarseGaugeChart`), the plaquette
logarithm `F(Z)` itself and the remainder bound (51.8): no derivative of the curvature and no full
gradient of `Z` enters. -/
theorem exists_norm_gaugeDefect_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ (N : ℕ) (m r t δ : ℝ), 1 ≤ m →
    r ≤ ρ → t ≤ ρ → ∀ (Z : LatticeLink (ι → ZMod N) ι → A) (ω ν : (ι → ZMod N) → A),
      (∀ l, ‖Z l‖ ≤ r / m) → (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
      (∀ x, ‖ω x‖ ≤ t) → (∀ x, ‖ν x‖ ≤ t) →
      (∀ l : LatticeLink (ι → ZMod N) ι, ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ t / m) →
      (∀ l : LatticeLink (ι → ZMod N) ι, ‖ν (l.target (Pi.single · 1)) - ν l.site‖ ≤ t / m) →
      (∀ x, ‖ω x - ν x‖ ≤ δ) →
      (∀ l : LatticeLink (ι → ZMod N) ι, ‖(ω (l.target (Pi.single · 1)) - ω l.site) -
        (ν (l.target (Pi.single · 1)) - ν l.site)‖ ≤ δ / m) →
      (∀ l, ‖(coarseGaugeChart ω Z l + (ω (l.target (Pi.single · 1)) - ω l.site)) -
          (coarseGaugeChart ν Z l + (ν (l.target (Pi.single · 1)) - ν l.site))‖ ≤
        C * (r + t) * δ / m) ∧
      ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (coarseGaugeChart ω Z l +
          (ω (l.target (Pi.single · 1)) - ω l.site)) -
          (coarseGaugeChart ν Z l + (ν (l.target (Pi.single · 1)) - ν l.site))) p‖ ≤
        C * (r + t) * δ / m ^ 2 := by
  obtain ⟨ρ2, hρ2, C2, hC2, h2⟩ := exists_norm_coarseGaugeChart_sub_le A (ι := ι)
  obtain ⟨ρ3, hρ3, C3, hC3, h3⟩ :=
    exists_norm_plaquetteLogC_sub_curlC_le A (ι := ι)
  obtain ⟨ρ4, hρ4, h4⟩ := exists_plaquetteLogC_coarseGaugeChart A (ι := ι)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (min ρ2 (ρ3 / 3)) (min ρ4 (min (1 / 8)
      (1 / (2 * C2 + C3 + 1)))) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ2' : ρ ≤ ρ2 := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ3' : ρ ≤ ρ3 / 3 := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ4' : ρ ≤ ρ4 := hρdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρ8 : ρ ≤ 1 / 8 :=
    hρdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρC : ρ * (2 * C2 + C3 + 1) ≤ 1 := by
    have h := hρdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (by positivity)).1 h
  refine ⟨ρ, hρ, C2 + 16 + 4 * C3, by positivity,
    fun N m r t δ hm hr ht Z ω ν hZ hcZ hω hν hdω hdν hδ hdδ ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have hlink (l : LatticeLink (ι → ZMod N) ι) := h2 N m r t δ hm (hr.trans hρ2') (ht.trans hρ2') Z
    ω ν l (hZ l) (hω _) (hν _) (hdω l) (hdν l) (hδ _) (hdδ l)
  have hlink' (l : LatticeLink (ι → ZMod N) ι) := h2 N m r t δ hm (hr.trans hρ2') (ht.trans hρ2')
    Z ν ω l (hZ l) (hν _) (hω _) (hdν l) (hdω l) (by rw [norm_sub_rev]; exact hδ _)
    (by rw [norm_sub_rev]; exact hdδ l)
  refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · have hr0 : 0 ≤ r := by
      have h0 := (norm_nonneg _).trans (hZ l)
      rwa [le_div_iff₀ hm0, zero_mul] at h0
    have ht0 : 0 ≤ t := (norm_nonneg _).trans (hω l.site)
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ l.site)
    refine (hlink l).1.trans ?_
    have : 0 ≤ (r + t) * δ / m := by positivity
    calc C2 * (r + t) * δ / m = C2 * ((r + t) * δ / m) := by ring
      _ ≤ (C2 + 16 + 4 * C3) * ((r + t) * δ / m) := by gcongr; linarith
      _ = _ := by ring
  have hr0 : 0 ≤ r := by
    have h0 := (norm_nonneg _).trans (hZ ⟨p.site, p.dir1⟩)
    rwa [le_div_iff₀ hm0, zero_mul] at h0
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (hω p.site)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ p.site)
  have hrm : r / m ≤ r := div_le_self hr0 hm
  have htm : t / m ≤ t := div_le_self ht0 hm
  have hC2 : C2 * (r + t) ≤ 1 := by nlinarith
  have hC3 : C3 * r ≤ 1 := by nlinarith
  have he : Real.exp t ≤ 2 := by
    linarith [Real.exp_sub_one_le_two_mul ht0 (by linarith : t ≤ 1)]
  have hn (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  -- the remainders of the two gauge charts
  have hBB (l : LatticeLink (ι → ZMod N) ι) :
      ‖coarseGaugeChart ω Z l - coarseGaugeChart ν Z l‖ ≤ 2 * δ / m := by
    refine (hlink l).2.2.1.trans ?_
    have : 0 ≤ δ / m := by positivity
    calc (1 + C2 * (r + t)) * δ / m = (1 + C2 * (r + t)) * (δ / m) := by ring
      _ ≤ 2 * (δ / m) := by gcongr; linarith
      _ = 2 * δ / m := by ring
  have hT2 := (h3 (Pi.single · 1 : ι → ι → ZMod N) ((r + 2 * t) / m) (by
      calc (r + 2 * t) / m ≤ r + 2 * t := div_le_self (by positivity) hm
        _ ≤ ρ3 := by linarith) (coarseGaugeChart ω Z) (fun l ↦ (hlink l).2.1) p).2.2
    (coarseGaugeChart ν Z) (2 * δ / m) (fun l ↦ (hlink' l).2.1) hBB
  -- the plaquette logarithm of `Z`
  have hF : ‖plaquetteLogC (Pi.single · 1) Z p‖ ≤ 2 * (r / m ^ 2) := by
    have h := (h3 (Pi.single · 1 : ι → ι → ZMod N) (r / m) (by linarith) Z hZ p).2.1
    have hsq : C3 * (r / m) ^ 2 ≤ r / m ^ 2 := by
      rw [div_pow, show C3 * (r ^ 2 / m ^ 2) = (C3 * r) * (r / m ^ 2) by ring]
      exact mul_le_of_le_one_left (by positivity) hC3
    calc ‖plaquetteLogC (Pi.single · 1) Z p‖
        = ‖(plaquetteLogC (Pi.single · 1) Z p - curlC (Pi.single · 1) Z p) +
            curlC (Pi.single · 1) Z p‖ := by rw [sub_add_cancel]
      _ ≤ C3 * (r / m) ^ 2 + r / m ^ 2 := (norm_add_le _ _).trans (add_le_add h (hcZ p))
      _ ≤ 2 * (r / m ^ 2) := by linarith
  -- the frames
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hexp (x : A) (hx : ‖x‖ ≤ t) : ‖exp x‖ ≤ 2 :=
    ((NormedSpace.norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 hx)).trans he
  have hdexp (x y : A) (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) (hxy : ‖x - y‖ ≤ δ) :
      ‖exp x - exp y‖ ≤ 2 * δ :=
    (norm_exp_sub_exp_le y x).trans (mul_le_mul ((Real.exp_le_exp.2 (max_le hy hx)).trans he)
      hxy (norm_nonneg _) (by norm_num))
  have hω' : ‖I • ω p.site‖ ≤ t := (hn _).trans_le (hω _)
  have hν' : ‖I • ν p.site‖ ≤ t := (hn _).trans_le (hν _)
  have hωn : ‖-(I • ω p.site)‖ ≤ t := by rw [norm_neg]; exact hω'
  have hνn : ‖-(I • ν p.site)‖ ≤ t := by rw [norm_neg]; exact hν'
  have hT1 : ‖exp (I • ω p.site) * plaquetteLogC (Pi.single · 1) Z p * exp (-(I • ω p.site)) -
      exp (I • ν p.site) * plaquetteLogC (Pi.single · 1) Z p * exp (-(I • ν p.site))‖ ≤
        16 * (r * δ / m ^ 2) := by
    have h1 := hdexp _ _ hω' hν' (by rw [← smul_sub, hn]; exact hδ _)
    have h2 := hdexp _ _ hωn hνn (by rw [neg_sub_neg, ← smul_sub, hn, norm_sub_rev]; exact hδ _)
    calc _ = ‖(exp (I • ω p.site) - exp (I • ν p.site)) * plaquetteLogC (Pi.single · 1) Z p *
            exp (-(I • ω p.site)) + exp (I • ν p.site) * plaquetteLogC (Pi.single · 1) Z p *
            (exp (-(I • ω p.site)) - exp (-(I • ν p.site)))‖ := by
          congr 1; simp only [sub_mul, mul_sub]; abel
      _ ≤ ‖exp (I • ω p.site) - exp (I • ν p.site)‖ * ‖plaquetteLogC (Pi.single · 1) Z p‖ *
            ‖exp (-(I • ω p.site))‖ + ‖exp (I • ν p.site)‖ *
            ‖plaquetteLogC (Pi.single · 1) Z p‖ *
            ‖exp (-(I • ω p.site)) - exp (-(I • ν p.site))‖ :=
          (norm_add_le _ _).trans (add_le_add norm_mul₃_le norm_mul₃_le)
      _ ≤ (2 * δ) * (2 * (r / m ^ 2)) * 2 + 2 * (2 * (r / m ^ 2)) * (2 * δ) := by
          gcongr
          exacts [hexp _ hωn, hexp _ hν']
      _ = 16 * (r * δ / m ^ 2) := by ring
  -- assembly through (51.10)
  have hcurl : curlC (Pi.single · 1) (fun l ↦ (coarseGaugeChart ω Z l +
      (ω (l.target (Pi.single · 1)) - ω l.site)) -
      (coarseGaugeChart ν Z l + (ν (l.target (Pi.single · 1)) - ν l.site))) p =
      (plaquetteLogC (Pi.single · 1) (coarseGaugeChart ω Z) p -
        plaquetteLogC (Pi.single · 1) (coarseGaugeChart ν Z) p) -
      ((plaquetteLogC (Pi.single · 1) (coarseGaugeChart ω Z) p -
          curlC (Pi.single · 1) (coarseGaugeChart ω Z) p) -
        (plaquetteLogC (Pi.single · 1) (coarseGaugeChart ν Z) p -
          curlC (Pi.single · 1) (coarseGaugeChart ν Z) p)) := by
    have hfun : (fun l : LatticeLink (ι → ZMod N) ι ↦ (coarseGaugeChart ω Z l +
        (ω (l.target (Pi.single · 1)) - ω l.site)) -
        (coarseGaugeChart ν Z l + (ν (l.target (Pi.single · 1)) - ν l.site))) =
        (coarseGaugeChart ω Z + fun l ↦ ω (l.target (Pi.single · 1)) - ω l.site) -
          (coarseGaugeChart ν Z + fun l ↦ ν (l.target (Pi.single · 1)) - ν l.site) := rfl
    rw [hfun, curlC_sub, curlC_add, curlC_add, curlC_target_sub_site, curlC_target_sub_site]
    abel
  have h4ω := h4 N Z ω (fun l ↦ (hZ l).trans (hrm.trans (hr.trans hρ4')))
    (fun x ↦ (hω x).trans (ht.trans hρ4')) (fun l ↦ (hdω l).trans (htm.trans (ht.trans hρ4'))) p
  have h4ν := h4 N Z ν (fun l ↦ (hZ l).trans (hrm.trans (hr.trans hρ4')))
    (fun x ↦ (hν x).trans (ht.trans hρ4')) (fun l ↦ (hdν l).trans (htm.trans (ht.trans hρ4'))) p
  rw [← h4ω, ← h4ν] at hT1
  rw [hcurl]
  refine (norm_sub_le _ _).trans ?_
  have hK0 : 0 ≤ (r + t) * δ / m ^ 2 := by positivity
  have hrK : r * δ / m ^ 2 ≤ (r + t) * δ / m ^ 2 := by gcongr; linarith
  have hK : C3 * ((r + 2 * t) / m) * (2 * δ / m) ≤ 4 * (C3 * ((r + t) * δ / m ^ 2)) := by
    calc C3 * ((r + 2 * t) / m) * (2 * δ / m) = 2 * (C3 * ((r + 2 * t) * δ / m ^ 2)) := by ring
      _ ≤ 2 * (C3 * (2 * ((r + t) * δ / m ^ 2))) := by
          gcongr
          calc (r + 2 * t) * δ / m ^ 2 ≤ (2 * (r + t)) * δ / m ^ 2 := by gcongr; linarith
            _ = 2 * ((r + t) * δ / m ^ 2) := by ring
      _ = 4 * (C3 * ((r + t) * δ / m ^ 2)) := by ring
  have hC2K : 0 ≤ C2 * ((r + t) * δ / m ^ 2) := by positivity
  have e1 : (C2 + 16 + 4 * C3) * (r + t) * δ / m ^ 2 =
      C2 * ((r + t) * δ / m ^ 2) + 16 * ((r + t) * δ / m ^ 2) +
        4 * (C3 * ((r + t) * δ / m ^ 2)) := by ring
  rw [e1]
  linarith

end Covariance

/-! ### The nonlinear Coulomb gauge -/

section Coulomb

variable [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The nonlinear Coulomb gauge in a closed invariant class** (rs17 §51.3): the contraction of
`exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse`, run on the intersection of the
`Y`-ball of radius `2 H r` with a closed class `Ψ` of gauge functions that contains `0` and is
preserved by `T(ω) = L₀ (B(Z, ω) + d₀ ω)` on the ball; the gauge function it produces lies in `Ψ`
(`Ψ = True`: `exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse`; self-adjoint gauge
functions: `exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero_of_flatInverse`). -/
theorem exists_divergence_coarseGaugeChart_eq_zero_of_isClosed [FiniteDimensional ℂ A] (H : ℝ)
    (hH : 0 ≤ H) : ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N] (m r : ℝ), 1 ≤ m → 0 ≤ r → r ≤ r₀ →
    ∀ L₀ : (LatticeLink (ι → ZMod N) ι → A) →+ ((ι → ZMod N) → A),
      (∀ (W : LatticeLink (ι → ZMod N) ι → A) (s : ℝ), 0 ≤ s → (∀ l, ‖W l‖ ≤ s / m) →
        (∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ s / m ^ 2) →
        (∀ x, ‖L₀ W x‖ ≤ H * s) ∧
          ∀ l : LatticeLink (ι → ZMod N) ι,
            ‖L₀ W (l.target (Pi.single · 1)) - L₀ W l.site‖ ≤ H * s / m) →
      (∀ W, divergence (Pi.single · 1)
          (fun l : LatticeLink (ι → ZMod N) ι ↦ L₀ W (l.target (Pi.single · 1)) - L₀ W l.site) =
        divergence (Pi.single · 1) W) →
      ∀ Z : LatticeLink (ι → ZMod N) ι → A, (∀ l, ‖Z l‖ ≤ r / m) →
        (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
        ∀ Ψ : ((ι → ZMod N) → A) → Prop, IsClosed {ω | Ψ ω} → Ψ 0 →
        (∀ ω, Ψ ω → (∀ x, ‖ω x‖ ≤ 2 * H * r) →
          (∀ l : LatticeLink (ι → ZMod N) ι,
            ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ 2 * H * r / m) →
          Ψ (L₀ fun l ↦ coarseGaugeChart ω Z l + (ω (l.target (Pi.single · 1)) - ω l.site))) →
        ∃ ω : (ι → ZMod N) → A, Ψ ω ∧ (∀ x, ‖ω x‖ ≤ 2 * H * r) ∧
          (∀ l : LatticeLink (ι → ZMod N) ι,
            ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ 2 * H * r / m) ∧
          divergence (Pi.single · 1) (coarseGaugeChart ω Z) = 0 ∧
          ∀ l, ‖coarseGaugeChart ω Z l‖ ≤ (2 * H + 2) * r / m := by
  obtain ⟨ρ, hρ, C, hC, hN⟩ := exists_norm_gaugeDefect_sub_le A (ι := ι)
  obtain ⟨ρL, hρL, CL, hCL, hL⟩ := exists_norm_linkChart_sub_add_sub_le A
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = min (min (ρ / (2 * H + 1)) ρL)
      (1 / (8 * (H * C * (1 + 2 * H)) + 1)) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by rw [hr₀def]; positivity
  refine ⟨r₀, hr₀, fun N _ m r hm hr0 hr L₀ hL₀ hdiv Z hZ hcZ Ψ hΨ hΨ0 hΨT ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have hrρ : r ≤ ρ / (2 * H + 1) :=
    hr.trans (hr₀def ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hrL : r ≤ ρL := hr.trans (hr₀def ▸ (min_le_left _ _).trans (min_le_right _ _))
  have hrK : r ≤ 1 / (8 * (H * C * (1 + 2 * H)) + 1) := hr.trans (hr₀def ▸ min_le_right _ _)
  have h1 : r * (2 * H + 1) ≤ ρ := (le_div_iff₀ (by positivity)).1 hrρ
  have hr' : r ≤ ρ := by nlinarith
  have ht' : 2 * H * r ≤ ρ := by nlinarith
  have hK : H * C * (r + 2 * H * r) ≤ 1 / 8 := by
    have h2 := (le_div_iff₀ (by positivity)).1 hrK
    have h3 : 0 ≤ H * C * (1 + 2 * H) := by positivity
    nlinarith
  have hK0 : 0 ≤ H * C * (r + 2 * H * r) := by positivity
  have ht0 : 0 ≤ 2 * H * r := by positivity
  -- the gauge functions with the `Y` norm
  obtain ⟨S, hS⟩ : ∃ S, S = gaugeScaling (A := A) (Pi.single · 1 : ι → ι → ZMod N)
      (1 : LatticeLink (ι → ZMod N) ι → unitary A) m⁻¹ (inv_pos.2 hm0) := ⟨_, rfl⟩
  have hY (ω : ScaledSup S) (s : ℝ) (hs : 0 ≤ s) : ‖ω‖ ≤ s ↔
      (∀ x, ‖ScaledSup.toFun ω x‖ ≤ s) ∧ ∀ l : LatticeLink (ι → ZMod N) ι,
        ‖ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site‖ ≤ s / m := by
    subst hS
    rw [GaugeScaledNorm.norm_le_iff hs]
    simp [covariantDiffC_apply, div_eq_mul_inv]
  -- the gauge chart at `ω = 0` is `Z`
  have hB0 (l : LatticeLink (ι → ZMod N) ι) :
      coarseGaugeChart (0 : (ι → ZMod N) → A) Z l = Z l := by
    have hZl : ‖Z l‖ ≤ ρL := (hZ l).trans ((div_le_self hr0 hm).trans hrL)
    have h := (hL 0 (Z l) 0 (by rw [norm_zero]; exact hρL.le) hZl
      (by rw [sub_zero, norm_zero]; exact hρL.le)).2.1
    simp only [sub_zero, norm_zero, mul_zero, add_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  -- the map `T(ω) = L₀ (B(Z, ω) + d₀ ω)`
  obtain ⟨T, hT⟩ : ∃ T : ScaledSup S → ScaledSup S, T = fun ω ↦ ScaledSup.ofFun S
      (L₀ (fun l ↦ coarseGaugeChart (ScaledSup.toFun ω) Z l +
        (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site))) := ⟨_, rfl⟩
  have hlip (ω ν : ScaledSup S) (hω : ‖ω‖ ≤ 2 * H * r) (hν : ‖ν‖ ≤ 2 * H * r) :
      ‖T ω - T ν‖ ≤ H * C * (r + 2 * H * r) * ‖ω - ν‖ := by
    obtain ⟨hω1, hω2⟩ := (hY ω _ ht0).1 hω
    obtain ⟨hν1, hν2⟩ := (hY ν _ ht0).1 hν
    obtain ⟨hd1, hd2⟩ := (hY (ω - ν) _ (norm_nonneg _)).1 le_rfl
    simp only [ScaledSup.toFun_sub, Pi.sub_apply] at hd1 hd2
    obtain ⟨hv, hc⟩ := hN N m r (2 * H * r) ‖ω - ν‖ hm hr' ht' Z (ScaledSup.toFun ω)
      (ScaledSup.toFun ν) hZ hcZ hω1 hν1 hω2 hν2 hd1 (fun l ↦ by convert hd2 l using 2; abel)
    obtain ⟨hx, hl⟩ := hL₀ _ _ (mul_nonneg (mul_nonneg hC (add_nonneg hr0 ht0)) (norm_nonneg _))
      hv hc
    have hTW : ScaledSup.toFun (T ω - T ν) = L₀ (fun l ↦
        (coarseGaugeChart (ScaledSup.toFun ω) Z l + (ScaledSup.toFun ω (l.target (Pi.single · 1)) -
          ScaledSup.toFun ω l.site)) - (coarseGaugeChart (ScaledSup.toFun ν) Z l +
          (ScaledSup.toFun ν (l.target (Pi.single · 1)) - ScaledSup.toFun ν l.site))) := by
      rw [hT, ScaledSup.toFun_sub, ScaledSup.toFun_ofFun, ScaledSup.toFun_ofFun, ← map_sub]
      rfl
    refine (hY _ _ (by positivity)).2 ⟨fun x ↦ ?_, fun l ↦ ?_⟩
    · rw [hTW]
      exact (hx x).trans_eq (by ring)
    · rw [hTW]
      exact (hl l).trans_eq (by ring)
  -- `T(0) = L₀ Z`
  have hT0 : ScaledSup.toFun (T 0) = L₀ Z := by
    rw [hT, ScaledSup.toFun_ofFun]
    congr 1
    funext l
    simp [hB0]
  have hT0n : ‖T 0‖ ≤ H * r := (hY _ _ (by positivity)).2 (by rw [hT0]; exact hL₀ Z r hr0 hZ hcZ)
  obtain ⟨s, hs⟩ : ∃ s : Set (ScaledSup S), s = Metric.closedBall 0 (2 * H * r) ∩
      {ω | Ψ (ScaledSup.toFun ω)} := ⟨_, rfl⟩
  have hmaps : Set.MapsTo T s s := by
    intro ω hω
    rw [hs] at hω ⊢
    obtain ⟨hω, hωΨ⟩ := hω
    rw [Metric.mem_closedBall, dist_zero_right] at hω
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h := hlip ω 0 hω (by rw [norm_zero]; exact ht0)
      rw [sub_zero] at h
      have hHr : 0 ≤ H * r := by positivity
      calc ‖T ω‖ = ‖(T ω - T 0) + T 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖T ω - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ H * C * (r + 2 * H * r) * ‖ω‖ + H * r := add_le_add h hT0n
        _ ≤ 1 / 8 * (2 * H * r) + H * r := by gcongr
        _ ≤ 2 * H * r := by linarith
    · obtain ⟨hω1, hω2⟩ := (hY ω _ ht0).1 hω
      change Ψ (ScaledSup.toFun (T ω))
      rw [hT, ScaledSup.toFun_ofFun]
      exact hΨT _ hωΨ hω1 hω2
  have hball (x : s) : ‖(x : ScaledSup S)‖ ≤ 2 * H * r := by
    have h : (x : ScaledSup S) ∈ Metric.closedBall 0 (2 * H * r) ∩
        {ω | Ψ (ScaledSup.toFun ω)} := hs ▸ x.2
    exact mem_closedBall_zero_iff.1 h.1
  have hcon : LipschitzOnWith (1 / 8 : NNReal) T s := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun x hx y hy ↦ ?_
    refine (hlip x y (hball ⟨x, hx⟩) (hball ⟨y, hy⟩)).trans ?_
    have h8 : ((1 / 8 : NNReal) : ℝ) = 1 / 8 := by norm_num
    rw [h8]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hsc : IsComplete s := by
    rw [hs]
    exact (Metric.isClosed_closedBall.inter
      (hΨ.preimage (ScaledSup.equiv S).continuous)).isComplete
  have h0s : (0 : ScaledSup S) ∈ s := by
    rw [hs]
    exact ⟨Metric.mem_closedBall_self ht0, by simpa using hΨ0⟩
  obtain ⟨ω, hωs, hfix, -⟩ := hcon.exists_unique_isFixedPt_of_mapsTo (by norm_num) hsc hmaps h0s
  rw [hs] at hωs
  obtain ⟨hω1, hω2⟩ := (hY ω _ ht0).1 (mem_closedBall_zero_iff.1 hωs.1)
  refine ⟨ScaledSup.toFun ω, hωs.2, hω1, hω2, ?_, fun l ↦ ?_⟩
  · -- `d₀*` of the fixed-point equation
    have hfix' : L₀ (fun l ↦ coarseGaugeChart (ScaledSup.toFun ω) Z l +
        (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site)) =
        ScaledSup.toFun ω := by
      have h := congrArg ScaledSup.toFun hfix.eq
      rwa [hT, ScaledSup.toFun_ofFun] at h
    have hd := hdiv (fun l ↦ coarseGaugeChart (ScaledSup.toFun ω) Z l +
        (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site))
    rw [hfix'] at hd
    have hsplit : (fun l : LatticeLink (ι → ZMod N) ι ↦ coarseGaugeChart (ScaledSup.toFun ω) Z l +
        (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site)) =
        coarseGaugeChart (ScaledSup.toFun ω) Z + fun l ↦
          ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site := rfl
    rw [hsplit, map_add] at hd
    simpa using hd
  · -- the size of the gauge chart
    obtain ⟨hv, -⟩ := hN N m r (2 * H * r) (2 * H * r) hm hr' ht' Z (ScaledSup.toFun ω) 0 hZ hcZ hω1
      (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; exact ht0) hω2
      (fun _ ↦ by rw [Pi.zero_apply, Pi.zero_apply, sub_zero, norm_zero]; positivity)
      (fun x ↦ by rw [Pi.zero_apply, sub_zero]; exact hω1 x)
      (fun l ↦ by rw [Pi.zero_apply, Pi.zero_apply, sub_zero, sub_zero]; exact hω2 l)
    have h := hv l
    rw [hB0, Pi.zero_apply, Pi.zero_apply, sub_zero, add_zero] at h
    have hCK : C * (r + 2 * H * r) * (2 * H * r) / m ≤ r / m := by
      gcongr
      calc C * (r + 2 * H * r) * (2 * H * r) = 2 * r * (H * C * (r + 2 * H * r)) := by ring
        _ ≤ 2 * r * (1 / 8) := mul_le_mul_of_nonneg_left hK (by positivity)
        _ ≤ r := by linarith
    calc ‖coarseGaugeChart (ScaledSup.toFun ω) Z l‖
        = ‖Z l - (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site) +
            ((coarseGaugeChart (ScaledSup.toFun ω) Z l +
              (ScaledSup.toFun ω (l.target (Pi.single · 1)) - ScaledSup.toFun ω l.site)) -
                Z l)‖ := by
          congr 1; abel
      _ ≤ r / m + 2 * H * r / m + r / m :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hZ l) (hω2 l)))
            (h.trans hCK))
      _ = (2 * H + 2) * r / m := by ring

variable (A) in
/-- **Reduction of the nonlinear Coulomb gauge (rs17 §51.3, (51.11)–(51.12)) to the flat inverse
(51.2)**: for a flat inverse `L₀` with `‖L₀ W‖_Y ≤ H ‖W‖_X` and `d₀* d₀ L₀ = d₀*` (in pointwise
form; discharged for `L₀ = Δ₀⁻¹ d₀*` in `exists_divergence_coarseGaugeChart_eq_zero`), there
is `r₀ > 0`, depending on `A` and `H` only, such that every field `Z` on every torus with
`‖Z‖_X ≤ r ≤ r₀` (`‖Z‖_∞ ≤ r / m`, `‖curl Z‖_∞ ≤ r / m²`, `m ≥ 1`) has a gauge function `ω` with
`‖ω‖_Y ≤ 2 H r` whose gauge chart `B = B(Z, ω)` is in the Coulomb gauge, `d₀* B = 0`, with
`‖B‖_∞ ≤ (2 H + 2) r / m`. The gauge function is the fixed point of
`T(ω) = L₀ (Z + N(Z, ω)) = L₀ (B(Z, ω) + d₀ ω)` on the `Y`-ball of radius `2 H r`, a contraction
of constant `1/8` by the gauge-defect bound (51.6) (`exists_norm_gaugeDefect_sub_le`); the ball is
complete since the algebra is finite-dimensional (rs17: "this finite-dimensional closed ball is
complete"). Applying `d₀*` to the fixed-point equation gives `d₀* B = 0`. -/
theorem exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse [FiniteDimensional ℂ A]
    (H : ℝ) (hH : 0 ≤ H) : ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N] (m r : ℝ), 1 ≤ m → 0 ≤ r → r ≤ r₀ →
    ∀ L₀ : (LatticeLink (ι → ZMod N) ι → A) →+ ((ι → ZMod N) → A),
      (∀ (W : LatticeLink (ι → ZMod N) ι → A) (s : ℝ), 0 ≤ s → (∀ l, ‖W l‖ ≤ s / m) →
        (∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ s / m ^ 2) →
        (∀ x, ‖L₀ W x‖ ≤ H * s) ∧
          ∀ l : LatticeLink (ι → ZMod N) ι,
            ‖L₀ W (l.target (Pi.single · 1)) - L₀ W l.site‖ ≤ H * s / m) →
      (∀ W, divergence (Pi.single · 1)
          (fun l : LatticeLink (ι → ZMod N) ι ↦ L₀ W (l.target (Pi.single · 1)) - L₀ W l.site) =
        divergence (Pi.single · 1) W) →
      ∀ Z : LatticeLink (ι → ZMod N) ι → A, (∀ l, ‖Z l‖ ≤ r / m) →
        (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
        ∃ ω : (ι → ZMod N) → A, (∀ x, ‖ω x‖ ≤ 2 * H * r) ∧
          (∀ l : LatticeLink (ι → ZMod N) ι,
            ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ 2 * H * r / m) ∧
          divergence (Pi.single · 1) (coarseGaugeChart ω Z) = 0 ∧
          ∀ l, ‖coarseGaugeChart ω Z l‖ ≤ (2 * H + 2) * r / m := by
  obtain ⟨r₀, hr₀, h⟩ :=
    exists_divergence_coarseGaugeChart_eq_zero_of_isClosed A (ι := ι) H hH
  refine ⟨r₀, hr₀, fun N _ m r hm hr0 hr L₀ hL₀ hdiv Z hZ hcZ ↦ ?_⟩
  obtain ⟨ω, -, h1, h2, h3, h4⟩ := h N m r hm hr0 hr L₀ hL₀ hdiv Z hZ hcZ (fun _ ↦ True)
    isClosed_univ trivial fun _ _ _ _ ↦ trivial
  exact ⟨ω, h1, h2, h3, h4⟩

end Coulomb

/-! ### Self-adjoint data -/

section SelfAdjoint

variable (A) in
/-- **The link chart of self-adjoint data is self-adjoint**: there is `ρ > 0`, depending on `A`
only, such that for self-adjoint `a, z, a′` of norms at most `ρ` the link chart
`-i log (e^{i a} e^{i z} e^{-i a′})` is self-adjoint: the product is a unitary near `1`, whose local
logarithm is `i` times its argument (`NormedSpace.eventually_localLog_coe_unitary`). -/
theorem exists_isSelfAdjoint_linkChart : ∃ ρ > 0, ∀ a z a' : A, IsSelfAdjoint a →
    IsSelfAdjoint z → IsSelfAdjoint a' → ‖a‖ ≤ ρ → ‖z‖ ≤ ρ → ‖a'‖ ≤ ρ →
      IsSelfAdjoint (linkChart a z a') := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (NormedSpace.eventually_localLog_coe_unitary A)
  have hl : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  refine ⟨Real.log (1 + ε) / 4, by positivity, fun a z a' ha hz ha' hna hnz hna' ↦ ?_⟩
  have hn (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hu : conjExp a z a' ∈ unitary A := by
    have h1 := (selfAdjoint.expUnitary ⟨a, ha⟩).2
    have h2 := (selfAdjoint.expUnitary ⟨z, hz⟩).2
    have h3 := (selfAdjoint.expUnitary ⟨-a', ha'.neg⟩).2
    simp only [selfAdjoint.expUnitary_coe, smul_neg] at h1 h2 h3
    exact mul_mem (mul_mem h1 h2) h3
  have hP : conjExp a z a' ∈ Metric.ball (1 : A) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (NormedSpace.norm_exp_mul_exp_mul_exp_sub_one_le _ _ _).trans_lt ?_
    rw [hn, hn, norm_neg, hn]
    have h3 : ‖a‖ + ‖z‖ + ‖a'‖ < Real.log (1 + ε) := by linarith
    have h4 := Real.exp_lt_exp.2 h3
    rw [Real.exp_log (by linarith)] at h4
    linarith
  have hlog := hball _ hP ⟨conjExp a z a', hu⟩ rfl
  have heq : linkChart a z a' = (Unitary.argSelfAdjoint ⟨conjExp a z a', hu⟩ : A) := by
    rw [linkChart, hlog, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [heq]
  exact (Unitary.argSelfAdjoint _).2

variable [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The nonlinear Coulomb gauge of a Lie-algebra-valued field is unitary** (rs17 §51.3, last
paragraph, for the unitary group): with the hypotheses of
`exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse`, if `Z` is self-adjoint
(`exp (i Z)` unitary) and the flat inverse maps self-adjoint fields to self-adjoint fields (a real
scalar operator, as `Δ₀⁻¹ d₀*`), the gauge function `ω` is self-adjoint, so the gauge
transformation `e^{i ω}` is unitary (discharged for `L₀ = Δ₀⁻¹ d₀*` in
`exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero`). -/
theorem exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero_of_flatInverse
    [FiniteDimensional ℂ A] (H : ℝ) (hH : 0 ≤ H) : ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N] (m r : ℝ),
    1 ≤ m → 0 ≤ r → r ≤ r₀ →
    ∀ L₀ : (LatticeLink (ι → ZMod N) ι → A) →+ ((ι → ZMod N) → A),
      (∀ (W : LatticeLink (ι → ZMod N) ι → A) (s : ℝ), 0 ≤ s → (∀ l, ‖W l‖ ≤ s / m) →
        (∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ s / m ^ 2) →
        (∀ x, ‖L₀ W x‖ ≤ H * s) ∧
          ∀ l : LatticeLink (ι → ZMod N) ι,
            ‖L₀ W (l.target (Pi.single · 1)) - L₀ W l.site‖ ≤ H * s / m) →
      (∀ W, divergence (Pi.single · 1)
          (fun l : LatticeLink (ι → ZMod N) ι ↦ L₀ W (l.target (Pi.single · 1)) - L₀ W l.site) =
        divergence (Pi.single · 1) W) →
      (∀ W : LatticeLink (ι → ZMod N) ι → A, (∀ l, IsSelfAdjoint (W l)) →
        ∀ x, IsSelfAdjoint (L₀ W x)) →
      ∀ Z : LatticeLink (ι → ZMod N) ι → A, (∀ l, IsSelfAdjoint (Z l)) →
        (∀ l, ‖Z l‖ ≤ r / m) → (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
        ∃ ω : (ι → ZMod N) → A, (∀ x, IsSelfAdjoint (ω x)) ∧ (∀ x, ‖ω x‖ ≤ 2 * H * r) ∧
          (∀ l : LatticeLink (ι → ZMod N) ι,
            ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤ 2 * H * r / m) ∧
          divergence (Pi.single · 1) (coarseGaugeChart ω Z) = 0 ∧
          ∀ l, ‖coarseGaugeChart ω Z l‖ ≤ (2 * H + 2) * r / m := by
  obtain ⟨r₁, hr₁, h⟩ :=
    exists_divergence_coarseGaugeChart_eq_zero_of_isClosed A (ι := ι) H hH
  obtain ⟨ρs, hρs, hsa⟩ := exists_isSelfAdjoint_linkChart A
  refine ⟨min r₁ (ρs / (2 * H + 1)), by positivity,
    fun N _ m r hm hr0 hr L₀ hL₀ hdiv hL₀sa Z hZsa hZ hcZ ↦ ?_⟩
  have hr1 : r ≤ r₁ := hr.trans (min_le_left _ _)
  have hrs : r * (2 * H + 1) ≤ ρs := (le_div_iff₀ (by positivity)).1 (hr.trans (min_le_right _ _))
  have hrρ : r ≤ ρs := by nlinarith
  have htρ : 2 * H * r ≤ ρs := by nlinarith
  have hclosed : IsClosed {ω : (ι → ZMod N) → A | ∀ x, IsSelfAdjoint (ω x)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_apply x).star (continuous_apply x)
  exact h N m r hm hr0 hr1 L₀ hL₀ hdiv Z hZ hcZ (fun ω ↦ ∀ x, IsSelfAdjoint (ω x)) hclosed
    (fun _ ↦ IsSelfAdjoint.zero A) fun ω hω hω1 _ ↦ hL₀sa _ fun l ↦
      (hsa (ω l.site) (Z l) (ω (l.target (Pi.single · 1))) (hω _) (hZsa l) (hω _)
        ((hω1 _).trans htρ) ((hZ l).trans ((div_le_self hr0 hm).trans hrρ))
        ((hω1 _).trans htρ)).add ((hω _).sub (hω _))

end SelfAdjoint

/-! ### The flat inverse `L₀ = Δ₀⁻¹ d₀*` and the nonlinear Coulomb gauge -/

section FlatInverse

open CubicalCell CubicalCochain

variable [Fintype ι] [LinearOrder ι] [FiniteDimensional ℂ A] {N : ℕ} [NeZero N]

/-- **rs17 (51.2) on link fields**, for `L₀ W = G₀ d₀* W` (`G₀ = hodgeGreen ℝ e 0`): on the torus
`(ℤ/N)^ι`, `d = |ι|`, if `‖W‖_∞ ≤ s / m` and `‖curl W‖_∞ ≤ s / m²` (`‖W‖_X ≤ s`) then
`‖L₀ W‖_∞ ≤ 32 d² (N / m) s` and `‖d₀ L₀ W‖_∞ ≤ (2 + 32 d² N / m) s / m`
(`CubicalCochain.norm_hodgeGreen_codiff_le_torus`,
`CubicalCochain.norm_coboundary_hodgeGreen_codiff_le_torus`). -/
theorem norm_hodgeGreen_codiff_le_of_curlC (W : LatticeLink (ι → ZMod N) ι → A) {m s : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hW : ∀ l, ‖W l‖ ≤ s / m)
    (hcW : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ s / m ^ 2) :
    (∀ x, ‖hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
        (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
        (vertexEquiv x)‖ ≤ 32 * Fintype.card ι ^ 2 * (N / m) * s) ∧
    ∀ l : LatticeLink (ι → ZMod N) ι,
      ‖hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
          (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
          (vertexEquiv (l.target (Pi.single · 1))) -
        hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
          (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
          (vertexEquiv l.site)‖ ≤ (2 + 32 * Fintype.card ι ^ 2 * N / m) * s / m := by
  set e : ι → ι → ZMod N := fun ν ↦ Pi.single ν 1 with he
  have hu : ∀ σ, ‖(W ∘ LatticeLink.equivCubicalCell.symm) σ‖ ≤ s / m := fun σ ↦ hW _
  have hdu : ∀ τ, ‖coboundary e 1 (W ∘ LatticeLink.equivCubicalCell.symm) τ‖ ≤ s / m ^ 2 :=
    fun τ ↦ by
      obtain ⟨p, rfl⟩ := LatticePlaquette.equivCubicalCell.surjective τ
      exact hcW p
  refine ⟨fun x ↦ (norm_hodgeGreen_codiff_le_torus _ (by positivity) hu x).trans
    (le_of_eq (by ring)), fun l ↦ ?_⟩
  have hc := coboundary_zero_apply_equivCubicalCell e (fun y ↦ hodgeGreen ℝ e 0
    (codiff e 0 (W ∘ LatticeLink.equivCubicalCell.symm)) (vertexEquiv y)) l
  simp only [vertexEquiv_site] at hc
  rw [LatticeLink.target, ← hc]
  exact (norm_coboundary_hodgeGreen_codiff_le_torus _ (by positivity) hu hdu _).trans
    (le_of_eq (by ring))

/-- **`d₀* d₀ L₀ = d₀*`** for `L₀ = G₀ d₀*` on link fields of the torus: `d₀* d₀ G₀ = Δ₀ G₀ =
1 - H₀` and `H₀ d₀* = 0` (`hodgeLaplacian_hodgeGreen`, `harmonicProjection_codiff`). -/
theorem divergence_hodgeGreen_codiff (W : LatticeLink (ι → ZMod N) ι → A) :
    divergence (Pi.single · 1) (fun l : LatticeLink (ι → ZMod N) ι ↦
      hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
          (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
          (vertexEquiv (l.target (Pi.single · 1))) -
        hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
          (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
          (vertexEquiv l.site)) = divergence (Pi.single · 1) W := by
  set e : ι → ι → ZMod N := fun ν ↦ Pi.single ν 1 with he
  set g := hodgeGreen ℝ e 0 (codiff e 0 (W ∘ LatticeLink.equivCubicalCell.symm)) with hg
  have hfun : (fun l : LatticeLink (ι → ZMod N) ι ↦ g (vertexEquiv (l.target e)) -
      g (vertexEquiv l.site)) ∘ LatticeLink.equivCubicalCell.symm = coboundary e 0 g :=
    funext fun σ ↦ by
      have hc := coboundary_zero_apply_equivCubicalCell e (fun y ↦ g (vertexEquiv y))
        (LatticeLink.equivCubicalCell.symm σ)
      simp only [vertexEquiv_site, Equiv.apply_symm_apply] at hc
      rw [Function.comp_apply, hc]
      rfl
  funext x
  rw [divergence_eq_codiff, divergence_eq_codiff, hfun,
    show codiff e 0 (coboundary e 0 g) = hodgeLaplacian e 0 g by rw [hodgeLaplacian_zero]; rfl,
    hg, hodgeLaplacian_hodgeGreen, harmonicProjection_codiff, sub_zero]

/-- **`L₀ = G₀ d₀*` preserves self-adjoint fields**: `G₀` commutes with the adjoint, a real-linear
map of the coefficients (`CubicalCochain.hodgeGreen_map_linearMap`). -/
theorem isSelfAdjoint_hodgeGreen_codiff (W : LatticeLink (ι → ZMod N) ι → A)
    (hW : ∀ l, IsSelfAdjoint (W l)) (x : ι → ZMod N) :
    IsSelfAdjoint (hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
      (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
      (vertexEquiv x)) := by
  set e : ι → ι → ZMod N := fun ν ↦ Pi.single ν 1 with he
  have hv : (fun c ↦ star (codiff e 0 (W ∘ LatticeLink.equivCubicalCell.symm) c)) =
      codiff e 0 (W ∘ LatticeLink.equivCubicalCell.symm) := funext fun c ↦ by
    obtain ⟨y, rfl⟩ := vertexEquiv.surjective c
    rw [codiff_zero_apply_equivCubicalCell, star_sum]
    simp only [star_sub, (hW _).star_eq]
  have h := congrFun (hodgeGreen_map_linearMap (K := ℝ) (e := e)
    (starL' ℝ : A ≃L[ℝ] A).toLinearEquiv.toLinearMap
    (codiff e 0 (W ∘ LatticeLink.equivCubicalCell.symm))) (vertexEquiv x)
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, starL'_apply] at h
  rw [hv] at h
  exact h.symm

end FlatInverse

section CoulombGauge

open CubicalCell CubicalCochain

variable [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The nonlinear Coulomb gauge** (rs17 (51.11)–(51.12), with the flat inverse (51.2)
discharged): for `c ≥ 0` there is `r₀ > 0`, depending on `A`, `d = |ι|` and `c` only, such that on
every torus `(ℤ/N)^ι` with `N ≤ c m`, `m ≥ 1`, every field `Z` with `‖Z‖_X ≤ r ≤ r₀`
(`‖Z‖_∞ ≤ r / m`, `‖curl Z‖_∞ ≤ r / m²`) has a gauge function `ω` with `‖ω‖_Y ≤ 2 H r` whose gauge
chart `B = B(Z, ω)` is in the Coulomb gauge, `d₀* B = 0`, with `‖B‖_∞ ≤ (2 H + 2) r / m`, where
`H = 2 + 32 d² c` (rs17 prints `H = 2 + d c C_d`, `C_d = 4 + 2^d π`). The flat inverse is
`L₀ = Δ₀⁻¹ d₀* = G₀ d₀*` (`norm_hodgeGreen_codiff_le_of_curlC`, `divergence_hodgeGreen_codiff`)
in `exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse`. -/
theorem exists_divergence_coarseGaugeChart_eq_zero [FiniteDimensional ℂ A] {c : ℝ} (hc : 0 ≤ c) :
    ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N] (m r : ℝ), 1 ≤ m → (N : ℝ) ≤ c * m → 0 ≤ r → r ≤ r₀ →
      ∀ Z : LatticeLink (ι → ZMod N) ι → A, (∀ l, ‖Z l‖ ≤ r / m) →
        (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
        ∃ ω : (ι → ZMod N) → A, (∀ x, ‖ω x‖ ≤ 2 * (2 + 32 * Fintype.card ι ^ 2 * c) * r) ∧
          (∀ l : LatticeLink (ι → ZMod N) ι, ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤
            2 * (2 + 32 * Fintype.card ι ^ 2 * c) * r / m) ∧
          divergence (Pi.single · 1) (coarseGaugeChart ω Z) = 0 ∧
          ∀ l, ‖coarseGaugeChart ω Z l‖ ≤ (2 * (2 + 32 * Fintype.card ι ^ 2 * c) + 2) * r / m := by
  obtain ⟨r₀, hr₀, h⟩ := exists_divergence_coarseGaugeChart_eq_zero_of_flatInverse A (ι := ι)
    (2 + 32 * Fintype.card ι ^ 2 * c) (by positivity)
  refine ⟨r₀, hr₀, fun N _ m r hm hNm hr0 hr Z hZ hcZ ↦ h N m r hm hr0 hr
    { toFun := fun W x ↦ hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
        (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
        (vertexEquiv x)
      map_zero' := funext fun x ↦ by simp only [Pi.zero_comp, map_zero, Pi.zero_apply]
      map_add' := fun W W' ↦ funext fun x ↦ by simp only [Pi.add_comp, map_add, Pi.add_apply] }
    (fun W s hs hW hcW ↦ ?_) divergence_hodgeGreen_codiff Z hZ hcZ⟩
  have hm0 : 0 < m := by linarith
  have hNm' : (N : ℝ) / m ≤ c := (div_le_iff₀ hm0).2 hNm
  obtain ⟨h1, h2⟩ := norm_hodgeGreen_codiff_le_of_curlC W hm0 hs hW hcW
  refine ⟨fun x ↦ (h1 x).trans ?_, fun l ↦ (h2 l).trans ?_⟩
  · have : 32 * (Fintype.card ι : ℝ) ^ 2 * (N / m) * s ≤ 32 * Fintype.card ι ^ 2 * c * s := by
      gcongr
    nlinarith
  · have : (2 + 32 * (Fintype.card ι : ℝ) ^ 2 * N / m) ≤ 2 + 32 * Fintype.card ι ^ 2 * c := by
      rw [mul_div_assoc]
      gcongr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hs) hm0.le

variable (A) in
/-- **The nonlinear Coulomb gauge of a Lie-algebra-valued field is unitary** (rs17 (51.11)–(51.12)
and §51.3, last paragraph, with the flat inverse discharged): as
`exists_divergence_coarseGaugeChart_eq_zero`, and for self-adjoint `Z` (`exp (i Z)` unitary) the
gauge function `ω` is self-adjoint, so the gauge transformation `e^{i ω}` is unitary
(`isSelfAdjoint_hodgeGreen_codiff`,
`exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero_of_flatInverse`). -/
theorem exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero [FiniteDimensional ℂ A] {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N] (m r : ℝ), 1 ≤ m → (N : ℝ) ≤ c * m → 0 ≤ r → r ≤ r₀ →
      ∀ Z : LatticeLink (ι → ZMod N) ι → A, (∀ l, IsSelfAdjoint (Z l)) →
        (∀ l, ‖Z l‖ ≤ r / m) → (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r / m ^ 2) →
        ∃ ω : (ι → ZMod N) → A, (∀ x, IsSelfAdjoint (ω x)) ∧
          (∀ x, ‖ω x‖ ≤ 2 * (2 + 32 * Fintype.card ι ^ 2 * c) * r) ∧
          (∀ l : LatticeLink (ι → ZMod N) ι, ‖ω (l.target (Pi.single · 1)) - ω l.site‖ ≤
            2 * (2 + 32 * Fintype.card ι ^ 2 * c) * r / m) ∧
          divergence (Pi.single · 1) (coarseGaugeChart ω Z) = 0 ∧
          ∀ l, ‖coarseGaugeChart ω Z l‖ ≤ (2 * (2 + 32 * Fintype.card ι ^ 2 * c) + 2) * r / m := by
  obtain ⟨r₀, hr₀, h⟩ :=
    exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero_of_flatInverse A (ι := ι)
      (2 + 32 * Fintype.card ι ^ 2 * c) (by positivity)
  refine ⟨r₀, hr₀, fun N _ m r hm hNm hr0 hr Z hZsa hZ hcZ ↦ h N m r hm hr0 hr
    { toFun := fun W x ↦ hodgeGreen ℝ (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0
        (codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod N)) 0 (W ∘ LatticeLink.equivCubicalCell.symm))
        (vertexEquiv x)
      map_zero' := funext fun x ↦ by simp only [Pi.zero_comp, map_zero, Pi.zero_apply]
      map_add' := fun W W' ↦ funext fun x ↦ by simp only [Pi.add_comp, map_add, Pi.add_apply] }
    (fun W s hs hW hcW ↦ ?_) divergence_hodgeGreen_codiff isSelfAdjoint_hodgeGreen_codiff Z hZsa
    hZ hcZ⟩
  have hm0 : 0 < m := by linarith
  have hNm' : (N : ℝ) / m ≤ c := (div_le_iff₀ hm0).2 hNm
  obtain ⟨h1, h2⟩ := norm_hodgeGreen_codiff_le_of_curlC W hm0 hs hW hcW
  refine ⟨fun x ↦ (h1 x).trans ?_, fun l ↦ (h2 l).trans ?_⟩
  · have : 32 * (Fintype.card ι : ℝ) ^ 2 * (N / m) * s ≤ 32 * Fintype.card ι ^ 2 * c * s := by
      gcongr
    nlinarith
  · have : (2 + 32 * (Fintype.card ι : ℝ) ^ 2 * N / m) ≤ 2 + 32 * Fintype.card ι ^ 2 * c := by
      rw [mul_div_assoc]
      gcongr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hs) hm0.le

end CoulombGauge

/-! ### The link divergence of a field in the Coulomb gauge -/

section LinkDivergence

variable [Fintype ι] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The link divergence of a field in the Coulomb gauge is quadratic** (rs17 (51.16)): if the
logarithm `B` of a field `W = exp (i B)` has `d₀* B (z) = 0` and `‖B‖ ≤ b ≤ 1` on the `2 d` links
at `z`, then `‖d₀* W (z)‖ ≤ 2 d b²`: the linear terms of `exp (i B) = 1 + i B + O(B²)` cancel
(`NormedSpace.norm_exp_sub_one_sub_le`, `Real.exp_sub_one_sub_le_sq`). -/
theorem norm_divergence_exp_le_of_divergence_eq_zero (B : LatticeLink X ι → A) {b : ℝ}
    (hb1 : b ≤ 1) {z : X} (hB : ∀ j, ‖B ⟨z - e j, j⟩‖ ≤ b ∧ ‖B ⟨z, j⟩‖ ≤ b)
    (hz : divergence e B z = 0) :
    ‖divergence e (fun l ↦ exp (I • B l)) z‖ ≤ 2 * Fintype.card ι * b ^ 2 := by
  have hR (l : LatticeLink X ι) (hl : ‖B l‖ ≤ b) : ‖exp (I • B l) - 1 - I • B l‖ ≤ b ^ 2 := by
    refine (norm_exp_sub_one_sub_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (Real.exp_sub_one_sub_le_sq (norm_nonneg _) (hl.trans hb1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hl 2)
  have hsplit : divergence e (fun l ↦ exp (I • B l)) z =
      ∑ j, ((exp (I • B ⟨z - e j, j⟩) - 1 - I • B ⟨z - e j, j⟩) -
        (exp (I • B ⟨z, j⟩) - 1 - I • B ⟨z, j⟩)) + I • divergence e B z := by
    rw [divergence_apply, divergence_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
    abel
  rw [hsplit, hz, smul_zero, add_zero]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(exp (I • B ⟨z - e j, j⟩) - 1 - I • B ⟨z - e j, j⟩) -
        (exp (I • B ⟨z, j⟩) - 1 - I • B ⟨z, j⟩)‖ ≤ ∑ _j : ι, (b ^ 2 + b ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans
          (add_le_add (hR _ (hB j).1) (hR _ (hB j).2))
    _ = 2 * Fintype.card ι * b ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end LinkDivergence

end LatticeGauge
