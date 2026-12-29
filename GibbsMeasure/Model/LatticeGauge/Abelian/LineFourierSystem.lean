/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFourier
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseForm
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The Fourier system of the straight-line average

The straight-line average of block side `n` from the fine torus `(ℤ/nN)^ι` to the coarse torus
`(ℤ/N)^ι` (`torusLineAverage`, `torusSiteAverage`) on the alias waves `ẽ_m` (`aliasWave`) of a
coarse momentum `p`, and the linear system that fixes the straight-line minimiser
`H = lineLandauMinimizer n N 1` of a coarse plane wave.

**Conventions.** The coarse momentum is `p̃ = coarseAngle N p ∈ (-π, π]^ι`, its aliases are
`q_m = p̃ + 2π m`, `m ∈ blockOffsets n`, and `ẽ_m(y) = e^{i q_m · (y - ⌊n/2⌋)/n}` puts the coarse
site `z` at the centre of its block. A fine link carries `n⁻¹` times the value of the continuum
`1`-form (the bond average sums `n` links of length `1/n`), so the fine field
`F_μ(x) = ∑_m f_μ(q_m) e^{i q_m · x}` is the link field `Re (aliasField n N p (f / n))`.
Complex fields enter through the real parts `Re (a ·)`, `a ∈ ℂ`, which is the complexification
of the real operators. The adjoint of the average carries `U(-q_m)`, `V(-q_{m,μ})`; on the real
axis these are the complex conjugates, and for odd `n` they equal `U(q_m)`, `u(q_{m,μ})`
(`boxMeanSymbol_neg_of_odd`, `lineMeanSymbol_neg_of_odd`).

## Main statements

* `torusSiteAverage_re_mul_aliasWave`, `torusLineAverage_re_mul_aliasWave`,
  `pathMeanSymbol_eq_of_odd` and `pathMeanSymbol_mul_fineDiffSymbol_aliasPoint`: the multipliers
  of block averaging (QED3 `31a47c5`, Proposition `prop:alias-multipliers`, L4595–4609),
  collected in `aliasWave_average_multipliers`.
* `averageSystem_iff`: the elimination of `E_μ b_μ + ρ_μ G w = a_μ`, `∑_μ ρ*_μ b_μ = 0`.
* `alias_sums_pos`, `averageSystem_iff_coarseAngle`, `lineFormSymbol_eq_alias_sums`,
  `lineGaugeSymbol_eq_alias_sums`, `lineLandauMinimizer_one_planeWave_eq_candidate`: the
  solution of the Fourier reconstruction equations (QED3 `31a47c5`, Proposition
  `prop:fourier-block-solution`, L4696–4712).
* `lineLandauSymbol_zero_alias_regularization`: the removal of the zero-momentum singularity
  (QED3 `31a47c5`, Proposition `prop:zero-alias-regularization`, L4783–4788).
* `alias_estimates_of_odd` (eq. `photon-alias-estimates`) and `uniform_analytic_alias_bounds`:
  the uniform analytic neighbourhood at the printed constants (QED3 `31a47c5`, Proposition
  `prop:uniform-analytic-alias-bounds`, L4888–4897), for every common bound `B ≥ 1`
  (`exists_common_bound_of_odd`) in `uniform_analytic_alias_bounds_of_bound`.
* `reconstruction_summability`: the uniform summability of the reconstruction coefficients on
  that strip for every `0 < α < 1` (QED3 `31a47c5`, Proposition `prop:reconstruction-summability`,
  L4996–5009); `reconstruction_summability_of_bound` for every `0 ≤ α < 1` and every common bound.
* `photon_reconstruction_locality`: `|H|, |∂H|, |δ_α ∂H| ≤ C_H(α) e^{-γ_H d}` for the kernel of the
  straight-line minimiser in the source's normalisation, `γ_H` independent of `α` (QED3 `31a47c5`,
  Proposition `prop:photon-reconstruction-locality`, L4527–4539, eq. `photon-kernel-regularity`),
  from the seam decay of the torus kernel (`LineKernelDecay`);
  `photon_reconstruction_locality_of_le` at every smaller rate.
* `reconstructed_energy_upper_bound`: with the same `γ_H`, the coarse form `Δ` has
  `|Δ(b, b')| ≤ C_Δ e^{-γ_H d}`, `‖Δ‖_{2→2} ≤ C_Δ^{(2)}` and `E(H A) ≤ ½ C_Δ^{(2)} ‖A‖²` (QED3
  `31a47c5`, Proposition `prop:reconstructed-energy-upper-bound` = `prop:induced-energy-locality`,
  L4541–4552); the operator bound by the Schur test (`induced_energy_locality_of_le`,
  `sum_abs_le_of_le_exp_neg_mul_norm_valMinAbs`).
-/

@[expose] public section

open Finset Function Complex ZMod
open scoped Real ComplexOrder

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The multipliers of block averaging -/

section Multipliers

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- **The scalar average of an alias wave**, for every alias `m`:
`Q (Re (a ẽ_m))(z) = Re (a U(q_m) e_p(z))`. -/
theorem torusSiteAverage_re_mul_aliasWave (p : ι → ZMod N) (m : ι → ℤ) (a : ℂ)
    (z : ι → ZMod N) :
    torusSiteAverage n N (fun x ↦ (a * aliasWave n N p m x).re) z =
      (a * boxMeanSymbol n (aliasPoint (coarseAngle N p) m) * torusChar N p z).re := by
  have key : ∑ r ∈ blockOffsets (ι := ι) n,
      a * aliasWave n N p m (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) =
        (n : ℂ) ^ Fintype.card ι *
          (a * boxMeanSymbol n (aliasPoint (coarseAngle N p) m) * torusChar N p z) := by
    simp only [aliasWave_torusBlockCenter_add, ← mul_assoc]
    rw [← mul_sum, sum_blockOffsets_exp]
    ring
  rw [torusSiteAverage_apply]
  simp only [sum_zsmul_single_one]
  rw [← mul_sum, ← Complex.re_sum, key,
    show ((n : ℂ) ^ Fintype.card ι) = (((n : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast
      (NeZero.ne n))), one_mul]

/-- **The straight-line average of an alias wave**, for every alias `m ∈ blockOffsets n`: the
link field of `A(x) = a e^{i q_m · x}` (`a ∈ ℂ^ι`, link value `a_μ ẽ_m / n`) has average
`(Q A)_μ(z) = Re (U(q_m) V(q_{m,μ}) a_μ e_p(z))`. -/
theorem torusLineAverage_re_mul_aliasWave (p : ι → ZMod N) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) (a : ι → ℂ) (z : ι → ZMod N) (μ : ι) :
    torusLineAverage n N (fun l ↦ (a l.dir * aliasWave n N p m l.site / n).re) ⟨z, μ⟩ =
      (boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
        pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ) * a μ * torusChar N p z).re := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := torusLineAverage_re_aliasField (n := n) p (fun m' σ ↦ if m' = m then a σ / n else 0) z μ
  have hX : (fun l ↦ (aliasField n N p (fun m' σ ↦ if m' = m then a σ / n else 0) l).re) =
      fun l ↦ (a l.dir * aliasWave n N p m l.site / n).re := by
    funext l
    simp only [aliasField, ite_mul, zero_mul, sum_ite_eq', hm, ite_true]
    ring_nf
  rw [hX] at h
  rw [h]
  congr 1
  simp only [ite_mul, zero_mul, sum_ite_eq', hm, ite_true]
  field_simp

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **The segment average in terms of the centred one**, odd `n`:
`V(s) = e^{i (1 - n⁻¹) s / 2} u(s)`. -/
theorem pathMeanSymbol_eq_of_odd (hn : Odd n) (s : ℂ) :
    pathMeanSymbol n s = cexp (I * (1 - (n : ℂ)⁻¹) * s / 2) * lineMeanSymbol n s := by
  obtain ⟨k, rfl⟩ := hn
  have hk : (2 * k + 1) / 2 = k := by omega
  have h0 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [pathMeanSymbol, hk]
  congr 2
  field_simp
  push_cast
  ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- For odd `n` the centred mean is even: `u(-s) = u(s)`. -/
theorem lineMeanSymbol_neg_of_odd (hn : Odd n) (s : ℂ) :
    lineMeanSymbol n (-s) = lineMeanSymbol n s := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨k, rfl⟩ := hn
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [lineMeanSymbol_neg_eq, hk]
  push_cast
  ring_nf
  simp

omit [LinearOrder ι] [NeZero n] in
/-- For odd `n` the block mean is even: `U(-q) = U(q)`. -/
theorem boxMeanSymbol_neg_of_odd (hn : Odd n) (q : ι → ℂ) :
    boxMeanSymbol n (-q) = boxMeanSymbol n q :=
  prod_congr rfl fun σ _ ↦ lineMeanSymbol_neg_of_odd hn (q σ)

/-- **The multipliers of block averaging** (QED3 `31a47c5`, Proposition
`prop:alias-multipliers`, L4595–4609; odd `n`, the source's block side `N`): for `m` in the alias
range `|m|_∞ ≤ (n - 1)/2` (`blockOffsets n`), the scalar average of `f = e^{i q_m · x}` is
`U(q_m) e^{i p · y}`, the average of `A = a e^{i q_m · x}` is `U(q_m) V_μ(q_m) a_μ e^{i p · y}`
(complexified through `Re (c ·)`, link convention of the module header), and
`V_μ(q) = e^{i (1 - n⁻¹) q_μ / 2} u(q_μ)`, `V_μ(q_m) d_μ(q_m) = ρ_μ(p)`. -/
theorem aliasWave_average_multipliers (hn : Odd n) (p : ι → ZMod N) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) :
    (∀ (c : ℂ) (z : ι → ZMod N),
      torusSiteAverage n N (fun x ↦ (c * aliasWave n N p m x).re) z =
        (c * (boxMeanSymbol n (aliasPoint (coarseAngle N p) m) * torusChar N p z)).re) ∧
    (∀ (a : ι → ℂ) (z : ι → ZMod N) (μ : ι),
      torusLineAverage n N (fun l ↦ (a l.dir * aliasWave n N p m l.site / n).re) ⟨z, μ⟩ =
        (boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
          pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ) * a μ * torusChar N p z).re) ∧
    (∀ (q : ι → ℂ) (μ : ι),
      pathMeanSymbol n (q μ) = cexp (I * (1 - (n : ℂ)⁻¹) * q μ / 2) * lineMeanSymbol n (q μ)) ∧
    ∀ μ, pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ) *
      fineDiffSymbol n (aliasPoint (coarseAngle N p) m μ) = coarseDiffSymbol (coarseAngle N p μ) :=
  ⟨fun c z ↦ by rw [torusSiteAverage_re_mul_aliasWave, mul_assoc],
    fun a z μ ↦ torusLineAverage_re_mul_aliasWave p hm a z μ,
    fun q μ ↦ pathMeanSymbol_eq_of_odd hn (q μ),
    fun μ ↦ pathMeanSymbol_mul_fineDiffSymbol_aliasPoint _ m μ⟩

end Multipliers

/-! ### The averaging system -/

section System

omit [LinearOrder ι] in
/-- **Elimination of the averaging system** `E_μ b_μ + ρ_μ G w = a_μ`, `∑_μ ρ*_μ b_μ = 0`, where
`E_μ`, `G` and `r = ∑_τ ρ_τ ρ*_τ / E_τ` are nonzero: its unique solution is
`w = (∑_ν ρ*_ν a_ν / E_ν) / (G r)`, `b_μ = ∑_ν (δ_{μν} / E_μ - ρ_μ ρ*_ν / (E_μ E_ν r)) a_ν`. -/
theorem averageSystem_iff [DecidableEq ι] {E ρ ρs a b : ι → ℂ} {G w : ℂ} (hE : ∀ μ, E μ ≠ 0)
    (hG : G ≠ 0) (hr : ∑ τ, ρ τ * ρs τ / E τ ≠ 0) :
    ((∀ μ, E μ * b μ + ρ μ * G * w = a μ) ∧ ∑ μ, ρs μ * b μ = 0) ↔
      w = (∑ ν, ρs ν * a ν / E ν) / (G * ∑ τ, ρ τ * ρs τ / E τ) ∧
        ∀ μ, b μ = ∑ ν, ((if μ = ν then (E μ)⁻¹ else 0) -
          ρ μ * ρs ν / (E μ * E ν * ∑ τ, ρ τ * ρs τ / E τ)) * a ν := by
  set r := ∑ τ, ρ τ * ρs τ / E τ with hr_def
  set S := ∑ ν, ρs ν * a ν / E ν with hS
  have hsum : ∀ μ, ∑ ν, ((if μ = ν then (E μ)⁻¹ else 0) -
      ρ μ * ρs ν / (E μ * E ν * r)) * a ν = a μ / E μ - ρ μ * S / (E μ * r) := fun μ ↦ by
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hS,
      mul_sum, sum_div]
    congr 1
    · rw [div_eq_inv_mul]
    · refine sum_congr rfl fun ν _ ↦ ?_
      field_simp [hE μ, hE ν, hr]
  simp only [hsum]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : ∀ μ, b μ = (a μ - ρ μ * G * w) / E μ := fun μ ↦ by
      rw [eq_div_iff (hE μ), ← h1 μ]; ring
    have h3 : ∑ μ, ρs μ * b μ = S - G * w * r := by
      simp only [hb, hS, hr_def, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun μ _ ↦ ?_
      field_simp [hE μ]
    have hw : w = S / (G * r) := by
      rw [h3, sub_eq_zero] at h2
      rw [h2]
      field_simp
    refine ⟨hw, fun μ ↦ ?_⟩
    rw [hb μ, hw]
    field_simp
  · rintro ⟨hw, hb⟩
    refine ⟨fun μ ↦ ?_, ?_⟩
    · rw [hb μ, hw]
      field_simp [hE μ]
      ring
    · calc ∑ μ, ρs μ * b μ
          = ∑ μ, (ρs μ * a μ / E μ - S / r * (ρ μ * ρs μ / E μ)) :=
            sum_congr rfl fun μ _ ↦ by rw [hb μ]; field_simp [hE μ]
        _ = 0 := by rw [sum_sub_distrib, ← mul_sum, ← hS, ← hr_def, div_mul_cancel₀ S hr, sub_self]

omit [LinearOrder ι] in
/-- `∑_τ ρ_τ ρ*_τ / E_τ = (∑_τ ρ_τ ρ*_τ ∏_{τ' ≠ τ} E_τ') / ∏ E` for nonzero `E`. -/
theorem sum_mul_div_eq_sum_mul_prod_erase_div [DecidableEq ι] {E ρ ρs : ι → ℂ}
    (hE : ∀ μ, E μ ≠ 0) :
    ∑ τ, ρ τ * ρs τ / E τ = (∑ τ, ρ τ * ρs τ * ∏ τ' ∈ univ.erase τ, E τ') / ∏ τ, E τ := by
  rw [sum_div]
  refine sum_congr rfl fun τ _ ↦ ?_
  have hP : ∏ τ, E τ = E τ * ∏ τ' ∈ univ.erase τ, E τ' := (mul_prod_erase _ _ (mem_univ τ)).symm
  have hP0 : ∏ τ' ∈ univ.erase τ, E τ' ≠ 0 := prod_ne_zero_iff.2 fun τ' _ ↦ hE τ'
  rw [hP]
  field_simp [hE τ, hP0]

end System

/-! ### The solution of the Fourier reconstruction equations -/

section Solution

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- **The coarse form symbol in the printed form** `Λ_{μν} = δ_{μν} / E_μ - ρ_μ ρ*_ν / (E_μ E_ν r)`,
`E_μ = N_μ / D_0`, `r = ∑_τ ρ_τ ρ*_τ / E_τ`, wherever `D_0, N_τ, Π ≠ 0`. -/
theorem lineFormSymbol_eq_alias_sums {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ τ, aliasN n p τ ≠ 0) (hPi : aliasPi n p ≠ 0) (μ ν : ι) :
    lineFormSymbol n p μ ν =
      (if μ = ν then (aliasN n p μ / fineLapSymbol n p)⁻¹ else 0) -
        coarseDiffSymbol (p μ) * coarseDiffSymbol (-p ν) /
          (aliasN n p μ / fineLapSymbol n p * (aliasN n p ν / fineLapSymbol n p) *
            ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) /
              (aliasN n p τ / fineLapSymbol n p)) := by
  have hE : ∀ τ, aliasN n p τ / fineLapSymbol n p ≠ 0 := fun τ ↦ div_ne_zero (hN τ) hD
  have key : ∀ X Y R P : ℂ, X / (Y * (R / P)) = X * P / (Y * R) := fun X Y R P ↦ by
    rw [mul_div_assoc', div_div_eq_mul_div]
  rw [lineFormSymbol_eq_div (NeZero.ne n) hD hN hPi,
    sum_mul_div_eq_sum_mul_prod_erase_div (ρ := fun τ ↦ coarseDiffSymbol (p τ))
      (ρs := fun τ ↦ coarseDiffSymbol (-p τ)) hE, key]

/-- **The gauge multiplier in the printed form** `ω_ν = ρ*_ν / (E_ν G r)`, `G = N_G / D_0²`,
wherever `D_0, N_τ, N_G, Π ≠ 0`; so `∑_ν ω_ν a_ν = (∑_ν ρ*_ν a_ν / E_ν) / (G r)`. -/
theorem lineGaugeSymbol_eq_alias_sums {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (ν : ι) :
    lineGaugeSymbol n p ν = coarseDiffSymbol (-p ν) /
      (aliasN n p ν / fineLapSymbol n p * (aliasNG n p / fineLapSymbol n p ^ 2) *
        ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) /
          (aliasN n p τ / fineLapSymbol n p)) := by
  have hE : ∀ τ, aliasN n p τ / fineLapSymbol n p ≠ 0 := fun τ ↦ div_ne_zero (hN τ) hD
  have key : ∀ X Y R P : ℂ, X / (Y * (R / P)) = X * P / (Y * R) := fun X Y R P ↦ by
    rw [mul_div_assoc', div_div_eq_mul_div]
  rw [lineGaugeSymbol_eq_div (NeZero.ne n) hD hN hG hPi,
    sum_mul_div_eq_sum_mul_prod_erase_div (ρ := fun τ ↦ coarseDiffSymbol (p τ))
      (ρs := fun τ ↦ coarseDiffSymbol (-p τ)) hE, key]

/-- `D_0`, `N_μ`, `N_G`, `Π` and `U_0 U_0^*` are positive at a nonzero momentum of the coarse
torus, for every `n`. -/
theorem fineLapSymbol_coarseAngle_pos {p : ι → ZMod N} (hp : p ≠ 0) :
    0 < fineLapSymbol n (coarseAngle N p) ∧ (∀ μ, 0 < aliasN n (coarseAngle N p) μ) ∧
      0 < aliasNG n (coarseAngle N p) ∧ 0 < aliasPi n (coarseAngle N p) ∧
        0 < boxMeanSymbol n (coarseAngle N p) * boxMeanSymbol n (-coarseAngle N p) := by
  set pr : ι → ℝ := fun σ ↦ 2 * π * (p σ).valMinAbs / N
  have hpr : ∀ σ, |pr σ| ≤ π := fun σ ↦ abs_two_pi_mul_valMinAbs_div_le (p σ)
  have hP : coarseAngle N p = fun σ ↦ (pr σ : ℂ) := coarseAngle_eq_ofReal p
  have h2π : (0 : ℂ) < ((2 / π : ℝ) : ℂ) := Complex.zero_lt_real.2 (by positivity)
  rw [hP]
  exact ⟨fineLapSymbol_ofReal_pos_of_ne_zero (NeZero.ne n) hpr
      (two_pi_mul_valMinAbs_div_ne_zero hp),
    fun μ ↦ (pow_pos h2π _).trans_le (le_aliasN (NeZero.ne n) hpr μ),
    (pow_pos h2π _).trans_le (le_aliasNG (NeZero.ne n) hpr),
    (pow_pos h2π _).trans_le (le_aliasPi (NeZero.ne n) hpr),
    (pow_pos (pow_pos h2π _) 2).trans_le (le_boxMeanSymbol_mul_neg (NeZero.ne n) hpr)⟩

/-- **The alias sums are positive** (QED3 `31a47c5`, Proposition `prop:fourier-block-solution`,
L4696–4712, first clause; every `n`): at a nonzero coarse momentum `p̃ = coarseAngle N p`,
`E_μ = ∑_m U(q_m) U(-q_m) u(q_{m,μ}) u(-q_{m,μ}) / D(q_m)` equals `N_μ / D_0`,
`G = ∑_m U(q_m) U(-q_m) / D(q_m)²` equals `N_G / D_0²`, and `E_μ`, `G`,
`r = ∑_μ ρ_μ ρ*_μ / E_μ` are positive. -/
theorem alias_sums_pos {p : ι → ZMod N} (hp : p ≠ 0) :
    (∀ μ, aliasN n (coarseAngle N p) μ / fineLapSymbol n (coarseAngle N p) =
        ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
          boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) *
            (lineMeanSymbol n (aliasPoint (coarseAngle N p) m μ) *
              lineMeanSymbol n (-aliasPoint (coarseAngle N p) m μ)) /
                fineLapSymbol n (aliasPoint (coarseAngle N p) m) ∧
      0 < aliasN n (coarseAngle N p) μ / fineLapSymbol n (coarseAngle N p)) ∧
    aliasNG n (coarseAngle N p) / fineLapSymbol n (coarseAngle N p) ^ 2 =
        ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
          boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) /
            fineLapSymbol n (aliasPoint (coarseAngle N p) m) ^ 2 ∧
    0 < aliasNG n (coarseAngle N p) / fineLapSymbol n (coarseAngle N p) ^ 2 ∧
    0 < ∑ τ, coarseDiffSymbol (coarseAngle N p τ) * coarseDiffSymbol (-coarseAngle N p τ) /
      (aliasN n (coarseAngle N p) τ / fineLapSymbol n (coarseAngle N p)) := by
  obtain ⟨hD, hN, hG, hPi, hU⟩ := fineLapSymbol_coarseAngle_pos (n := n) hp
  obtain ⟨σ, -⟩ := Function.ne_iff.1 hp
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨σ⟩; omega⟩
  have hE : ∀ τ, 0 < aliasN n (coarseAngle N p) τ / fineLapSymbol n (coarseAngle N p) :=
    fun τ ↦ div_pos (hN τ) hD
  refine ⟨fun μ ↦ ⟨aliasN_div_fineLapSymbol (NeZero.ne n) hD.ne' μ, hE μ⟩,
    aliasNG_div_fineLapSymbol_sq (NeZero.ne n) hD.ne', div_pos hG (pow_pos hD 2), ?_⟩
  rw [sum_mul_div_eq_sum_mul_prod_erase_div (ρ := fun τ ↦ coarseDiffSymbol (coarseAngle N p τ))
    (ρs := fun τ ↦ coarseDiffSymbol (-coarseAngle N p τ)) fun τ ↦ (hE τ).ne',
    sum_coarseDiffSymbol_mul_prod_div (NeZero.ne n) hD.ne' hPi.ne' hk]
  exact div_pos (div_pos (mul_pos hD hPi) (mul_pos hU (pow_pos hD k)))
    (prod_pos fun τ _ ↦ hE τ)

/-- **The unique solution of the averaging system** (QED3 `31a47c5`, Proposition
`prop:fourier-block-solution`, L4696–4712, eq. `fourier-multipliers`; every `n`): at a nonzero
coarse momentum, with `E_μ = N_μ / D_0`, `G = N_G / D_0²` (the alias sums of `alias_sums_pos`),
`E_μ b_μ + ρ_μ G w = a_μ`, `∑_μ ρ*_μ b_μ = 0` holds iff `w = (∑_ν ρ*_ν a_ν / E_ν) / (G r)` and
`b_μ = ∑_ν Λ_{μν} a_ν`, `Λ_{μν} = δ_{μν} / E_μ - ρ_μ ρ*_ν / (E_μ E_ν r)`; these are
`w = ∑_ν ω_ν a_ν` and `Λ = lineFormSymbol` (`lineGaugeSymbol_eq_alias_sums`,
`lineFormSymbol_eq_alias_sums`). -/
theorem averageSystem_iff_coarseAngle {p : ι → ZMod N} (hp : p ≠ 0) (a b : ι → ℂ) (w : ℂ) :
    ((∀ μ, aliasN n (coarseAngle N p) μ / fineLapSymbol n (coarseAngle N p) * b μ +
        coarseDiffSymbol (coarseAngle N p μ) *
          (aliasNG n (coarseAngle N p) / fineLapSymbol n (coarseAngle N p) ^ 2) * w = a μ) ∧
      ∑ μ, coarseDiffSymbol (-coarseAngle N p μ) * b μ = 0) ↔
    w = (∑ ν, coarseDiffSymbol (-coarseAngle N p ν) * a ν /
        (aliasN n (coarseAngle N p) ν / fineLapSymbol n (coarseAngle N p))) /
      (aliasNG n (coarseAngle N p) / fineLapSymbol n (coarseAngle N p) ^ 2 *
        ∑ τ, coarseDiffSymbol (coarseAngle N p τ) * coarseDiffSymbol (-coarseAngle N p τ) /
          (aliasN n (coarseAngle N p) τ / fineLapSymbol n (coarseAngle N p))) ∧
    ∀ μ, b μ = ∑ ν, ((if μ = ν then
        (aliasN n (coarseAngle N p) μ / fineLapSymbol n (coarseAngle N p))⁻¹ else 0) -
      coarseDiffSymbol (coarseAngle N p μ) * coarseDiffSymbol (-coarseAngle N p ν) /
        (aliasN n (coarseAngle N p) μ / fineLapSymbol n (coarseAngle N p) *
          (aliasN n (coarseAngle N p) ν / fineLapSymbol n (coarseAngle N p)) *
          ∑ τ, coarseDiffSymbol (coarseAngle N p τ) * coarseDiffSymbol (-coarseAngle N p τ) /
            (aliasN n (coarseAngle N p) τ / fineLapSymbol n (coarseAngle N p)))) * a ν := by
  obtain ⟨hE, -, hG, hr⟩ := alias_sums_pos (n := n) hp
  exact averageSystem_iff (fun μ ↦ (hE μ).2.ne') hG.ne' hr.ne'

/-- **The minimiser of a coarse plane wave is the Fourier candidate** (QED3 `31a47c5`, Proposition
`prop:fourier-block-solution`, L4696–4712, last clause, with eq. `fourier-candidate`; every `n`):
for `A = a e^{i p · y}`, `a ∈ ℂ^ι`, `p ≠ 0`, `H A = F`, `F_μ(x) = ∑_m f_μ(q_m) e^{i q_m · x}`,
`f_μ(q_m) = U(-q_m) V(-q_{m,μ}) b_μ / D(q_m) + d_μ(q_m) U(-q_m) w / D(q_m)²` with the solution
`b_μ = ∑_ν Λ_{μν} a_ν`, `w = ∑_ν ω_ν a_ν` of `averageSystem_iff_coarseAngle` (link convention of
the module header; for odd `n`, `U(-q_m) = U(q_m)` by `boxMeanSymbol_neg_of_odd`). -/
theorem lineLandauMinimizer_one_planeWave_eq_candidate {p : ι → ZMod N} (hp : p ≠ 0)
    (a : ι → ℂ) :
    (lineLandauMinimizer n N 1 (fun l ↦ (a l.dir * torusChar N p l.site).re) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ) =
      fun l ↦ (aliasField n N p (fun m μ ↦
        (boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) *
            pathMeanSymbol n (-aliasPoint (coarseAngle N p) m μ) *
              (∑ ν, lineFormSymbol n (coarseAngle N p) μ ν * a ν) /
                fineLapSymbol n (aliasPoint (coarseAngle N p) m) +
          fineDiffSymbol n (aliasPoint (coarseAngle N p) m μ) *
            boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) *
              (∑ ν, lineGaugeSymbol n (coarseAngle N p) ν * a ν) /
                fineLapSymbol n (aliasPoint (coarseAngle N p) m) ^ 2) / n) l).re := by
  obtain ⟨hD, hN, hG, hPi, -⟩ := fineLapSymbol_coarseAngle_pos (n := n) hp
  have hsplit : (fun l : LatticeLink (ι → ZMod N) ι ↦ (a l.dir * torusChar N p l.site).re) =
      ∑ ν, fun l ↦ (a ν * torusChar N p l.site * if l.dir = ν then 1 else 0).re := by
    funext l
    simp only [Finset.sum_apply, ← Complex.re_sum, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
  rw [hsplit, map_sum]
  simp only [lineLandauMinimizer_one_planeWave hp]
  funext l
  refine (Finset.sum_apply (M := fun _ ↦ ℝ) l univ _).trans ?_
  rw [← Complex.re_sum]
  congr 1
  simp only [aliasField]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← sum_mul]
  congr 1
  simp only [lineLandauSymbol_eq _ hD.ne' (fun σ ↦ (hN σ).ne') hG.ne' hPi.ne', mul_sum, sum_div,
    ← sum_add_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  ring

end Solution

/-! ### Removal of the zero-momentum singularity -/

section ZeroAlias

variable {n : ℕ} [NeZero n]

/-- **The minimiser symbol at zero momentum**, for every `n` and every alias:
`h(0, 0) = 1` and `h(0, m) = 0` for `m ≠ 0`. -/
theorem lineLandauSymbol_zero (m : ι → ℤ) (μ ν : ι) :
    lineLandauSymbol n 0 m μ ν = if m = 0 ∧ μ = ν then 1 else 0 := by
  have hU : boxMeanSymbol n (0 : ι → ℂ) = 1 := by
    simp [boxMeanSymbol, lineMeanSymbol_zero (NeZero.ne n)]
  have hD : fineLapSymbol n (0 : ι → ℂ) = 0 := by simp [fineLapSymbol, fineSineSymbol]
  have hN : aliasN n 0 μ = 1 := by simp [aliasN, hU, hD, lineMeanSymbol_zero (NeZero.ne n)]
  have hV : pathMeanSymbol n 0 = 1 := by simp [pathMeanSymbol, lineMeanSymbol_zero (NeZero.ne n)]
  have hd : fineDiffSymbol n 0 = 0 := by simp [fineDiffSymbol]
  have hρ : coarseDiffSymbol 0 = 0 := by simp [coarseDiffSymbol]
  unfold lineLandauSymbol
  by_cases hm : m = 0
  · subst hm
    by_cases hμν : μ = ν
    · subst hμν
      simp [hU, hN, hV, hd]
    · simp [hμν, hd]
  · have hΛ : lineFormSymbol n 0 μ ν = 0 := by simp [lineFormSymbol, hD, hρ]
    have hω : lineGaugeSymbol n 0 ν = 0 := by simp [lineGaugeSymbol, hρ]
    simp [hm, hΛ, hω]

/-- **The minimiser symbols are holomorphic near the real cube**, for every `n`: on an open set
`V ⊆ ℂ^ι` containing `[-π, π]^ι` every `p ↦ h_{μν}(p, m)`, `m ∈ blockOffsets n`, is analytic. -/
theorem exists_isOpen_analyticOnNhd_lineLandauSymbol :
    ∃ V : Set (ι → ℂ), IsOpen V ∧ (∀ x : ι → ℝ, (∀ σ, |x σ| ≤ π) → (fun σ ↦ (x σ : ℂ)) ∈ V) ∧
      ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ ν,
        AnalyticOnNhd ℂ (fun p ↦ lineLandauSymbol n p m μ ν) V := by
  set W : Set (ι → ℂ) :=
    {p | ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0} with hW
  have hWo : IsOpen W := by
    have : W = ⋂ m ∈ nonzeroAliases (ι := ι) n, {p | fineLapSymbol n (aliasPoint p m) ≠ 0} := by
      ext; simp [W]
    rw [this]
    exact isOpen_biInter_finset fun m _ ↦
      isOpen_ne_fun (differentiable_fineLapSymbol_aliasPoint n m).continuous continuous_const
  set F : (ι → ℂ) → ℂ := fun p ↦ (∏ τ, aliasN n p τ) * aliasNG n p * aliasPi n p with hF
  have hFc : ContinuousOn F W := fun p hp ↦ by
    have hN : ∀ τ, DifferentiableAt ℂ (fun q ↦ aliasN n q τ) p :=
      differentiableAt_aliasN (n := n) hp
    have hG := differentiableAt_aliasNG (n := n) hp
    have hPi := differentiableAt_aliasPi (n := n) hp
    have hd : DifferentiableAt ℂ F p := by simp only [hF]; fun_prop
    exact hd.continuousAt.continuousWithinAt
  have hVo := hFc.isOpen_inter_preimage hWo (isOpen_compl_singleton (x := (0 : ℂ)))
  refine ⟨W ∩ F ⁻¹' {0}ᶜ, hVo, fun x hx ↦ ⟨fun m hm ↦ (fineLapSymbol_aliasPoint_pos hx hm).ne', ?_⟩,
    fun m hm μ ν ↦ DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun p hp ↦ ?_) hVo⟩
  · exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.2 fun τ _ ↦
      aliasN_ofReal_ne_zero (NeZero.ne n) hx τ) (aliasNG_ofReal_ne_zero (NeZero.ne n) hx))
      (aliasPi_ofReal_ne_zero (NeZero.ne n) hx)
  · obtain ⟨hD, hF0⟩ := hp
    have hF0 : F p ≠ 0 := hF0
    have hN : ∀ τ, aliasN n p τ ≠ 0 := fun τ ↦
      prod_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hF0)) τ (mem_univ τ)
    exact (differentiableAt_lineLandauSymbol hD hN
      (right_ne_zero_of_mul (left_ne_zero_of_mul hF0)) (right_ne_zero_of_mul hF0)
      (fun hm0 ↦ hD m (mem_erase.2 ⟨hm0, hm⟩)) μ ν).differentiableWithinAt

/-- **Removal of the zero-momentum singularity** (QED3 `31a47c5`, Proposition
`prop:zero-alias-regularization`, L4783–4788; matrix form, every `n`): the matrices
`h(p, m) = lineLandauSymbol n p m`, `m ∈ blockOffsets n`, are analytic on an open neighbourhood
of the real cube `[-π, π]^ι` in `ℂ^ι`; on the nonzero real points of the cube they are the
coefficients `U(-q_m) V(-q_{m,μ}) Λ_{μν} / D(q_m) + d_μ(q_m) U(-q_m) ω_ν / D(q_m)²` of the
Fourier solution (`lineLandauMinimizer_one_planeWave_eq_candidate`); at `p = 0`, `h(0, 0) = 1`
and `h(0, m) = 0` for `m ≠ 0`, i.e. `f(0) = a`, `f(2π m) = 0`. -/
theorem lineLandauSymbol_zero_alias_regularization :
    (∃ V : Set (ι → ℂ), IsOpen V ∧ (∀ x : ι → ℝ, (∀ σ, |x σ| ≤ π) → (fun σ ↦ (x σ : ℂ)) ∈ V) ∧
      ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ ν,
        AnalyticOnNhd ℂ (fun p ↦ lineLandauSymbol n p m μ ν) V) ∧
    (∀ x : ι → ℝ, (∀ σ, |x σ| ≤ π) → x ≠ 0 → ∀ (m : ι → ℤ) (μ ν : ι),
      lineLandauSymbol n (fun σ ↦ (x σ : ℂ)) m μ ν =
        boxMeanSymbol n (-aliasPoint (fun σ ↦ (x σ : ℂ)) m) *
            pathMeanSymbol n (-aliasPoint (fun σ ↦ (x σ : ℂ)) m μ) *
              lineFormSymbol n (fun σ ↦ (x σ : ℂ)) μ ν /
                fineLapSymbol n (aliasPoint (fun σ ↦ (x σ : ℂ)) m) +
          fineDiffSymbol n (aliasPoint (fun σ ↦ (x σ : ℂ)) m μ) *
            boxMeanSymbol n (-aliasPoint (fun σ ↦ (x σ : ℂ)) m) *
              lineGaugeSymbol n (fun σ ↦ (x σ : ℂ)) ν /
                fineLapSymbol n (aliasPoint (fun σ ↦ (x σ : ℂ)) m) ^ 2) ∧
    (∀ μ ν : ι, lineLandauSymbol n 0 0 μ ν = if μ = ν then 1 else 0) ∧
    ∀ m : ι → ℤ, m ≠ 0 → ∀ μ ν : ι, lineLandauSymbol n 0 m μ ν = 0 :=
  ⟨exists_isOpen_analyticOnNhd_lineLandauSymbol,
    fun x hx hx0 m μ ν ↦ lineLandauSymbol_eq _
      (fineLapSymbol_ofReal_pos_of_ne_zero (NeZero.ne n) hx hx0).ne'
      (aliasN_ofReal_ne_zero (NeZero.ne n) hx) (aliasNG_ofReal_ne_zero (NeZero.ne n) hx)
      (aliasPi_ofReal_ne_zero (NeZero.ne n) hx) m μ ν,
    fun μ ν ↦ by rw [lineLandauSymbol_zero]; simp,
    fun m hm μ ν ↦ by rw [lineLandauSymbol_zero]; simp [hm]⟩

end ZeroAlias

/-! ### The uniform analytic neighbourhood -/

section UniformStrip

/-- **The alias estimates** (QED3 `31a47c5`, eq. `photon-alias-estimates`, L4907–4911; odd
block side `n` and `d = #ι ≤ 3`, as in the source): on `|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4`,
`Re D(q_m) ≥ |m|²` for `m ≠ 0` and `|u(q_{m,μ})| ≤ C ⟨m_μ⟩⁻¹`, `C` independent of `n`. -/
theorem alias_estimates_of_odd (hd : Fintype.card ι ≤ 3) :
    ∃ C : ℝ, ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
      (∀ m ∈ nonzeroAliases (ι := ι) n,
        ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) ∧
      ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ,
        ‖lineMeanSymbol n (aliasPoint p m μ)‖ ≤ C / max 1 |(m μ : ℝ)| := by
  obtain ⟨Cu, _Cd, B, -, -, -, h⟩ := exists_rectangle_bounds_of_odd ι hd
  exact ⟨Cu, fun n hn p hp hpi ↦
    (h n hn p (fun τ ↦ (hp τ).le) (fun τ ↦ (hpi τ).le)).imp_right fun h' ↦ h'.1⟩

variable (ι) in
/-- **A common bound** of `N_μ, N_G, Π` on the rectangle `|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4`,
independent of the odd block side `n` (`d = #ι ≤ 3`; `exists_rectangle_bounds_of_odd`). -/
theorem exists_common_bound_of_odd (hd : Fintype.card ι ≤ 3) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B := by
  obtain ⟨_Cu, _Cd, B₀, -, -, hB₀, hrect⟩ := exists_rectangle_bounds_of_odd ι hd
  refine ⟨B₀ + 1, by linarith, fun n hn p hp hpi ↦ ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hN, hG, hP⟩ :=
    hrect n hn p (fun τ ↦ (hp τ).le) (fun τ ↦ (hpi τ).le)
  exact ⟨fun μ ↦ (hN μ).trans (by linarith), hG.trans (by linarith), hP.trans (by linarith)⟩

/-- **The uniform analytic neighbourhood of a common bound** (the proof of QED3 `31a47c5`,
Proposition `prop:uniform-analytic-alias-bounds`, L4899–4984; odd block side `n`, `d = #ι ≤ 3`):
for every common bound `B ≥ 1` of `N_μ, N_G, Π` on the rectangle `|Re p_μ| < 5π/4`,
`|Im p_μ| < 1/4`, with `κ = sin (5π/8) / (5π/8)` and `c = κ^{(2d + 2) d}`, at every `p` of the
strip `|Re p_μ| < 5π/4 - 1/4`, `|Im p_μ| < c / (16 B)`: `|N_μ|, |N_G|, |Π| ≥ c / 2` and every
`q ↦ h_{μν}(q, m)`, `m ∈ blockOffsets n`, is analytic at `p`. -/
theorem uniform_analytic_alias_bounds_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {n : ℕ} (hn : Odd n) {p : ι → ℂ} (hpr : ∀ τ, |(p τ).re| < 5 * π / 4 - 1 / 4)
    (hpi : ∀ τ, |(p τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) :
    (∀ μ, (Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasN n p μ‖) ∧
      (Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasNG n p‖ ∧
      (Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasPi n p‖ ∧
      ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ ν,
        AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) p := by
  obtain ⟨_Cu, _Cd, _B, -, -, -, hrect⟩ := exists_rectangle_bounds_of_odd ι hd
  have hθ : (0 : ℝ) < 5 * π / 8 := by positivity
  have hθπ : 5 * π / 8 ≤ π := by linarith [Real.pi_pos]
  set κ : ℝ := Real.sin (5 * π / 8) / (5 * π / 8) with hκ
  set c : ℝ := κ ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) with hc
  have hκ0 : 0 < κ := div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hθ]; exact Real.sin_le hθ.le
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hn0 : n ≠ 0 := hn.pos.ne'
  -- the open rectangle `|Re q| < 5π/4`, `|Im q| < 1/4`
  have hbox : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < 1 / 4) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ μ, ‖aliasN n q μ‖ ≤ B) ∧ ‖aliasNG n q‖ ≤ B ∧ ‖aliasPi n q‖ ≤ B := by
    intro q hq
    obtain ⟨hD, -⟩ := hrect n hn q (fun τ ↦ (hq τ).1.le) (fun τ ↦ (hq τ).2.le)
    refine ⟨fun m hm h0 ↦ ?_, hB n hn q (fun τ ↦ (hq τ).1) (fun τ ↦ (hq τ).2)⟩
    have h1 := hD m hm
    rw [h0, Complex.zero_re] at h1
    linarith [one_le_sum_sq (Finset.mem_erase.1 hm).1]
  -- the real lower bounds `N_μ ≥ κ^{2d+2}`, `N_G ≥ κ^{2d}`, `Π ≥ κ^{(2d+2)d}` on `|x| < 5π/4`
  have hreal : ∀ k, k ≤ (2 * Fintype.card ι + 2) * Fintype.card ι → ∀ z : ℂ,
      ((κ : ℝ) : ℂ) ^ k ≤ z → c ≤ ‖z‖ := by
    intro k hk z hz
    have h1 : κ ^ k ≤ z.re := by
      have := (Complex.le_def.1 hz).1
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at this
    calc c ≤ κ ^ k := pow_le_pow_of_le_one hκ0.le hκ1 hk
      _ ≤ z.re := h1
      _ ≤ ‖z‖ := Complex.re_le_norm z
  have hx : ∀ x : ι → ℝ, (∀ τ, |x τ| < 5 * π / 4 - 1 / 4) →
      (∀ τ, |x τ| < 2 * π) ∧ ∀ σ, κ ≤ ‖lineMeanSymbol n (x σ)‖ := fun x hx ↦
    ⟨fun τ ↦ by linarith [hx τ, Real.pi_pos],
      fun σ ↦ sin_div_le_norm_lineMeanSymbol hn0 hθ hθπ (by linarith [hx σ])⟩
  -- Schwarz's lemma along the imaginary directions, `g = c / (16 B)`
  have hlow : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 - 1 / 4) →
      (∀ τ, |(q τ).im| < c / (16 * B)) →
      (∀ μ, c / 2 ≤ ‖aliasN n q μ‖) ∧ c / 2 ≤ ‖aliasNG n q‖ ∧ c / 2 ≤ ‖aliasPi n q‖ := by
    intro q hqr hqi
    have hqi' : ∀ τ, |(q τ).im| < c * (1 / 4) / (4 * B) := fun τ ↦ (hqi τ).trans_eq (by ring)
    refine ⟨fun μ ↦ ?_, ?_, ?_⟩
    · exact half_le_norm_of_le_norm_re (W := 5 * π / 4) (h := 1 / 4) (by norm_num) hc0
        (fun q hq ↦ differentiableAt_aliasN (hbox q hq).1 μ) (fun q hq ↦ (hbox q hq).2.1 μ)
        (fun x hx' ↦ hreal _ (Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.2 ⟨μ⟩)) _
          (pow_le_aliasN (hx x hx').1 hκ0.le (hx x hx').2 μ)) hqr hqi'
    · exact half_le_norm_of_le_norm_re (W := 5 * π / 4) (h := 1 / 4) (by norm_num) hc0
        (fun q hq ↦ differentiableAt_aliasNG (hbox q hq).1) (fun q hq ↦ (hbox q hq).2.2.1)
        (fun x hx' ↦ hreal _ (by nlinarith) _
          (pow_le_aliasNG (hx x hx').1 hκ0.le (hx x hx').2)) hqr hqi'
    · exact half_le_norm_of_le_norm_re (W := 5 * π / 4) (h := 1 / 4) (by norm_num) hc0
        (fun q hq ↦ differentiableAt_aliasPi (hbox q hq).1) (fun q hq ↦ (hbox q hq).2.2.2)
        (fun x hx' ↦ hreal _ le_rfl _ (pow_le_aliasPi (hx x hx').1 hκ0.le (hx x hx').2))
        hqr hqi'
  obtain ⟨hN, hG, hP⟩ := hlow p hpr hpi
  refine ⟨hN, hG, hP, fun m hm μ ν ↦ ?_⟩
  -- analyticity on the open strip
  have hg : c / (16 * B) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hSo : IsOpen {q : ι → ℂ | ∀ τ, |(q τ).re| < 5 * π / 4 - 1 / 4 ∧
      |(q τ).im| < c / (16 * B)} := by
    have e : {q : ι → ℂ | ∀ τ, |(q τ).re| < 5 * π / 4 - 1 / 4 ∧ |(q τ).im| < c / (16 * B)} =
        ⋂ τ, ({q : ι → ℂ | |(q τ).re| < 5 * π / 4 - 1 / 4} ∩
          {q : ι → ℂ | |(q τ).im| < c / (16 * B)}) := by
      ext q; simp
    rw [e]
    exact isOpen_iInter_of_finite fun τ ↦
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply τ)))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply τ)))
        continuous_const)
  have hpS : p ∈ {q : ι → ℂ | ∀ τ, |(q τ).re| < 5 * π / 4 - 1 / 4 ∧
      |(q τ).im| < c / (16 * B)} := fun τ ↦ ⟨hpr τ, hpi τ⟩
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun q hq ↦ ?_) hSo p hpS
  have hq : ∀ τ, |(q τ).re| < 5 * π / 4 - 1 / 4 ∧ |(q τ).im| < c / (16 * B) := hq
  have hq' : ∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < 1 / 4 := fun τ ↦
    ⟨by linarith [(hq τ).1], by linarith [(hq τ).2]⟩
  obtain ⟨hNq, hGq, hPq⟩ := hlow q (fun τ ↦ (hq τ).1) (fun τ ↦ (hq τ).2)
  have hcn : ∀ z : ℂ, c / 2 ≤ ‖z‖ → z ≠ 0 := fun z hz h0 ↦ by
    rw [h0, norm_zero] at hz; linarith
  exact (differentiableAt_lineLandauSymbol (hbox q hq').1 (fun τ ↦ hcn _ (hNq τ))
    (hcn _ hGq) (hcn _ hPq) (fun hm0 ↦ (hbox q hq').1 m (Finset.mem_erase.2 ⟨hm0, hm⟩))
    μ ν).differentiableWithinAt

/-- **Uniform analytic neighbourhood** (QED3 `31a47c5`, Proposition
`prop:uniform-analytic-alias-bounds`, L4888–4897, with the constants of its proof, L4899–4984;
odd block side `n` and `d = #ι ≤ 3`, as in the source): with `κ = sin (5π/8) / (5π/8)` and
`c = κ^{(2d + 2) d}` (`κ²⁴` at `d = 3`) there is `B > 0`, independent of `n`, bounding `N_μ`,
`N_G`, `Π` on the rectangle `|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4`, such that on the strip
`|Re p_μ| < 5π/4 - 1/4`, `|Im p_μ| < g = c / (16 B)`: `|N_μ|, |N_G|, |Π| ≥ c / 2` (their
reciprocals are bounded by `2 / c`, independently of `n`), and every entry
`p ↦ h_{μν}(p, m) = lineLandauSymbol n p m μ ν`, `m ∈ blockOffsets n`, is analytic. For odd `n`
the native `N_μ, N_G, Π` are the printed ones (`U(-q) = U(q)`, `u(-s) = u(s)`,
`boxMeanSymbol_neg_of_odd`, `lineMeanSymbol_neg_of_odd`). -/
theorem uniform_analytic_alias_bounds (hd : Fintype.card ι ≤ 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, Odd n →
      (∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) → (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B) ∧
      ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4 - 1 / 4) →
        (∀ τ, |(p τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
          ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) →
        (∀ μ, (Real.sin (5 * π / 8) / (5 * π / 8)) ^
          ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasN n p μ‖) ∧
        (Real.sin (5 * π / 8) / (5 * π / 8)) ^
          ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasNG n p‖ ∧
        (Real.sin (5 * π / 8) / (5 * π / 8)) ^
          ((2 * Fintype.card ι + 2) * Fintype.card ι) / 2 ≤ ‖aliasPi n p‖ ∧
        ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ ν,
          AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) p := by
  obtain ⟨B, hB1, hB⟩ := exists_common_bound_of_odd ι hd
  exact ⟨B, by linarith, fun n hn ↦ ⟨fun p hp hpi ↦ hB n hn p hp hpi,
    fun p hpr hpi ↦ uniform_analytic_alias_bounds_of_bound hd hB1 hB hn hpr hpi⟩⟩

/-- **Uniform summability on the strip of a common bound** (the proof of QED3 `31a47c5`,
Proposition `prop:reconstruction-summability`, L5011–5079, for every `0 ≤ α < 1`; odd block side
`n`, `d = #ι ≤ 3`): for every common bound `B ≥ 1` of `N_μ, N_G, Π` on the rectangle
`|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4` there is `S`, independent of `n`, with
`∑_m |h_{μν}(p, m)| max {1, |d_l(q_m)|, |d_l(q_m)| |q_m|_1^α} ≤ S` for all `μ, ν, l` at every `p`
of the strip of `uniform_analytic_alias_bounds_of_bound`. The summands with `m ≠ 0` are bounded by
`norm_lineLandauSymbol_mul_max_le` (eq. `photon-h-alias-bound`, `norm_lineLandauSymbol_le_inv_mul`)
and summed by `sum_prod_max_one_abs_rpow_le`. -/
theorem reconstruction_summability_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ S : ℝ, ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4 - 1 / 4) →
      (∀ τ, |(p τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) → ∀ μ ν l : ι,
        ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ *
          max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
            (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) ≤ S := by
  obtain ⟨Cu, Cd, B₀, hCu, hCd, hB₀, hrect⟩ := exists_rectangle_bounds_of_odd ι hd
  have hθ : (0 : ℝ) < 5 * π / 8 := by positivity
  set κ : ℝ := Real.sin (5 * π / 8) / (5 * π / 8) with hκ
  set c : ℝ := κ ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) with hc
  have hκ0 : 0 < κ := div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hθ]; exact Real.sin_le hθ.le
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hg : c / (16 * B) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set c' : ℝ := c / 2 with hc'
  have hc'0 : 0 < c' := by positivity
  set Bm : ℝ := max B B₀ with hBm_def
  have hBm : 0 ≤ Bm := hB₀.trans (le_max_right _ _)
  set BU : ℝ := Cu ^ Fintype.card ι with hBU_def
  have hBU : 0 ≤ BU := pow_nonneg hCu _
  set Bρ : ℝ := Real.exp 1 + 1 with hBρ_def
  have hBρ : 0 ≤ Bρ := by positivity
  set Cv : ℝ := Real.exp 1 * Cu with hCv_def
  have hCv : 0 ≤ Cv := mul_nonneg he hCu
  set LΛ : ℝ := Bm / c' + Bρ ^ 2 * BU ^ 2 * Bm ^ Fintype.card ι / c' ^ 3 with hLΛ_def
  set Lω : ℝ := Bρ * Bm * BU ^ 2 * Bm ^ Fintype.card ι / c' ^ 3 with hLω_def
  have hLΛ : 0 ≤ LΛ := by positivity
  have hLω : 0 ≤ Lω := by positivity
  set L : ℝ := LΛ + Lω with hL_def
  have hL : 0 ≤ L := add_nonneg hLΛ hLω
  set H0 : ℝ := BU * Cv / c' + Cd * Bρ * BU ^ 3 * (Bm + Cu ^ 2 * Bm * Bm) * Bm ^ Fintype.card ι /
    c' ^ 4 with hH0_def
  have hH0 : 0 ≤ H0 := by positivity
  set A : ℝ := Cu ^ Fintype.card ι * Cv * L / 1 + Cd * Cu ^ Fintype.card ι * L / 1 ^ 2 with hA_def
  have hA : 0 ≤ A := by positivity
  set K : ℝ := 1 + Cd + Cd * (Fintype.card ι * (5 * π / 4 + 1 + 2 * π)) ^ α with hK_def
  have hK : 0 ≤ K := by positivity
  set b : ℝ := 1 + 2 / (Fintype.card ι + 1 : ℝ) * ((1 - α) / 2) with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / (Fintype.card ι + 1 : ℝ) * ((1 - α) / 2) :=
      mul_pos (by positivity) (by linarith)
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have hT : 0 ≤ T := tsum_nonneg fun k ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨H0 * K + A * K * T ^ Fintype.card ι, fun n hn p hpr hpi μ ν l ↦ ?_⟩
  have hn0 : n ≠ 0 := hn.pos.ne'
  obtain ⟨hNl, hGl, hPl, -⟩ := uniform_analytic_alias_bounds_of_bound hd hB1 hB hn hpr hpi
  have hpr' : ∀ τ, |(p τ).re| ≤ 5 * π / 4 := fun τ ↦ by linarith [hpr τ]
  have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 16 := fun τ ↦ (hpi τ).le.trans hg
  have hpi1 : ∀ τ, |(p τ).im| ≤ 1 := fun τ ↦ (hpi' τ).trans (by norm_num)
  have hpi2 : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi' τ).trans (by norm_num)
  obtain ⟨hD, hu, hu', hdd, hX, hY, hD0, -, -, -⟩ :=
    hrect n hn p hpr' fun τ ↦ (hpi' τ).trans (by norm_num)
  obtain ⟨hNB, -, -⟩ := hB n hn p (fun τ ↦ by linarith [hpr τ]) fun τ ↦ by linarith [hpi' τ]
  have hN : ∀ τ, c' ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ Bm := fun τ ↦
    ⟨hNl τ, (hNB τ).trans (le_max_left _ _)⟩
  have hDn : ‖fineLapSymbol n p‖ ≤ Bm := hD0.trans (le_max_right _ _)
  have hXm : ∀ τ, ‖aliasX n p τ‖ ≤ Bm := fun τ ↦ (hX τ).trans (le_max_right _ _)
  have hYm : ‖aliasY n p‖ ≤ Bm := hY.trans (le_max_right _ _)
  have h0 := zero_mem_blockOffsets (ι := ι) hn0
  have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
    fun s hs ↦ Real.exp_le_exp.2 (by linarith)
  have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
    simpa [aliasPoint_zero] using hu 0 h0 τ
  have hu0' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Cu := fun τ ↦ by
    simpa [aliasPoint_zero] using hu' 0 h0 τ
  have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
    simpa [aliasPoint_zero] using hdd 0 h0 τ
  have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
    simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
      (fun σ ↦ by simpa using hu0 σ)
  have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ BU := by
    simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
      (fun σ ↦ by simpa using hu0' σ)
  have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
    (norm_pathMeanSymbol_neg_le hn0 (p τ)).trans
      (mul_le_mul (hexp _ (hpi2 τ)) (hu0' τ) (norm_nonneg _) he)
  have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
    intro τ
    have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi2 τ])
    refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
      (norm_coarseDiffSymbol_le _).trans ?_⟩
    rw [Complex.neg_im, abs_neg]
    linarith
  have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
    (norm_lineFormSymbol_le hc'0 hBρ hN hPl hDn hU0 hU0' hρ μ ν).trans
      (le_add_of_nonneg_right hLω)
  have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
    (norm_lineGaugeSymbol_le hc'0 hBρ hN hGl hPl hDn hU0 hU0' (fun τ ↦ (hρ τ).2) ν).trans
      (le_add_of_nonneg_left hLΛ)
  have hz : ‖lineLandauSymbol n p 0 μ ν‖ ≤ H0 :=
    norm_lineLandauSymbol_zero_le hc'0 hBU hCv hCd hBρ hN hGl hPl hDn hXm hYm hU0 hU0' hV0 hd0
      (fun τ ↦ (hρ τ).2) hu0 hu0' μ ν
  have hV : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)| := fun m hmb σ ↦ by
    rw [hCv_def, mul_div_assoc]
    exact (norm_pathMeanSymbol_neg_le hn0 _).trans (mul_le_mul
      (hexp _ (by rw [aliasPoint_im]; exact hpi2 σ)) (hu' m hmb σ) (norm_nonneg _) he)
  -- the nonzero aliases
  have hmb : ∀ m ∈ (blockOffsets (ι := ι) n).erase 0, ‖lineLandauSymbol n p m μ ν‖ *
      max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
        (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) ≤
      A * K * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := fun m hm ↦ by
    obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
    exact norm_lineLandauSymbol_mul_max_le hm0 hCu hCv hCd one_pos hL (by positivity)
      zero_le_one hα0 hα1.le hpr' hpi1 (hu' m hmb) (hV m hmb) (hdd m hmb)
      (by rw [one_mul]; exact hD m hm) hΛ hω
  -- the zero alias
  have hx0 : ‖fineDiffSymbol n (aliasPoint p 0 l)‖ ≤ Cd * 1 := by
    rw [aliasPoint_zero, mul_one]; exact hd0 l
  have hy0 : ∑ j, ‖aliasPoint p 0 j‖ ≤ Fintype.card ι * (5 * π / 4 + 1 + 2 * π) * 1 :=
    (sum_norm_aliasPoint_le (m := 0) hpr' hpi1 le_rfl fun j ↦ by simp).trans_eq
      (mul_assoc _ _ _).symm
  have hw0 := max_max_mul_rpow_le (norm_nonneg _) (sum_nonneg fun j _ ↦ norm_nonneg _) le_rfl hα0
    hx0 hy0
  rw [Real.one_rpow, mul_one] at hw0
  have hwt0 : 0 ≤ max (max 1 ‖fineDiffSymbol n (aliasPoint p 0 l)‖)
      (‖fineDiffSymbol n (aliasPoint p 0 l)‖ * (∑ j, ‖aliasPoint p 0 j‖) ^ α) :=
    (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  rw [← Finset.add_sum_erase _ _ h0]
  refine add_le_add (mul_le_mul hz hw0 hwt0 hH0) ((sum_le_sum hmb).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_prod_max_one_abs_rpow_le hb _) (mul_nonneg hA hK)

/-- **Uniform summability** (QED3 `31a47c5`, Proposition `prop:reconstruction-summability`,
L4996–5009; odd block side `n` and `d = #ι ≤ 3`, as in the source): there is a common bound
`B > 0` of `N_μ, N_G, Π` on the rectangle `|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4`, so that the strip
`|Re p_μ| < 5π/4 - 1/4`, `|Im p_μ| < g = c / (16 B)` is the strip of
`prop:uniform-analytic-alias-bounds` (`uniform_analytic_alias_bounds_of_bound`), such that for
every `0 < α < 1` there is `S_α`, independent of `n`, with
`∑_m |h_{μν}(p, m)| max {1, |d_λ(q_m)|, |d_λ(q_m)| |q_m|_1^α} ≤ S_α` for every `μ, ν, λ` and every
`p` of that strip, the sum over the Fourier range `m ∈ blockOffsets n`. -/
theorem reconstruction_summability (hd : Fintype.card ι ≤ 3) :
    ∃ B : ℝ, 0 < B ∧
      (∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
        (∀ τ, |(p τ).im| < 1 / 4) →
          (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ S : ℝ, ∀ n : ℕ, Odd n → ∀ p : ι → ℂ,
        (∀ τ, |(p τ).re| < 5 * π / 4 - 1 / 4) →
        (∀ τ, |(p τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
          ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) → ∀ μ ν l : ι,
          ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ *
            max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
              (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) ≤ S := by
  obtain ⟨B, hB1, hB⟩ := exists_common_bound_of_odd ι hd
  exact ⟨B, by linarith, hB, fun α hα0 hα1 ↦
    reconstruction_summability_of_bound hd hB1 hB hα0.le hα1⟩

end UniformStrip

/-! ### Uniform locality of the reconstruction -/

section Locality

omit [LinearOrder ι] in
/-- **The physical distance from a unit site exceeds the block distance by at most one**:
`d(y, z') ≤ |⌊y⌋ - z'| + 1`, `d(y, z') = |y - c(z')|_∞ / n` the periodic sup distance of the fine
site `y` from the unit site `z'` (the centre `c(z')` of its block), in units of the unit
lattice. -/
theorem torusSupDist_torusBlockCenter_div_le {n N : ℕ} [NeZero n] [NeZero N]
    (y : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    (torusSupDist y (torusBlockCenter n N z') : ℝ) / n ≤
      ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖ + 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [div_le_iff₀ hn0]
  have hB : 0 ≤ (‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖ + 1) * n := by positivity
  refine (Nat.cast_le.2 (torusSupDist_le_iff.2 fun σ ↦ Nat.le_floor ?_)).trans (Nat.floor_le hB)
  have h := natAbs_valMinAbs_sub_le_mul_torusBlockIndex y (torusBlockCenter n N z') σ
  rw [torusBlockIndex_torusBlockCenter] at h
  have h' := h.trans (Nat.add_le_add_left (Nat.sub_le n 1) _)
  have hσ : ((torusBlockIndex n N y σ - z' σ).valMinAbs.natAbs : ℝ) ≤
      ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖ := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
    exact norm_le_pi_norm (fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs) σ
  have h'' : ((y σ - torusBlockCenter n N z' σ).valMinAbs.natAbs : ℝ) ≤
      n * ((torusBlockIndex n N y σ - z' σ).valMinAbs.natAbs : ℝ) + n := by exact_mod_cast h'
  linarith [mul_le_mul_of_nonneg_left hσ hn0.le]

omit [LinearOrder ι] in
/-- The block-distance decay `e^{-γ' |⌊y⌋ - z'|}` is at most `e^γ e^{-γ d(y, z')}` for
`0 ≤ γ ≤ γ'`. -/
theorem exp_neg_mul_norm_valMinAbs_torusBlockIndex_sub_le {n N : ℕ} [NeZero n] [NeZero N]
    {γ γ' : ℝ} (hγ : 0 ≤ γ) (hγγ' : γ ≤ γ') (y : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    Real.exp (-(γ' * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) ≤
      Real.exp γ * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (torusSupDist_torusBlockCenter_div_le y z') hγ
  have h2 := mul_le_mul_of_nonneg_right hγγ'
    (norm_nonneg fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs)
  linarith

omit [LinearOrder ι] in
/-- Moving the fine site by at most one unit changes `e^{-γ d(·, c)}` by at most `e^γ`. -/
theorem exp_neg_mul_torusSupDist_div_le {M n : ℕ} {γ : ℝ} (hn : 0 < n) (hγ : 0 ≤ γ)
    {x x' c : ι → ZMod M} (hx : torusSupDist x x' ≤ n) :
    Real.exp (-(γ * ((torusSupDist x' c : ℝ) / n))) ≤
      Real.exp γ * Real.exp (-(γ * ((torusSupDist x c : ℝ) / n))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ht : (torusSupDist x c : ℝ) ≤ torusSupDist x x' + torusSupDist x' c := by
    exact_mod_cast torusSupDist_triangle x x' c
  have hx' : (torusSupDist x x' : ℝ) ≤ n := by exact_mod_cast hx
  have h : (torusSupDist x c : ℝ) / n ≤ 1 + (torusSupDist x' c : ℝ) / n := by
    rw [div_le_iff₀ hn0, add_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h hγ]

/-- **Kernel bound in the physical normalisation**: from `|x| ≤ C n⁻¹ e` and `e ≤ F D`,
`|n x| ≤ F |C| D`. -/
theorem abs_mul_le_abs_mul_of_le_inv {n x C e F D : ℝ} (hn : 0 < n) (hx : |x| ≤ C * n⁻¹ * e)
    (he : 0 ≤ e) (heE : e ≤ F * D) : |n * x| ≤ F * |C| * D := by
  rw [abs_mul, abs_of_pos hn]
  calc n * |x| ≤ n * (C * n⁻¹ * e) := mul_le_mul_of_nonneg_left hx hn.le
    _ = C * e := by field_simp
    _ ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self C) he
    _ ≤ |C| * (F * D) := mul_le_mul_of_nonneg_left heE (abs_nonneg C)
    _ = F * |C| * D := by ring

/-- **Hölder quotient of a far pair**: if `|a| ≤ A`, `|b| ≤ B`, `0 < t ≤ 1`, `1 < K t` and
`α ≤ 1`, then `|a - b| / t^α ≤ K (A + B)`. -/
theorem abs_sub_div_rpow_le_of_one_lt_mul {a b A B K t α : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hKt : 1 < K * t) (hα1 : α ≤ 1) :
    |a - b| / t ^ α ≤ K * (A + B) := by
  have htα : t ≤ t ^ α := by simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hα1
  have htα0 : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  have hAB : |a - b| ≤ A + B := by
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    rw [abs_le]
    constructor <;> linarith
  have h0 : 0 ≤ A + B := (abs_nonneg _).trans hAB
  have hK : 0 ≤ K := by
    by_contra h
    nlinarith
  rw [div_le_iff₀ htα0]
  calc |a - b| ≤ A + B := hAB
    _ ≤ (K * t) * (A + B) := le_mul_of_one_le_left h0 hKt.le
    _ ≤ (K * t ^ α) * (A + B) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htα hK) h0
    _ = K * (A + B) * t ^ α := by ring

/-- **Hölder quotient of a near pair**: from `|X - Y| ≤ C n⁻¹ u^α e` with `0 ≤ u ≤ K t`,
`1 ≤ K`, `0 < t`, `0 ≤ α ≤ 1` and `0 ≤ e ≤ F D`, `|n X - n Y| / t^α ≤ |C| K F D`. -/
theorem abs_mul_sub_mul_div_rpow_le {n X Y C u e F D K t α : ℝ} (hn : 0 < n)
    (hXY : |X - Y| ≤ C * n⁻¹ * u ^ α * e) (hu0 : 0 ≤ u) (huK : u ≤ K * t) (hK : 1 ≤ K)
    (ht : 0 < t) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e) (heE : e ≤ F * D) :
    |n * X - n * Y| / t ^ α ≤ |C| * K * F * D := by
  have htα0 : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have huα : 0 ≤ u ^ α := Real.rpow_nonneg hu0 α
  have hu : u ^ α ≤ K * t ^ α :=
    calc u ^ α ≤ (K * t) ^ α := Real.rpow_le_rpow hu0 huK hα0
      _ = K ^ α * t ^ α := Real.mul_rpow (by linarith) ht.le
      _ ≤ K * t ^ α := mul_le_mul_of_nonneg_right
          (by simpa using Real.rpow_le_rpow_of_exponent_le hK hα1) htα0.le
  rw [div_le_iff₀ htα0, ← mul_sub, abs_mul, abs_of_pos hn]
  have hC := abs_nonneg C
  have h1 : C * u ^ α ≤ |C| * (K * t ^ α) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) huα).trans (mul_le_mul_of_nonneg_left hu hC)
  have h2 : 0 ≤ |C| * (K * t ^ α) := mul_nonneg hC (mul_nonneg (by linarith) htα0.le)
  calc n * |X - Y| ≤ n * (C * n⁻¹ * u ^ α * e) := mul_le_mul_of_nonneg_left hXY hn.le
    _ = C * u ^ α * e := by field_simp
    _ ≤ |C| * (K * t ^ α) * (F * D) := mul_le_mul h1 heE he h2
    _ = |C| * K * F * D * t ^ α := by ring

/-- **Uniform locality of the reconstruction at every smaller rate**: the bounds of
`photon_reconstruction_locality` hold for every rate `0 < γ ≤ γ₀`. -/
theorem photon_reconstruction_locality_of_le :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ,
      ∀ (n N : ℕ) [NeZero n] [NeZero N] (z' : ι → ZMod N) (ν μ : ι) (y : ι → ZMod (n * N)),
        |(n : ℝ) * (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
          C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) ∧
        (∀ β : ι, |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| ≤
          C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n)))) ∧
        ∀ (y' : ι → ZMod (n * N)) (β : ι), 0 < torusSupDist y y' → torusSupDist y y' ≤ n →
          |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y' + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y', μ⟩)) -
            (n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| /
              ((torusSupDist y y' : ℝ) / n) ^ α ≤
            C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) := by
  obtain ⟨C₁, γ₁, hγ₁, h₁⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, h₂⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨γ₃, hγ₃, h₃⟩ := exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le_forall (ι := ι)
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ0 hγ α hα0 hα1 ↦ ?_⟩
  have hg₁ : γ ≤ γ₁ := hγ.trans (min_le_left _ _)
  have hg₂ : γ ≤ γ₂ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ : γ ≤ γ₃ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C₃, h₃⟩ := h₃ α hα0.le hα1
  have hK1 : (1 : ℝ) ≤ Fintype.card ι + 1 := by
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hcK : (Fintype.card ι : ℝ) ≤ Fintype.card ι + 1 := by linarith
  generalize (Fintype.card ι : ℝ) + 1 = K at hK1 hcK
  have he := Real.exp_pos γ
  have hP₁ : 0 ≤ Real.exp γ * |C₁| := mul_nonneg he.le (abs_nonneg _)
  have hP₂ : 0 ≤ Real.exp γ * |C₂| := mul_nonneg he.le (abs_nonneg _)
  have hP₃ : 0 ≤ |C₃| * K * Real.exp γ :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) he.le
  have hP₄ : 0 ≤ K * (Real.exp γ * |C₂| * Real.exp γ + Real.exp γ * |C₂|) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hP₂ he.le) hP₂)
  refine ⟨Real.exp γ * |C₁| + Real.exp γ * |C₂| + |C₃| * K * Real.exp γ +
    K * (Real.exp γ * |C₂| * Real.exp γ + Real.exp γ * |C₂|),
    fun n N _ _ z' ν μ y ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have c₂ : ∀ (x : ι → ZMod (n * N)) (β : ι),
      |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(x + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨x, μ⟩))| ≤
        Real.exp γ * |C₂| *
          Real.exp (-(γ * ((torusSupDist x (torusBlockCenter n N z') : ℝ) / n))) :=
    fun x β ↦ abs_mul_le_abs_mul_of_le_inv hn0 (h₂ n N z' ν x μ β) (Real.exp_pos _).le
      (exp_neg_mul_norm_valMinAbs_torusBlockIndex_sub_le hγ0.le hg₂ x z')
  refine ⟨?_, fun β ↦ ?_, fun y' β hr0 hrn ↦ ?_⟩
  · exact (abs_mul_le_abs_mul_of_le_inv hn0 (h₁ n N z' ν y μ) (Real.exp_pos _).le
      (exp_neg_mul_norm_valMinAbs_torusBlockIndex_sub_le hγ0.le hg₁ y z')).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact (c₂ y β).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  obtain ⟨s, hy', hs⟩ : ∃ s : ι → ℤ, y' = y + (fun σ ↦ (s σ : ZMod (n * N))) ∧
      ∀ σ, |(s σ : ℝ)| ≤ torusSupDist y y' := by
    refine ⟨fun σ ↦ (y' σ - y σ).valMinAbs, funext fun σ ↦ ?_, fun σ ↦ ?_⟩
    · simp [ZMod.coe_valMinAbs]
    · rw [← Int.cast_abs, ← Nat.cast_natAbs, torusSupDist_comm]
      exact_mod_cast natAbs_valMinAbs_le_torusSupDist y' y σ
  have hr0' : (0 : ℝ) < torusSupDist y y' := Nat.cast_pos.2 hr0
  have hrn' : (torusSupDist y y' : ℝ) ≤ n := by exact_mod_cast hrn
  have ht0 : 0 < (torusSupDist y y' : ℝ) / n := div_pos hr0' hn0
  have ht1 : (torusSupDist y y' : ℝ) / n ≤ 1 := (div_le_one hn0).2 hrn'
  have hSK : ∑ σ, |(s σ : ℝ)| ≤ K * torusSupDist y y' :=
    calc ∑ σ, |(s σ : ℝ)| ≤ ∑ _σ : ι, (torusSupDist y y' : ℝ) := sum_le_sum fun σ _ ↦ hs σ
      _ = (Fintype.card ι : ℝ) * torusSupDist y y' := by simp
      _ ≤ K * torusSupDist y y' := mul_le_mul_of_nonneg_right hcK hr0'.le
  by_cases hS : ∑ σ, |(s σ : ℝ)| ≤ n
  · have h := h₃ n N z' ν y s hS μ β
    rw [← hy'] at h
    refine (abs_mul_sub_mul_div_rpow_le hn0 h (by positivity) ?_ hK1 ht0 hα0.le hα1.le
      (Real.exp_pos _).le (exp_neg_mul_norm_valMinAbs_torusBlockIndex_sub_le hγ0.le hg₃ y z')).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hSK hn0.le
  · replace hS := not_le.1 hS
    have hKt : 1 < K * ((torusSupDist y y' : ℝ) / n) := by
      rw [← mul_div_assoc, one_lt_div hn0]
      linarith
    have ha := (c₂ y' β).trans (mul_le_mul_of_nonneg_left
      (exp_neg_mul_torusSupDist_div_le (NeZero.pos n) hγ0.le hrn) hP₂)
    refine (abs_sub_div_rpow_le_of_one_lt_mul ha (c₂ y β) ht0 ht1 hKt hα1.le).trans ?_
    have hD := Real.exp_pos (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n)))
    generalize Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) = D at hD ⊢
    calc K * (Real.exp γ * |C₂| * (Real.exp γ * D) + Real.exp γ * |C₂| * D) =
        K * (Real.exp γ * |C₂| * Real.exp γ + Real.exp γ * |C₂|) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hD.le

/-- **Uniform locality of the reconstruction** (QED3 `31a47c5`, Proposition
`prop:photon-reconstruction-locality`, L4527–4539, eq. `photon-kernel-regularity`; completion
L5180–5255). There is `γ_H > 0` such that for every `0 < α < 1` there is `C_H(α)`, independent of
the block side `n` (the source's `N = L^k`) and of the torus `N` (the source's `ℓ`), with

  `|H(b, b')|, |∂_β H(b, b')|, |δ_α ∂_β H((b, b̃); b')| ≤ C_H(α) e^{-γ_H d(b, b')}`.

`H(b, b') = n H_1(δ_{b'})(b)` is the kernel of the straight-line minimiser
`H_1 = lineLandauMinimizer n N 1` from the unit lattice `(ℤ/N)^ι` to the fine lattice
`(ℤ/nN)^ι` in the source's normalisation (a fine link carries `n⁻¹` times the continuum
`1`-form), `b = (y, μ)` a fine bond, `b' = (z', ν)` a unit bond, `∂_β f(y) = n (f(y + e_β) - f(y))`
the fine difference at mesh `1/n`, and `d(b, b') = |y - c(z')|_∞ / n` the periodic sup distance
of the initial points in unit-lattice units (`c(z')` the centre of the block `z'`, the source's
unit site). The Hölder quotient is taken over parallel fine bonds `b̃ = (y', μ)` with
`0 < d(b, b̃) = |y - y'|_∞ / n ≤ 1`. The rate `γ_H` does not depend on `α`. The proof bounds
the torus kernel directly by the seam decay of its symbol
(`exists_abs_lineLandauMinimizer_one_single_le` and its difference forms), without the covering
kernel `H^∞`; for every dimension and every `n`, not only `n = L^k` with `L ≥ 5` odd. -/
theorem photon_reconstruction_locality :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ,
      ∀ (n N : ℕ) [NeZero n] [NeZero N] (z' : ι → ZMod N) (ν μ : ι) (y : ι → ZMod (n * N)),
        |(n : ℝ) * (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
          C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) ∧
        (∀ β : ι, |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| ≤
          C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n)))) ∧
        ∀ (y' : ι → ZMod (n * N)) (β : ι), 0 < torusSupDist y y' → torusSupDist y y' ≤ n →
          |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y' + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y', μ⟩)) -
            (n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| /
              ((torusSupDist y y' : ℝ) / n) ^ α ≤
            C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) := by
  obtain ⟨γ₀, hγ₀, h⟩ := photon_reconstruction_locality_of_le (ι := ι)
  exact ⟨γ₀, hγ₀, h γ₀ hγ₀ le_rfl⟩

omit [LinearOrder ι] in
/-- The unit-lattice sup distance `|z - z'|_∞` bounds the periodic sup distance `torusSupDist`. -/
theorem torusSupDist_le_norm_valMinAbs {N : ℕ} (z z' : ι → ZMod N) :
    (torusSupDist z z' : ℝ) ≤ ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ := by
  refine (Nat.cast_le.2 (torusSupDist_le_iff.2 fun σ ↦ Nat.le_floor ?_)).trans
    (Nat.floor_le (norm_nonneg _))
  rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
  exact norm_le_pi_norm (fun σ ↦ (z σ - z' σ).valMinAbs) σ

omit [LinearOrder ι] in
/-- The sup-distance decay `e^{-γ |z - z'|_∞}` is at most `e^{-(γ / (d + 1)) d₁(z, z')}`,
`d₁ = torusDist` the periodic `ℓ¹` distance. -/
theorem exp_neg_mul_norm_valMinAbs_le_exp_neg_mul_torusDist {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (z z' : ι → ZMod N) :
    Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) ≤
      Real.exp (-(γ / (Fintype.card ι + 1) * torusDist z z')) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have hd : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hv := norm_nonneg fun σ ↦ (z σ - z' σ).valMinAbs
  have h1 : torusDist z z' ≤ (Fintype.card ι + 1) * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ :=
    calc torusDist z z' = ∑ ν, ((z ν - z' ν).valMinAbs.natAbs : ℝ) := rfl
      _ ≤ ∑ _ν : ι, ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ := sum_le_sum fun ν _ ↦ by
          rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
          exact norm_le_pi_norm (fun σ ↦ (z σ - z' σ).valMinAbs) ν
      _ = Fintype.card ι * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ := by simp
      _ ≤ (Fintype.card ι + 1) * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hv
  calc γ / (Fintype.card ι + 1) * torusDist z z' ≤
      γ / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hγ hd.le)
    _ = γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ := by field_simp

/-- **Row sums of a sup-distance-decaying kernel on the links of the torus**, uniformly in `N`:
if `|K((z, μ), (z', ν))| ≤ C e^{-γ |z - z'|_∞}` then
`∑_{(z', ν)} |K((z, μ), (z', ν))| ≤ d C K_d(γ / (d + 1))`, and the same for column sums. -/
theorem sum_abs_le_of_le_exp_neg_mul_norm_valMinAbs {N : ℕ} [NeZero N] {γ C : ℝ} (hγ : 0 < γ)
    {K : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod N) ι → ℝ}
    (hK : ∀ b b', |K b b'| ≤ C * Real.exp (-(γ * ‖fun σ ↦ (b.site σ - b'.site σ).valMinAbs‖))) :
    (∀ b, ∑ b', |K b b'| ≤ Fintype.card ι * (|C| * ((1 + Real.exp (-(γ / (Fintype.card ι + 1)))) /
        (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι)) ∧
      ∀ b', ∑ b, |K b b'| ≤ Fintype.card ι * (|C| * ((1 + Real.exp (-(γ / (Fintype.card ι + 1)))) /
        (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι) := by
  have hd : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hα : 0 < γ / (Fintype.card ι + 1) := div_pos hγ hd
  have hpt : ∀ b b', |K b b'| ≤
      |C| * Real.exp (-(γ / (Fintype.card ι + 1) * torusDist b.site b'.site)) := fun b b' ↦
    (hK b b').trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_valMinAbs_le_exp_neg_mul_torusDist hγ.le _ _)
        (abs_nonneg C)))
  have hsum : ∀ (x : ι → ZMod N) (f : (ι → ZMod N) → ι → ℝ),
      (∀ y ν, f y ν ≤ |C| * Real.exp (-(γ / (Fintype.card ι + 1) * torusDist x y))) →
      ∑ l : LatticeLink (ι → ZMod N) ι, f l.site l.dir ≤
        Fintype.card ι * (|C| * ((1 + Real.exp (-(γ / (Fintype.card ι + 1)))) /
          (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι) := by
    intro x f hf
    rw [← (LatticeLink.equivProd).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    calc ∑ ν : ι, ∑ y, f ((LatticeLink.equivProd).symm (y, ν)).site
          ((LatticeLink.equivProd).symm (y, ν)).dir ≤
        ∑ _ν : ι, |C| * ∑ y, Real.exp (-(γ / (Fintype.card ι + 1) * torusDist x y)) :=
          sum_le_sum fun ν _ ↦ by rw [mul_sum]; exact sum_le_sum fun y _ ↦ hf y ν
      _ ≤ ∑ _ν : ι, |C| * ((1 + Real.exp (-(γ / (Fintype.card ι + 1)))) /
          (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι :=
          sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_left
            (sum_exp_neg_mul_torusDist_le_one_add_div x hα) (abs_nonneg C)
      _ = _ := by simp
  refine ⟨fun b ↦ hsum b.site (fun y ν ↦ |K b ⟨y, ν⟩|) fun y ν ↦ hpt b ⟨y, ν⟩,
    fun b' ↦ hsum b'.site (fun y ν ↦ |K ⟨y, ν⟩ b'|) fun y ν ↦ ?_⟩
  rw [torusDist_comm]
  exact hpt ⟨y, ν⟩ b'

open Matrix in
open scoped Matrix.Norms.L2Operator in
/-- **Bounds for the induced energy at every smaller rate**: the bounds of
`reconstructed_energy_upper_bound` on the coarse form hold for every rate `0 < γ ≤ γ₀`. -/
theorem induced_energy_locality_of_le :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C C₂ : ℝ,
      ∀ (n N : ℕ) [NeZero n] [NeZero N],
        (∀ (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
          |(n : ℝ) ^ 4 / n ^ Fintype.card ι *
              (lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
            C * Real.exp (-(γ * (torusSupDist z z' : ℝ)))) ∧
        ‖((n : ℝ) ^ 4 / n ^ Fintype.card ι) • lineCoarseForm (ι := ι) n N 1‖ ≤ C₂ ∧
        ∀ A : LatticeLink (ι → ZMod N) ι → ℝ,
          1 / 2 * (((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ P,
            ((n : ℝ) ^ 2 * curl (Pi.single · 1) (lineLandauMinimizer n N 1 A) P) ^ 2) ≤
            1 / 2 * C₂ * ∑ b, A b ^ 2 := by
  obtain ⟨C₀, γ₀, hγ₀, h₀⟩ := exists_abs_lineCoarseForm_one_mulVec_single_le (ι := ι)
  refine ⟨γ₀, hγ₀, fun γ hγ hγle ↦ ⟨|C₀|, Fintype.card ι * (|C₀| *
    ((1 + Real.exp (-(γ₀ / (Fintype.card ι + 1)))) /
      (1 - Real.exp (-(γ₀ / (Fintype.card ι + 1))))) ^ Fintype.card ι), fun n N _ _ ↦ ?_⟩⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hc : (0 : ℝ) < (n : ℝ) ^ 4 / n ^ Fintype.card ι := by positivity
  -- the physical kernel bound at the rate `γ₀`
  have hk : ∀ (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
      |(n : ℝ) ^ 4 / n ^ Fintype.card ι * (lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
        C₀ * Real.exp (-(γ₀ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
    intro z' ν z μ
    rw [abs_mul, abs_of_pos hc]
    calc (n : ℝ) ^ 4 / n ^ Fintype.card ι * |(lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩|
        ≤ (n : ℝ) ^ 4 / n ^ Fintype.card ι * (C₀ * ((n : ℝ) ^ Fintype.card ι / n ^ 4) *
          Real.exp (-(γ₀ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) :=
          mul_le_mul_of_nonneg_left (h₀ n N z' ν z μ) hc.le
      _ = C₀ * Real.exp (-(γ₀ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by field_simp
  -- row and column sums of the physical coarse form
  obtain ⟨hR, hC⟩ := sum_abs_le_of_le_exp_neg_mul_norm_valMinAbs hγ₀
    (K := ((n : ℝ) ^ 4 / n ^ Fintype.card ι) • lineCoarseForm (ι := ι) n N 1) fun b b' ↦ by
      have e : lineCoarseForm n N 1 b b' = (lineCoarseForm n N 1 *ᵥ Pi.single b' 1) b := by
        rw [Matrix.mulVec_single_one]; rfl
      rw [Matrix.smul_apply, smul_eq_mul, e]
      exact hk b'.site b'.dir b.site b.dir
  have hα : 0 < γ₀ / (Fintype.card ι + 1) := div_pos hγ₀ (by positivity)
  have hq : 0 < 1 - Real.exp (-(γ₀ / (Fintype.card ι + 1))) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hα))
  have hR0 : 0 ≤ Fintype.card ι * (|C₀| * ((1 + Real.exp (-(γ₀ / (Fintype.card ι + 1)))) /
      (1 - Real.exp (-(γ₀ / (Fintype.card ι + 1))))) ^ Fintype.card ι) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _)
      (pow_nonneg (div_nonneg (by positivity) hq.le) _))
  generalize Fintype.card ι * (|C₀| * ((1 + Real.exp (-(γ₀ / (Fintype.card ι + 1)))) /
      (1 - Real.exp (-(γ₀ / (Fintype.card ι + 1))))) ^ Fintype.card ι) = R at hR hC hR0 ⊢
  have hR' : ∀ i, ∑ j, ‖(((n : ℝ) ^ 4 / n ^ Fintype.card ι) •
      lineCoarseForm (ι := ι) n N 1) i j‖ ≤ R := fun i ↦ by
    simpa only [Real.norm_eq_abs] using hR i
  have hC' : ∀ j, ∑ i, ‖(((n : ℝ) ^ 4 / n ^ Fintype.card ι) •
      lineCoarseForm (ι := ι) n N 1) i j‖ ≤ R := fun j ↦ by
    simpa only [Real.norm_eq_abs] using hC j
  refine ⟨fun z' ν z μ ↦ ?_, ?_, fun A ↦ ?_⟩
  · refine (hk z' ν z μ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (abs_nonneg C₀)))
    exact mul_le_mul hγle (torusSupDist_le_norm_valMinAbs z z') (Nat.cast_nonneg _) hγ₀.le
  · calc _ ≤ Real.sqrt (R * R) := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le hR0 hR0 hR' hC'
      _ = R := Real.sqrt_mul_self hR0
  · have hQ := Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le hR0 hR' hC' A
    simp only [star_trivial, Real.norm_eq_abs, sq_abs, Real.sqrt_mul_self hR0] at hQ
    have hE : ((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ P,
        ((n : ℝ) ^ 2 * curl (Pi.single · 1) (lineLandauMinimizer n N 1 A) P) ^ 2 =
        A ⬝ᵥ ((((n : ℝ) ^ 4 / n ^ Fintype.card ι) • lineCoarseForm (ι := ι) n N 1) *ᵥ A) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_lineCoarseForm_mulVec,
        smul_eq_mul, mul_sum, mul_sum]
      exact sum_congr rfl fun P _ ↦ by ring
    rw [hE]
    linarith [le_abs_self (A ⬝ᵥ ((((n : ℝ) ^ 4 / n ^ Fintype.card ι) •
      lineCoarseForm (ι := ι) n N 1) *ᵥ A))]

open Matrix in
open scoped Matrix.Norms.L2Operator in
/-- **Bounds for the induced energy** (QED3 `31a47c5`, Proposition
`prop:reconstructed-energy-upper-bound` = `prop:induced-energy-locality`, L4541–4552,
eq. `photon-form-kernel-decay`; proofs L5263–5345). With the rate `γ_H` of
`prop:photon-reconstruction-locality` (the first conjunct restates its bounds at that rate) there
are `C_Δ, C_Δ^{(2)}`, independent of the block side `n` and the torus `N`, with

  `|Δ(b, b')| ≤ C_Δ e^{-γ_H d(b, b')}`, `‖Δ‖_{2→2} ≤ C_Δ^{(2)}`, `E(H A) ≤ ½ C_Δ^{(2)} ‖A‖₂²`.

`Δ = n^{4-d} lineCoarseForm n N 1` is the coarse form `(dH)ᵀ dH` in the source's normalisation (the
fine field `n H_1 A`, `d = n · curl`, fine volume `n^{-d}`), `b = (z, μ)`, `b' = (z', ν)` unit bonds
with `d(b, b') = torusSupDist z z'`, `‖·‖_{2→2}` the `L²` operator norm, and
`E(H A) = ½ n^{-d} ∑_P (n² curl (H_1 A)(P))²`. The operator bound is the Schur test on the kernel
decay (`Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le`), not the source's Parseval argument; the
source's constant `C_Δ^{(2)} = 3A_1` is existential there. -/
theorem reconstructed_energy_upper_bound :
    ∃ γ : ℝ, 0 < γ ∧ (∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ,
        ∀ (n N : ℕ) [NeZero n] [NeZero N] (z' : ι → ZMod N) (ν μ : ι) (y : ι → ZMod (n * N)),
          |(n : ℝ) * (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
            C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n))) ∧
          (∀ β : ι, |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| ≤
            C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n)))) ∧
          ∀ (y' : ι → ZMod (n * N)) (β : ι), 0 < torusSupDist y y' → torusSupDist y y' ≤ n →
            |(n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
                LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y' + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
              (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
                LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y', μ⟩)) -
              (n : ℝ) * ((n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
                LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single β 1 : ι → ZMod (n * N)), μ⟩ -
              (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
                LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩))| /
                ((torusSupDist y y' : ℝ) / n) ^ α ≤
              C * Real.exp (-(γ * ((torusSupDist y (torusBlockCenter n N z') : ℝ) / n)))) ∧
      ∃ C C₂ : ℝ, ∀ (n N : ℕ) [NeZero n] [NeZero N],
        (∀ (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
          |(n : ℝ) ^ 4 / n ^ Fintype.card ι *
              (lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
            C * Real.exp (-(γ * (torusSupDist z z' : ℝ)))) ∧
        ‖((n : ℝ) ^ 4 / n ^ Fintype.card ι) • lineCoarseForm (ι := ι) n N 1‖ ≤ C₂ ∧
        ∀ A : LatticeLink (ι → ZMod N) ι → ℝ,
          1 / 2 * (((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ P,
            ((n : ℝ) ^ 2 * curl (Pi.single · 1) (lineLandauMinimizer n N 1 A) P) ^ 2) ≤
            1 / 2 * C₂ * ∑ b, A b ^ 2 := by
  obtain ⟨γ₁, hγ₁, hH⟩ := photon_reconstruction_locality_of_le (ι := ι)
  obtain ⟨γ₂, hγ₂, hΔ⟩ := induced_energy_locality_of_le (ι := ι)
  exact ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, hH _ (lt_min hγ₁ hγ₂) (min_le_left _ _),
    hΔ _ (lt_min hγ₁ hγ₂) (min_le_right _ _)⟩

end Locality

end LatticeGauge.Abelian
