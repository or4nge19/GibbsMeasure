/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Symbol

/-!
# Free chamber coercivity in each fibre

FBM1 Proposition 2.4 (`prop:free-coercivity`) bounds the chamber energy by the square of the free
chamber operator, `‖D₀ f‖² ≥ c_b a⁻² (f, 𝓛₀ f)`, uniformly in the mesh. This file owns the
fibre form of that bound: for the free symbol `𝒟_m(q)` (`Model/ChamberDirac/Symbol`) at real
momentum `q` and mass `m ≥ 0`,

  `c_b (u, 𝓛(q) u) ≤ ‖𝒟_m(q) u‖²`,

with FBM1's constant `c_b = freeCoercivityConst w ρ > 0`, depending only on the dimension, the
weights and `ρ`.

## Main definitions

FBM1's numbers (L417–428, prop:schur-symbol and the proof of Proposition 2.4) for dimension
`n + 1`, weights `w` and Wilson parameter `ρ`: `heavyGap` (`g_h = ρ λ_int / 2`),
`photonEnergyConst` (`c_*`), `lightHeavyConst` (`c_lh`), `schurExpansionConst` (`K_ρ`),
`schurLowerConst` (`c_l`), `freeLightConst` (`A₁`), `freeHeavyConst` (`A₂`) and
`freeCoercivityConst` (`c_b`). For the standard weights `(6, 6√2, 6√2, 6)` in three dimensions
they are FBM1's printed formulas: `c_* = min(6, λ_int)/18`, `c_lh = √3 (1 + ρ)`,
`K_ρ = ρ + 2 c_lh²/g_h`, `c_l = ρ c_*/(2 K_ρ)`, `A₁ = (√2/c_l)(1 + 6(1 + ρ)/g_h)`,
`A₂ = g_h⁻¹(1 + c_lh A₁)`, `c_b = (3 A₁² + (30 + 24√2) A₂²)⁻¹` (`photonEnergyConst_standard`,
`lightHeavyConst_standard`, `schurExpansionConst_standard`, `schurLowerConst_standard`,
`freeLightConst_standard`, `freeCoercivityConst_standard`; `internalGap_standard_le`:
`λ_int ≤ 12 + 24√2`). The standard weights satisfy the hypotheses of the coercivity
(`sum_smul_bondDirection_standard`, `standardWeights_pos`); `freeCoercivityConst_standard_pos`.

## Main results

* `sq_schurLowerConst_mul_wilsonT_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq`: the Schur symbol
  is bounded below by `t(q)^{1/2}`, `|B_m(q) v|² ≥ c_l² t(q) |v|²` for all real `q` and `m ≥ 0`
  (the Dirac part for `t ≤ t₀`, the real part for `t ≥ t₀`).
* `clusterRemainder_eq_and_chamberSchurSymbol_mulVec_eq`: the fibre equations of FBM1's proof,
  `h = H_m (f - D J v)` and `B_m v = J* f - J* D H_m f` for `u = J v + h`, `f = 𝒟_m(q) u`.
* `two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le`,
  `sum_norm_clusterRemainder_sq_le_freeHeavyConst`: `(2 t(q))^{1/2} |v| ≤ A₁ ‖f‖`, `‖h‖ ≤ A₂ ‖f‖`.
* `freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq`: the fibre
  coercivity `c_b (u, 𝓛(q) u) ≤ ‖𝒟_m(q) u‖²`;
  `exists_pos_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq` is its printed existential
  form.
* `exists_pos_mul_sum_sq_mul_le_sum_norm_chamberSymbol_mulVec_sq` ([TP1] (term-symbol-nozero)):
  `‖𝒟_m(q) u‖² ≥ c_nz² |q|² ‖u‖²` on the momentum cube `[-π, π]^(n+1)`, `m ≥ 0`.
* `sum_norm_sub_mean_sq_le_chamberEnergyOn` (chamber-poincare): on a set `E` of photon sites,
  `‖f - P_E f‖²_E ≤ (c_E / c_* + 1/λ_int) (f, 𝓛_A f)_E` from a photon Poincaré constant `c_E`.

## Related files

The photon Poincaré constant `c_E = ℓ_E²/8` on cubes, the input of
`sum_norm_sub_mean_sq_le_chamberEnergyOn`, is `Model/ChamberDirac/CubePoincare`; the passage from
the fibres to the torus is `Model/ChamberDirac/Bloch`.

## References

* FBM1: *Chamber fermion locality and local integration*, §2.3, Proposition 2.4
  (`prop:free-coercivity`).
* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 4.2, (term-symbol-nozero).
-/

@[expose] public section

open Finset Function Matrix

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}

theorem wilsonT_le (q : Fin (n + 1) → ℝ) : wilsonT q ≤ 2 * (n + 1) := by
  calc wilsonT q ≤ ∑ _μ : Fin (n + 1), (2 : ℝ) :=
        sum_le_sum fun μ _ ↦ by linarith [Real.neg_one_le_cos (q μ)]
    _ = 2 * (n + 1) := by simp [mul_comm]

/-! ### FBM1's constants

The numbers of FBM1 L417–428, (eq:schur-expansion) and the proof of Proposition 2.4, for
dimension `n + 1`, weights `w` and Wilson parameter `ρ`. For the standard weights
`(6, 6√2, 6√2, 6)` in three dimensions they are the printed ones (`photonEnergyConst_standard`,
`lightHeavyConst_standard`, `schurExpansionConst_standard`, `schurLowerConst_standard`,
`freeLightConst_standard`, `freeCoercivityConst_standard`). -/

variable (w ρ) in
/-- **The heavy gap** `g_h = ρ λ_int / 2` (FBM1 L426): `‖H_m(q)‖ ≤ (m + g_h)⁻¹`
(`sq_mul_sum_norm_chamberHeavySymbol_mulVec_sq_le`). -/
noncomputable def heavyGap : ℝ := ρ * internalGap w / 2

variable (w) in
/-- **FBM1's `c_*`** (L427): `min(w_{n+1}, λ_int) / (6 (n + 1))`, the constant of
`(f, 𝓛 f) ≥ c_* |O| ‖∇_A J* f‖²` (FBM1 (cluster-energy), `mul_sum_norm_photonDiff_sq_le`);
`min(w₃, λ_int)/18` in three dimensions. -/
noncomputable def photonEnergyConst : ℝ :=
  min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))

variable (w ρ) in
/-- **FBM1's `c_lh`** (L428): `w_{n+1} (1 + ρ) / (2 √(n + 1))`, so that
`‖D_lh(q)‖, ‖D_hl(q)‖ ≤ c_lh (2 t(q))^{1/2}`
(`sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le`,
`sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le`, which carry `c_lh²` as
`(|w_{n+1}| / 2 · (|ρ| + 1))² / (n + 1)`, `lightHeavyConst_sq`); `√3 (1 + ρ)` for the standard
weights. -/
noncomputable def lightHeavyConst : ℝ :=
  w (Fin.last (n + 1)) * (1 + ρ) / (2 * √((n : ℝ) + 1))

variable (w ρ) in
/-- **FBM1's `K_ρ`** (prop:schur-symbol, (eq:schur-expansion)): `K_ρ = κ ρ + 2 c_lh² / g_h`,
`κ = w_{n+1} / (2 (n + 1))` the coefficient of the Dirac part of the Schur symbol,
`‖B_m(q) - m - iκ γ·sin q‖ ≤ K_ρ t(q)` for `m ≥ 0` (`l2_opNorm_chamberSchurSymbol_sub_le`). For
the standard weights `κ = 1`. -/
noncomputable def schurExpansionConst : ℝ :=
  w (Fin.last (n + 1)) / (2 * (n + 1)) * ρ + 2 * lightHeavyConst w ρ ^ 2 / heavyGap w ρ

variable (w ρ) in
/-- **FBM1's `c_l`** (proof of prop:free-coercivity): `c_l = ρ c_* min(1, κ / (2 K_ρ))`,
`|B_m(q) v| ≥ c_l t(q)^{1/2} |v|`
(`sq_schurLowerConst_mul_wilsonT_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq`). For the standard
weights `κ = 1 ≤ 2 K_ρ` and `c_l = ρ c_* / (2 K_ρ)` (`schurLowerConst_standard`). -/
noncomputable def schurLowerConst : ℝ :=
  ρ * photonEnergyConst w *
    min 1 (w (Fin.last (n + 1)) / (2 * (n + 1)) / (2 * schurExpansionConst w ρ))

variable (w ρ) in
/-- **FBM1's `A₁`** (proof of prop:free-coercivity): `A₁ = (√2 / c_l)(1 + w_{n+1}(1 + ρ)/g_h)`,
`(2 t(q))^{1/2} |J* u| ≤ A₁ ‖𝒟_m(q) u‖` (`two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le`);
`w_{n+1} (1 + ρ) = c_lh (4 (n + 1))^{1/2}` bounds `c_lh (2 t(q))^{1/2}`, and is `6 (1 + ρ)` for the
standard weights. -/
noncomputable def freeLightConst : ℝ :=
  √2 / schurLowerConst w ρ * (1 + w (Fin.last (n + 1)) * (1 + ρ) / heavyGap w ρ)

variable (w ρ) in
/-- **FBM1's `A₂`** (proof of prop:free-coercivity): `A₂ = g_h⁻¹ (1 + c_lh A₁)`,
`‖Q u‖ ≤ A₂ ‖𝒟_m(q) u‖` (`sum_norm_clusterRemainder_sq_le_freeHeavyConst`). -/
noncomputable def freeHeavyConst : ℝ :=
  (heavyGap w ρ)⁻¹ * (1 + lightHeavyConst w ρ * freeLightConst w ρ)

variable (w ρ) in
/-- **The free coercivity constant** `c_b` (FBM1 Prop 2.4, `prop:free-coercivity`):
`c_b = (3 w_{n+1} / (2 (n + 1)) A₁² + (2 ∑_{i ≤ n} wᵢ + 3 w_{n+1}) A₂²)⁻¹`, from
`(u, 𝓛 u) ≤ 3 w_{n+1} / (n + 1) t(q) |v|² + (2 ∑_{i ≤ n} wᵢ + 3 w_{n+1}) ‖h‖²` (`chamberEnergy_le`);
FBM1's `(3 A₁² + (30 + 24√2) A₂²)⁻¹` for the standard weights (`freeCoercivityConst_standard`).
It is the constant of QCM1 Theorem 5.16 (`C₅ = 108 c_b⁻¹ + 6`). -/
noncomputable def freeCoercivityConst : ℝ :=
  (3 * w (Fin.last (n + 1)) / (2 * (n + 1)) * freeLightConst w ρ ^ 2 +
    (2 * ∑ i : Fin (n + 1), w i.castSucc + 3 * w (Fin.last (n + 1))) * freeHeavyConst w ρ ^ 2)⁻¹

theorem heavyGap_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < heavyGap w ρ := by
  have := internalGap_pos fun i ↦ hw0 i.castSucc
  unfold heavyGap
  positivity

theorem photonEnergyConst_pos (hw0 : ∀ i, 0 < w i) : 0 < photonEnergyConst w :=
  div_pos (lt_min (hw0 _) (internalGap_pos fun i ↦ hw0 _)) (by positivity)

theorem lightHeavyConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < lightHeavyConst w ρ := by
  have := hw0 (Fin.last (n + 1))
  unfold lightHeavyConst
  positivity

/-- `c_lh² = (w_{n+1}/2 · (1 + ρ))² / (n + 1)`. -/
theorem lightHeavyConst_sq (hρ : 0 ≤ ρ) (hw0 : 0 ≤ w (Fin.last (n + 1))) :
    lightHeavyConst w ρ ^ 2 = (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) := by
  rw [lightHeavyConst, abs_of_nonneg hρ, abs_of_nonneg hw0, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem schurExpansionConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    0 < schurExpansionConst w ρ := by
  have := hw0 (Fin.last (n + 1))
  have := heavyGap_pos hρ hw0
  unfold schurExpansionConst
  positivity

theorem schurLowerConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < schurLowerConst w ρ := by
  have := hw0 (Fin.last (n + 1))
  have := photonEnergyConst_pos hw0
  have := schurExpansionConst_pos hρ hw0
  unfold schurLowerConst
  have : 0 < min 1 (w (Fin.last (n + 1)) / (2 * (n + 1)) / (2 * schurExpansionConst w ρ)) :=
    lt_min one_pos (by positivity)
  positivity

theorem freeLightConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < freeLightConst w ρ := by
  have := hw0 (Fin.last (n + 1))
  have := schurLowerConst_pos hρ hw0
  have := heavyGap_pos hρ hw0
  unfold freeLightConst
  positivity

theorem freeHeavyConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) : 0 < freeHeavyConst w ρ := by
  have := lightHeavyConst_pos hρ hw0
  have := freeLightConst_pos hρ hw0
  have := heavyGap_pos hρ hw0
  unfold freeHeavyConst
  positivity

/-- **`c_b > 0`** for `ρ > 0` and positive weights. -/
theorem freeCoercivityConst_pos (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    0 < freeCoercivityConst w ρ := by
  have := hw0 (Fin.last (n + 1))
  have : 0 ≤ ∑ i : Fin (n + 1), w i.castSucc := sum_nonneg fun i _ ↦ (hw0 _).le
  have := freeLightConst_pos hρ hw0
  have := freeHeavyConst_pos hρ hw0
  unfold freeCoercivityConst
  positivity

/-! ### The standard weights in three dimensions -/

section Standard

/-- The standard weights are `6 |nᵢ|`, `|nᵢ| = (1, √2, √2, 1)` the lengths of the wall normals
([Q] (2.11), `sum_smul_bondDirection` at `c = 6`). -/
theorem standardWeights_eq_mul_sqrt : (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) =
    fun i ↦ 6 * √((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ) := by
  have h : ∀ i : Fin (2 + 2), wallNormal i ⬝ᵥ wallNormal i = ![1, 2, 2, 1] i := by decide
  funext i
  rw [h]
  fin_cases i <;> simp

/-- **The standard weights balance the bond directions** ([Q] (2.11)): the hypothesis `hw` of the
free coercivity at FBM1's weights. -/
theorem sum_smul_bondDirection_standard (r : SignedPerm (Fin (2 + 1))) :
    ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i • bondDirection r i = 0 := by
  rw [standardWeights_eq_mul_sqrt]
  exact sum_smul_bondDirection 6 r

theorem standardWeights_pos : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i := fun i ↦ by
  fin_cases i <;> simp

/-- **`c_b > 0`** at the standard weights, `ρ > 0`. -/
theorem freeCoercivityConst_standard_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ :=
  freeCoercivityConst_pos hρ standardWeights_pos

/-- `c_* = min(w₃, λ_int) / 18` for the standard weights (FBM1 L427). -/
theorem photonEnergyConst_standard :
    photonEnergyConst (n := 2) ![6, 6 * √2, 6 * √2, 6] =
      min 6 (internalGap (n := 2) ![6, 6 * √2, 6 * √2, 6]) / 18 := by
  rw [photonEnergyConst]
  norm_num [Fin.last]

/-- `c_lh = √3 (1 + ρ)` for the standard weights (FBM1 L428). -/
theorem lightHeavyConst_standard (ρ : ℝ) :
    lightHeavyConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ = √3 * (1 + ρ) := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √(3 : ℝ) := by positivity
  rw [lightHeavyConst]
  norm_num [Fin.last]
  field_simp
  linear_combination (-2 * (1 + ρ)) * h3

/-- `K_ρ = ρ + 2 c_lh² / g_h` for the standard weights (FBM1 prop:schur-symbol). -/
theorem schurExpansionConst_standard (ρ : ℝ) :
    schurExpansionConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ =
      ρ + 2 * lightHeavyConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ ^ 2 /
        heavyGap (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ := by
  rw [schurExpansionConst]
  norm_num [Fin.last]

/-- `λ_int ≤ 12 + 24√2 < 48` for the standard weights (FBM1 L596; `internalGap_le`). -/
theorem internalGap_standard_le :
    internalGap (n := 2) ![6, 6 * √2, 6 * √2, 6] ≤ 12 + 24 * √2 := by
  refine (internalGap_le (n := 2) (w := ![6, 6 * √2, 6 * √2, 6]) fun i ↦
    (standardWeights_pos _).le).trans_eq ?_
  simp [Fin.sum_univ_succ]
  ring

/-- **`c_l = ρ c_* / (2 K_ρ)`** for the standard weights and `ρ > 0` (FBM1, proof of
prop:free-coercivity): `κ = 1 ≤ 2 K_ρ`, since `K_ρ ≥ 2 c_lh² / g_h ≥ 48 / λ_int > 1`. -/
theorem schurLowerConst_standard {ρ : ℝ} (hρ : 0 < ρ) :
    schurLowerConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ =
      ρ * photonEnergyConst (n := 2) ![6, 6 * √2, 6 * √2, 6] /
        (2 * schurExpansionConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ) := by
  have hlam := internalGap_pos (n := 2) fun i ↦ standardWeights_pos i.castSucc
  have hlam48 : internalGap (n := 2) ![6, 6 * √2, 6 * √2, 6] ≤ 48 := by
    have := internalGap_standard_le
    have : √(2 : ℝ) < 3/2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hK : 1 ≤ 2 * schurExpansionConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ := by
    rw [schurExpansionConst_standard, lightHeavyConst_standard, heavyGap]
    set lam := internalGap (n := 2) ![6, 6 * √2, 6 * √2, 6]
    have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc : 1 / 2 ≤ 2 * (√3 * (1 + ρ)) ^ 2 / (ρ * lam / 2) := by
      rw [le_div_iff₀ (by positivity), mul_pow, h3]
      nlinarith [sq_nonneg (1 - ρ)]
    linarith
  rw [schurLowerConst, min_eq_right]
  · norm_num [Fin.last]
    ring
  · norm_num [Fin.last]
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith

/-- `A₁ = (√2 / c_l)(1 + 6 (1 + ρ) / g_h)` for the standard weights (FBM1, proof of
prop:free-coercivity). -/
theorem freeLightConst_standard (ρ : ℝ) :
    freeLightConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ =
      √2 / schurLowerConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ *
        (1 + 6 * (1 + ρ) / heavyGap (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ) := by
  rw [freeLightConst]
  norm_num [Fin.last]

/-- **FBM1's `c_b = (3 A₁² + (30 + 24√2) A₂²)⁻¹`** for the standard weights (FBM1, proof of
prop:free-coercivity), `A₂ = g_h⁻¹ (1 + c_lh A₁)` (`freeHeavyConst`). -/
theorem freeCoercivityConst_standard (ρ : ℝ) :
    freeCoercivityConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ =
      (3 * freeLightConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ ^ 2 +
        (30 + 24 * √2) * freeHeavyConst (n := 2) ![6, 6 * √2, 6 * √2, 6] ρ ^ 2)⁻¹ := by
  rw [freeCoercivityConst]
  congr 1
  simp [Fin.sum_univ_succ, Fin.last]
  ring

end Standard

open scoped Matrix.Norms.L2Operator in
/-- **The Schur symbol is bounded below by `t(q)^{1/2}`** (FBM1 Prop 2.4, proof):
`|B_m(q) v|² ≥ c_l² t(q) |v|²` for all real `q` and `m ≥ 0`, `c_l = schurLowerConst w ρ`. The
Dirac part gives `|B_m v|² ≥ (κ²/4) t |v|²` for `t ≤ t₀ = min(1, κ²/(4 K_ρ²))`
(`l2_opNorm_chamberSchurSymbol_sub_le`), the real part `(ρ c_* t)² |v|²`
(`re_dotProduct_chamberSchurSymbol_mulVec_ge`), and `c_l² ≤ min(κ²/4, (ρ c_*)² t₀)`. -/
theorem sq_schurLowerConst_mul_wilsonT_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (v : Unit × s → ℂ) :
    schurLowerConst w ρ ^ 2 * wilsonT q * ∑ b, ‖v b‖ ^ 2 ≤
      ∑ b, ‖(chamberSchurSymbol γ w ρ m q *ᵥ v) b‖ ^ 2 := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hcl : schurLowerConst w ρ = ρ * photonEnergyConst w *
      min 1 (w (Fin.last (n + 1)) / (2 * (n + 1)) / (2 * (w (Fin.last (n + 1)) / (2 * (n + 1)) *
        ρ + 2 * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)) /
          (ρ * internalGap w / 2)))) := by
    rw [schurLowerConst, schurExpansionConst, lightHeavyConst_sq hρ.le (hw0 _).le, heavyGap]
  set κ := w (Fin.last (n + 1)) / (2 * (n + 1))
  set c2 := (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)
  set g := ρ * internalGap w / 2
  set K := κ * ρ + 2 * c2 / g
  set cs := min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))
  set t0 := min 1 (κ ^ 2 / (4 * K ^ 2))
  have hκ : 0 < κ := by have := hw0 (Fin.last (n + 1)); positivity
  have hg : 0 < g := by positivity
  have hK : 0 < K := by positivity
  have hcs : 0 < cs := div_pos (lt_min (hw0 _) hlam) (by positivity)
  have ht0 : 0 < t0 := lt_min one_pos (by positivity)
  have hC : schurLowerConst w ρ ^ 2 ≤ min (κ ^ 2 / 4) ((ρ * cs) ^ 2 * t0) := by
    rw [hcl, show photonEnergyConst w = cs from rfl]
    set μ := min 1 (κ / (2 * K))
    have hμ0 : 0 ≤ μ := le_min zero_le_one (by positivity)
    have hμ1 : μ ≤ 1 := min_le_left _ _
    have hμK : μ ≤ κ / (2 * K) := min_le_right _ _
    have hcsκ : cs ≤ κ := by
      have h1 : cs ≤ w (Fin.last (n + 1)) / (6 * (n + 1)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      have h2 : w (Fin.last (n + 1)) / (6 * (n + 1)) ≤ κ :=
        div_le_div_of_nonneg_left (hw0 _).le (by positivity) (by linarith)
      linarith
    have hρcs : ρ * cs ≤ K := by
      have : 0 ≤ 2 * c2 / g := by positivity
      nlinarith
    refine le_min ?_ ?_
    · have h2 : ρ * cs * μ ≤ κ / 2 :=
        calc ρ * cs * μ ≤ K * (κ / (2 * K)) := mul_le_mul hρcs hμK hμ0 hK.le
          _ = κ / 2 := by field_simp
      have h0 : 0 ≤ ρ * cs * μ := by positivity
      nlinarith
    · have hμ2 : μ ^ 2 ≤ t0 := by
        refine le_min (by nlinarith) ?_
        calc μ ^ 2 ≤ (κ / (2 * K)) ^ 2 := pow_le_pow_left₀ hμ0 hμK 2
          _ = κ ^ 2 / (4 * K ^ 2) := by rw [div_pow, mul_pow]; norm_num
      calc (ρ * cs * μ) ^ 2 = (ρ * cs) ^ 2 * μ ^ 2 := by ring
        _ ≤ (ρ * cs) ^ 2 * t0 := by gcongr
  have hV0 : 0 ≤ ∑ b, ‖v b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (wilsonT_nonneg q)) hV0) ?_
  have hmg : 0 < m + ρ * internalGap w / 2 := by positivity
  set t := wilsonT q
  have ht : 0 ≤ t := wilsonT_nonneg q
  rcases le_or_gt t t0 with hsmall | hlarge
  · have hE : ‖chamberSchurSymbol γ w ρ m q - ((m : ℂ) • 1 + (κ : ℂ) •
        (Complex.I • ∑ μ, ((Real.sin (q μ) : ℝ) : ℂ) • spinLift (γ μ)))‖ ≤
        (κ * ρ + 2 * c2 / (m + g)) * t :=
      l2_opNorm_chamberSchurSymbol_sub_le hγ hγγ hw hρ.le (fun i ↦ (hw0 i).le) hmg q
    have hEK : κ * ρ + 2 * c2 / (m + g) ≤ K := by
      have : 2 * c2 / (m + g) ≤ 2 * c2 / g :=
        div_le_div_of_nonneg_left (by positivity) hg (by linarith)
      linarith
    have htK : K ^ 2 * t ≤ κ ^ 2 / 4 := by
      have := hsmall.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h1 := quarter_mul_le_sum_norm_mulVec_sq_of_l2_opNorm_sub_le hγ hγγ q hκ.le hK.le
      (hE.trans (mul_le_mul_of_nonneg_right hEK ht)) (hsmall.trans (min_le_left _ _)) htK v
    calc min (κ ^ 2 / 4) ((ρ * cs) ^ 2 * t0) * t * ∑ b, ‖v b‖ ^ 2 ≤
          κ ^ 2 / 4 * t * ∑ b, ‖v b‖ ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ ≤ 1 / 4 * (m ^ 2 + κ ^ 2 * t) * ∑ b, ‖v b‖ ^ 2 := by
          have : κ ^ 2 / 4 * t ≤ 1 / 4 * (m ^ 2 + κ ^ 2 * t) := by nlinarith [sq_nonneg m]
          exact mul_le_mul_of_nonneg_right this hV0
      _ ≤ _ := h1
  · have hre := re_dotProduct_chamberSchurSymbol_mulVec_ge hγ hρ.le (fun i ↦ (hw0 i).le) hm hmg q
      v
    have hL : (ρ * cs * t) * ∑ b, ‖v b‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (chamberSchurSymbol γ w ρ m q *ᵥ v)) := by
      refine le_trans ?_ hre
      gcongr
      linarith
    have h1 := sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq (by positivity) v hL
    calc min (κ ^ 2 / 4) ((ρ * cs) ^ 2 * t0) * t * ∑ b, ‖v b‖ ^ 2 ≤
          (ρ * cs) ^ 2 * t0 * t * ∑ b, ‖v b‖ ^ 2 := by
          gcongr
          exact min_le_right _ _
      _ ≤ (ρ * cs * t) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
          have : (ρ * cs) ^ 2 * t0 * t ≤ (ρ * cs * t) ^ 2 := by
            have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlarge.le ht)
              (sq_nonneg (ρ * cs))
            nlinarith
          exact mul_le_mul_of_nonneg_right this hV0
      _ ≤ _ := h1

/-- **The fibre equations** (FBM1 Prop 2.4, proof): for `u = J v + h` (`v = J* u`, `h = Q u`)
and `f = 𝒟_m(q) u`, `h = H_m (f - 𝒟_m J v)` and `B_m v = J* f - J* 𝒟_m H_m f`. -/
theorem clusterRemainder_eq_and_chamberSchurSymbol_mulVec_eq (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) {m : ℝ} (hm : 0 < m + ρ * internalGap w / 2)
    (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterRemainder u = chamberHeavySymbol γ w ρ m q *ᵥ
        (chamberSymbol γ w ρ m q *ᵥ u - chamberSymbol γ w ρ m q *ᵥ clusterLift (clusterMean u)) ∧
      chamberSchurSymbol γ w ρ m q *ᵥ clusterMean u =
        clusterMean (chamberSymbol γ w ρ m q *ᵥ u) -
          clusterMean (chamberSymbol γ w ρ m q *ᵥ
            (chamberHeavySymbol γ w ρ m q *ᵥ (chamberSymbol γ w ρ m q *ᵥ u))) := by
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  have hA := isUnit_det_chamberSymbol_heavy hγ hρ hw0 hm q
  set A := chamberSymbol γ w ρ m q
  set H := chamberHeavySymbol γ w ρ m q
  set v := clusterMean u
  have hu : u = clusterLift v + clusterRemainder u := by
    rw [clusterRemainder, add_sub_cancel]
  -- `H A Q = Q`
  have hHAQ : H *ᵥ (A *ᵥ clusterRemainder u) = clusterRemainder u := by
    rw [← one_sub_clusterLiftMatrix_mul_mulVec, mulVec_mulVec, mulVec_mulVec]
    change (splitHeavyInverse clusterLiftMatrix clusterMeanMatrix A * A *
      (1 - clusterLiftMatrix * clusterMeanMatrix)) *ᵥ u = _
    rw [splitHeavyInverse_mul_mul_one_sub hJ hA]
  have hh : clusterRemainder u = H *ᵥ (A *ᵥ u - A *ᵥ clusterLift v) := by
    conv_rhs => rw [hu]
    rw [mulVec_add, add_sub_cancel_left, hHAQ]
  refine ⟨hh, ?_⟩
  have hB : chamberSchurSymbol γ w ρ m q *ᵥ v = clusterMean (A *ᵥ clusterLift v) -
      clusterMean (A *ᵥ (H *ᵥ (A *ᵥ clusterLift v))) := by
    rw [chamberSchurSymbol, splitSchur, sub_mulVec, ← clusterMeanMatrix_mulVec,
      ← clusterMeanMatrix_mulVec, ← clusterLiftMatrix_mulVec]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
    rfl
  have hf : clusterMean (A *ᵥ u) = clusterMean (A *ᵥ clusterLift v) +
      clusterMean (A *ᵥ (H *ᵥ (A *ᵥ u))) - clusterMean (A *ᵥ (H *ᵥ (A *ᵥ clusterLift v))) := by
    have : A *ᵥ u = A *ᵥ clusterLift v + A *ᵥ (H *ᵥ (A *ᵥ u)) -
        A *ᵥ (H *ᵥ (A *ᵥ clusterLift v)) := by
      conv_lhs => rw [hu, hh]
      rw [mulVec_add, mulVec_sub, mulVec_sub]
      abel
    conv_lhs => rw [this]
    rw [clusterMean_sub, clusterMean_add]
  rw [hB, hf]
  abel

/-- `‖H_m y‖² ≤ ‖y‖² / g_h²` for `m ≥ 0`. -/
theorem sum_norm_chamberHeavySymbol_mulVec_sq_le (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {m : ℝ} (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ)
    (y : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖(chamberHeavySymbol γ w ρ m q *ᵥ y) a‖ ^ 2 ≤
      (∑ a, ‖clusterRemainder y a‖ ^ 2) / (ρ * internalGap w / 2) ^ 2 := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hg : 0 < ρ * internalGap w / 2 := by positivity
  have hmg : 0 < m + ρ * internalGap w / 2 := by positivity
  have h := sq_mul_sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ.le (fun i ↦ (hw0 i).le) hmg q y
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h
  gcongr
  linarith

/-- `‖J* 𝒟_m H_m f‖² ≤ 4 c_lh² (n + 1) / g_h² · |O|⁻¹ ‖f‖²` for `m ≥ 0`. -/
theorem sum_norm_clusterMean_chamberSymbol_mulVec_heavy_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (f : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ b, ‖clusterMean (chamberSymbol γ w ρ m q *ᵥ (chamberHeavySymbol γ w ρ m q *ᵥ f)) b‖ ^ 2 ≤
      4 * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)) * (n + 1) /
        (ρ * internalGap w / 2) ^ 2 *
          ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2) := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  have hy0 : clusterMean (chamberHeavySymbol γ w ρ m q *ᵥ f) = 0 := by
    rw [← clusterMeanMatrix_mulVec, mulVec_mulVec, chamberHeavySymbol,
      mul_splitHeavyInverse _ hJ, zero_mulVec]
  have h1 := sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le (ρ := ρ) (m := m)
    hγ hγγ hw q (chamberHeavySymbol γ w ρ m q *ᵥ f)
  rw [clusterRemainder_of_clusterMean_eq_zero hy0] at h1
  have h2 := sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ hw0 hm q f
  have h3 := sum_norm_clusterRemainder_sq_le f
  have ht := wilsonT_le q
  have ht0 := wilsonT_nonneg q
  refine h1.trans ?_
  calc (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) * (2 * wilsonT q) *
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
          ∑ a, ‖(chamberHeavySymbol γ w ρ m q *ᵥ f) a‖ ^ 2) ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) * (2 * (2 * (n + 1))) *
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
          ((∑ a, ‖f a‖ ^ 2) / (ρ * internalGap w / 2) ^ 2)) := by
        gcongr
        exact h2.trans (div_le_div_of_nonneg_right h3 (by positivity))
    _ = _ := by ring

/-- **The Schur part of `𝒟_m u`** (FBM1 Prop 2.4, proof: `B_m v = f_l - D_lh H_m f_h`):
`|B_m(q) J* u| ≤ (1 + w_{n+1} (1 + ρ) / g_h) ‖𝒟_m(q) u‖` in the chamber measure, i.e.
`∑ |B_m J* u|² ≤ (1 + w_{n+1} (1 + ρ) / g_h)² |O|⁻¹ ‖𝒟_m(q) u‖²` in counting measure. -/
theorem sum_norm_chamberSchurSymbol_mulVec_clusterMean_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ b, ‖(chamberSchurSymbol γ w ρ m q *ᵥ clusterMean u) b‖ ^ 2 ≤
      (1 + w (Fin.last (n + 1)) * (1 + ρ) / heavyGap w ρ) ^ 2 *
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
          ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2) := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hmg : 0 < m + ρ * internalGap w / 2 := by positivity
  have hg := heavyGap_pos hρ hw0
  have hW : 0 ≤ w (Fin.last (n + 1)) * (1 + ρ) / heavyGap w ρ := by
    have := hw0 (Fin.last (n + 1))
    positivity
  obtain ⟨-, hBv⟩ := clusterRemainder_eq_and_chamberSchurSymbol_mulVec_eq hγ hρ.le
    (fun i ↦ (hw0 i).le) hmg q u
  rw [hBv]
  refine sum_norm_sub_sq_le_add_sq_mul univ zero_le_one hW ?_ ?_
  · have := sum_norm_sq_eq_card_mul_add (chamberSymbol γ w ρ m q *ᵥ u)
    have h0 : 0 ≤ ∑ a, ‖clusterRemainder (chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ by positivity
    rw [one_pow, one_mul, le_inv_mul_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith
  · refine (sum_norm_clusterMean_chamberSymbol_mulVec_heavy_sq_le hγ hγγ hw hρ hw0 hm q
      (chamberSymbol γ w ρ m q *ᵥ u)).trans (le_of_eq ?_)
    rw [heavyGap, abs_of_nonneg hρ.le, abs_of_nonneg (hw0 _).le]
    field_simp
    ring

/-- **`(2 t(q))^{1/2} |J* u| ≤ A₁ ‖𝒟_m(q) u‖`** (FBM1 Prop 2.4, proof), in counting measure
`2 t(q) |J* u|² ≤ A₁² |O|⁻¹ ‖𝒟_m(q) u‖²`, `A₁ = freeLightConst w ρ`: the Schur lower bound
(`sq_schurLowerConst_mul_wilsonT_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq`) and the Schur
part of `𝒟_m u` (`sum_norm_chamberSchurSymbol_mulVec_clusterMean_sq_le`). -/
theorem two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2 ≤
      freeLightConst w ρ ^ 2 * ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
        ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2) := by
  have h := (sq_schurLowerConst_mul_wilsonT_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq hγ hγγ
    hw hρ hw0 hm q (clusterMean u)).trans
    (sum_norm_chamberSchurSymbol_mulVec_clusterMean_sq_le hγ hγγ hw hρ hw0 hm q u)
  have hc := schurLowerConst_pos hρ hw0
  rw [freeLightConst, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
  set c := schurLowerConst w ρ
  calc 2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2 =
        2 / c ^ 2 * (c ^ 2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2) := by
        field_simp
    _ ≤ 2 / c ^ 2 * ((1 + w (Fin.last (n + 1)) * (1 + ρ) / heavyGap w ρ) ^ 2 *
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
          ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **`‖Q u‖ ≤ A₂ ‖𝒟_m(q) u‖`** (FBM1 Prop 2.4, proof: `h = H_m (f_h - D_hl v)`), in counting
measure, `A₂ = freeHeavyConst w ρ = g_h⁻¹ (1 + c_lh A₁)`: `‖H_m y‖ ≤ g_h⁻¹ ‖Q y‖`
(`sum_norm_chamberHeavySymbol_mulVec_sq_le`), `‖Q 𝒟_m J v‖ ≤ c_lh (2 t(q))^{1/2} |v|`
(`sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le`) and
`two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le`. -/
theorem sum_norm_clusterRemainder_sq_le_freeHeavyConst (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖clusterRemainder u a‖ ^ 2 ≤
      freeHeavyConst w ρ ^ 2 * ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2 := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hmg : 0 < m + ρ * internalGap w / 2 := by positivity
  have hg := heavyGap_pos hρ hw0
  have hA := freeLightConst_pos hρ hw0
  have hc := lightHeavyConst_pos hρ hw0
  obtain ⟨hh, -⟩ := clusterRemainder_eq_and_chamberSchurSymbol_mulVec_eq hγ hρ.le
    (fun i ↦ (hw0 i).le) hmg q u
  set F := ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hfree : freeHeavyConst w ρ = (heavyGap w ρ)⁻¹ +
      lightHeavyConst w ρ * freeLightConst w ρ / heavyGap w ρ := by
    rw [freeHeavyConst]
    ring
  rw [hh, mulVec_sub, hfree]
  refine sum_norm_sub_sq_le_add_sq_mul univ (by positivity) (by positivity) ?_ ?_
  · refine (sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ hw0 hm q
      (chamberSymbol γ w ρ m q *ᵥ u)).trans ?_
    calc _ ≤ F / (ρ * internalGap w / 2) ^ 2 :=
          div_le_div_of_nonneg_right (sum_norm_clusterRemainder_sq_le _) (by positivity)
      _ = _ := by rw [heavyGap]; field_simp
  · have hx := sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le (ρ := ρ) (m := m)
      hγ hγγ hw q (clusterMean u)
    rw [← lightHeavyConst_sq hρ.le (hw0 _).le, inv_mul_le_iff₀ hN] at hx
    have hL := two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le hγ hγγ hw hρ hw0 hm q u
    have hQ : ∑ a, ‖clusterRemainder (chamberSymbol γ w ρ m q *ᵥ
        clusterLift (clusterMean u)) a‖ ^ 2 ≤
        lightHeavyConst w ρ ^ 2 * freeLightConst w ρ ^ 2 * F :=
      calc _ ≤ N * (lightHeavyConst w ρ ^ 2 *
            (2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2)) := hx
        _ ≤ N * (lightHeavyConst w ρ ^ 2 * (freeLightConst w ρ ^ 2 * (N⁻¹ * F))) := by gcongr
        _ = _ := by field_simp
    refine (sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ hw0 hm q _).trans ?_
    calc _ ≤ lightHeavyConst w ρ ^ 2 * freeLightConst w ρ ^ 2 * F /
          (ρ * internalGap w / 2) ^ 2 := div_le_div_of_nonneg_right hQ (by positivity)
      _ = _ := by rw [heavyGap]; ring

/-- **FBM1 Proposition 2.4, the fibre coercivity, at FBM1's constant**: `c_b (u, 𝓛(q) u) ≤
‖𝒟_m(q) u‖²` for every real momentum `q`, mass `m ≥ 0` and `u`, `c_b = freeCoercivityConst w ρ`
(counting measure on both sides; FBM1's chamber measure `|O|⁻¹ ∑_g` scales both sides alike). The
proof is FBM1's: with `u = J v + h` and `f = 𝒟_m(q) u`, `2 t(q) |v|² ≤ A₁² ‖f‖²`
(`two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le`), `‖h‖² ≤ A₂² ‖f‖²`
(`sum_norm_clusterRemainder_sq_le_freeHeavyConst`), and
`(u, 𝓛 u) ≤ (3 w_{n+1} / (n + 1)) t(q) |v|² + (2 ∑_{i ≤ n} wᵢ + 3 w_{n+1}) ‖h‖²`
(`chamberEnergy_le`). -/
theorem freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    freeCoercivityConst w ρ *
        chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) w u ≤
      ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2 := by
  have hL := two_mul_wilsonT_mul_sum_norm_clusterMean_sq_le hγ hγγ hw hρ hw0 hm q u
  have hH := sum_norm_clusterRemainder_sq_le_freeHeavyConst hγ hγγ hw hρ hw0 hm q u
  have hA := freeLightConst_pos hρ hw0
  have hB := freeHeavyConst_pos hρ hw0
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  set F := ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2
  set ch := 2 * ∑ i : Fin (n + 1), w i.castSucc + 3 * w (Fin.last (n + 1))
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hwl := hw0 (Fin.last (n + 1))
  have hch : 0 < ch := by
    have : 0 ≤ ∑ i : Fin (n + 1), w i.castSucc := sum_nonneg fun i _ ↦ (hw0 _).le
    positivity
  have hE := chamberEnergy_le (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q)
    (fun i ↦ (hw0 i).le) u
  rw [sum_norm_photonDiff_momentumLink_sq] at hE
  have hNf : ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) = N / (n + 1) := by
    rw [eq_div_iff (by positivity), show N = ((Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)
      from rfl, card_signedPerm_eq]
    push_cast
    ring
  rw [hNf] at hE
  have h1 : 3 * w (Fin.last (n + 1)) / 2 * (N / (n + 1)) *
      (2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2) ≤
      3 * w (Fin.last (n + 1)) / (2 * (n + 1)) * freeLightConst w ρ ^ 2 * F :=
    calc _ = 3 * w (Fin.last (n + 1)) / (2 * (n + 1)) * N *
          (2 * wilsonT q * ∑ b, ‖clusterMean u b‖ ^ 2) := by field_simp
      _ ≤ 3 * w (Fin.last (n + 1)) / (2 * (n + 1)) * N *
          (freeLightConst w ρ ^ 2 * (N⁻¹ * F)) := by gcongr
      _ = _ := by field_simp
  have h2 : ch * ∑ a, ‖clusterRemainder u a‖ ^ 2 ≤ ch * (freeHeavyConst w ρ ^ 2 * F) := by
    gcongr
  rw [freeCoercivityConst, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **FBM1 Proposition 2.4, the fibre coercivity, as printed**: there is `c_b > 0`, depending
only on the dimension, the weights and `ρ`, with `c_b (u, 𝓛(q) u) ≤ ‖𝒟_m(q) u‖²`; `c_b` is
`freeCoercivityConst w ρ`
(`freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq`). -/
theorem exists_pos_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C > 0, ∀ m : ℝ, 0 ≤ m → ∀ (q : Fin (n + 1) → ℝ)
      (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ),
      C * chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) w u ≤
        ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2 :=
  ⟨freeCoercivityConst w ρ, freeCoercivityConst_pos hρ hw0, fun _ hm q u ↦
    freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq hγ hγγ hw hρ hw0
      hm q u⟩
/-- **[TP1] (term-symbol-nozero)**: the free chamber symbol has no zero off the origin of the
momentum cube, `‖𝒟_m(q) u‖² ≥ c_nz² |q|² ‖u‖²` for `q ∈ [-π, π]^(n+1)`, `m ≥ 0`, with
`c_nz > 0` depending only on the dimension, the weights and `ρ`. From the fibre coercivity
(`exists_pos_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq`): the chamber energy bounds
`λ_int ‖Q u‖²` (`internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergy`) and
`2 c_* |O| t(q) ‖J* u‖²` (`mul_sum_norm_photonDiff_sq_le_chamberEnergy`,
`sum_norm_photonDiff_momentumLink_sq`), and `|q|² ≤ (π²/2) t(q)`, `t(q) ≤ 2 (n + 1)`. -/
theorem exists_pos_mul_sum_sq_mul_le_sum_norm_chamberSymbol_mulVec_sq
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ c > 0, ∀ m : ℝ, 0 ≤ m → ∀ q : Fin (n + 1) → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      ∀ u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ,
        c * (∑ μ, q μ ^ 2) * ∑ a, ‖u a‖ ^ 2 ≤ ∑ a, ‖(chamberSymbol γ w ρ m q *ᵥ u) a‖ ^ 2 := by
  obtain ⟨C, hC, hcoer⟩ :=
    exists_pos_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq hγ hγγ hw hρ hw0
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set cs := min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)) with hcs_def
  have hcs : 0 < cs := div_pos (lt_min (hw0 _) hlam) (by positivity)
  set K := Real.pi ^ 2 / 2 * (1 / (2 * cs) + 2 * (n + 1) / internalGap w) with hK_def
  have hK : 0 < K := by positivity
  refine ⟨C / K, div_pos hC hK, fun m hm q hq u ↦ ?_⟩
  set E := chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) w u
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set V := ∑ b, ‖clusterMean u b‖ ^ 2
  set H := ∑ a, ‖clusterRemainder u a‖ ^ 2
  set t := wilsonT q
  have hV : 0 ≤ V := sum_nonneg fun _ _ ↦ by positivity
  have hH : 0 ≤ H := sum_nonneg fun _ _ ↦ by positivity
  have ht0 : 0 ≤ t := wilsonT_nonneg q
  have htn : t ≤ 2 * (n + 1) := wilsonT_le q
  have hq2 : ∑ μ, q μ ^ 2 ≤ Real.pi ^ 2 / 2 * t := by
    have h := two_div_pi_sq_mul_sum_sq_le_wilsonT hq
    have hpi : 0 < Real.pi ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h
    linarith
  have hEH : internalGap w * H ≤ E :=
    internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergy _ _ (fun i ↦ (hw0 i).le) u
  have hEV : cs * (2 * t * V) ≤ N⁻¹ * E := by
    have h := mul_sum_norm_photonDiff_sq_le_chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit)
      (momentumLink q) (fun i ↦ (hw0 i).le) u
    rwa [sum_norm_photonDiff_momentumLink_sq] at h
  have hu : ∑ a, ‖u a‖ ^ 2 = N * V + H := sum_norm_sq_eq_card_mul_add u
  have hE0 : 0 ≤ E := (mul_nonneg hlam.le hH).trans hEH
  -- `t ‖u‖² ≤ (1/(2 c_*) + 2 (n + 1)/λ_int) E`
  have htu : t * ∑ a, ‖u a‖ ^ 2 ≤ (1 / (2 * cs) + 2 * (n + 1) / internalGap w) * E := by
    rw [hu, mul_add]
    have h1 : t * (N * V) ≤ 1 / (2 * cs) * E := by
      have h' : 2 * cs * (t * (N * V)) ≤ E := by
        have := mul_le_mul_of_nonneg_left hEV hN.le
        rw [← mul_assoc N N⁻¹, mul_inv_cancel₀ hN.ne', one_mul] at this
        nlinarith
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    have h2 : t * H ≤ 2 * (n + 1) / internalGap w * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      calc t * H * internalGap w ≤ 2 * (n + 1) * H * internalGap w := by gcongr
        _ = 2 * (n + 1) * (internalGap w * H) := by ring
        _ ≤ 2 * (n + 1) * E := by gcongr
    linarith
  have hfin : (∑ μ, q μ ^ 2) * ∑ a, ‖u a‖ ^ 2 ≤ K * E := by
    have hu0 : 0 ≤ ∑ a, ‖u a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    calc (∑ μ, q μ ^ 2) * ∑ a, ‖u a‖ ^ 2 ≤ Real.pi ^ 2 / 2 * t * ∑ a, ‖u a‖ ^ 2 := by gcongr
      _ = Real.pi ^ 2 / 2 * (t * ∑ a, ‖u a‖ ^ 2) := by ring
      _ ≤ Real.pi ^ 2 / 2 * ((1 / (2 * cs) + 2 * (n + 1) / internalGap w) * E) := by gcongr
      _ = K * E := by rw [hK_def]; ring
  calc C / K * (∑ μ, q μ ^ 2) * ∑ a, ‖u a‖ ^ 2
      = C / K * ((∑ μ, q μ ^ 2) * ∑ a, ‖u a‖ ^ 2) := by ring
    _ ≤ C / K * (K * E) := by gcongr
    _ = C * E := by field_simp
    _ ≤ _ := hcoer m hm q u

/-! ### The chamber Poincaré inequality on a set of photon sites -/

section Poincare

/-- **The variance decomposition**: `∑ᵢ |c + qᵢ|² = N |c|² + ∑ᵢ |qᵢ|²` when `∑ᵢ qᵢ = 0`. -/
theorem sum_norm_add_sq_of_sum_eq_zero {ι : Type*} [Fintype ι] (c : ℂ) (q : ι → ℂ)
    (hq : ∑ i, q i = 0) :
    ∑ i, ‖c + q i‖ ^ 2 = Fintype.card ι * ‖c‖ ^ 2 + ∑ i, ‖q i‖ ^ 2 := by
  have h : ∀ i, ‖c + q i‖ ^ 2 = ‖c‖ ^ 2 + ‖q i‖ ^ 2 + 2 * (c * (starRingEnd ℂ) (q i)).re :=
    fun i ↦ by simp only [Complex.sq_norm, Complex.normSq_add]
  have hre : ∑ i, (c * (starRingEnd ℂ) (q i)).re = 0 := by
    rw [← Complex.re_sum, ← mul_sum, ← map_sum, hq, map_zero, mul_zero, Complex.zero_re]
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hre, mul_zero,
    add_zero]

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  (p : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

omit [DecidableEq s] [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- **The cluster decomposition over a set `E` of photon sites, about a constant spinor `m`**:
`‖f - J m‖²_E = |O| ‖J* f - m‖²_E + ‖Q f‖²_E`. -/
theorem sum_norm_sub_sq_eq_card_mul_add (E : Finset X)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (m : s → ℂ) :
    ∑ k ∈ E, ∑ g, ∑ α, ‖f ((k, g), α) - m α‖ ^ 2 =
      Fintype.card (SignedPerm (Fin (n + 1))) *
          ∑ k ∈ E, ∑ α, ‖clusterMean f (k, α) - m α‖ ^ 2 +
        ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm, mul_sum, sum_comm (s := univ (α := SignedPerm (Fin (n + 1)))),
    ← sum_add_distrib]
  refine sum_congr rfl fun α _ ↦ ?_
  have h : ∀ g, f ((k, g), α) - m α =
      (clusterMean f (k, α) - m α) + clusterRemainder f ((k, g), α) := fun g ↦ by
    rw [clusterRemainder_apply]
    ring
  simp only [h]
  exact sum_norm_add_sq_of_sum_eq_zero _ _ (sum_clusterRemainder_eq_zero f k α)

/-- **FBM1 (chamber-poincare), reduced to the photon Poincaré inequality**: if
`‖ξ - ⟨ξ⟩_E‖²_E ≤ c_E ‖∇_A ξ‖²_E` for the photon spinors over `E` (`⟨ξ⟩_E` the mean over `E`,
the differences along the links in `E`), then for chamber fields
`‖f - P_E f‖²_E ≤ (c_E / c_* + 1/λ_int) (f, 𝓛_A f)_E`, `P_E f` the mean over `E × O`. For a cube of
side `ℓ_E = n` with `c_E = n²/8` this is FBM1's `C_P ℓ_E²`, `C_P = 1/(8 c_*) + 1/λ_int`
(using `1 ≤ n²`). -/
theorem sum_norm_sub_mean_sq_le_chamberEnergyOn (hw0 : ∀ i, 0 < w i) (E : Finset X)
    {cE : ℝ} (hcE : 0 ≤ cE)
    (hE : ∀ ξ : X × s → ℂ, ∑ k ∈ E, ∑ α, ‖ξ (k, α) - (E.card : ℂ)⁻¹ * ∑ k' ∈ E, ξ (k', α)‖ ^ 2 ≤
      cE * ∑ l with l.1 ∈ E ∧ l.1 + p (Pi.single l.2 1) ∈ E, ∑ α, ‖photonDiff p u ξ l α‖ ^ 2)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ k ∈ E, ∑ g, ∑ α,
        ‖f ((k, g), α) - (E.card : ℂ)⁻¹ * ∑ k' ∈ E, clusterMean f (k', α)‖ ^ 2 ≤
      (cE / (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))) +
        (internalGap w)⁻¹) * chamberEnergyOn p u w E f := by
  have hw : ∀ i, 0 ≤ w i := fun i ↦ (hw0 i).le
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set cs := min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))
  have hcs : 0 < cs := div_pos (lt_min (hw0 _) hlam) (by positivity)
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set En := chamberEnergyOn p u w E f
  set G := ∑ l with l.1 ∈ E ∧ l.1 + p (Pi.single l.2 1) ∈ E,
    ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2
  set B := ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2
  rw [sum_norm_sub_sq_eq_card_mul_add E f]
  have hA := hE (clusterMean f)
  have hG : cs * G ≤ N⁻¹ * En := mul_sum_norm_photonDiff_sq_le p u (fun i ↦ hw _) (hw _) E f
  have hB : internalGap w * B ≤ En :=
    internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergyOn p u hw E f
  have hNG : N * G ≤ En / cs := by
    rw [le_div_iff₀ hcs]
    have := mul_le_mul_of_nonneg_left hG hN.le
    rw [mul_inv_cancel_left₀ hN.ne'] at this
    linarith
  have hB' : B ≤ (internalGap w)⁻¹ * En := by
    rw [le_inv_mul_iff₀ hlam]
    exact hB
  calc N * ∑ k ∈ E, ∑ α, ‖clusterMean f (k, α) - (E.card : ℂ)⁻¹ *
        ∑ k' ∈ E, clusterMean f (k', α)‖ ^ 2 + B ≤ N * (cE * G) + B := by
        gcongr
    _ = cE * (N * G) + B := by ring
    _ ≤ cE * (En / cs) + (internalGap w)⁻¹ * En := by gcongr
    _ = _ := by ring

end Poincare

end AffineSignedPerm
