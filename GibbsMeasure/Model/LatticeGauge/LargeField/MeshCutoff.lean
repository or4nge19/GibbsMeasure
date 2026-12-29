/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TentWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The mesh cutoffs of the local resolvents

YM3_main.tex (upstream `5d883a6`), "Local resolvents and their strings" (L37964–37973): for a mesh
cube `□` with centre `y_□` (mesh side `h`), the periodic product cutoff
`h_□(b) = ∏_ν cos (π (x_b - y_□)_ν / (2h))` if `|x_b - y_□|_∞ < h` and `0` otherwise, `x_b` the
midpoint of the bond `b`, least lifts on the support; "the one-dimensional identity
`cos² u + sin² u = 1` gives `∑_□ h_□² = 1`".

* `cosineCutoff u = cos (π u / 2)` for `|u| < 1`, `0` otherwise, the factor at
  `u = (x_b - y_□)_ν / h`; `tsum_cosineCutoff_sub_sq`: `∑_{m ∈ ℤ} cosineCutoff (t - m)² = 1`
  for every real `t`.
* `meshCutoff T h Q q b`: `h_□(b)` on the torus `(ℤ/T)^ι` for the mesh cube `q ∈ (ℤ/Q)^ι` (the
  sites `h q, …, h q + h - 1` of each coordinate), in the carrier's coordinates (the site `x` sits
  at `x + ½`, so `y_□ = h q + h/2` and `x_b = x + ½ + ½ e_{dir b}`), periodised with the period `T`
  in each coordinate; at `T = h Q`, `Q ≥ 2` at most one image lies in the support
  (`eq_of_cosineCutoff_ne_zero`), so it is the least-lift value (a reading of "least lifts").
* `sum_meshCutoff_sq`: `∑_□ h_□(b)² = 1` at `T = h Q`, `h ≥ 1`, `Q ≥ 2` (L37972–37973).
-/

@[expose] public section

open Finset Real

namespace LatticeGauge.LargeField

/-! ### The one-dimensional cutoff -/

/-- **The cosine cutoff** `cos (π u / 2)` on `|u| < 1`, `0` otherwise (L37966–37970, the factor of
`h_□` at `u = (x_b - y_□)_ν / h`). -/
noncomputable def cosineCutoff (u : ℝ) : ℝ :=
  if |u| < 1 then cos (π * u / 2) else 0

theorem cosineCutoff_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : cosineCutoff u = 0 :=
  ite_eq_right (not_lt.2 hu)

theorem abs_lt_one_of_cosineCutoff_ne_zero {u : ℝ} (hu : cosineCutoff u ≠ 0) : |u| < 1 := by
  by_contra h
  exact hu (cosineCutoff_eq_zero (not_lt.1 h))

/-- On `[0, 1)`: `φ(s)² + φ(s - 1)² = cos²(πs/2) + sin²(πs/2) = 1`. -/
theorem cosineCutoff_sq_add_cosineCutoff_sub_one_sq {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    cosineCutoff s ^ 2 + cosineCutoff (s - 1) ^ 2 = 1 := by
  have e1 : cosineCutoff s = cos (π * s / 2) :=
    ite_eq_left (abs_lt.2 ⟨by linarith, h1⟩)
  have e2 : cosineCutoff (s - 1) = sin (π * s / 2) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, cosineCutoff_eq_zero (u := 0 - 1) (by norm_num), mul_zero, zero_div, sin_zero]
    · rw [cosineCutoff, ite_eq_left (abs_lt.2 ⟨by linarith, by linarith⟩),
        show π * (s - 1) / 2 = π * s / 2 - π / 2 by ring, cos_sub_pi_div_two]
  rw [e1, e2, cos_sq_add_sin_sq]

/-- Only the translates `⌊t⌋`, `⌊t⌋ + 1` of `t` meet the support. -/
theorem cosineCutoff_sub_eq_zero (t : ℝ) {m : ℤ} (hm : m ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) :
    cosineCutoff (t - m) = 0 := by
  rw [mem_insert, mem_singleton, not_or] at hm
  have hf := Int.floor_le t
  have hf' := Int.lt_floor_add_one t
  refine cosineCutoff_eq_zero ?_
  rcases lt_or_gt_of_ne hm.1 with h | h
  · have hle : (m : ℝ) ≤ ⌊t⌋ - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hle : (⌊t⌋ : ℝ) + 2 ≤ m := by exact_mod_cast (show ⌊t⌋ + 2 ≤ m by omega)
    rw [abs_of_neg (by linarith)]
    linarith

theorem summable_cosineCutoff_sub_sq (t : ℝ) :
    Summable fun m : ℤ ↦ cosineCutoff (t - m) ^ 2 :=
  summable_of_ne_finset_zero (s := {⌊t⌋, ⌊t⌋ + 1}) fun m hm ↦ by
    rw [cosineCutoff_sub_eq_zero t hm, zero_pow two_ne_zero]

/-- **The one-dimensional partition** `∑_{m ∈ ℤ} φ(t - m)² = 1` (L37972: `cos² u + sin² u = 1`). -/
theorem tsum_cosineCutoff_sub_sq (t : ℝ) : ∑' m : ℤ, cosineCutoff (t - m) ^ 2 = 1 := by
  rw [tsum_eq_sum (s := {⌊t⌋, ⌊t⌋ + 1}) fun m hm ↦ by
      rw [cosineCutoff_sub_eq_zero t hm, zero_pow two_ne_zero],
    sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
  have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = (t - ⌊t⌋) - 1 := by
    push_cast
    ring
  rw [e]
  exact cosineCutoff_sq_add_cosineCutoff_sub_one_sq (sub_nonneg.2 (Int.floor_le t))
    (by linarith [Int.lt_floor_add_one t])

/-- **At most one periodic image in the support** when the period is at least `2`. -/
theorem eq_of_cosineCutoff_ne_zero {Q : ℕ} (hQ : 2 ≤ Q) {s : ℝ} {m m' : ℤ}
    (hm : cosineCutoff (s - Q * m) ≠ 0) (hm' : cosineCutoff (s - Q * m') ≠ 0) : m = m' := by
  obtain ⟨h1a, h1b⟩ := abs_lt.1 (abs_lt_one_of_cosineCutoff_ne_zero hm)
  obtain ⟨h2a, h2b⟩ := abs_lt.1 (abs_lt_one_of_cosineCutoff_ne_zero hm')
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (m : ℝ) + 1 ≤ m' := by exact_mod_cast Int.add_one_le_of_lt h
    nlinarith
  · have hle : (m' : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt h
    nlinarith

/-- With at most one image in the support, the square of the periodisation is the periodisation
of the square. -/
theorem sq_tsum_cosineCutoff {Q : ℕ} (hQ : 2 ≤ Q) (s : ℝ) :
    (∑' m : ℤ, cosineCutoff (s - Q * m)) ^ 2 = ∑' m : ℤ, cosineCutoff (s - Q * m) ^ 2 := by
  by_cases h : ∃ m₀ : ℤ, cosineCutoff (s - Q * m₀) ≠ 0
  · obtain ⟨m₀, hm₀⟩ := h
    have hz (m : ℤ) (hm : m ≠ m₀) : cosineCutoff (s - Q * m) = 0 := by
      by_contra h'
      exact hm (eq_of_cosineCutoff_ne_zero hQ h' hm₀)
    rw [tsum_eq_single m₀ hz, tsum_eq_single m₀ fun m hm ↦ by rw [hz m hm, zero_pow two_ne_zero]]
  · simp only [not_exists, not_not] at h
    simp [h]

/-! ### The mesh cutoffs on the torus -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The mesh cutoff** `h_□(b)` (L37964–37970) of the mesh cube `q ∈ (ℤ/Q)^ι` (side `h`, centre
`y_□ = h q + h/2`) at the bond `b` of `(ℤ/T)^ι` (midpoint `x_b = x + ½ + ½ e_{dir b}` of the
carrier's site positions `x + ½`): `∏_ν ∑_{m ∈ ℤ} cos (π (x_b - y_□ - T m)_ν / (2h))` on the
support. The source's domain is `T = h Q`, `Q ≥ 2` (one image in the support). -/
noncomputable def meshCutoff (T h Q : ℕ) (q : ι → ZMod Q) (b : LatticeLink (ι → ZMod T) ι) : ℝ :=
  ∏ ν, ∑' m : ℤ, cosineCutoff
    ((((b.site ν).val : ℝ) + (if ν = b.dir then 1 else 1 / 2) - h * (q ν).val - h / 2 - T * m) / h)

/-- **The product partition**: for `Q ≥ 2` and every `t : ι → ℝ`,
`∑_{q ∈ (ℤ/Q)^ι} ∏_ν (∑_m φ(t_ν - q_ν - Q m))² = 1`. -/
theorem sum_prod_tsum_cosineCutoff_sq {Q : ℕ} [NeZero Q] (hQ : 2 ≤ Q) (t : ι → ℝ) :
    ∑ q : ι → ZMod Q, ∏ ν, (∑' m : ℤ, cosineCutoff (t ν - (q ν).val - Q * m)) ^ 2 = 1 := by
  rw [← Fintype.prod_sum (fun ν (a : ZMod Q) ↦ (∑' m : ℤ, cosineCutoff (t ν - a.val - Q * m)) ^ 2)]
  refine prod_eq_one fun ν _ ↦ ?_
  simp only [sq_tsum_cosineCutoff hQ]
  refine Eq.trans ?_ (tsum_cosineCutoff_sub_sq (t ν))
  rw [tsum_int_eq_sum_zmod (n := Q) (summable_cosineCutoff_sub_sq (t ν))]
  refine sum_congr rfl fun a _ ↦ tsum_congr fun m ↦ ?_
  push_cast
  rw [sub_sub]

/-- **The mesh cutoffs are a quadratic partition of unity** `∑_□ h_□(b)² = 1` (L37972–37973) at
`T = h Q`, `h ≥ 1`, `Q ≥ 2`. -/
theorem sum_meshCutoff_sq {T h Q : ℕ} [NeZero Q] (hh : 0 < h) (hT : T = h * Q) (hQ : 2 ≤ Q)
    (b : LatticeLink (ι → ZMod T) ι) : ∑ q : ι → ZMod Q, meshCutoff T h Q q b ^ 2 = 1 := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have hT' : (T : ℝ) = h * Q := by rw [hT, Nat.cast_mul]
  refine Eq.trans ?_ (sum_prod_tsum_cosineCutoff_sq hQ fun ν ↦
    (((b.site ν).val : ℝ) + (if ν = b.dir then 1 else 1 / 2) - h / 2) / h)
  refine sum_congr rfl fun q _ ↦ ?_
  rw [meshCutoff, ← prod_pow]
  refine prod_congr rfl fun ν _ ↦ ?_
  congr 1
  refine tsum_congr fun m ↦ congrArg cosineCutoff ?_
  rw [hT']
  field_simp
  ring

end LatticeGauge.LargeField
