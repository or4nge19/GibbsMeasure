/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourier
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Yukawa

/-!
# Radial sums over the half-shifted lattice

For `a > 0` the half-shifted lattice `p_k = 2a (k + ½)`, `k ∈ ℤ^ι` (the antiperiodic momenta
`(2π/n)(ℤ + ½)^ι` for `a = π/n`) has no point within `a` of the coordinate hyperplanes, so each
`p_k` dominates the points `y` of its cube `2a k + [0, 2a)^ι` coordinatewise up to a factor two:
`‖y‖ ≤ 2 ‖p_k‖` (`EuclideanSpace.norm_le_two_mul_norm_shiftedLatticePoint`). Hence, for a radial
weight `h` decreasing on `[0, ∞)`, comparing each term with the integral over its cube,

  `(2a)^d ∑_k h(‖p_k‖) ≤ 2^d ∫ h(‖y‖) dy`
  (`EuclideanSpace.ofReal_pow_mul_tsum_le_lintegral`),

the cube comparison of [PR1] §3.2 ("for a decreasing radial function `h`,
`n^{-3} ∑_p h(|p|) ≤ π^{-3} ∫ h(|y|) dy`"). With `∫_{ℝ³} (m² + |y|²)⁻² dy = π²/m`
(`integral_inv_sq_add_sq_mul_norm_sq_sq`) it gives the antiperiodic momentum sum
`R⁻³ ∑_k ((m² + |p_k|²)²)⁻¹ ≤ (π m)⁻¹` over `p_k = (2π/R)(k + ½)`
(`EuclideanSpace.tsum_ofReal_inv_sq_add_norm_sq_sq_le`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2 and eq:response-four-momentum-sums.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The half-shifted lattice point `p_k = 2a (k + ½)`. -/
def shiftedLatticePoint (a : ℝ) (k : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ 2 * a * (k μ + 1 / 2)

/-- The points of the cube `2a k + [0, 2a)^ι` are at most twice as long as `p_k`. -/
theorem norm_le_two_mul_norm_shiftedLatticePoint {a : ℝ} (ha : 0 < a) (k : ι → ℤ)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxIco (fun μ ↦ 2 * a * k μ) (2 * a)) :
    ‖y‖ ≤ 2 * ‖shiftedLatticePoint a k‖ := by
  have hco : ∀ μ, y μ ^ 2 ≤ (2 * (2 * a * (k μ + 1 / 2))) ^ 2 := fun μ ↦ by
    obtain ⟨h1, h2⟩ := hy μ
    rcases le_or_gt 0 (k μ) with hk | hk
    · have hk' : (0 : ℝ) ≤ k μ := by exact_mod_cast hk
      have hy0 : 0 ≤ y μ := le_trans (by positivity) h1
      exact pow_le_pow_left₀ hy0 (by nlinarith) 2
    · have hk' : (k μ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have hy0 : y μ ≤ 0 := by nlinarith
      rw [← neg_sq (y μ), ← neg_sq (2 * _)]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq zero_le_two,
    ← Real.sqrt_mul (sq_nonneg 2), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun μ _ ↦ ?_)
  simp only [shiftedLatticePoint, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]
  calc y μ ^ 2 ≤ (2 * (2 * a * (k μ + 1 / 2))) ^ 2 := hco μ
    _ = 2 ^ 2 * (2 * a * (k μ + 1 / 2)) ^ 2 := by ring

omit [Fintype ι] in
theorem boxIco_shiftedLattice_disjoint {a : ℝ} (ha : 0 < a) :
    Pairwise fun k l : ι → ℤ ↦
      Disjoint (boxIco (fun μ ↦ 2 * a * k μ) (2 * a)) (boxIco (fun μ ↦ 2 * a * l μ) (2 * a)) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun y hk hl ↦ hkl ?_
  funext μ
  obtain ⟨h1, h2⟩ := hk μ
  obtain ⟨h3, h4⟩ := hl μ
  have e1 : (k μ : ℝ) ≤ y μ / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e2 : y μ / (2 * a) < k μ + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have e3 : (l μ : ℝ) ≤ y μ / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e4 : y μ / (2 * a) < l μ + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h5 : ((k μ : ℤ) : ℝ) < ((l μ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h6 : ((l μ : ℤ) : ℝ) < ((k μ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h5' := Int.cast_lt.1 h5
  have h6' := Int.cast_lt.1 h6
  omega

/-- **The cube comparison for radial weights**: for `h` decreasing on `[0, ∞)`,
`(2a)^d ∑_k h(‖p_k‖) ≤ 2^d ∫ h(‖y‖) dy` over the half-shifted lattice `p_k = 2a(k + ½)`. -/
theorem ofReal_pow_mul_tsum_le_lintegral {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ≥0∞}
    (hh : AntitoneOn h (Ici 0)) (hm : Measurable h) :
    ENNReal.ofReal (2 * a) ^ Fintype.card ι * ∑' k : ι → ℤ, h ‖shiftedLatticePoint a k‖ ≤
      2 ^ Fintype.card ι * ∫⁻ y : EuclideanSpace ℝ ι, h ‖y‖ := by
  set C : (ι → ℤ) → Set (EuclideanSpace ℝ ι) := fun k ↦ boxIco (fun μ ↦ 2 * a * k μ) (2 * a)
  set g : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y ↦ h ((1 / 2 : ℝ) * ‖y‖)
  have hg : Measurable g := hm.comp (measurable_const.mul measurable_norm)
  have hterm : ∀ k, ENNReal.ofReal (2 * a) ^ Fintype.card ι * h ‖shiftedLatticePoint a k‖ ≤
      ∫⁻ y in C k, g y := fun k ↦ by
    have hvol : volume (C k) = ENNReal.ofReal (2 * a) ^ Fintype.card ι := volume_boxIco _ _
    rw [← hvol, mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono hg fun y hy ↦ ?_
    have hle := norm_le_two_mul_norm_shiftedLatticePoint ha k hy
    exact hh (by simp only [mem_Ici]; positivity) (norm_nonneg _) (by linarith)
  have hsum : ∑' k, ∫⁻ y in C k, g y ≤ ∫⁻ y, g y := by
    rw [← lintegral_iUnion (fun k ↦ measurableSet_boxIco _ _) (boxIco_shiftedLattice_disjoint ha)]
    exact setLIntegral_le_lintegral _ _
  have hscale : ∫⁻ y, g y = 2 ^ Fintype.card ι * ∫⁻ y : EuclideanSpace ℝ ι, h ‖y‖ := by
    have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ ι))
      (r := (1 / 2 : ℝ)) (by norm_num)
    have e : ∀ y : EuclideanSpace ℝ ι, g y = (fun z ↦ h ‖z‖) ((1 / 2 : ℝ) • y) := fun y ↦ by
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hl := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (f := fun z ↦ h ‖z‖) (hm.comp measurable_norm) (measurable_const_smul (1 / 2 : ℝ))
    rw [hmap, lintegral_smul_measure] at hl
    simp_rw [e]
    rw [← hl, finrank_euclideanSpace, one_div, inv_pow, inv_inv,
      abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      smul_eq_mul]
  rw [← hscale, ← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum hterm).trans hsum

/-- The radial weight `t ↦ ((m² + t²)²)⁻¹` decreases on `[0, ∞)` for `m ≠ 0`. -/
theorem antitoneOn_ofReal_inv_sq_add_sq_sq {m : ℝ} (hm : m ≠ 0) :
    AntitoneOn (fun t : ℝ ↦ ENNReal.ofReal (((m ^ 2 + t ^ 2) ^ 2)⁻¹)) (Ici 0) := by
  intro s hs t ht hst
  have hm2 : 0 < m ^ 2 := by positivity
  refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
  have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- **The antiperiodic momentum sum** ([PR1] eq:response-four-momentum-sums, first two bounds):
for the momenta `p_k = (2π/R)(k + ½)`, `k ∈ ℤ³`, `R > 0`,
`R⁻³ ∑_k ((m² + |p_k|²)²)⁻¹ ≤ (π m)⁻¹` (on the lattice of side `n`, `R = n`; on the torus of
side `R`, the momenta `P`). -/
theorem tsum_ofReal_inv_sq_add_norm_sq_sq_le {R : ℝ} (hR : 0 < R) {m : ℝ} (hm : 0 < m) :
    (ENNReal.ofReal R ^ 3)⁻¹ * ∑' k : Fin 3 → ℤ,
      ENNReal.ofReal (((m ^ 2 + ‖shiftedLatticePoint (Real.pi / R) k‖ ^ 2) ^ 2)⁻¹) ≤
        ENNReal.ofReal ((Real.pi * m)⁻¹) := by
  have hπ := Real.pi_pos
  have hn' : (0 : ℝ) < R := hR
  have hcmp := ofReal_pow_mul_tsum_le_lintegral (ι := Fin 3) (a := Real.pi / R) (by positivity)
    (antitoneOn_ofReal_inv_sq_add_sq_sq hm.ne') (by fun_prop)
  have hint : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (((m ^ 2 + ‖y‖ ^ 2) ^ 2)⁻¹) =
      ENNReal.ofReal (Real.pi ^ 2 / m) := by
    have h := integral_inv_sq_add_sq_mul_norm_sq_sq (V := EuclideanSpace ℝ (Fin 3)) (by simp) hm
      one_pos
    have hi := integrable_inv_sq_add_sq_mul_norm_sq_sq (V := EuclideanSpace ℝ (Fin 3)) (by simp)
      hm one_pos
    simp only [one_pow, one_mul, mul_one] at h hi
    rw [← h, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ξ ↦ by positivity)]
  rw [hint, Fintype.card_fin] at hcmp
  set S := ∑' k : Fin 3 → ℤ,
    ENNReal.ofReal (((m ^ 2 + ‖shiftedLatticePoint (Real.pi / R) k‖ ^ 2) ^ 2)⁻¹)
  set c := ENNReal.ofReal (8 * Real.pi ^ 3)
  have hc0 : c ≠ 0 := by simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : ENNReal.ofReal (2 * (Real.pi / R)) ^ 3 = c * (ENNReal.ofReal R ^ 3)⁻¹ := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow
      hn'.le, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  have e2 : (2 : ℝ≥0∞) ^ 3 * ENNReal.ofReal (Real.pi ^ 2 / m) =
      c * ENNReal.ofReal ((Real.pi * m)⁻¹) := by
    rw [show (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e1, e2, mul_assoc] at hcmp
  exact (ENNReal.mul_le_mul_iff_right hc0 hc).1 hcmp

end EuclideanSpace
