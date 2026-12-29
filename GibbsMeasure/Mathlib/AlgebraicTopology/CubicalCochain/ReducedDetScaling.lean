/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ReducedDetSides
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Trigonometric.CosProd
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeHeat
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The reduced determinant of the scalar Laplacian of the three-torus under scaling

For sides `m = (m₀, m₁, m₂)`, `ℒ(m) = log det′Δ₀` of the scalar Laplacian of `∏ᵢ ℤ/mᵢ`
(`reducedLogDet`) is the sum of `log λ(p)` over the momenta, `λ(p) = ∑_μ 4 sin²(π p_μ / m_μ)`
(`scalarReducedDet_pi_zmod`). Summing first over the momentum `k` of the first coordinate, with
the transverse eigenvalue `M = 2cosh ω - 2` of the transverse momentum `p'`, the factorizations
`∏_k (2cosh ω - 2cos(2πk/m₀)) = 4 sinh²(m₀ω/2)` and `∏_{k≠0} 4 sin²(πk/m₀) = m₀²` give

`ℒ(m₀, m₁, m₂) = 2 log m₀ + ∑_{p'} log(4 sinh²(m₀ ω(p')/2))` (`reducedLogDet_cons`).

With `g(z) = -log(1 - e^{-2z})`, `log(4 sinh²(jz)) - j log(4 sinh² z) ≤ 2j g(z)`, so enlarging
the first side `j` times costs at most `2 log(jm₀) - 2j log m₀ + 2j ∑_{p'} g(m₀ω(p')/2)`
(`reducedLogDet_cons_mul_sub_le`). When the transverse sides are at most `j m₀`, the transverse
rates satisfy `m₀ω/2 ≥ c_j |k'|`, `c_j = 1.6/j`, and the sum is at most
`G_j = (1 + j/3.2) 2j²/2.56` (`sum_transverseTail_le`). Telescoping the three sides gives

`½(ℒ(jn, jn, jn) - j³ ℒ(n, n, n)) ≤ -(j³ - 1) log n + K_j`, `K_j = (1 + j + j²)(log j + j G_j)`

(`reducedLogDet_scale_le`). The logarithm `log n` cancels the scale dependence of a Gaussian
normalization on the torus, which a bulk bound on the determinant would lose.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §4.1, `eq:transfer-photon-logdet`,
  `eq:transfer-photon-one-direction`, `eq:transfer-photon-side-difference`, L721–824.

## Searches

The carrier has `scalarReducedDet_pi_zmod` (the momentum product) and no estimate of it; Mathlib
`d13f23b7` has no determinant of a torus Laplacian.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace CubicalCochain

/-! ### Definitions -/

/-- `ℒ(m) = log det′Δ₀` of the scalar Laplacian of the torus `∏ᵢ ℤ/mᵢ`, `i : Fin 3`. -/
def reducedLogDet (m : Fin 3 → ℕ) [∀ i, NeZero (m i)] : ℝ :=
  Real.log (scalarReducedDet (fun μ : Fin 3 ↦ (Pi.single μ 1 : ∀ i, ZMod (m i))))

theorem reducedLogDet_congr {m m' : Fin 3 → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (m' i)]
    (h : m = m') : reducedLogDet m = reducedLogDet m' := by
  subst h
  rfl

/-- The eigenvalue `∑_μ 4 sin²(π p_μ / m_μ)` of the scalar Laplacian at the momentum `p`. -/
def laplacianEigenvalue {d : ℕ} (m : Fin d → ℕ) (p : ∀ i, ZMod (m i)) : ℝ :=
  latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / m μ)

/-- The lattice Laplace symbol at torus momentum has the usual sine-square formula. -/
theorem laplacianEigenvalue_apply {d : ℕ} (m : Fin d → ℕ) (p : ∀ i, ZMod (m i)) :
    laplacianEigenvalue m p = ∑ μ, 4 * Real.sin (π * (p μ).val / m μ) ^ 2 := by
  unfold laplacianEigenvalue latticeLaplaceSymbol
  refine sum_congr rfl fun μ _ ↦ ?_
  congr 2
  ring

/-- The transverse rate `ω(p') = 2 arsinh(√M/2)`, `2cosh ω = 2 + M`, of the transverse
eigenvalue `M = laplacianEigenvalue t p'`. -/
def transverseRate (t : Fin 2 → ℕ) (p : ∀ i, ZMod (t i)) : ℝ :=
  2 * Real.arsinh (√(laplacianEigenvalue t p) / 2)

instance neZero_cons {k : ℕ} (a : ℕ) [NeZero a] (t : Fin k → ℕ) [∀ i, NeZero (t i)]
    (i : Fin (k + 1)) : NeZero ((Fin.cons a t : Fin (k + 1) → ℕ) i) := by
  cases i using Fin.cases with
  | zero => simpa using ‹NeZero a›
  | succ i => simpa using ‹∀ i, NeZero (t i)› i

/-! ### The eigenvalues -/

theorem four_mul_sin_sq_pos {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    0 < 4 * Real.sin (π * k / m) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hk.trans hkm
  have h1 : 0 < π * k / m := by positivity
  have h2 : π * k / m < π := by
    rw [div_lt_iff₀ hm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hkm) pi_pos
  have := Real.sin_pos_of_pos_of_lt_pi h1 h2
  positivity

theorem laplacianEigenvalue_nonneg {d : ℕ} (m : Fin d → ℕ) (p : ∀ i, ZMod (m i)) :
    0 ≤ laplacianEigenvalue m p := latticeLaplaceSymbol_nonneg _

theorem laplacianEigenvalue_le {d : ℕ} (m : Fin d → ℕ) (p : ∀ i, ZMod (m i)) :
    laplacianEigenvalue m p ≤ 4 * d := by
  rw [laplacianEigenvalue_apply]
  calc (∑ μ, 4 * Real.sin (π * (p μ).val / m μ) ^ 2) ≤ ∑ _μ : Fin d, (4 : ℝ) :=
        sum_le_sum fun μ _ ↦ by nlinarith [Real.sin_sq_le_one (π * (p μ).val / m μ)]
    _ = 4 * d := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem laplacianEigenvalue_pos {d : ℕ} {m : Fin d → ℕ} [∀ i, NeZero (m i)]
    {p : ∀ i, ZMod (m i)} (hp : p ≠ 0) : 0 < laplacianEigenvalue m p := by
  rw [laplacianEigenvalue_apply]
  obtain ⟨μ, hμ⟩ : ∃ μ, p μ ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext h)
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun μ ↦ 4 * Real.sin (π * (p μ).val / m μ) ^ 2)
    (fun _ _ ↦ by positivity) (mem_univ μ))
  exact four_mul_sin_sq_pos (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).2 hμ)) (ZMod.val_lt _)

/-- `ℒ(m) = ∑_p log λ(p)` over all momenta (the zero momentum contributes `log 0 = 0`). -/
theorem reducedLogDet_eq_sum (m : Fin 3 → ℕ) [∀ i, NeZero (m i)] :
    reducedLogDet m = ∑ p : ∀ i, ZMod (m i), Real.log (laplacianEigenvalue m p) := by
  rw [reducedLogDet, scalarReducedDet_pi_zmod]
  simp_rw [← laplacianEigenvalue_apply m]
  change Real.log (∏ p ∈ univ.erase 0, laplacianEigenvalue m p) = _
  rw [Real.log_prod (fun p hp ↦ (laplacianEigenvalue_pos (ne_of_mem_erase hp)).ne')]
  refine sum_erase _ ?_
  have h0 : laplacianEigenvalue m 0 = 0 := by simp [laplacianEigenvalue_apply]
  change Real.log (laplacianEigenvalue m 0) = 0
  rw [h0, Real.log_zero]

/-- A sum over `ZMod m` of a function of the representative is the sum over `range m`. -/
theorem sum_zmod_val (m : ℕ) [NeZero m] (f : ℕ → ℝ) :
    ∑ a : ZMod m, f a.val = ∑ k ∈ range m, f k := by
  refine sum_nbij' (fun a ↦ a.val) (fun k ↦ (k : ZMod m)) (fun a _ ↦ ?_) (fun k _ ↦ mem_univ _)
    (fun a _ ↦ ZMod.natCast_zmod_val a) (fun k hk ↦ ?_) (fun a _ ↦ rfl)
  · simpa using ZMod.val_lt a
  · exact ZMod.val_cast_of_lt (mem_range.1 hk)

/-! ### Summing out the first coordinate -/

/-- The momenta with zero transverse part: `∑_{k} log λ = 2 log m₀`. -/
theorem sum_range_log_four_mul_sin_sq (a : ℕ) [NeZero a] :
    ∑ k ∈ range a, Real.log (4 * Real.sin (π * k / a) ^ 2) = 2 * Real.log a := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_div, Real.sin_zero]
  have hpos : ∀ k ∈ range n, 4 * Real.sin (π * ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 :=
    fun k hk ↦ (four_mul_sin_sq_pos (Nat.succ_pos k) (by simpa using mem_range.1 hk)).ne'
  rw [← Real.log_prod hpos]
  have h := Real.prod_range_four_sin_sq n
  push_cast at h ⊢
  rw [h, Real.log_pow]
  norm_num

/-- The momenta with a transverse eigenvalue `M > 0`: `∑_k log(4sin²(πk/m₀) + M) =
log(4 sinh²(m₀ω/2))`, `ω = 2 arsinh(√M/2)`. -/
theorem sum_range_log_four_mul_sin_sq_add (a : ℕ) [NeZero a] {M : ℝ} (hM : 0 < M) :
    ∑ k ∈ range a, Real.log (4 * Real.sin (π * k / a) ^ 2 + M) =
      Real.log (4 * Real.sinh (a * (2 * Real.arsinh (√M / 2)) / 2) ^ 2) := by
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  set ω := 2 * Real.arsinh (√M / 2)
  have hcosh : 2 * Real.cosh ω = 2 + M := by
    have hs : Real.sinh (Real.arsinh (√M / 2)) = √M / 2 := Real.sinh_arsinh _
    have hc := Real.cosh_sq (Real.arsinh (√M / 2))
    rw [show ω = 2 * Real.arsinh (√M / 2) from rfl, Real.cosh_two_mul, hc, hs]
    have := Real.sq_sqrt hM.le
    nlinarith
  have hfac : ∀ k ∈ range a, 4 * Real.sin (π * k / a) ^ 2 + M =
      2 * Real.cosh ω - 2 * Real.cos (2 * π * k / a) := by
    intro k _
    rw [hcosh]
    have h2 : 2 * π * k / a = 2 * (π * k / a) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  have hpos : ∀ k ∈ range a, 4 * Real.sin (π * k / a) ^ 2 + M ≠ 0 :=
    fun k _ ↦ (add_pos_of_nonneg_of_pos (by positivity) hM).ne'
  rw [← Real.log_prod hpos, prod_congr rfl hfac, Real.prod_range_two_cosh_sub_two_cos ha]

/-- **The one-direction formula** ([VT] `eq:transfer-photon-one-direction`):
`ℒ(m₀, t) = 2 log m₀ + ∑_{p'} log(4 sinh²(m₀ ω(p')/2))`. -/
theorem reducedLogDet_cons (a : ℕ) [NeZero a] (t : Fin 2 → ℕ) [∀ i, NeZero (t i)] :
    reducedLogDet (Fin.cons a t) = 2 * Real.log a +
      ∑ p : ∀ i, ZMod (t i), Real.log (4 * Real.sinh (a * transverseRate t p / 2) ^ 2) := by
  let e : ZMod a × (∀ i : Fin 2, ZMod (t i)) ≃ ∀ i : Fin 3, ZMod ((Fin.cons a t : Fin 3 → ℕ) i) :=
    Fin.consEquiv fun i : Fin 3 ↦ ZMod ((Fin.cons a t : Fin 3 → ℕ) i)
  rw [reducedLogDet_eq_sum, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  have hev : ∀ (x : ZMod a) (p : ∀ i, ZMod (t i)), laplacianEigenvalue (Fin.cons a t) (e (x, p)) =
      4 * Real.sin (π * x.val / a) ^ 2 + laplacianEigenvalue t p := by
    intro x p
    rw [laplacianEigenvalue_apply, laplacianEigenvalue_apply, Fin.sum_univ_succ]
    rfl
  have hslice : ∀ p : ∀ i, ZMod (t i),
      ∑ x : ZMod a, Real.log (laplacianEigenvalue (Fin.cons a t) (e (x, p))) =
        (if p = 0 then 2 * Real.log a else 0) +
          Real.log (4 * Real.sinh (a * transverseRate t p / 2) ^ 2) := by
    intro p
    simp only [hev]
    rw [sum_zmod_val a (fun k ↦ Real.log (4 * Real.sin (π * k / a) ^ 2 +
      laplacianEigenvalue t p))]
    by_cases hp : p = 0
    · subst hp
      have h0 : laplacianEigenvalue t 0 = 0 := by simp [laplacianEigenvalue_apply]
      simp only [h0, add_zero, ↓reduceIte, transverseRate, Real.sqrt_zero, zero_div,
        Real.arsinh_zero, mul_zero, Real.sinh_zero]
      rw [sum_range_log_four_mul_sin_sq]
      norm_num
    · simp only [hp, ↓reduceIte, zero_add]
      rw [sum_range_log_four_mul_sin_sq_add a (laplacianEigenvalue_pos hp)]
      rfl
  simp only [hslice, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

/-! ### Enlarging one side -/

/-- The transverse tail `∑_{p'} g(m₀ω(p')/2)`, `g(z) = -log(1 - e^{-2z})` ([VT] L770–780). -/
def transverseTail (a : ℕ) (t : Fin 2 → ℕ) [∀ i, NeZero (t i)] : ℝ :=
  ∑ p : ∀ i, ZMod (t i), -Real.log (1 - Real.exp (-(a * transverseRate t p)))

theorem transverseRate_nonneg (t : Fin 2 → ℕ) (p : ∀ i, ZMod (t i)) : 0 ≤ transverseRate t p := by
  have := Real.arsinh_nonneg_iff.2 (div_nonneg (Real.sqrt_nonneg (laplacianEigenvalue t p))
    zero_le_two)
  rw [transverseRate]
  positivity

/-- `log(4 sinh²(jz)) - j log(4 sinh² z) ≤ -2j log(1 - e^{-2z})` for `z ≥ 0`
([VT] L770–774; both sides vanish at `z = 0`). -/
theorem log_four_sinh_sq_mul_sub_le {z : ℝ} (hz : 0 ≤ z) {j : ℕ} (hj : 1 ≤ j) :
    Real.log (4 * Real.sinh (j * z) ^ 2) - j * Real.log (4 * Real.sinh z ^ 2) ≤
      2 * j * -Real.log (1 - Real.exp (-(2 * z))) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  have hfac : ∀ y : ℝ, 4 * Real.sinh y ^ 2 = Real.exp (2 * y) * (1 - Real.exp (-(2 * y))) ^ 2 := by
    intro y
    rw [Real.sinh_eq]
    have h1 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : Real.exp (-(2 * y)) = Real.exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, h2]
    linear_combination (2 * (Real.exp y * Real.exp (-y)) -
      Real.exp (-y) ^ 2 * (Real.exp y * Real.exp (-y) + 1)) * h3
  have hpos : ∀ y : ℝ, 0 < y → 0 < 1 - Real.exp (-(2 * y)) := fun y hy ↦ by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hjz : 0 < j * z := mul_pos (by exact_mod_cast hj) hz
  have hlog : ∀ y : ℝ, 0 < y →
      Real.log (4 * Real.sinh y ^ 2) = 2 * y + 2 * Real.log (1 - Real.exp (-(2 * y))) := by
    intro y hy
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' (pow_pos (hpos y hy) 2).ne', Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  rw [hlog _ hjz, hlog _ hz]
  have hle : Real.log (1 - Real.exp (-(2 * (j * z)))) ≤ 0 :=
    Real.log_nonpos (hpos _ hjz).le (by linarith [Real.exp_pos (-(2 * (j * z)))])
  nlinarith

/-- **Enlarging the first side `j` times** ([VT] `eq:transfer-photon-side-difference`):
`ℒ(jm₀, t) - j ℒ(m₀, t) ≤ 2 log(jm₀) - 2j log m₀ + 2j ∑_{p'} g(m₀ω(p')/2)`. -/
theorem reducedLogDet_cons_mul_sub_le (a : ℕ) [NeZero a] {j : ℕ} [NeZero j] (t : Fin 2 → ℕ)
    [∀ i, NeZero (t i)] :
    reducedLogDet (Fin.cons (j * a) t) - j * reducedLogDet (Fin.cons a t) ≤
      2 * Real.log (j * a : ℕ) - 2 * j * Real.log a + 2 * j * transverseTail a t := by
  rw [reducedLogDet_cons, reducedLogDet_cons, transverseTail, mul_add, mul_sum, mul_sum]
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (NeZero.ne j)
  have key : ∀ p : ∀ i, ZMod (t i),
      Real.log (4 * Real.sinh (((j * a : ℕ) : ℝ) * transverseRate t p / 2) ^ 2) -
        j * Real.log (4 * Real.sinh (a * transverseRate t p / 2) ^ 2) ≤
      2 * j * -Real.log (1 - Real.exp (-(a * transverseRate t p))) := by
    intro p
    have h := log_four_sinh_sq_mul_sub_le (z := a * transverseRate t p / 2)
      (by have := transverseRate_nonneg t p; positivity) hj
    have e1 : ((j * a : ℕ) : ℝ) * transverseRate t p / 2 = j * (a * transverseRate t p / 2) := by
      push_cast; ring
    have e2 : 2 * (a * transverseRate t p / 2) = a * transverseRate t p := by ring
    rw [e1]
    rwa [e2] at h
  have hsum := sum_le_sum fun p (_ : p ∈ univ) ↦ key p
  rw [sum_sub_distrib] at hsum
  have : (2 : ℝ) * j * Real.log a = j * (2 * Real.log a) := by ring
  rw [this]
  linarith

/-! ### The transverse tail -/

/-- `sinh(0.4 s) ≤ s/2` for `0 ≤ s ≤ √8`, i.e. `ω = 2 arsinh(s/2) ≥ 0.8 s`. -/
theorem sinh_mul_le_half {s : ℝ} (hs : 0 ≤ s) (hs8 : s ^ 2 ≤ 8) :
    Real.sinh (0.4 * s) ≤ s / 2 := by
  have hs2 : s ≤ 2.83 := by nlinarith
  have hsinh : Real.sinh 1.132 ≤ 1.415 := by
    have he : Real.exp 1.132 < 3.14 := by
      have h1 := Real.exp_one_lt_d9
      have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 0.132) (by norm_num) (by norm_num)
      have h3 : Real.exp 1.132 = Real.exp 1 * Real.exp 0.132 := by
        rw [← Real.exp_add]; norm_num
      rw [h3]
      calc Real.exp 1 * Real.exp 0.132 < 2.7182818286 * (1 / (1 - 0.132)) :=
            mul_lt_mul'' h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ < 3.14 := by norm_num
    have hpos := Real.exp_pos 1.132
    rw [Real.sinh_eq, Real.exp_neg]
    have hinv : (Real.exp 1.132)⁻¹ ≥ 1 / 3.14 := by
      rw [ge_iff_le, one_div]
      exact inv_anti₀ hpos he.le
    rw [one_div] at hinv
    nlinarith
  have hτ0 : 0 ≤ s / 2.83 := by positivity
  have hτ1 : s / 2.83 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hs2
  have h := Real.sinh_mul_le_mul_sinh (a := 1.132) (by norm_num) hτ0 hτ1
  have heq : s / 2.83 * 1.132 = 0.4 * s := by ring
  rw [heq] at h
  calc Real.sinh (0.4 * s) ≤ s / 2.83 * Real.sinh 1.132 := h
    _ ≤ s / 2.83 * 1.415 := mul_le_mul_of_nonneg_left hsinh hτ0
    _ = s / 2 := by ring

/-- `ω(p') ≥ 0.8 √M` for a transverse eigenvalue `M ≤ 8`. -/
theorem le_transverseRate (t : Fin 2 → ℕ) (p : ∀ i, ZMod (t i)) :
    0.8 * √(laplacianEigenvalue t p) ≤ transverseRate t p := by
  set s := √(laplacianEigenvalue t p)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs8 : s ^ 2 ≤ 8 := by
    rw [Real.sq_sqrt (laplacianEigenvalue_nonneg t p)]
    have := laplacianEigenvalue_le t p
    norm_num at this
    linarith
  have h := sinh_mul_le_half hs hs8
  rw [← Real.arsinh_le_arsinh, Real.arsinh_sinh] at h
  rw [transverseRate]
  linarith

/-- **Jordan's bound on the lattice eigenvalue**: `4 sin²(π a.val / m) ≥ 16 k²/m²` with
`k = a.valMinAbs` the centred representative. -/
theorem sixteen_mul_sq_div_le_four_mul_sin_sq {m : ℕ} [NeZero m] (a : ZMod m) :
    16 * (a.valMinAbs : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 4 * Real.sin (π * a.val / m) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set k : ℤ := a.valMinAbs
  have hval : (a.val : ℝ) = k + (if a.val ≤ m / 2 then 0 else (m : ℝ)) := by
    have h := ZMod.val_eq_ite_valMinAbs a
    split_ifs at h ⊢
    · have h2 : (a.val : ℤ) = k := by simpa using h
      rw [add_zero]
      exact_mod_cast h2
    · have h2 : (a.val : ℤ) = k + m := by simpa using h
      exact_mod_cast h2
  have hsin : Real.sin (π * a.val / m) ^ 2 = Real.sin (π * k / m) ^ 2 := by
    rw [hval]
    split_ifs
    · simp
    · have : π * (k + m) / m = π * k / m + (1 : ℤ) * π := by field_simp; push_cast; ring
      rw [this, Real.sin_add_int_mul_pi]
      simp
  rw [hsin]
  have hk : 2 * |(k : ℝ)| ≤ m := by
    have h1 := ZMod.natAbs_valMinAbs_le a
    have h2 : 2 * k.natAbs ≤ m := by omega
    have h3 : (2 * k.natAbs : ℝ) ≤ m := by exact_mod_cast h2
    rwa [Nat.cast_natAbs, Int.cast_abs] at h3
  set x := π * k / m with hxdef
  have hx : |x| ≤ π / 2 := by
    rw [hxdef, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hm, div_le_iff₀ hm]
    nlinarith [pi_pos]
  have hj : 2 / π * |x| ≤ |Real.sin x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx ⊢
      exact (Real.mul_le_sin h hx).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hx ⊢
      have h1 := Real.mul_le_sin (neg_nonneg.2 h) hx
      rw [Real.sin_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hjsq := pow_le_pow_left₀ (by positivity) hj 2
  rw [mul_pow, sq_abs, sq_abs] at hjsq
  have h4 : (2 / π) ^ 2 * x ^ 2 = 4 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
    rw [hxdef]
    field_simp
    ring
  have h16 : 16 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 = 4 * (4 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 2)) := by ring
  rw [h4] at hjsq
  rw [h16]
  linarith

/-- `∑_{a : ℤ/m} y^{|a|} ≤ (1 + y)/(1 - y)` over the centred representatives, `0 ≤ y < 1`. -/
theorem sum_pow_natAbs_valMinAbs_le (m : ℕ) [NeZero m] {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∑ a : ZMod m, y ^ a.valMinAbs.natAbs ≤ (1 + y) / (1 - y) := by
  have hf : HasSum (fun i : ℤ ↦ y ^ i.natAbs) ((1 - y)⁻¹ + y * (1 - y)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa using hasSum_geometric_of_lt_one hy0 hy1
    · have h := (hasSum_geometric_of_lt_one hy0 hy1).mul_left y
      refine h.congr_fun fun n ↦ ?_
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
  have hs := sum_le_hasSum (Finset.univ.image fun a : ZMod m ↦ a.valMinAbs)
    (fun i _ ↦ pow_nonneg hy0 _) hf
  rw [Finset.sum_image fun a _ b _ h ↦ ZMod.valMinAbs_inj.1 h] at hs
  have hne : (1 - y) ≠ 0 := by linarith
  calc ∑ a : ZMod m, y ^ a.valMinAbs.natAbs ≤ (1 - y)⁻¹ + y * (1 - y)⁻¹ := hs
    _ = (1 + y) / (1 - y) := by field_simp

/-- `-log(1 - e^{-u}) ≤ e^{-u}(1 + 1/u)` for `u > 0`. -/
theorem neg_log_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    -Real.log (1 - Real.exp (-u)) ≤ Real.exp (-u) * (1 + 1 / u) := by
  have he : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-u) := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have heu : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hge : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hexp : 0 < Real.exp u - 1 := by linarith
  -- `1/(1 - e^{-u}) - 1 = 1/(e^u - 1)`
  have hid : (1 - Real.exp (-u))⁻¹ - 1 = Real.exp (-u) * (1 + 1 / (Real.exp u - 1)) := by
    field_simp
    linear_combination Real.exp (-u) * heu
  have h2 : 1 / (Real.exp u - 1) ≤ 1 / u := one_div_le_one_div_of_le hu hge
  have h3 : Real.exp (-u) * (1 + 1 / (Real.exp u - 1)) ≤ Real.exp (-u) * (1 + 1 / u) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  linarith

/-- The constant `G_j = (1 + j/3.2) · 2j²/2.56` of the transverse tail ([VT] L736–738). -/
def reducedLogDetTailConst (j : ℝ) : ℝ := (1 + j / 3.2) * (2 * j ^ 2 / 2.56)

/-- **The transverse tail bound** ([VT] L782–810): if `a ≤ tᵢ ≤ j a`, the transverse rates obey
`a ω(p')/2 ≥ c_j |k'|`, `c_j = 1.6/j`, and `∑_{p'} g(aω(p')/2) ≤ G_j`. -/
theorem transverseTail_le {a j : ℕ} [NeZero a] [NeZero j] (t : Fin 2 → ℕ) [∀ i, NeZero (t i)]
    (ht : ∀ i, t i ≤ j * a) : transverseTail a t ≤ reducedLogDetTailConst j := by
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
  set c : ℝ := 1.6 / j with hc
  have hc0 : 0 < c := by positivity
  set b : ℝ := c / √2 with hb
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hb0 : 0 < b := by positivity
  set y : ℝ := Real.exp (-(2 * b)) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : (∀ i, ZMod (t i)) → Fin 2 → ℤ := fun p i ↦ (p i).valMinAbs
  -- the per-momentum bound
  have hpt : ∀ p : ∀ i, ZMod (t i),
      -Real.log (1 - Real.exp (-(a * transverseRate t p))) ≤
        (1 + 1 / (2 * c)) * (∏ i, y ^ (k p i).natAbs - if p = 0 then 1 else 0) := by
    intro p
    by_cases hp : p = 0
    · subst hp
      have h0 : laplacianEigenvalue t 0 = 0 := by simp [laplacianEigenvalue_apply]
      have hk0 : ∀ i, (k 0 i).natAbs = 0 := fun i ↦ by simp [k]
      simp [transverseRate, h0, hk0]
    · simp only [hp, ↓reduceIte]
      set S : ℝ := ∑ i, ((k p i : ℤ) : ℝ) ^ 2 with hS
      -- `M ≥ 16 S / (ja)²`
      have hM : 16 * S / ((j : ℝ) * a) ^ 2 ≤ laplacianEigenvalue t p := by
        rw [laplacianEigenvalue_apply, hS, mul_sum, sum_div]
        refine sum_le_sum fun i _ ↦ le_trans ?_ (sixteen_mul_sq_div_le_four_mul_sin_sq (p i))
        have hti : (0 : ℝ) < t i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (t i))
        have hti' : (t i : ℝ) ≤ j * a := by exact_mod_cast ht i
        rw [mul_div_assoc, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
          (pow_pos hti 2) (pow_le_pow_left₀ hti.le hti' 2)) (by norm_num)
      -- `S ≥ 1` and `S ≥ (|k₀| + |k₁|)²/2`
      have hS1 : 1 ≤ S := by
        obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
          by_contra h
          push Not at h
          exact hp (funext h)
        have hki : k p i ≠ 0 := by simpa [k, ZMod.valMinAbs_eq_zero] using hi
        have h1 : (1 : ℝ) ≤ ((k p i : ℤ) : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ (k p i) ^ 2 := by
            have := Int.one_le_abs hki
            nlinarith [sq_abs (k p i)]
          exact_mod_cast this
        exact h1.trans (single_le_sum (f := fun i ↦ ((k p i : ℤ) : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i))
      have hSabs : (∑ i, |((k p i : ℤ) : ℝ)|) ^ 2 ≤ 2 * S := by
        rw [hS, Fin.sum_univ_two, Fin.sum_univ_two]
        nlinarith [sq_abs ((k p 0 : ℤ) : ℝ), sq_abs ((k p 1 : ℤ) : ℝ),
          sq_nonneg (|((k p 0 : ℤ) : ℝ)| - |((k p 1 : ℤ) : ℝ)|)]
      -- `a ω ≥ 3.2 √S / j`
      have hrate : 3.2 * √S / j ≤ a * transverseRate t p := by
        have h1 := le_transverseRate t p
        have h2 : 4 * √S / (j * a) ≤ √(laplacianEigenvalue t p) := by
          refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
          have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [div_pow, mul_pow, Real.sq_sqrt hS0]
          norm_num
          exact hM
        have h3 : 0.8 * (4 * √S / (j * a)) ≤ transverseRate t p := (mul_le_mul_of_nonneg_left
          h2 (by norm_num)).trans h1
        have h4 : 3.2 * √S / j = a * (0.8 * (4 * √S / (j * a))) := by field_simp; ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left h3 ha.le
      set u := a * transverseRate t p
      have hsqrtS : 1 ≤ √S := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hS1
      have hu2c : 2 * c ≤ u := by
        refine le_trans ?_ hrate
        rw [hc]
        have : 3.2 / (j : ℝ) ≤ 3.2 * √S / j := by
          gcongr
          linarith
        linarith [show 2 * (1.6 / (j : ℝ)) = 3.2 / j by ring]
      have hu0 : 0 < u := by linarith
      -- `e^{-u} ≤ ∏ᵢ y^{|kᵢ|}`
      have hexp : Real.exp (-u) ≤ ∏ i, y ^ (k p i).natAbs := by
        have hprod : ∏ i, y ^ (k p i).natAbs =
            Real.exp (-(2 * b * ∑ i, |((k p i : ℤ) : ℝ)|)) := by
          rw [mul_sum, neg_eq_neg_one_mul, mul_sum, Real.exp_sum]
          refine prod_congr rfl fun i _ ↦ ?_
          rw [hy, ← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
          ring_nf
        rw [hprod, Real.exp_le_exp, neg_le_neg_iff]
        refine le_trans ?_ hrate
        have hT : ∑ i, |((k p i : ℤ) : ℝ)| ≤ √2 * √S := by
          rw [← Real.sqrt_mul zero_le_two]
          exact Real.le_sqrt_of_sq_le (by linarith)
        have h2b : 2 * b = 3.2 / (√2 * j) := by rw [hb, hc]; field_simp; ring
        rw [h2b, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hj]
        have hT' := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 3.2)
        have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
        nlinarith [mul_le_mul_of_nonneg_right hT' (le_of_lt hj)]
      have hcoef : 1 + 1 / u ≤ 1 + 1 / (2 * c) := by
        have := one_div_le_one_div_of_le (by positivity) hu2c
        linarith
      calc -Real.log (1 - Real.exp (-u)) ≤ Real.exp (-u) * (1 + 1 / u) :=
            neg_log_one_sub_exp_neg_le hu0
        _ ≤ (∏ i, y ^ (k p i).natAbs) * (1 + 1 / (2 * c)) :=
            mul_le_mul hexp hcoef (by positivity) (prod_nonneg fun _ _ ↦ pow_nonneg hy0 _)
        _ = (1 + 1 / (2 * c)) * (∏ i, y ^ (k p i).natAbs - 0) := by ring
  -- summing
  have hsum : ∑ p : ∀ i, ZMod (t i), ∏ i, y ^ (k p i).natAbs ≤ ((1 + y) / (1 - y)) ^ 2 := by
    have h := (Fintype.prod_sum fun i (a : ZMod (t i)) ↦ y ^ a.valMinAbs.natAbs).symm
    simp only [k]
    rw [h, Fin.prod_univ_two, sq]
    exact mul_le_mul (sum_pow_natAbs_valMinAbs_le _ hy0 hy1)
      (sum_pow_natAbs_valMinAbs_le _ hy0 hy1) (sum_nonneg fun _ _ ↦ pow_nonneg hy0 _)
      (by have : 0 < 1 - y := by linarith
          positivity)
  have htail : transverseTail a t ≤ (1 + 1 / (2 * c)) * (((1 + y) / (1 - y)) ^ 2 - 1) := by
    rw [transverseTail]
    refine (sum_le_sum fun p _ ↦ hpt p).trans ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq' univ (0 : ∀ i, ZMod (t i)) (fun _ ↦ (1 : ℝ))]
    simp only [mem_univ, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- `((1+y)/(1-y))² - 1 = 4y/(1-y)² ≤ 1/b² = 2/c²`
  have hfinal : ((1 + y) / (1 - y)) ^ 2 - 1 ≤ 2 / c ^ 2 := by
    have h1y : 0 < 1 - y := by linarith
    have hsinh : 2 * b ≤ Real.exp b - Real.exp (-b) := by
      have := Real.self_le_sinh_iff.2 hb0.le
      rw [Real.sinh_eq] at this
      linarith
    have hyb : y = Real.exp (-b) ^ 2 := by rw [hy, ← Real.exp_nat_mul]; push_cast; ring_nf
    have heb : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    -- `(1 - y)² = y (e^b - e^{-b})² ≥ 4b² y`
    have hkey : 4 * b ^ 2 * y ≤ (1 - y) ^ 2 := by
      have hid : (1 - y) ^ 2 = y * (Real.exp b - Real.exp (-b)) ^ 2 := by
        rw [hyb]
        linear_combination (-(1 + Real.exp b * Real.exp (-b) - 2 * Real.exp (-b) ^ 2)) * heb
      rw [hid]
      have := pow_le_pow_left₀ (by positivity) hsinh 2
      nlinarith
    have hb2 : b ^ 2 = c ^ 2 / 2 := by
      rw [hb, div_pow, Real.sq_sqrt zero_le_two]
    rw [div_pow, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc transverseTail a t ≤ (1 + 1 / (2 * c)) * (((1 + y) / (1 - y)) ^ 2 - 1) := htail
    _ ≤ (1 + 1 / (2 * c)) * (2 / c ^ 2) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = reducedLogDetTailConst j := by
        rw [reducedLogDetTailConst, hc]
        field_simp
        ring

/-! ### Telescoping the three sides -/

/-- **`ℒ` is invariant under permutations of the sides.** -/
theorem reducedLogDet_comp_perm (m : Fin 3 → ℕ) [∀ i, NeZero (m i)] (σ : Equiv.Perm (Fin 3))
    [∀ i, NeZero ((m ∘ σ) i)] : reducedLogDet (m ∘ σ) = reducedLogDet m := by
  rw [reducedLogDet_eq_sum, reducedLogDet_eq_sum]
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun i ↦ ZMod (m i)) σ) _ _ fun p ↦ ?_
  congr 1
  rw [laplacianEigenvalue_apply, laplacianEigenvalue_apply]
  refine Fintype.sum_equiv σ _ _ fun a ↦ ?_
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- The constant `K_j = (1 + j + j²)(log j + j G_j)` of [VT] L737–738. -/
def reducedLogDetScaleConst (j : ℝ) : ℝ :=
  (1 + j + j ^ 2) * (Real.log j + j * reducedLogDetTailConst j)

/-- One enlargement step, with transverse sides at most `j a`:
`ℒ(ja, t) - j ℒ(a, t) ≤ 2 log j + 2(1 - j) log a + 2j G_j`. -/
theorem reducedLogDet_cons_mul_sub_le_const (a : ℕ) [NeZero a] {j : ℕ} [NeZero j]
    (t : Fin 2 → ℕ) [∀ i, NeZero (t i)] (ht : ∀ i, t i ≤ j * a) :
    reducedLogDet (Fin.cons (j * a) t) - j * reducedLogDet (Fin.cons a t) ≤
      2 * Real.log j + 2 * (1 - j) * Real.log a + 2 * j * reducedLogDetTailConst j := by
  have h := reducedLogDet_cons_mul_sub_le a (j := j) t
  have htail := transverseTail_le (a := a) (j := j) t ht
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne j)
    (by exact_mod_cast NeZero.ne a)] at h
  nlinarith [mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * j)]

/-- **The photon log-determinant under scaling** ([VT] `eq:transfer-photon-logdet`, L740–745,
proof L812–824): for `n, j ≥ 1`,
`½ (ℒ(jn, jn, jn) - j³ ℒ(n, n, n)) ≤ -(j³ - 1) log n + K_j`. -/
theorem reducedLogDet_scale_le (n j : ℕ) [NeZero n] [NeZero j] :
    (reducedLogDet (fun _ ↦ j * n) - (j : ℝ) ^ 3 * reducedLogDet (fun _ ↦ n)) / 2 ≤
      -((j : ℝ) ^ 3 - 1) * Real.log n + reducedLogDetScaleConst j := by
  have hjn : n ≤ j * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne j))
  -- the three intermediate tori
  let tJ : Fin 2 → ℕ := fun _ ↦ j * n
  let tN : Fin 2 → ℕ := fun _ ↦ n
  let t2 : Fin 2 → ℕ := Fin.cons n fun _ : Fin 1 ↦ j * n
  have : ∀ i, NeZero (tJ i) := fun _ ↦ inferInstanceAs (NeZero (j * n))
  have : ∀ i, NeZero (tN i) := fun _ ↦ inferInstanceAs (NeZero n)
  have : ∀ i, NeZero (t2 i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact inferInstanceAs (NeZero n)
    | succ i => exact inferInstanceAs (NeZero (j * n))
  have B1 := reducedLogDet_cons_mul_sub_le_const n tJ fun _ ↦ le_rfl
  have B2 := reducedLogDet_cons_mul_sub_le_const n t2 fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hjn
    | succ i => exact le_rfl
  have B3 := reducedLogDet_cons_mul_sub_le_const n tN fun _ ↦ hjn
  -- identify the tori
  have e1 : reducedLogDet (fun _ : Fin 3 ↦ j * n) = reducedLogDet (Fin.cons (j * n) tJ) :=
    reducedLogDet_congr (funext fun i ↦ by cases i using Fin.cases <;> rfl)
  have e0 : reducedLogDet (fun _ : Fin 3 ↦ n) = reducedLogDet (Fin.cons n tN) :=
    reducedLogDet_congr (funext fun i ↦ by cases i using Fin.cases <;> rfl)
  -- `(n, jn, jn) ∘ (0 1) = (jn, n, jn)` and `(n, n, jn) ∘ (0 1) = (n, n, jn)`
  have e2 : reducedLogDet (Fin.cons n tJ) = reducedLogDet (Fin.cons (j * n) t2) := by
    have : ∀ i, NeZero (((Fin.cons (j * n) t2 : Fin 3 → ℕ) ∘ Equiv.swap 0 1) i) :=
      fun i ↦ inferInstanceAs (NeZero ((Fin.cons (j * n) t2 : Fin 3 → ℕ) _))
    rw [← reducedLogDet_comp_perm (Fin.cons (j * n) t2) (Equiv.swap 0 1)]
    exact reducedLogDet_congr (funext fun i ↦ by fin_cases i <;> rfl)
  -- `(n, n, jn) ∘ (0 2) = (jn, n, n)`
  have e3 : reducedLogDet (Fin.cons n t2) = reducedLogDet (Fin.cons (j * n) tN) := by
    have : ∀ i, NeZero (((Fin.cons (j * n) tN : Fin 3 → ℕ) ∘ Equiv.swap 0 2) i) :=
      fun i ↦ inferInstanceAs (NeZero ((Fin.cons (j * n) tN : Fin 3 → ℕ) _))
    rw [← reducedLogDet_comp_perm (Fin.cons (j * n) tN) (Equiv.swap 0 2)]
    exact reducedLogDet_congr (funext fun i ↦ by fin_cases i <;> rfl)
  rw [e1, e0]
  rw [← e2] at B2
  rw [← e3] at B3
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsum : reducedLogDet (Fin.cons (j * n) tJ) - (j : ℝ) ^ 3 * reducedLogDet (Fin.cons n tN) =
      (reducedLogDet (Fin.cons (j * n) tJ) - j * reducedLogDet (Fin.cons n tJ)) +
      j * (reducedLogDet (Fin.cons n tJ) - j * reducedLogDet (Fin.cons n t2)) +
      j ^ 2 * (reducedLogDet (Fin.cons n t2) - j * reducedLogDet (Fin.cons n tN)) := by ring
  rw [hsum, reducedLogDetScaleConst]
  nlinarith [mul_le_mul_of_nonneg_left B2 hj, mul_le_mul_of_nonneg_left B3 (sq_nonneg (j : ℝ))]

end CubicalCochain
