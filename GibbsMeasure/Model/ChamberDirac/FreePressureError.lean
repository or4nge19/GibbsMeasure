/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreePressure
public import GibbsMeasure.Model.ChamberDirac.LogSymbol
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Aliasing
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.LatticeSum
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The free chamber pressure and its finite-volume error

[TP1] Proposition 4.1 (`prop:term-free-pressure`), (term-free-pressure-error): for the doubled
spins `γ_μ = diag(σ_μ, -σ_μ)`, lattice mass `0 < m ≤ 1` and any constant link field `e^{iφ}` on the
torus `(ℤ/M)^(n+1)`,

  `|log det 𝒟[e^{iφ}] - M^(n+1) p⁰(m)| ≤ C log (1 - e^{-κ m M})⁻¹`,

`p⁰(m) = ∫ log 𝔡_m(2πx) dx` the free chamber pressure (`freeChamberPressure`), with `C`, `κ`
depending only on the spin matrices, the weights and `ρ` (`exists_abs_log_det_chamberDirac_sub_le`).
This is `ε₅(mM)` of [TP1] (term-epsilon-five). Comparing two constant connections cancels the
pressure term and bounds their real log-determinant ratio by twice this error
(`exists_abs_log_det_chamberDirac_div_le`).

The proof is [TP1]'s:

* the determinant is the product of the symbol determinants over the Bloch momenta
  (`log_det_chamberDirac_constantLink_eq_sum`), a Riemann sum of `log 𝔡_m` on the shifted grid;
* the Riemann sum is `M^(n+1) ∑_l (log 𝔡_m)^(M l)` (aliasing,
  `UnitAddTorus.sum_add_eq_card_mul_tsum`), whose `l = 0` term is `M^(n+1) p⁰(m)`;
* `(log 𝔡_m)^(c) = (∂_μ log 𝔡_m)^(c) / (2πi c_μ)`
  (`UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt`, with `|c_μ| = |c|`), and
  `∂_μ log 𝔡_m = 2π tr(𝒟⁻¹ ∂_μ 𝒟)` has Fourier coefficients
  `O(e^{-κ m |c|} (1 + |c|)^{-n})` (`exists_norm_mFourierCoeff_complexLogSymbolDeriv_le`), so
  `|(log 𝔡_m)^(c)| ≤ C e^{-κ m |c|} |c|^{-(n+1)}` (`exists_norm_mFourierCoeff_logSymbol_le`);
* the aliases sum to `∑_{l ≠ 0} e^{-κ m M |l|} |l|^{-(n+1)} ≤ 2(n+1) 3^n log (1 - e^{-κ m M})⁻¹`
  (`LatticeSum.tsum_ite_exp_neg_mul_norm_mul_rpow_neg_le`: the shells `|l| = t` have at most
  `2(n+1) 3^n t^n` points, and `∑_t e^{-xt}/t = -log(1 - e^{-x})`).

[TP1]'s light-heavy split of `log 𝔡_m` is replaced by the split of the inverse symbol in
`complexLogSymbolDeriv`; no complex logarithm is chosen.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, Proposition 4.1, (term-free-pressure) and (term-free-pressure-error).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### The aliases -/

namespace LatticeSum

variable {d : ℕ}

theorem norm_eq_natNorm (c : Fin d → ℤ) : ‖c‖ = natNorm c := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i ↦ ?_)
    (natNorm_le_norm c)
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast le_sup (f := fun i ↦ (c i).natAbs) (mem_univ i)

theorem natNorm_eq_zero_iff {c : Fin d → ℤ} : natNorm c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have := (natNorm_le_iff (k := 0)).1 h.le
    rw [mem_box] at this
    simpa using this i
  · rintro rfl
    simp [natNorm]

/-- **The sum of the aliases**: on `ℤ^d`, `d ≥ 1`, `x > 0`,
`∑_{l ≠ 0} e^{-x ‖l‖} ‖l‖^{-d} ≤ 2d 3^{d-1} log (1 - e^{-x})⁻¹`: the shell `‖l‖ = t` has at most
`2d (2t + 1)^{d-1} ≤ 2d 3^{d-1} t^{d-1}` points, and `∑_{t ≥ 1} e^{-xt}/t = -log(1 - e^{-x})`. -/
theorem tsum_ite_exp_neg_mul_norm_mul_rpow_neg_le (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    ∑' l : Fin d → ℤ, (if l = 0 then 0 else Real.exp (-(x * ‖l‖)) * ‖l‖ ^ (-(d : ℝ))) ≤
      2 * d * 3 ^ (d - 1) * -Real.log (1 - Real.exp (-x)) := by
  set y := Real.exp (-x) with hydef
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  set K : ℝ := 2 * d * 3 ^ (d - 1) with hKdef
  have hK : 0 ≤ K := by positivity
  set g : (Fin d → ℤ) → ℝ := fun l ↦
    if l = 0 then 0 else Real.exp (-(x * ‖l‖)) * ‖l‖ ^ (-(d : ℝ)) with hgdef
  have hg0 : 0 ≤ g := fun l ↦ by
    simp only [hgdef]
    split_ifs <;> positivity
  -- the shells
  have hshell : ∀ t : ℕ, ∀ R : ℕ, t ≤ R →
      ∑ l ∈ box d R with natNorm l = t, g l ≤ K * (if t = 0 then 0 else y ^ t / t) := by
    intro t R htR
    have hsub : {l ∈ box d R | natNorm l = t} = {l ∈ box d t | natNorm l = t} := by
      ext l
      simp only [mem_filter]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨natNorm_le_iff.1 h.le, h⟩
      · rintro ⟨-, h⟩
        exact ⟨natNorm_le_iff.1 (h.le.trans htR), h⟩
    rw [hsub]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [ite_eq_left rfl, mul_zero]
      refine (sum_eq_zero fun l hl ↦ ?_).le
      simp only [mem_filter] at hl
      simp [hgdef, natNorm_eq_zero_iff.1 hl.2]
    · rw [ite_eq_right ht.ne']
      have hterm : ∀ l ∈ ({l ∈ box d t | natNorm l = t} : Finset _),
          g l = y ^ t * (t : ℝ) ^ (-(d : ℝ)) := fun l hl ↦ by
        simp only [mem_filter] at hl
        have hl0 : l ≠ 0 := fun h ↦ by
          have h2 := hl.2
          rw [h, natNorm_eq_zero_iff.2 rfl] at h2
          omega
        simp only [hgdef, ite_eq_right hl0, norm_eq_natNorm, hl.2, hydef]
        rw [← Real.exp_nat_mul]
        congr 2
        ring
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hcard := card_sphere_le hd t
      have h3 : (2 * (t : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (t : ℝ) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hpow : (t : ℝ) ^ (d - 1) * (t : ℝ) ^ (-(d : ℝ)) = (t : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), Nat.cast_sub hd, Nat.cast_one,
          show ((d : ℝ) - 1 + -(d : ℝ)) = -1 by ring, Real.rpow_neg_one]
      calc (#{l ∈ box d t | natNorm l = t} : ℝ) * (y ^ t * (t : ℝ) ^ (-(d : ℝ)))
          ≤ (2 * d * (3 ^ (d - 1) * (t : ℝ) ^ (d - 1))) * (y ^ t * (t : ℝ) ^ (-(d : ℝ))) := by
            gcongr
            exact hcard.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = K * (y ^ t * ((t : ℝ) ^ (d - 1) * (t : ℝ) ^ (-(d : ℝ)))) := by rw [hKdef]; ring
        _ = K * (y ^ t / t) := by rw [hpow, div_eq_mul_inv]
  -- the partial sums of the series
  have hpart : ∀ R : ℕ, ∑ t ∈ range (R + 1), (if t = 0 then 0 else y ^ t / t) ≤
      -Real.log (1 - y) := fun R ↦ by
    rw [sum_range_succ']
    have := sum_le_hasSum (range R) (fun i _ ↦ by positivity) hser
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Real.tsum_le_of_sum_le hg0 fun S ↦ ?_
  set R := S.sup natNorm
  have hS : S ⊆ box d R := fun l hl ↦ natNorm_le_iff.1 (le_sup (f := natNorm) hl)
  have hmaps : ∀ l ∈ box d R, natNorm l ∈ range (R + 1) := fun l hl ↦ by
    rw [mem_range, Nat.lt_succ_iff, natNorm_le_iff]
    exact hl
  calc ∑ l ∈ S, g l ≤ ∑ l ∈ box d R, g l :=
        sum_le_sum_of_subset_of_nonneg hS fun l _ _ ↦ hg0 l
    _ = ∑ t ∈ range (R + 1), ∑ l ∈ box d R with natNorm l = t, g l :=
        (sum_fiberwise_of_maps_to hmaps g).symm
    _ ≤ ∑ t ∈ range (R + 1), K * (if t = 0 then 0 else y ^ t / t) :=
        sum_le_sum fun t ht ↦ hshell t R (Nat.lt_succ_iff.1 (mem_range.1 ht))
    _ = K * ∑ t ∈ range (R + 1), (if t = 0 then 0 else y ^ t / t) := by rw [mul_sum]
    _ ≤ K * -Real.log (1 - y) := mul_le_mul_of_nonneg_left (hpart R) hK

end LatticeSum

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleFreePressureError : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

/-! ### The doubled spins -/

section Doubled

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {σ : Fin (n + 1) → Matrix s s ℂ}

omit [DecidableEq s] [Fintype s] in
theorem isHermitian_fromBlocks_neg (hσ : ∀ μ, (σ μ).IsHermitian) (μ : Fin (n + 1)) :
    (fromBlocks (σ μ) 0 0 (-σ μ)).IsHermitian := by
  rw [IsHermitian, fromBlocks_conjTranspose, (hσ μ).eq, conjTranspose_neg, (hσ μ).eq,
    conjTranspose_zero]

end Doubled

/-! ### The logarithm of the symbol -/

section LogSymbol

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

theorem continuous_torusChamberSymbol (m : ℂ) :
    Continuous (torusChamberSymbol (s := s) γ w ρ m) := by
  unfold torusChamberSymbol
  refine continuous_const.sub (Continuous.mul ?_ continuous_const)
  refine Continuous.matrix_diagonal (continuous_pi fun a ↦ ?_)
  exact (map_continuous (fourier _)).comp (continuous_apply _)

/-- **The logarithm of the symbol determinant** `log 𝔡_m(2πx)` on the momentum torus. -/
def logSymbol (m : ℝ) (x : UnitAddTorus (Fin (n + 1))) : ℂ :=
  ((Real.log (det (torusChamberSymbol (s := s) γ w ρ m x)).re : ℝ) : ℂ)

/-- **The free chamber pressure** `p⁰(m) = ∫_{[-π, π]^{n+1}} log 𝔡_m(p) dp/(2π)^{n+1}`
([TP1] (term-free-pressure)). -/
def freeChamberPressure (m : ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin (n + 1)), Real.log (det (torusChamberSymbol (s := s) γ w ρ m x)).re

theorem mFourierCoeff_logSymbol_zero (m : ℝ) :
    UnitAddTorus.mFourierCoeff (logSymbol (s := s) γ w ρ m) 0 =
      (freeChamberPressure (n := n) (s := s) γ w ρ m : ℂ) := by
  rw [UnitAddTorus.mFourierCoeff, freeChamberPressure, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul, logSymbol]

/-! ### Positivity and the derivative, for the doubled spins -/

variable {σ : Fin (n + 1) → Matrix s s ℂ} {w} {ρ}

/-- **The symbol determinant is positive** at real momenta and positive mass, for the doubled
spins. -/
theorem det_complexChamberSymbol_pos (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : 0 < m) (q : Fin (n + 1) → ℝ) :
    0 < det (complexChamberSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m : ℂ)
      fun ν ↦ (q ν : ℂ)) := by
  rw [complexChamberSymbol_ofReal, chamberSymbol]
  exact det_chamberDirac_fromBlocks_neg_pos (0 : (Fin (n + 1) → ℤ) →+ Unit) w ρ _ hσ hρ hw
    (by rw [add_sub_cancel_right]; exact hm) (momentumLink q)

theorem det_torusChamberSymbol_pos (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : 0 < m) (x : UnitAddTorus (Fin (n + 1))) :
    0 < det (torusChamberSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m : ℂ) x) := by
  have hx : x = fun ν ↦ (((x ν).out : ℝ) : UnitAddCircle) :=
    funext fun ν ↦ (QuotientAddGroup.out_eq' (x ν)).symm
  rw [hx, torusChamberSymbol_coe]
  exact det_complexChamberSymbol_pos hσ hρ hw hm _

theorem complex_eq_ofReal_re_of_pos {z : ℂ} (hz : 0 < z) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [← (Complex.lt_def.1 hz).2])

theorem continuous_logSymbol (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : 0 < m) :
    Continuous (logSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m) := by
  refine Complex.continuous_ofReal.comp (Continuous.log ?_ fun x ↦ ?_)
  · exact Complex.continuous_re.comp
      ((continuous_id.matrix_det).comp (continuous_torusChamberSymbol _ w ρ _))
  · exact (Complex.lt_def.1 (det_torusChamberSymbol_pos hσ hρ hw hm x)).1.ne'

/-- **The partial derivative of the logarithm of the symbol**: along the momentum `x_μ`,
`∂_μ log 𝔡_m(2πx) = 2π tr(𝒟⁻¹ ∂_μ 𝒟)(m, 2πx)` (Jacobi's formula,
`HasDerivAt.log_matrix_det`). -/
theorem hasDerivAt_logSymbol_update (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : 0 < m) (μ : Fin (n + 1)) (y : Fin (n + 1) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ logSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m
        fun ν ↦ ((Function.update y μ t ν : ℝ) : UnitAddCircle))
      (2 * Real.pi * complexLogSymbolDeriv (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ μ
        ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ))) (y μ) := by
  set γ : Fin (n + 1) → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
  set D := fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexChamberSymbol γ w ρ p.1 p.2 with hDdef
  set Zc : ℂ → Fin (n + 1) → ℂ := fun z ν ↦
    if ν = μ then 2 * Real.pi * z else ((2 * Real.pi * y ν : ℝ) : ℂ) with hZcdef
  set W := fun z : ℂ ↦ D ((m : ℂ), Zc z) with hWdef
  have hZ : ∀ z : ℂ, HasDerivAt (fun z ↦ ((m : ℂ), Zc z))
      ((0 : ℂ), Pi.single μ (2 * Real.pi : ℂ)) z := fun z ↦ by
    refine (hasDerivAt_const z (m : ℂ)).prodMk (hasDerivAt_pi.2 fun ν ↦ ?_)
    by_cases hν : ν = μ
    · subst hν
      simp only [hZcdef, ↓reduceIte, Pi.single_eq_same]
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi : ℂ)
    · simp only [hZcdef, hν, ↓reduceIte, Pi.single_eq_of_ne hν]
      exact hasDerivAt_const z _
  have hDd : ∀ p, HasFDerivAt D (fderiv ℂ D p) p := fun p ↦
    ((contDiff_complexChamberSymbol γ w ρ (N := 1)).differentiable (by norm_num) p).hasFDerivAt
  set p₀ : ℂ × (Fin (n + 1) → ℂ) := ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) with hp₀
  have hZ0 : ((m : ℂ), Zc (y μ : ℂ)) = p₀ := by
    rw [hp₀]
    congr 1
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp [hZcdef]
    · simp [hZcdef, hν]
  have hW : HasDerivAt W ((2 * Real.pi : ℂ) • complexChamberSymbolDeriv γ w ρ μ p₀)
      (y μ : ℂ) := by
    have h := (hDd _).comp_hasDerivAt (y μ : ℂ) (hZ (y μ : ℂ))
    rw [hZ0] at h
    have h' : HasDerivAt W (fderiv ℂ D p₀ ((0 : ℂ), Pi.single μ (2 * Real.pi : ℂ)))
        (y μ : ℂ) := h
    refine h'.congr_deriv ?_
    unfold complexChamberSymbolDeriv
    rw [← map_smul]
    congr 1
    ext
    · simp
    · simp [Pi.single_apply]
  have hpos := det_complexChamberSymbol_pos hσ hρ hw hm (fun ν ↦ 2 * Real.pi * y ν)
  have hWy : W (y μ : ℂ) = complexChamberSymbol γ w ρ (m : ℂ)
      (fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) := by
    change D ((m : ℂ), Zc (y μ : ℂ)) = _
    rw [hZ0]
  have hslit : (W (y μ : ℂ)).det ∈ Complex.slitPlane := by
    rw [hWy]
    exact Or.inl (Complex.lt_def.1 hpos).1
  have hlog := (hW.log_matrix_det hslit).comp_ofReal
  have hfun : (fun t : ℝ ↦ Complex.log (W (t : ℂ)).det) = fun t : ℝ ↦
      logSymbol γ w ρ m fun ν ↦ ((Function.update y μ t ν : ℝ) : UnitAddCircle) := by
    funext t
    have hWt : W (t : ℂ) = complexChamberSymbol γ w ρ (m : ℂ)
        (fun ν ↦ ((2 * Real.pi * Function.update y μ t ν : ℝ) : ℂ)) := by
      simp only [hWdef, hDdef]
      congr 1
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp [hZcdef]
      · simp [hZcdef, hν]
    rw [hWt, logSymbol, torusChamberSymbol_coe]
    have hp := det_complexChamberSymbol_pos hσ hρ hw hm
      (fun ν ↦ 2 * Real.pi * Function.update y μ t ν)
    conv_lhs => rw [complex_eq_ofReal_re_of_pos hp]
    rw [← Complex.ofReal_log (Complex.lt_def.1 hp).1.le]
  rw [hfun] at hlog
  convert hlog using 1
  rw [hWy, complexLogSymbolDeriv, Matrix.mul_smul, trace_smul, smul_eq_mul,
    nonsing_inv_eq_ringInverse]

/-- The sup norm of a nonzero integer vector is attained at a coordinate. -/
theorem exists_norm_eq_abs (c : Fin (n + 1) → ℤ) : ∃ μ, ‖c‖ = |(c μ : ℝ)| := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup univ univ_nonempty fun i ↦ (c i).natAbs
  refine ⟨μ, ?_⟩
  rw [LatticeSum.norm_eq_natNorm, LatticeSum.natNorm, hμ, Nat.cast_natAbs, Int.cast_abs]

/-- **The Fourier coefficients of `log 𝔡_m` decay as `e^{-κ m |c|} |c|^{-(n+1)}`** ([TP1]
(term-heavy-log-Fourier), (term-light-log-Fourier)): `(log 𝔡_m)^(c) = (∂_μ log 𝔡_m)^(c)/(2πi c_μ)`
with `|c_μ| = |c|` (`UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt`), and
`∂_μ log 𝔡_m = 2π tr(𝒟⁻¹ ∂_μ 𝒟)` (`hasDerivAt_logSymbol_update`) has coefficients
`O(e^{-κ m |c|} (1 + |c|)^{-n})` (`exists_norm_mFourierCoeff_complexLogSymbolDeriv_le`). -/
theorem exists_norm_mFourierCoeff_logSymbol_le (hn : 1 ≤ n) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ c : Fin (n + 1) → ℤ, c ≠ 0 →
      ‖UnitAddTorus.mFourierCoeff (logSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m) c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * ‖c‖ ^ (-((n : ℝ) + 1)) := by
  set γ : Fin (n + 1) → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
  have hγ : ∀ μ, (γ μ).IsHermitian := isHermitian_fromBlocks_neg hσ
  have hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0 := fromBlocks_neg_anticomm hσσ
  have hw0' : ∀ i, 0 ≤ w i := fun i ↦ (hw0 i).le
  obtain ⟨κ₀, hκ₀, hmem⟩ := exists_strip_subset_complexInvertibleDomain γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ, hκ, C, hdec⟩ :=
    exists_norm_mFourierCoeff_complexLogSymbolDeriv_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, max C 0, le_max_right _ _, fun m hm hm1 c hc ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := exists_norm_eq_abs c
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  -- the logarithmic derivative on the torus
  set Gμ : (Fin (n + 1) → ℝ) → ℂ := fun y ↦
    complexLogSymbolDeriv γ w ρ μ ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) with hGμdef
  have hper : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ),
      Gμ (y + fun i ↦ (k i : ℝ)) = Gμ y := fun y k ↦ by
    have e : (fun ν ↦ ((2 * Real.pi * (y + fun i ↦ (k i : ℝ)) ν : ℝ) : ℂ)) =
        (fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) + fun ν ↦ 2 * Real.pi * (k ν : ℂ) := by
      funext ν
      simp only [Pi.add_apply]
      push_cast
      ring
    simp only [hGμdef]
    rw [e, complexLogSymbolDeriv_add_two_pi_mul]
  set gμ := UnitAddTorus.descend Gμ with hgμdef
  have hgμ : ∀ y : Fin (n + 1) → ℝ, gμ (fun ν ↦ (y ν : UnitAddCircle)) = Gμ y :=
    UnitAddTorus.descend_coe hper
  have hGcont : Continuous Gμ := by
    refine (contDiffOn_complexLogSymbolDeriv γ w ρ μ (N := 0)).continuousOn.comp_continuous
      (by fun_prop) fun y ↦ hmem m hm hm1 _ fun ν ↦ ?_
    simp only [Complex.ofReal_im, abs_zero]
    positivity
  have hgcont : Continuous gμ := UnitAddTorus.continuous_descend hper hGcont
  obtain ⟨-, hd⟩ := hdec m hm.le hm1 μ gμ hgμ
  -- the integration by parts
  have hibp := UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt μ
    (F := fun y ↦ logSymbol γ w ρ m fun ν ↦ (y ν : UnitAddCircle))
    (G := fun y ↦ 2 * Real.pi * Gμ y) (f := logSymbol γ w ρ m)
    (g := fun x ↦ (2 * Real.pi : ℂ) * gμ x) (continuous_logSymbol hσ hρ.le hw0' hm)
    (continuous_const.mul hgcont) (fun y ↦ rfl) (fun y ↦ by simp only [hgμ])
    (fun y ↦ hasDerivAt_logSymbol_update hσ hρ.le hw0' hm μ y) c
  have hg : UnitAddTorus.mFourierCoeff (fun x ↦ (2 * Real.pi : ℂ) * gμ x) c =
      (2 * Real.pi : ℂ) * UnitAddTorus.mFourierCoeff gμ c := by
    have := UnitAddTorus.mFourierCoeff_const_smul (2 * Real.pi : ℂ) gμ c
    simpa only [smul_eq_mul] using this
  rw [hg] at hibp
  -- dividing by `2π c_μ`
  have hcμ : 0 < |(c μ : ℝ)| := hμ ▸ hcpos
  have hnorm : ‖UnitAddTorus.mFourierCoeff (logSymbol γ w ρ m) c‖ * ‖c‖ =
      ‖UnitAddTorus.mFourierCoeff gμ c‖ := by
    have h := congrArg norm hibp
    simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    rw [← hμ] at h
    have h' := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (h.trans
      (by ring : 2 * Real.pi * ‖c‖ * ‖UnitAddTorus.mFourierCoeff (logSymbol γ w ρ m) c‖ =
        2 * Real.pi * (‖UnitAddTorus.mFourierCoeff (logSymbol γ w ρ m) c‖ * ‖c‖)))
    exact h'.symm
  have hd' := hd c
  rw [← hnorm] at hd'
  -- the final bound
  have hbd : ‖UnitAddTorus.mFourierCoeff (logSymbol γ w ρ m) c‖ ≤
      C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) / ‖c‖ := by
    rw [le_div_iff₀ hcpos]
    exact hd'
  refine hbd.trans ?_
  have hrp : (1 + ‖c‖) ^ (-(n : ℝ)) ≤ ‖c‖ ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hcpos (by linarith) (by simp)
  have hq : ‖c‖ ^ (-(n : ℝ)) / ‖c‖ = ‖c‖ ^ (-((n : ℝ) + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hcpos]
    congr 1
    ring
  calc C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) / ‖c‖
      ≤ max C 0 * Real.exp (-(κ * m * ‖c‖)) * ‖c‖ ^ (-(n : ℝ)) / ‖c‖ := by
        gcongr
        · exact le_max_left _ _
    _ = max C 0 * Real.exp (-(κ * m * ‖c‖)) * ‖c‖ ^ (-((n : ℝ) + 1)) := by
        rw [mul_div_assoc, hq]

end LogSymbol

/-! ### The free pressure error -/

section Error

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ}

theorem one_le_norm_of_ne_zero {d : ℕ} {l : Fin d → ℤ} (hl : l ≠ 0) : (1 : ℝ) ≤ ‖l‖ := by
  rw [LatticeSum.norm_eq_natNorm]
  have : LatticeSum.natNorm l ≠ 0 := fun h ↦ hl (LatticeSum.natNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- **[TP1] Proposition 4.1, the free pressure error** (term-free-pressure-error): for the doubled
spins `γ_μ = diag(σ_μ, -σ_μ)`, lattice mass `0 < m ≤ 1`, any torus `(ℤ/M)^(n+1)` and any constant
link field `e^{iφ}`, `|log det 𝒟[e^{iφ}] - M^(n+1) p⁰(m)| ≤ ε₅(m M)`,
`ε₅(x) = C log (1 - e^{-κ x})⁻¹`, with `C`, `κ` depending only on the spins, the weights and
`ρ`. -/
theorem exists_abs_log_det_chamberDirac_sub_le (hn : 1 ≤ n) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ (M : ℕ) [NeZero M]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ φ : Fin (n + 1) → ℝ,
      |Real.log (det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ))).re -
        (M : ℝ) ^ (n + 1) * freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m| ≤
        C * -Real.log (1 - Real.exp (-(κ * m * M))) := by
  obtain ⟨κ, hκ, C, hC, hf⟩ := exists_norm_mFourierCoeff_logSymbol_le hn hσ hσσ hw hρ hw0
  set K : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * 3 ^ n with hKdef
  refine ⟨κ, hκ, C * K, by positivity, fun m hm hm1 M _ p hp φ ↦ ?_⟩
  have hw0' : ∀ i, 0 ≤ w i := fun i ↦ (hw0 i).le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hx : 0 < κ * m * M := by positivity
  set F : C(UnitAddTorus (Fin (n + 1)), ℂ) :=
    ⟨logSymbol (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m,
      continuous_logSymbol hσ hρ.le hw0' hm⟩ with hFdef
  -- the Fourier coefficients
  set M₀ := max C ‖UnitAddTorus.mFourierCoeff F 0‖ with hM₀def
  have hFc : ∀ c, ‖UnitAddTorus.mFourierCoeff F c‖ ≤ M₀ * Real.exp (-(κ * m * ‖c‖)) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp only [norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact le_max_right _ _
    · refine (hf m hm hm1 c hc).trans ?_
      have h1 := one_le_norm_of_ne_zero hc
      have hrp : ‖c‖ ^ (-((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      calc C * Real.exp (-(κ * m * ‖c‖)) * ‖c‖ ^ (-((n : ℝ) + 1)) ≤
            C * Real.exp (-(κ * m * ‖c‖)) * 1 := by gcongr
        _ ≤ M₀ * Real.exp (-(κ * m * ‖c‖)) := by
            rw [mul_one]
            gcongr
            exact le_max_left _ _
  have hsumN : Summable fun c ↦ ‖UnitAddTorus.mFourierCoeff F c‖ :=
    ((summable_exp_neg_mul_norm_int (ι := Fin (n + 1)) (by positivity : 0 < κ * m)).mul_left
      M₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFc
  have hsum : Summable (UnitAddTorus.mFourierCoeff F) := hsumN.of_norm
  -- the Riemann sum
  set sh : UnitAddTorus (Fin (n + 1)) := fun μ ↦ ((φ μ / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hal := UnitAddTorus.sum_add_eq_card_mul_tsum (N := M) F hsum sh
  have hterm : ∀ P : Fin (n + 1) → ZMod M,
      Real.log (det (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit)
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
        (constantLink (blochMomentum φ P)))).re =
        (F (ZMod.toUnitAddTorus P + sh)).re := by
    intro P
    have hpt : ZMod.toUnitAddTorus P + sh =
        fun μ ↦ ((((P μ).val : ℝ) / M + φ μ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      funext μ
      simp [sh, ZMod.toAddCircle_apply]
    have hb : blochMomentum φ P =
        fun μ ↦ 2 * Real.pi * (((P μ).val : ℝ) / M + φ μ / (2 * Real.pi)) := by
      funext μ
      rw [blochMomentum]
      field_simp
      ring
    rw [hpt, hFdef, ContinuousMap.coe_mk, logSymbol, torusChamberSymbol_coe,
      complexChamberSymbol_ofReal, chamberSymbol, hb, Complex.ofReal_re]
  have hcard : (Fintype.card (Fin (n + 1) → ZMod M) : ℂ) = (M : ℂ) ^ (n + 1) := by
    simp [ZMod.card]
  -- the aliases
  set a : (Fin (n + 1) → ℤ) → ℂ := fun l ↦
    UnitAddTorus.mFourierCoeff F ((M : ℤ) • l) * UnitAddTorus.mFourier ((M : ℤ) • l) sh with hadef
  have hinj : Injective fun l : Fin (n + 1) → ℤ ↦ (M : ℤ) • l :=
    smul_right_injective _ (by exact_mod_cast (NeZero.ne M))
  have haN : ∀ l, ‖a l‖ = ‖UnitAddTorus.mFourierCoeff F ((M : ℤ) • l)‖ := fun l ↦ by
    rw [hadef, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  have hsumA : Summable fun l ↦ ‖a l‖ := by
    simp_rw [haN]
    exact hsumN.comp_injective hinj
  have ha0 : a 0 = (freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m : ℂ) := by
    simp only [hadef, smul_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one]
    exact mFourierCoeff_logSymbol_zero (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m
  have hsplit := hsumA.of_norm.tsum_eq_add_tsum_ite 0
  rw [ha0] at hsplit
  set T := ∑' l, if l = 0 then 0 else a l with hTdef
  have hsumLHS : ∑ P : Fin (n + 1) → ZMod M, F (ZMod.toUnitAddTorus P + sh) =
      (M : ℂ) ^ (n + 1) *
        ((freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m : ℂ) + T) := by
    rw [hal, hcard, ← hsplit]
  -- the left side
  have hLHS : Real.log (det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
      (m + ρ / 2 * ∑ i, w i) (constantLink φ))).re =
      (M : ℝ) ^ (n + 1) *
        (freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m + T.re) := by
    rw [log_det_chamberDirac_constantLink_eq_sum hp hσ hρ.le hw0'
      (by rw [add_sub_cancel_right]; exact hm) φ]
    simp_rw [hterm]
    rw [← Complex.re_sum, hsumLHS]
    simp [Complex.mul_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  rw [hLHS, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
  -- the bound of the aliases
  have hTb : |T.re| ≤ ∑' l : Fin (n + 1) → ℤ,
      (if l = 0 then 0 else ‖UnitAddTorus.mFourierCoeff F ((M : ℤ) • l)‖) := by
    refine (Complex.abs_re_le_norm T).trans ?_
    rw [hTdef]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · refine hsumA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
      split_ifs <;> simp
    · congr 1
      funext l
      split_ifs <;> simp [haN]
  have hbound : ∀ l : Fin (n + 1) → ℤ,
      (if l = 0 then 0 else ‖UnitAddTorus.mFourierCoeff F ((M : ℤ) • l)‖) ≤
        C * (M : ℝ)⁻¹ ^ (n + 1) * (if l = 0 then 0 else
          Real.exp (-(κ * m * M * ‖l‖)) * ‖l‖ ^ (-((n + 1 : ℕ) : ℝ))) := fun l ↦ by
    split_ifs with hl
    · simp
    · have hMl : (M : ℤ) • l ≠ 0 := fun h ↦ hl (hinj (h.trans (smul_zero _).symm))
      have hnorm : ‖(M : ℤ) • l‖ = M * ‖l‖ := by
        rw [norm_smul, Int.norm_natCast]
      have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl
      refine (hf m hm hm1 _ hMl).trans (le_of_eq ?_)
      rw [hnorm, Real.mul_rpow hMpos.le hlpos.le]
      have hMp : (M : ℝ) ^ (-((n : ℝ) + 1)) = (M : ℝ)⁻¹ ^ (n + 1) := by
        rw [Real.rpow_neg hMpos.le, inv_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      rw [hMp]
      push_cast
      ring_nf
  have hsumR : Summable fun l : Fin (n + 1) → ℤ ↦ (if l = 0 then (0 : ℝ) else
      Real.exp (-(κ * m * M * ‖l‖)) * ‖l‖ ^ (-((n + 1 : ℕ) : ℝ))) := by
    refine (summable_exp_neg_mul_norm_int (ι := Fin (n + 1)) hx).of_nonneg_of_le
      (fun l ↦ by split_ifs <;> positivity) fun l ↦ ?_
    split_ifs with hl
    · positivity
    · have h1 := one_le_norm_of_ne_zero hl
      have hrp : ‖l‖ ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by
          have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      calc Real.exp (-(κ * m * M * ‖l‖)) * ‖l‖ ^ (-((n + 1 : ℕ) : ℝ)) ≤
            Real.exp (-(κ * m * M * ‖l‖)) * 1 := by gcongr
        _ = Real.exp (-(κ * m * M * ‖l‖)) := mul_one _
  have hlat := LatticeSum.tsum_ite_exp_neg_mul_norm_mul_rpow_neg_le (d := n + 1) (by omega) hx
  have hsumL : Summable fun l : Fin (n + 1) → ℤ ↦
      (if l = 0 then 0 else ‖UnitAddTorus.mFourierCoeff F ((M : ℤ) • l)‖) :=
    (hsumN.comp_injective hinj).of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      fun l ↦ by split_ifs <;> simp
  calc (M : ℝ) ^ (n + 1) * |T.re|
      ≤ (M : ℝ) ^ (n + 1) * ∑' l : Fin (n + 1) → ℤ, C * (M : ℝ)⁻¹ ^ (n + 1) *
          (if l = 0 then 0 else Real.exp (-(κ * m * M * ‖l‖)) * ‖l‖ ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hTb.trans (hsumL.tsum_le_tsum hbound
          (hsumR.mul_left _))) (by positivity)
    _ = C * ∑' l : Fin (n + 1) → ℤ,
          (if l = 0 then 0 else Real.exp (-(κ * m * M * ‖l‖)) * ‖l‖ ^ (-((n + 1 : ℕ) : ℝ))) := by
        rw [tsum_mul_left, ← mul_assoc, ← mul_assoc, mul_comm ((M : ℝ) ^ (n + 1)) C,
          mul_assoc C, ← mul_pow, mul_inv_cancel₀ hMpos.ne', one_pow, mul_one]
    _ ≤ C * (2 * ((n + 1 : ℕ) : ℝ) * 3 ^ (n + 1 - 1) * -Real.log (1 - Real.exp (-(κ * m * M)))) :=
        mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hlat) hC
    _ = C * K * -Real.log (1 - Real.exp (-(κ * m * M))) := by
        rw [hKdef, Nat.add_sub_cancel]
        ring

/-- The free determinant ratio between any two constant connections is controlled by twice the
finite-volume pressure error. Its bound depends on the torus size only through `m * M`. -/
theorem exists_abs_log_det_chamberDirac_div_le (hn : 1 ≤ n) (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C ≥ 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ (M : ℕ) [NeZero M]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → ∀ φ φ' : Fin (n + 1) → ℝ,
      |Real.log
        ((chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ)).det.re /
          (chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
            (m + ρ / 2 * ∑ i, w i) (constantLink φ')).det.re)| ≤
        C * -Real.log (1 - Real.exp (-(κ * m * M))) := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ :=
    exists_abs_log_det_chamberDirac_sub_le hn hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, 2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro m hm hm1 M _ p hp φ φ'
  have hpos (φ) := Complex.pos_iff.mp (det_chamberDirac_fromBlocks_neg_pos p w ρ
    (m + ρ / 2 * ∑ i, w i) hσ hρ.le (fun i ↦ (hw0 i).le) (by simpa using hm) (constantLink φ)) |>.1
  rw [Real.log_div (hpos φ).ne' (hpos φ').ne']
  let P := (M : ℝ) ^ (n + 1) *
    freeChamberPressure (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ m
  calc
    _ ≤ |Real.log (chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ)).det.re - P| +
        |P - Real.log (chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink φ')).det.re| := abs_sub_le _ P _
    _ ≤ C * -Real.log (1 - Real.exp (-(κ * m * M))) +
        C * -Real.log (1 - Real.exp (-(κ * m * M))) := by
      apply add_le_add (hbound m hm hm1 M p hp φ)
      rw [abs_sub_comm]
      exact hbound m hm hm1 M p hp φ'
    _ = _ := by ring

end Error

end AffineSignedPerm

end
