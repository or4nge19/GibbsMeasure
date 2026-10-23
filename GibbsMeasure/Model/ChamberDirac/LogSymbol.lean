/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernelDecay
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDeriv
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PartialDeriv

/-!
# The logarithmic derivative of the chamber symbol and its Fourier decay

[TP1] §4, proof of Proposition 4.1 (`prop:term-free-pressure`): the Fourier coefficients of
`log 𝔡_m`, `𝔡_m = det 𝒟_m` the chamber symbol, are controlled through the derivatives
`∂_μ log 𝔡_m = tr(𝒟_m⁻¹ ∂_μ 𝒟_m)`, holomorphic in the strip `|Im z_μ| ≤ κ m`; no complex logarithm
is chosen off the real momenta.

* `complexChamberSymbolDeriv`: `∂_{z_μ} 𝒟_m(z)`, entire and `2π`-periodic.
* `complexLogSymbolDeriv`: `tr(𝒟_m(z)⁻¹ ∂_{z_μ} 𝒟_m(z))`, holomorphic on the invertible domain.
* `exists_norm_iteratedFDeriv_complexLogSymbolDeriv_le`: it has order `-1` on the strip:
  `‖Dᵏ‖ ≤ C (|Re z|² + m²)^{-(1+k)/2}`, from `𝒟⁻¹ = J B⁻¹ J* + (𝒟⁻¹ - J B⁻¹ J*)` (orders `-1` and
  `0`) and the bounded derivatives of `∂_μ 𝒟`. This replaces [TP1]'s split
  `log 𝔡_m = log det D_hh + log det B_m` (the heavy and light factors) by the split of the inverse.
* `exists_norm_mFourierCoeff_complexLogSymbolDeriv_le`: its Fourier coefficients on the momentum
  torus are `O(e^{-κ m |c|} (1 + |c|)^{-n})` (contour shift and the singular Fourier estimate,
  `exists_norm_mFourierCoeff_le_exp_of_order`), [TP1] (term-heavy-log-Fourier) and
  (term-light-log-Fourier) after one integration by parts.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, Proposition 4.1 and its proof.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleLogSymbol : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### The derivative of the symbol -/

/-- **The derivative of the chamber symbol in the momentum `z_μ`**, `∂_{z_μ} 𝒟_m(z)`. -/
def complexChamberSymbolDeriv (μ : Fin (n + 1)) (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  fderiv ℂ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexChamberSymbol γ w ρ p.1 p.2) p
    (0, Pi.single μ 1)

theorem contDiff_complexChamberSymbolDeriv (μ : Fin (n + 1)) {N : WithTop ℕ∞} :
    ContDiff ℂ N (complexChamberSymbolDeriv (n := n) γ w ρ μ) :=
  ((contDiff_complexChamberSymbol γ w ρ (N := ⊤)).fderiv_right le_top).clm_apply contDiff_const
    |>.of_le le_top

theorem complexChamberSymbolDeriv_add_two_pi_mul (μ : Fin (n + 1)) (m : ℂ)
    (z : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ) :
    complexChamberSymbolDeriv (n := n) γ w ρ μ (m, z + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) =
      complexChamberSymbolDeriv γ w ρ μ (m, z) := by
  set v : ℂ × (Fin (n + 1) → ℂ) := (0, fun ν ↦ 2 * Real.pi * (k ν : ℂ))
  have hper : (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexChamberSymbol γ w ρ (p + v).1 (p + v).2) =
      fun p ↦ complexChamberSymbol γ w ρ p.1 p.2 := by
    funext p
    simp only [v, Prod.fst_add, Prod.snd_add, add_zero, complexChamberSymbol_add_two_pi_mul]
  have h := fderiv_comp_add_right (𝕜 := ℂ)
    (f := fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexChamberSymbol γ w ρ p.1 p.2) (x := (m, z)) v
  rw [hper] at h
  have hv : ((m, z) : ℂ × (Fin (n + 1) → ℂ)) + v = (m, z + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) := by
    simp [v]
  rw [complexChamberSymbolDeriv, complexChamberSymbolDeriv, h, hv]

/-- **The logarithmic derivative of the chamber determinant** in the momentum `z_μ`,
`tr(𝒟_m(z)⁻¹ ∂_{z_μ} 𝒟_m(z))`. -/
def complexLogSymbolDeriv (μ : Fin (n + 1)) (p : ℂ × (Fin (n + 1) → ℂ)) : ℂ :=
  trace (Ring.inverse (complexChamberSymbol γ w ρ p.1 p.2) *
    complexChamberSymbolDeriv (n := n) γ w ρ μ p)

theorem contDiffOn_ringInverse_complexChamberSymbol {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2))
      (complexInvertibleDomain γ w ρ) :=
  ((contDiff_complexChamberSymbol γ w ρ).contDiffOn).ringInverse
    fun _ hp ↦ isUnit_complexChamberSymbol_of_mem γ w ρ hp

/-- The trace as a continuous linear map. -/
def traceCLM : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
    ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (traceLinearMap _ ℂ ℂ)

omit [DecidableEq s] in
theorem traceCLM_apply (A : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
    ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ) : traceCLM (n := n) (s := s) A = trace A :=
  rfl

theorem contDiffOn_complexLogSymbolDeriv (μ : Fin (n + 1)) {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (complexLogSymbolDeriv (n := n) (s := s) γ w ρ μ)
      (complexInvertibleDomain γ w ρ) :=
  (traceCLM (n := n) (s := s)).contDiff.comp_contDiffOn
    ((contDiffOn_ringInverse_complexChamberSymbol γ w ρ).mul
      (contDiff_complexChamberSymbolDeriv γ w ρ μ).contDiffOn)

theorem complexLogSymbolDeriv_add_two_pi_mul (μ : Fin (n + 1)) (m : ℂ) (z : Fin (n + 1) → ℂ)
    (k : Fin (n + 1) → ℤ) :
    complexLogSymbolDeriv (n := n) (s := s) γ w ρ μ (m, z + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) =
      complexLogSymbolDeriv γ w ρ μ (m, z) := by
  simp only [complexLogSymbolDeriv, complexChamberSymbol_add_two_pi_mul,
    complexChamberSymbolDeriv_add_two_pi_mul]

/-! ### The order of the logarithmic derivative -/

/-- **The logarithmic derivative of the chamber determinant has order `-1` on the strip**: there
is `κ ∈ (0, θ₀]` and, for every order `N`, a constant `C` with
`‖Dᵏ tr(𝒟⁻¹ ∂_μ 𝒟)(m, z)‖ ≤ C (|Re z|² + m²)^{-(1+k)/2}`, `k ≤ N`, for `0 ≤ m ≤ 1`,
`|Re z_μ| ≤ 3π/2`, `|Im z_μ| ≤ κ m`, `(Re z, m) ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_complexLogSymbolDeriv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∀ N : ℕ, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) → (∀ μ, |(z μ).im| ≤ κ * m) →
      0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 →
      ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ ∧ ∀ μ, ∀ k ≤ N,
        ‖iteratedFDeriv ℂ k (complexLogSymbolDeriv (s := s) γ w ρ μ) ((m : ℂ), z)‖ ≤
          C * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((-1 : ℤ) - k) := by
  obtain ⟨κ₁, hκ₁, hκ₁θ, hfac⟩ :=
    exists_complexHeavyRemainder_factor_bounds (s := s) γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₂, hκ₂, -, hrem⟩ :=
    exists_norm_iteratedFDeriv_complexHeavyRemainder_le (s := s) γ w ρ hγ hγγ hw hρ hw0
  set κ := min κ₁ κ₂
  refine ⟨κ, lt_min hκ₁ hκ₂, (min_le_left _ _).trans hκ₁θ, fun N ↦ ?_⟩
  obtain ⟨CL, CR, CH, T₀, hCL, -, hT₀, hb⟩ := hfac N
  obtain ⟨Cr, hCr⟩ := hrem N
  choose K hK using fun μ : Fin (n + 1) ↦
    exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 N
      (contDiff_complexChamberSymbolDeriv (s := s) γ w ρ μ (N := N)).contDiffOn
  set Kt := ∑ μ, max (K μ) 0 with hKtdef
  have hKt : ∀ μ, K μ ≤ Kt := fun μ ↦ (le_max_left _ _).trans
    (single_le_sum (f := fun μ ↦ max (K μ) 0) (fun _ _ ↦ le_max_right _ _) (mem_univ μ))
  have hKt0 : 0 ≤ Kt := sum_nonneg fun _ _ ↦ le_max_right _ _
  set CI := CL + max Cr 0 * T₀ with hCIdef
  have hCI : 0 ≤ CI := by positivity
  refine ⟨‖traceCLM (n := n) (s := s)‖ * (2 ^ N * (CI * (Kt * T₀ ^ N))),
    fun m hm0 hm1 z hre him ht ↦ ?_⟩
  have him₁ : ∀ μ, |(z μ).im| ≤ κ₁ * m := fun μ ↦
    (him μ).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0)
  have him₂ : ∀ μ, |(z μ).im| ≤ κ₂ * m := fun μ ↦
    (him μ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0)
  obtain ⟨hS0, htT, hbd⟩ := hb m hm0 hm1 z hre him₁ ht
  obtain ⟨-, hRb⟩ := hCr m hm0 hm1 z hre him₂ ht
  refine ⟨hS0, fun μ k hk ↦ ?_⟩
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2) with htdef
  have htpos : 0 < t := Real.sqrt_pos.2 ht
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hle : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ⊤ := fun j ↦ by exact_mod_cast le_top
  -- the inverse symbol has order `-1`
  have hInvEq : (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2)) =
      fun p ↦ complexLightInverse γ w ρ p + complexHeavyRemainder γ w ρ p := by
    funext p
    rw [complexHeavyRemainder]
    abel
  have hLc := (contDiffOn_complexLightInverse (s := s) γ w ρ (N := ⊤)).contDiffAt
    (hS.mem_nhds hS0)
  have hRc := (contDiffOn_complexHeavyRemainder (s := s) γ w ρ (N := ⊤)).contDiffAt
    (hS.mem_nhds hS0)
  have hInv : ∀ i ≤ N, ‖iteratedFDeriv ℂ i (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2)) ((m : ℂ), z)‖ ≤
        CI * t ^ ((-1 : ℤ) - i) := fun i hi ↦ by
    rw [hInvEq]
    refine (norm_iteratedFDeriv_add_le (hLc.of_le (hle i)) (hRc.of_le (hle i))).trans ?_
    have h1 := (hbd i hi).1
    have h2 := (hRb i hi)
    have e : t ^ (-(i : ℤ)) = t * t ^ ((-1 : ℤ) - i) := by
      rw [show (-(i : ℤ)) = 1 + ((-1 : ℤ) - i) by ring, zpow_add₀ htpos.ne', zpow_one]
    have h3 : Cr * t ^ (-(i : ℤ)) ≤ max Cr 0 * T₀ * t ^ ((-1 : ℤ) - i) := by
      rw [e]
      have hz : 0 ≤ t ^ ((-1 : ℤ) - i) := by positivity
      calc Cr * (t * t ^ ((-1 : ℤ) - i)) ≤ max Cr 0 * (t * t ^ ((-1 : ℤ) - i)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Cr 0 * (T₀ * t ^ ((-1 : ℤ) - i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hz) (le_max_right _ _)
        _ = max Cr 0 * T₀ * t ^ ((-1 : ℤ) - i) := by ring
    calc _ ≤ CL * t ^ ((-1 : ℤ) - i) + Cr * t ^ (-(i : ℤ)) := add_le_add h1 h2
      _ ≤ CL * t ^ ((-1 : ℤ) - i) + max Cr 0 * T₀ * t ^ ((-1 : ℤ) - i) := add_le_add le_rfl h3
      _ = CI * t ^ ((-1 : ℤ) - i) := by rw [hCIdef]; ring
  -- the derivative of the symbol has order `0`
  have hre2 : ∀ ν, |(z ν).re| ≤ 2 * Real.pi := fun ν ↦ (hre ν).trans (by linarith [Real.pi_pos])
  have him3 : ∀ ν, |(z ν).im| ≤ heavyStripWidth w ρ := fun ν ↦
    (him₁ ν).trans ((mul_le_of_le_one_right hκ₁.le hm1).trans hκ₁θ)
  have hD : ∀ i ≤ N, ‖iteratedFDeriv ℂ i (complexChamberSymbolDeriv (s := s) γ w ρ μ)
      ((m : ℂ), z)‖ ≤ (Kt * T₀ ^ N) * t ^ ((0 : ℤ) - i) := fun i hi ↦ by
    have h1 := hK μ m hm0 hm1 z hre2 him3 i hi
    have h2 := one_le_pow_mul_zpow htpos htT hT₀ hi le_rfl (Int.natCast_nonneg i)
    calc _ ≤ Kt := h1.trans (hKt μ)
      _ ≤ Kt * (T₀ ^ N * t ^ ((0 : ℤ) - i)) := le_mul_of_one_le_right hKt0 h2
      _ = Kt * T₀ ^ N * t ^ ((0 : ℤ) - i) := by ring
  -- the product and the trace
  have hprod := norm_iteratedFDeriv_mul_le_of_le_zpow hS
    (contDiffOn_ringInverse_complexChamberSymbol (s := s) γ w ρ (N := ⊤))
    ((contDiff_complexChamberSymbolDeriv (s := s) γ w ρ μ (N := ⊤)).contDiffOn) hS0 (hle k)
    htpos (fun i hi ↦ hInv i (hi.trans hk)) (fun i hi ↦ hD i (hi.trans hk))
  have hfun : complexLogSymbolDeriv (s := s) γ w ρ μ = (traceCLM (n := n) (s := s)) ∘
      fun p : ℂ × (Fin (n + 1) → ℂ) ↦ Ring.inverse (complexChamberSymbol γ w ρ p.1 p.2) *
        complexChamberSymbolDeriv γ w ρ μ p := rfl
  have hca : ContDiffAt ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2) *
        complexChamberSymbolDeriv γ w ρ μ p) ((m : ℂ), z) :=
    ((contDiffOn_ringInverse_complexChamberSymbol (s := s) γ w ρ (N := ⊤)).mul
      (contDiff_complexChamberSymbolDeriv (s := s) γ w ρ μ).contDiffOn).contDiffAt
      (hS.mem_nhds hS0)
  rw [hfun]
  refine ((traceCLM (n := n) (s := s)).norm_iteratedFDeriv_comp_left hca (hle k)).trans ?_
  rw [show (-1 : ℤ) + 0 - k = (-1 : ℤ) - k by ring] at hprod
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hk
  calc ‖traceCLM (n := n) (s := s)‖ * ‖iteratedFDeriv ℂ k (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
        Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2) *
          complexChamberSymbolDeriv γ w ρ μ p) ((m : ℂ), z)‖
      ≤ ‖traceCLM (n := n) (s := s)‖ * (2 ^ k * (CI * (Kt * T₀ ^ N)) * t ^ ((-1 : ℤ) - k)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ ‖traceCLM (n := n) (s := s)‖ * (2 ^ N * (CI * (Kt * T₀ ^ N)) * t ^ ((-1 : ℤ) - k)) := by
        gcongr
    _ = _ := by ring

/-! ### Fourier decay -/

/-- **The Fourier coefficients of the logarithmic derivative decay as
`e^{-κ m |c|} (1 + |c|)^{-n}`** on the momentum torus `(ℝ/ℤ)^(n+1)` ([TP1] (term-heavy-log-Fourier),
(term-light-log-Fourier), before the integration by parts): order `-1` and the contour shift to
`Im = -κ m sgn c_μ`. -/
theorem exists_norm_mFourierCoeff_complexLogSymbolDeriv_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (μ : Fin (n + 1)) (g : UnitAddTorus (Fin (n + 1)) → ℂ),
      (∀ y : Fin (n + 1) → ℝ, g (fun ν ↦ (y ν : UnitAddCircle)) =
        complexLogSymbolDeriv (s := s) γ w ρ μ ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ))) →
      Integrable g ∧ ∀ c, ‖UnitAddTorus.mFourierCoeff g c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ₀, hκ₀, hmem⟩ :=
    exists_strip_subset_complexInvertibleDomain (s := s) γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₁, hκ₁, -, hB⟩ :=
    exists_norm_iteratedFDeriv_complexLogSymbolDeriv_le (s := s) γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C1, hC1⟩ := hB (n + 1)
  obtain ⟨C₀, hC₀, hT⟩ := exists_norm_mFourierCoeff_le_exp_of_order (G := ℂ) (n := n) (n + 1)
    (α := -1) (by norm_num) (by push_cast; exact_mod_cast Nat.lt_succ_of_le hn)
    (by push_cast; linarith)
  set κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  refine ⟨κ, hκ, C₀ * (max C1 0 * (2 * Real.pi) ^ (-1 : ℤ)), fun m hm0 hm1 μ g hg ↦ ?_⟩
  obtain ⟨hint, hdec⟩ := hT (isOpen_complexInvertibleDomain γ w ρ)
    (contDiffOn_complexLogSymbolDeriv (s := s) γ w ρ μ)
    (fun m z j ↦ complexLogSymbolDeriv_add_two_pi_mul γ w ρ μ m z j) κ m C1 hκ.le hm0
    (fun hm z hz ↦ hmem m hm hm1 z fun ν ↦ (hz ν).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0))
    (fun sh hsh y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      obtain ⟨hu, hbd⟩ := hC1 m hm0 hm1
        (fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh ν : ℂ) * Complex.I)
        (fun ν ↦ by rw [re_ofReal_add_mul_I]; exact hre ν)
        (fun ν ↦ by
          simp only [im_ofReal_add_mul_I]
          exact (hsh ν).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0))
        (by simpa only [re_ofReal_add_mul_I] using ht)
      simp only [re_ofReal_add_mul_I] at hbd
      refine ⟨hu, ?_, hbd μ (n + 1) le_rfl⟩
      have h0 := hbd μ 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      simpa using h0)
    g hg
  refine ⟨hint, fun c ↦ (hdec c).trans (le_of_eq ?_)⟩
  congr 2
  push_cast
  ring

end AffineSignedPerm
