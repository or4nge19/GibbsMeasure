/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMultiSeries

/-!
# Decay of the free chamber Green kernel

FBM1 Proposition 2.3 (`prop:free-chamber-kernel`) on `ℤ^(n+1)`, `n ≥ 1`, uniformly in the mass
`0 ≤ m ≤ 1`: there is `κ > 0` such that, with `E = e^{-κ m |c|_∞}`, the free Green kernel
`G_m = J G_m^l J* + G_m^h` (`freeChamberKernel`, `freeLightKernel`, `freeHeavyKernel`) satisfies

* `|G_m^l(c)| ≤ C_G E (1 + |c|_∞)^{-n}`,
* `|G_m^l(c ± e_μ) - G_m^l(c)| ≤ C_G E (1 + |c|_∞)^{-(n+1)}`,
* `|G_m^h(c)| ≤ C_G E (1 + |c|_∞)^{-(n+1)}`,

in the `L²` operator norm (`exists_norm_freeKernel_le`); hence
`|G_m(c)| ≤ 2 C_G E (1 + |c|_∞)^{-n}` (`exists_norm_freeChamberKernel_le`). For FBM1's `n = 2` these
are the exponents `-2`, `-3`, `-3`. Between chamber sites (`freeKernelBlock`), across a bond
`x → x^{(i)}`: `|G_m(x^{(i)}, x') - G_m(x, x')| ≤ (2 + 2^{n+1}) e^κ C_G E (1 + |c - c'|)^{-(n+1)}`
(`exists_norm_freeKernelBlock_chamberNeighbor_sub_le`, FBM1 (free-bond-difference), `10 e^κ C_G`
for `n = 2`; `le_mul_of_le_mul_exp_neg` drops `E ≤ 1`), and at mesh `a`:
`|a^{-n} G_{μa}(c)| ≤ 2 C_G e^{-κ μ a |c|} (a + a|c|)^{-n}` (`exists_norm_meshFreeKernel_le`,
FBM1 (mesh-free-kernel)).

The factor `E` is the contour shift (`UnitAddTorus.mFourierCoeff_eq_exp_mul_of_strip`) of each
Fourier coefficient to `Im x_μ = -κ m sgn c_μ` along the largest coordinate of `c`, through
`exists_norm_mFourierCoeff_le_exp_of_order`; the strip `|Im z| ≤ κ m` lies in the invertible
domain (`exists_strip_subset_complexInvertibleDomain`).

The Hölder bound (free-holder-kernel) in three dimensions is in
`Model/ChamberDirac/FreeKernelHolder`; the inverse identities `𝒟 G_m = G_m 𝒟 = 1` (L717–718) are in
`Model/ChamberDirac/FreeKernelInverse`.

Each bound is the singular Fourier decay estimate
(`UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular`, through
`exists_norm_mFourierCoeff_le_of_order`) applied to a piece of the inverse symbol of known order:
`B⁻¹` of order `-1` (`exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le`), and
`(e^{iσz_μ} - 1) B⁻¹` and the heavy remainder `𝒟⁻¹ - J B⁻¹ J*` of order `0`
(`exists_norm_iteratedFDeriv_bond_inverse_le`,
`exists_norm_iteratedFDeriv_complexHeavyRemainder_le`), at complex momenta in the strip. FBM1's
proof uses a smooth cutoff; the decay estimate here uses finite differences.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix SemidirectProduct CubicalCell MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleFreeKernelDecay : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [DecidableEq s] [Fintype s] in
/-- The points `(m, 2πy)`, `0 < ‖y‖ < 3/4`, lie in the box of the symbol bounds. -/
theorem abs_two_pi_mul_le_and_pos {y : Fin (n + 1) → ℝ} (hy0 : y ≠ 0) (hy : ‖y‖ < 3 / 4)
    (m : ℝ) : (∀ μ, |2 * Real.pi * y μ| ≤ 3 * Real.pi / 2) ∧
      0 < ∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2 := by
  have hπ := Real.pi_pos
  refine ⟨fun μ ↦ ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := (norm_le_pi_norm y μ).trans hy.le
    rw [Real.norm_eq_abs] at this
    nlinarith
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hy0
    have h1 : 0 < (2 * Real.pi * y μ) ^ 2 := by
      have : 2 * Real.pi * y μ ≠ 0 := mul_ne_zero (by positivity) hμ
      positivity
    have h2 := Finset.single_le_sum (f := fun μ ↦ (2 * Real.pi * y μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    nlinarith [sq_nonneg m]

omit [DecidableEq s] [Fintype s] in
theorem exists_abs_sub_two_pi_mul_le_pi (x : ℝ) : ∃ k : ℤ, |x - 2 * Real.pi * k| ≤ Real.pi := by
  have hπ := Real.pi_pos
  refine ⟨⌊x / (2 * Real.pi) + 1 / 2⌋, abs_le.2 ⟨?_, ?_⟩⟩
  · have h := Int.floor_le (x / (2 * Real.pi) + 1 / 2)
    have : x / (2 * Real.pi) * (2 * Real.pi) = x := div_mul_cancel₀ _ (by positivity)
    nlinarith
  · have h := Int.lt_floor_add_one (x / (2 * Real.pi) + 1 / 2)
    have : x / (2 * Real.pi) * (2 * Real.pi) = x := div_mul_cancel₀ _ (by positivity)
    nlinarith

theorem mem_complexInvertibleDomain_add_two_pi_mul {m : ℂ} {z : Fin (n + 1) → ℂ}
    (j : Fin (n + 1) → ℤ) :
    (m, z + fun μ ↦ 2 * Real.pi * (j μ : ℂ)) ∈ complexInvertibleDomain γ w ρ ↔
      (m, z) ∈ complexInvertibleDomain γ w ρ := by
  simp only [complexInvertibleDomain, complexHeavyDomain, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_preimage, complexChamberSymbol_add_two_pi_mul, complexSchurSymbol_add_two_pi_mul]

/-- **The invertible domain contains the strip** `|Im z_μ| ≤ κ m` for `0 < m ≤ 1`: reduce `Re z` to
`[-π, π]` by periodicity and use the ellipticity on the strip. -/
theorem exists_strip_subset_complexInvertibleDomain (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).im| ≤ κ * m) →
      ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ := by
  obtain ⟨κ, hκ, hκθ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C, hC⟩ := hB 0
  refine ⟨κ, hκ, fun m hm hm1 z hz ↦ ?_⟩
  choose j hj using fun μ ↦ exists_abs_sub_two_pi_mul_le_pi (z μ).re
  set z' : Fin (n + 1) → ℂ := z + fun μ ↦ 2 * Real.pi * ((-j μ : ℤ) : ℂ)
  have hre : ∀ μ, (z' μ).re = (z μ).re - 2 * Real.pi * j μ := fun μ ↦ by
    simp [z', sub_eq_add_neg]
  have him : ∀ μ, (z' μ).im = (z μ).im := fun μ ↦ by simp [z']
  have hz' : ((m : ℂ), z') ∈ complexInvertibleDomain γ w ρ := by
    have hpos : 0 < ∑ μ, (z' μ).re ^ 2 + m ^ 2 := by
      have := Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) ↦ sq_nonneg (z' μ).re
      positivity
    obtain ⟨hu, -⟩ := hC m hm.le hm1 z' (fun μ ↦ by
      rw [hre]; linarith [hj μ, Real.pi_pos]) (fun μ ↦ by rw [him]; exact hz μ) hpos
    exact ⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm.le fun μ ↦ by
      rw [him]; exact (hz μ).trans ((mul_le_of_le_one_right hκ.le hm1).trans hκθ), hu⟩
  have hzz : z = z' + fun μ ↦ 2 * Real.pi * (j μ : ℂ) := by
    funext μ
    simp [z']
  rw [hzz, mem_complexInvertibleDomain_add_two_pi_mul]
  exact hz'

omit [DecidableEq s] [Fintype s] in
theorem re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

omit [DecidableEq s] [Fintype s] in
theorem im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- **The light kernel decays as `e^{-κ m |c|} (1 + |c|)^{-n}`**, and the inverse Schur symbol on
the torus is integrable. -/
theorem exists_norm_freeLightKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      Integrable (fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)) ∧
      ∀ c, ‖freeLightKernel γ w ρ m c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ₀, hκ₀, hmem⟩ := exists_strip_subset_complexInvertibleDomain γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₁, hκ₁, hκ₁θ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C1, hC1⟩ := hB (n + 1)
  obtain ⟨C₀, hC₀, hT⟩ := exists_norm_mFourierCoeff_le_exp_of_order
    (G := Matrix (Unit × s) (Unit × s) ℂ) (n := n) (n + 1) (α := -1) (by norm_num)
    (by push_cast; exact_mod_cast Nat.lt_succ_of_le hn) (by push_cast; linarith)
  have hinv : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  set κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  refine ⟨κ, hκ, C₀ * (max C1 0 * (2 * Real.pi) ^ (-1 : ℤ)), fun m hm0 hm1 ↦ ?_⟩
  obtain ⟨hint, hdec⟩ := hT (isOpen_complexInvertibleDomain γ w ρ) hinv
    (fun m z j ↦ by simp only; rw [complexSchurSymbol_add_two_pi_mul]) κ m C1 hκ.le hm0
    (fun hm z hz ↦ hmem m hm hm1 z fun μ ↦ (hz μ).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0))
    (fun sh hsh y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      obtain ⟨hu, hbd⟩ := hC1 m hm0 hm1
        (fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I)
        (fun μ ↦ by rw [re_ofReal_add_mul_I]; exact hre μ)
        (fun μ ↦ by
          simp only [im_ofReal_add_mul_I]
          exact (hsh μ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0))
        (by simpa only [re_ofReal_add_mul_I] using ht)
      simp only [re_ofReal_add_mul_I] at hbd
      refine ⟨⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 fun μ ↦ by
          rw [im_ofReal_add_mul_I]
          exact (hsh μ).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hm0).trans
            ((mul_le_of_le_one_right hκ₁.le hm1).trans hκ₁θ)), hu⟩, ?_, hbd (n + 1) le_rfl⟩
      · have h0 := hbd 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero] at h0
        simpa using h0)
    (fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)) fun y ↦ by rw [torusSchurSymbol_coe]
  refine ⟨hint, fun c ↦ ?_⟩
  have h := hdec (-c)
  rw [norm_neg] at h
  rw [freeLightKernel]
  convert h using 3
  push_cast
  ring

theorem contDiffOn_complexHeavyRemainder {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (complexHeavyRemainder (n := n) γ w ρ) (complexInvertibleDomain γ w ρ) :=
  (((contDiff_complexChamberSymbol γ w ρ).contDiffOn).ringInverse
    fun _ hp ↦ isUnit_complexChamberSymbol_of_mem γ w ρ hp).sub
      (contDiffOn_complexLightInverse γ w ρ)

theorem complexHeavyRemainder_add_two_pi_mul (m : ℂ) (z : Fin (n + 1) → ℂ)
    (j : Fin (n + 1) → ℤ) :
    complexHeavyRemainder (n := n) γ w ρ (m, z + fun μ ↦ 2 * Real.pi * (j μ : ℂ)) =
      complexHeavyRemainder γ w ρ (m, z) := by
  simp only [complexHeavyRemainder, complexLightInverse, complexChamberSymbol_add_two_pi_mul,
    complexSchurSymbol_add_two_pi_mul]

/-- **The heavy kernel decays as `e^{-κ m |c|} (1 + |c|)^{-(n+1)}`**. -/
theorem exists_norm_freeHeavyKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      Integrable (fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)) ∧ ∀ c,
      ‖freeHeavyKernel γ w ρ m c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨κL, hκL, CL, hL⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨κ₀, hκ₀, hmem⟩ := exists_strip_subset_complexInvertibleDomain γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₁, hκ₁, -, hH⟩ :=
    exists_norm_iteratedFDeriv_complexHeavyRemainder_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨Ch, hCh⟩ := hH (n + 2)
  obtain ⟨C₀, hC₀, hT⟩ := exists_norm_mFourierCoeff_le_exp_of_order
    (G := Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ)
    (n := n) (n + 2) (α := 0) le_rfl
    (by have := (n.cast_nonneg : (0 : ℝ) ≤ n); push_cast; linarith) (by push_cast; linarith)
  set κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  refine ⟨κ, hκ, C₀ * (max Ch 0 * (2 * Real.pi) ^ (0 : ℤ)), fun m hm0 hm1 ↦ ?_⟩
  set gl := fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)
  set gA := fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)
  set gh := fun x ↦ gA x - lightLift (gl x)
  obtain ⟨hinth, hdec⟩ := hT (isOpen_complexInvertibleDomain γ w ρ)
    (contDiffOn_complexHeavyRemainder γ w ρ)
    (fun m z j ↦ complexHeavyRemainder_add_two_pi_mul γ w ρ m z j) κ m Ch hκ.le hm0
    (fun hm z hz ↦ hmem m hm hm1 z fun μ ↦ (hz μ).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0))
    (fun sh hsh y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      obtain ⟨hS0, hbd⟩ := hCh m hm0 hm1
        (fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I)
        (fun μ ↦ by rw [re_ofReal_add_mul_I]; exact hre μ)
        (fun μ ↦ by
          simp only [im_ofReal_add_mul_I]
          exact (hsh μ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0))
        (by simpa only [re_ofReal_add_mul_I] using ht)
      simp only [re_ofReal_add_mul_I] at hbd
      refine ⟨hS0, ?_, ?_⟩
      · have h0 := hbd 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero] at h0
        simpa using h0
      · have h := hbd (n + 2) le_rfl
        rwa [show (-((n + 2 : ℕ) : ℤ)) = 0 - ((n + 2 : ℕ) : ℤ) by ring] at h)
    gh fun y ↦ by
      simp only [gh, gA, gl, torusChamberSymbol_coe, torusSchurSymbol_coe,
        complexHeavyRemainder, complexLightInverse]
  have hintl := (hL m hm0 hm1).1
  have hintL : Integrable fun x ↦ lightLift (n := n) (gl x) := lightLift.integrable_comp hintl
  have hintA : Integrable gA := by
    have : gA = fun x ↦ gh x + lightLift (gl x) := funext fun x ↦ by simp [gh]
    rw [this]
    exact hinth.add hintL
  refine ⟨hintA, fun c ↦ ?_⟩
  have hk : freeHeavyKernel γ w ρ m c = UnitAddTorus.mFourierCoeff gh (-c) := by
    rw [freeHeavyKernel, freeChamberKernel, freeLightKernel,
      ← UnitAddTorus.mFourierCoeff_comp_continuousLinearMap lightLift hintl,
      ← UnitAddTorus.mFourierCoeff_sub hintA hintL]
    rfl
  rw [hk]
  have h := hdec (-c)
  rw [norm_neg] at h
  convert h using 3
  push_cast
  ring

theorem mFourier_single_coe (μ : Fin (n + 1)) (σ : ℤ) (y : Fin (n + 1) → ℝ) :
    UnitAddTorus.mFourier (Pi.single μ σ) (fun ν ↦ (y ν : UnitAddCircle)) =
      Complex.exp ((σ : ℂ) * ((2 * Real.pi * y μ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single μ (fun ν _ hν ↦ by simp [Pi.single_eq_of_ne hν]) (by simp),
    Pi.single_eq_same, fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- **The bond differences of the light kernel decay as `e^{-κ m |c|} (1 + |c|)^{-(n+1)}`**:
`G^l(c + σ e_μ) - G^l(c)` is the coefficient of `(e^{2πiσx_μ} - 1) B⁻¹`. -/
theorem exists_norm_freeLightKernel_add_single_sub_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c (σ : ℤˣ) (μ : Fin (n + 1)),
      ‖freeLightKernel γ w ρ m (c + Pi.single μ (σ : ℤ)) - freeLightKernel γ w ρ m c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨κL, hκL, CL, hL⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨κ₀, hκ₀, hmem⟩ := exists_strip_subset_complexInvertibleDomain γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₁, hκ₁, -, hBd⟩ := exists_norm_iteratedFDeriv_bond_inverse_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨Cb, hCb⟩ := hBd (n + 2)
  obtain ⟨κ₂, hκ₂, -, hH⟩ :=
    exists_norm_iteratedFDeriv_complexHeavyRemainder_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨Ch, hCh⟩ := hH 0
  obtain ⟨C₀, hC₀, hT⟩ := exists_norm_mFourierCoeff_le_exp_of_order
    (G := Matrix (Unit × s) (Unit × s) ℂ) (n := n) (n + 2) (α := 0) le_rfl
    (by have := (n.cast_nonneg : (0 : ℝ) ≤ n); push_cast; linarith) (by push_cast; linarith)
  have hinv : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  set κ := min κ₀ (min κ₁ κ₂)
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκ₁ hκ₂)
  have hκ₁' : ∀ m : ℝ, 0 ≤ m → κ * m ≤ κ₁ * m := fun m hm ↦
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hm
  have hκ₂' : ∀ m : ℝ, 0 ≤ m → κ * m ≤ κ₂ * m := fun m hm ↦
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hm
  refine ⟨κ, hκ, C₀ * (max Cb 0 * (2 * Real.pi) ^ (0 : ℤ)), fun m hm0 hm1 c σ μ ↦ ?_⟩
  set gl := fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)
  set gb := fun x ↦ (UnitAddTorus.mFourier (Pi.single μ (σ : ℤ)) x - 1) • gl x
  obtain ⟨-, hdec⟩ := hT (F := fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      (Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1) •
        Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (isOpen_complexInvertibleDomain γ w ρ)
    ((by fun_prop : ContDiff ℂ ⊤ fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1).contDiffOn.smul hinv)
    (fun m z j ↦ by
      simp only [Pi.add_apply, complexSchurSymbol_add_two_pi_mul]
      congr 2
      rw [show (σ : ℂ) * (z μ + 2 * Real.pi * (j μ : ℂ)) * Complex.I =
        (σ : ℂ) * z μ * Complex.I + ((σ * j μ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
    κ m Cb hκ.le hm0
    (fun hm z hz ↦ hmem m hm hm1 z fun μ ↦ (hz μ).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0))
    (fun sh hsh y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      have hre' : ∀ μ, |((fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I) μ).re|
          ≤ 3 * Real.pi / 2 := fun μ ↦ by rw [re_ofReal_add_mul_I]; exact hre μ
      have ht' : 0 < ∑ μ, ((fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) +
          (sh μ : ℂ) * Complex.I) μ).re ^ 2 + m ^ 2 := by
        simpa only [re_ofReal_add_mul_I] using ht
      refine ⟨(hCh m hm0 hm1 _ hre' (fun μ ↦ by
          rw [im_ofReal_add_mul_I]; exact (hsh μ).trans (hκ₂' m hm0)) ht').1, ?_, ?_⟩
      · have h0 := hCb m hm0 hm1 _ hre' (fun μ ↦ by
          rw [im_ofReal_add_mul_I]; exact (hsh μ).trans (hκ₁' m hm0)) ht' σ μ 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero] at h0
        simp only [re_ofReal_add_mul_I] at h0
        simpa using h0
      · have h := hCb m hm0 hm1 _ hre' (fun μ ↦ by
          rw [im_ofReal_add_mul_I]; exact (hsh μ).trans (hκ₁' m hm0)) ht' σ μ (n + 2) le_rfl
        simp only [re_ofReal_add_mul_I] at h
        rwa [show (-((n + 2 : ℕ) : ℤ)) = 0 - ((n + 2 : ℕ) : ℤ) by ring] at h)
    gb fun y ↦ by
      simp only [gb, gl, mFourier_single_coe, torusSchurSymbol_coe]
  have hintl := (hL m hm0 hm1).1
  have hk : freeLightKernel γ w ρ m (c + Pi.single μ (σ : ℤ)) - freeLightKernel γ w ρ m c =
      UnitAddTorus.mFourierCoeff gb (-c) := by
    rw [freeLightKernel, freeLightKernel, neg_add, ← sub_eq_add_neg,
      ← UnitAddTorus.mFourierCoeff_mFourier_smul,
      ← UnitAddTorus.mFourierCoeff_sub (UnitAddTorus.integrable_mFourier_smul hintl _) hintl]
    congr 1
    funext x
    simp only [gb, Pi.sub_apply, sub_smul, one_smul]
    rfl
  rw [hk]
  have h := hdec (-c)
  rw [norm_neg] at h
  convert h using 3
  push_cast
  ring

/-- **FBM1 Proposition 2.3 (`prop:free-chamber-kernel`), the split**: for `n ≥ 1` there are
`κ > 0` and `C_G` such that, for `0 ≤ m ≤ 1` and `c ∈ ℤ^(n+1)`, with `E = e^{-κ m |c|}`:
`|G_m^l(c)| ≤ C_G E (1 + |c|)^{-n}`, `|G_m^l(c ± e_μ) - G_m^l(c)| ≤ C_G E (1 + |c|)^{-(n+1)}` and
`|G_m^h(c)| ≤ C_G E (1 + |c|)^{-(n+1)}`, with `G_m(c) = J G_m^l(c) J* + G_m^h(c)`
(`freeChamberKernel_eq`). -/
theorem exists_norm_freeKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c : Fin (n + 1) → ℤ,
      ‖freeLightKernel γ w ρ m c‖ ≤ C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) ∧
      (∀ (σ : ℤˣ) (μ : Fin (n + 1)),
        ‖freeLightKernel γ w ρ m (c + Pi.single μ (σ : ℤ)) - freeLightKernel γ w ρ m c‖ ≤
          C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n + 1 : ℝ))) ∧
      ‖freeHeavyKernel γ w ρ m c‖ ≤
        C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨κ1, hκ1, C1, h1⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨κ2, hκ2, C2, h2⟩ := exists_norm_freeLightKernel_add_single_sub_le γ w ρ hn hγ hγγ hw hρ
    hw0
  obtain ⟨κ3, hκ3, C3, h3⟩ := exists_norm_freeHeavyKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  set κ := min κ1 (min κ2 κ3)
  have hE : ∀ κ' m (c : Fin (n + 1) → ℤ), κ ≤ κ' → 0 ≤ m →
      Real.exp (-(κ' * m * ‖c‖)) ≤ Real.exp (-(κ * m * ‖c‖)) := fun κ' m c h hm ↦
    Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  set C := max C1 (max C2 (max C3 0))
  have hC0 : 0 ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hle : ∀ {Ci κi m X : ℝ} {c : Fin (n + 1) → ℤ}, Ci ≤ C → κ ≤ κi → 0 ≤ m → 0 ≤ X →
      Ci * Real.exp (-(κi * m * ‖c‖)) * X ≤ C * Real.exp (-(κ * m * ‖c‖)) * X :=
    fun hCi hκi hm hX ↦
      mul_le_mul_of_nonneg_right (mul_le_mul hCi (hE _ _ _ hκi hm) (Real.exp_pos _).le hC0) hX
  refine ⟨κ, lt_min hκ1 (lt_min hκ2 hκ3), C, fun m hm0 hm1 c ↦ ⟨?_, fun σ μ ↦ ?_, ?_⟩⟩
  · exact ((h1 m hm0 hm1).2 c).trans
      (hle (le_max_left _ _) (min_le_left _ _) hm0 (by positivity))
  · exact (h2 m hm0 hm1 c σ μ).trans (hle ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) hm0 (by positivity))
  · exact ((h3 m hm0 hm1).2 c).trans
      (hle (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) hm0 (by positivity))

theorem freeChamberKernel_eq (m : ℂ) (c : Fin (n + 1) → ℤ) :
    freeChamberKernel γ w ρ m c = lightLift (freeLightKernel γ w ρ m c) +
      freeHeavyKernel γ w ρ m c := by
  rw [freeHeavyKernel, add_sub_cancel]

/-- **FBM1 Proposition 2.3, the total kernel**: `|G_m(c)| ≤ 2 C_G (1 + |c|)^{-n}`. -/
theorem exists_norm_freeChamberKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c : Fin (n + 1) → ℤ,
      ‖freeChamberKernel γ w ρ m c‖ ≤
        2 * C * Real.exp (-(κ * m * ‖c‖)) * (1 + ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ, hκ, C, hC⟩ := exists_norm_freeKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, C, fun m hm0 hm1 c ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := hC m hm0 hm1 c
  have hc : 1 ≤ 1 + ‖c‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (1 + ‖c‖) ^ (-(n + 1 : ℝ)) ≤ (1 + ‖c‖) ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  set E := Real.exp (-(κ * m * ‖c‖))
  have hCE : 0 ≤ C * E := by
    have := (norm_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [freeChamberKernel_eq]
  calc ‖lightLift (freeLightKernel γ w ρ m c) + freeHeavyKernel γ w ρ m c‖
      ≤ ‖freeLightKernel γ w ρ m c‖ + ‖freeHeavyKernel γ w ρ m c‖ :=
        (norm_add_le _ _).trans (by gcongr; exact l2_opNorm_lightLift_apply_le _)
    _ ≤ C * E * (1 + ‖c‖) ^ (-(n : ℝ)) + C * E * (1 + ‖c‖) ^ (-(n : ℝ)) :=
        add_le_add h1 (h3.trans (mul_le_mul_of_nonneg_left hp hCE))
    _ = 2 * C * E * (1 + ‖c‖) ^ (-(n : ℝ)) := by ring

/-! ### The kernel between chamber sites -/

/-- **The free kernel between chamber sites** `x = (c, g)`, `x' = (c', g')` of `ℤ^(n+1)`: the spin
block `G_m(x, x')` of `G_m(c - c')` at the labels `g`, `g'`. -/
noncomputable def freeKernelBlock (m : ℂ) (x x' : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :
    Matrix s s ℂ :=
  (freeChamberKernel γ w ρ m (x.1 - x'.1)).submatrix (fun α ↦ (((), x.2), α))
    (fun β ↦ (((), x'.2), β))

theorem lightLift_apply_apply (X : Matrix (Unit × s) (Unit × s) ℂ)
    (a a' : (Unit × SignedPerm (Fin (n + 1))) × s) :
    lightLift (n := n) X a a' =
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ * X (a.1.1, a.2) (a'.1.1, a'.2) := by
  simp [lightLift_apply, Matrix.mul_apply, clusterLiftMatrix, clusterMeanMatrix, Matrix.smul_apply,
    Finset.sum_ite_eq, mul_comm]

/-- The block of `J X J*` does not depend on the labels: it is `|O|⁻¹ X`. -/
theorem lightLift_submatrix (X : Matrix (Unit × s) (Unit × s) ℂ) (g g' : SignedPerm (Fin (n + 1))) :
    (lightLift (n := n) X).submatrix (fun α ↦ (((), g), α)) (fun β ↦ (((), g'), β)) =
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ •
        X.submatrix (fun α ↦ ((), α)) (fun β ↦ ((), β)) := by
  ext α β
  simp [lightLift_apply_apply]

omit [DecidableEq s] [Fintype s] in
theorem one_add_norm_le_two_mul_one_add_norm_add (c v : Fin (n + 1) → ℤ) (hv : ‖v‖ ≤ 1) :
    1 + ‖c‖ ≤ 2 * (1 + ‖c + v‖) := by
  have := norm_sub_norm_le c (-v)
  rw [sub_neg_eq_add, norm_neg] at this
  linarith [norm_nonneg (c + v)]

omit [DecidableEq s] [Fintype s] in
/-- Dropping the factor `e^{-κ m r} ≤ 1` from a bound of a nonnegative quantity. -/
theorem le_mul_of_le_mul_exp_neg {a C κ m r X : ℝ} (h : a ≤ C * Real.exp (-(κ * m * r)) * X)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hr : 0 ≤ r) (hX : 0 < X) : a ≤ C * X := by
  have hE : Real.exp (-(κ * m * r)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hC : 0 ≤ C := by
    have := ha.trans h
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left this hX) (Real.exp_pos _)
  calc a ≤ C * X * Real.exp (-(κ * m * r)) := h.trans_eq (by ring)
    _ ≤ C * X := mul_le_of_le_one_right (by positivity) hE

/-- **FBM1 (free-bond-difference)**: across a bond `x → x^{(i)}` of the chamber graph of
`ℤ^(n+1)`, `|G_m(x^{(i)}, x') - G_m(x, x')| ≤ (2 + 2^{n+1}) C e^{-κ m |c - c'|}
(1 + |c - c'|)^{-(n+1)}` with `C = e^κ C_G` (`10 C` for `n = 2`; FBM1 states `20 C_G` using
`e^{κ m} < √3`). An internal bond changes only the heavy part; an external bond moves `c` by
`±e_μ`, which costs `e^{κ m} ≤ e^κ` in the exponential factor of the heavy part. -/
theorem exists_norm_freeKernelBlock_chamberNeighbor_sub_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (x x' : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)),
      ‖freeKernelBlock γ w ρ m (chamberNeighbor (AddMonoidHom.id _) x i) x' -
          freeKernelBlock γ w ρ m x x'‖ ≤
        (2 + 2 ^ (n + 1)) * C * Real.exp (-(κ * m * ‖x.1 - x'.1‖)) *
          (1 + ‖x.1 - x'.1‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨κ, hκ, C, hC⟩ := exists_norm_freeKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, Real.exp κ * C, fun m hm0 hm1 x x' i ↦ ?_⟩
  set c := x.1 - x'.1
  set y := chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) x i
  set E := Real.exp (-(κ * m * ‖c‖))
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨h1, h2, h3⟩ := hC m hm0 hm1 c
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left this (by positivity)) hE0
  have hO : (1 : ℝ) ≤ Fintype.card (SignedPerm (Fin (n + 1))) := by
    exact_mod_cast Fintype.card_pos
  set ι : s → Unit × s := fun α ↦ ((), α)
  have hι : Function.Injective ι := fun a b h ↦ by simpa [ι] using h
  have hblk : ∀ (z : Fin (n + 1) → ℤ) (g g' : SignedPerm (Fin (n + 1))),
      (freeChamberKernel γ w ρ m z).submatrix (fun α ↦ (((), g), α)) (fun β ↦ (((), g'), β)) =
        (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ •
          (freeLightKernel γ w ρ m z).submatrix ι ι +
        (freeHeavyKernel γ w ρ m z).submatrix (fun α ↦ (((), g), α)) (fun β ↦ (((), g'), β)) := by
    intro z g g'
    ext α β
    simp [freeChamberKernel_eq, lightLift_apply_apply, ι]
  have hinj : ∀ g : SignedPerm (Fin (n + 1)), Function.Injective fun α : s ↦ (((), g), α) :=
    fun g a b h ↦ by simpa using h
  have hheavy : ∀ (z : Fin (n + 1) → ℤ) (g g' : SignedPerm (Fin (n + 1))),
      ‖(freeHeavyKernel γ w ρ m z).submatrix (fun α ↦ (((), g), α)) (fun β ↦ (((), g'), β))‖ ≤
        ‖freeHeavyKernel γ w ρ m z‖ := fun z g g' ↦ l2_opNorm_submatrix_le _ (hinj g) (hinj g')
  have hinvO : ‖(Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hO
  -- the displacement of the bond
  obtain ⟨v, hv, hyv⟩ : ∃ v : Fin (n + 1) → ℤ, ‖v‖ ≤ 1 ∧ y.1 - x'.1 = c + v ∧
      (v ≠ 0 → ∃ (σ : ℤˣ) (μ : Fin (n + 1)), v = Pi.single μ (σ : ℤ)) := by
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      refine ⟨Pi.single (x.2.right 0) ((x.2.left (x.2.right 0) : ℤˣ) : ℤ), ?_, ?_,
        fun _ ↦ ⟨_, _, rfl⟩⟩
      · rw [Pi.norm_single]
        rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> simp [h]
      · have hfst := chamberNeighbor_last_fst (AddMonoidHom.id (Fin (n + 1) → ℤ)) x
        simp only [AddMonoidHom.id_apply] at hfst
        rw [hfst]
        have : ((x.2.left (x.2.right 0) : ℤˣ) : ℤ) • (Pi.single (x.2.right 0) (1 : ℤ) :
            Fin (n + 1) → ℤ) = Pi.single (x.2.right 0) ((x.2.left (x.2.right 0) : ℤˣ) : ℤ) := by
          ext j
          rcases eq_or_ne j (x.2.right 0) with rfl | hj <;> simp [*]
        rw [this]
        change x.1 + _ - x'.1 = (x.1 - x'.1) + _
        abel
    · refine ⟨0, by simp, ?_, fun h ↦ absurd rfl h⟩
      rw [chamberNeighbor_fst_of_ne _ x hi, add_zero]
  rw [freeKernelBlock, freeKernelBlock, hyv.1, hblk, hblk]
  have hlight : ‖freeLightKernel γ w ρ m (c + v) - freeLightKernel γ w ρ m c‖ ≤
      C * E * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
    by_cases hv0 : v = 0
    · rw [hv0, add_zero, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 hE0.le) (by positivity)
    · obtain ⟨σ, μ, rfl⟩ := hyv.2 hv0
      exact h2 σ μ
  have hshift : (1 + ‖c + v‖) ^ (-(n + 1 : ℝ)) ≤ 2 ^ (n + 1) * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
    have hle := one_add_norm_le_two_mul_one_add_norm_add c v hv
    have hpos : 0 < 1 + ‖c‖ := by positivity
    calc (1 + ‖c + v‖) ^ (-(n + 1 : ℝ)) ≤ ((1 + ‖c‖) / 2) ^ (-(n + 1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ (n + 1) * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
          rw [Real.div_rpow hpos.le zero_le_two, Real.rpow_neg zero_le_two,
            Real.rpow_add_one two_ne_zero, Real.rpow_natCast]
          field_simp
          ring
  have hEv : Real.exp (-(κ * m * ‖c + v‖)) ≤ Real.exp κ * E := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := norm_sub_le (c + v) v
    rw [add_sub_cancel_right] at h
    have hκm : κ * m ≤ κ := mul_le_of_le_one_right hκ.le hm1
    nlinarith [mul_nonneg hκ.le hm0, norm_nonneg c]
  have h3' : ‖freeHeavyKernel γ w ρ m (c + v)‖ ≤
      C * (Real.exp κ * E) * (2 ^ (n + 1) * (1 + ‖c‖) ^ (-(n + 1 : ℝ))) :=
    (hC m hm0 hm1 (c + v)).2.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEv hC0) hshift
      (by positivity) (mul_nonneg hC0 (by positivity)))
  have hX : 0 ≤ (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by positivity
  have hk : 1 ≤ Real.exp κ := Real.one_le_exp hκ.le
  calc ‖(Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ •
          (freeLightKernel γ w ρ m (c + v)).submatrix ι ι +
        (freeHeavyKernel γ w ρ m (c + v)).submatrix (fun α ↦ (((), y.2), α))
          (fun β ↦ (((), x'.2), β)) -
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ •
          (freeLightKernel γ w ρ m c).submatrix ι ι +
        (freeHeavyKernel γ w ρ m c).submatrix (fun α ↦ (((), x.2), α))
          (fun β ↦ (((), x'.2), β)))‖
      ≤ ‖freeLightKernel γ w ρ m (c + v) - freeLightKernel γ w ρ m c‖ +
          ‖freeHeavyKernel γ w ρ m (c + v)‖ + ‖freeHeavyKernel γ w ρ m c‖ := by
        have hsubm : (freeLightKernel γ w ρ m (c + v)).submatrix ι ι -
            (freeLightKernel γ w ρ m c).submatrix ι ι =
              (freeLightKernel γ w ρ m (c + v) - freeLightKernel γ w ρ m c).submatrix ι ι := by
          ext
          simp
        rw [show ∀ a b a' b' : Matrix s s ℂ, a + b - (a' + b') = (a - a') + b - b' from
          fun _ _ _ _ ↦ by abel, ← smul_sub, hsubm]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ (hheavy _ _ _))) (hheavy _ _ _))
        refine (norm_smul_le _ _).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) hinvO).trans
          (l2_opNorm_submatrix_le _ hι hι)
    _ ≤ C * E * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) +
          C * (Real.exp κ * E) * (2 ^ (n + 1) * (1 + ‖c‖) ^ (-(n + 1 : ℝ))) +
          C * E * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) :=
        add_le_add (add_le_add hlight h3') h3
    _ ≤ (2 + 2 ^ (n + 1)) * (Real.exp κ * C) * E * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC0 hE0.le) hX) (sub_nonneg.2 hk)]

/-- **FBM1 (mesh-free-kernel)**: the kernel at mesh `a`, `a^{-n} G_{μa}`, for `0 ≤ μa ≤ 1`, at
lattice displacement `c` (physical distance `a ‖c‖`):
`|a^{-n} G_{μa}(c)| ≤ 2 C_G e^{-κ μ a ‖c‖} (a + a‖c‖)^{-n}`. -/
theorem exists_norm_meshFreeKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, ∀ a μ : ℝ, 0 < a → 0 ≤ μ * a → μ * a ≤ 1 → ∀ c : Fin (n + 1) → ℤ,
      ‖((a ^ (-(n : ℝ)) : ℝ) : ℂ) • freeChamberKernel γ w ρ (μ * a : ℝ) c‖ ≤
        2 * C * Real.exp (-(κ * μ * (a * ‖c‖))) * (a + a * ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ, hκ, C, hC⟩ := exists_norm_freeChamberKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, C, fun a μ ha h0 h1 c ↦ ?_⟩
  have h := hC (μ * a) h0 h1 c
  rw [show κ * (μ * a) * ‖c‖ = κ * μ * (a * ‖c‖) by ring] at h
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc a ^ (-(n : ℝ)) * ‖freeChamberKernel γ w ρ (μ * a : ℝ) c‖
      ≤ a ^ (-(n : ℝ)) * (2 * C * Real.exp (-(κ * μ * (a * ‖c‖))) * (1 + ‖c‖) ^ (-(n : ℝ))) := by
        gcongr
    _ = 2 * C * Real.exp (-(κ * μ * (a * ‖c‖))) * (a + a * ‖c‖) ^ (-(n : ℝ)) := by
        rw [show a + a * ‖c‖ = a * (1 + ‖c‖) by ring,
          Real.mul_rpow ha.le (by positivity)]
        ring

end AffineSignedPerm
