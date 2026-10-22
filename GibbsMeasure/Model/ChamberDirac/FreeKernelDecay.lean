/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernel

/-!
# Decay of the free chamber Green kernel

FBM1 Proposition 2.3 (`prop:free-chamber-kernel`) on `ℤ^(n+1)`, `n ≥ 1`, uniformly in the mass
`0 ≤ m ≤ 1`: the free Green kernel `G_m = J G_m^l J* + G_m^h` (`freeChamberKernel`,
`freeLightKernel`, `freeHeavyKernel`) satisfies

* `|G_m^l(c)| ≤ C_G (1 + |c|_∞)^{-n}`,
* `|G_m^l(c ± e_μ) - G_m^l(c)| ≤ C_G (1 + |c|_∞)^{-(n+1)}`,
* `|G_m^h(c)| ≤ C_G (1 + |c|_∞)^{-(n+1)}`,

in the `L²` operator norm (`exists_norm_freeKernel_le`); hence
`|G_m(c)| ≤ 2 C_G (1 + |c|_∞)^{-n}` (`exists_norm_freeChamberKernel_le`). For FBM1's `n = 2` these
are the exponents `-2`, `-3`, `-3`.

Each bound is the singular Fourier decay estimate
(`UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular`, through
`exists_norm_mFourierCoeff_le_of_order`) applied to a piece of the inverse symbol of known order:
`B⁻¹` of order `-1` (`exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le`), and
`(e^{iσz_μ} - 1) B⁻¹` and the heavy remainder `𝒟⁻¹ - J B⁻¹ J*` of order `0`
(`exists_norm_iteratedFDeriv_bond_inverse_le`,
`exists_norm_iteratedFDeriv_complexHeavyRemainder_le`). FBM1's proof uses a smooth cutoff; the
decay estimate here uses finite differences.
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

/-- **The light kernel decays as `(1 + |c|)^{-n}`**, and the inverse Schur symbol on the torus is
integrable. -/
theorem exists_norm_freeLightKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      Integrable (fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)) ∧
      ∀ c, ‖freeLightKernel γ w ρ m c‖ ≤ C * (1 + ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ, hκ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C1, hC1⟩ := hB (n + 1)
  have hinv : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  have hθ := (heavyStripWidth_pos w ρ hρ hw0).le
  obtain ⟨C', hC'⟩ := exists_norm_mFourierCoeff_le_of_order (isOpen_complexInvertibleDomain γ w ρ)
    hinv (n + 1) (α := -1) (by norm_num) (by push_cast; exact_mod_cast Nat.lt_succ_of_le hn)
    (by push_cast; linarith) (C := C1) fun m hm0 hm1 y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      obtain ⟨hu, hbd⟩ := hC1 m hm0 hm1 (fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))
        (fun μ ↦ by simpa using hre μ) (fun μ ↦ by simp; positivity) (by simpa using ht)
      simp only [Complex.ofReal_re] at hbd
      refine ⟨⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 fun μ ↦ by simp [hθ], hu⟩, ?_,
        hbd (n + 1) le_rfl⟩
      have h0 := hbd 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      simpa using h0
  refine ⟨C', fun m hm0 hm1 ↦ ?_⟩
  obtain ⟨hint, hdec⟩ := hC' m hm0 hm1 (fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x))
    fun y ↦ by rw [torusSchurSymbol_coe]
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

/-- **The heavy kernel decays as `(1 + |c|)^{-(n+1)}`**. -/
theorem exists_norm_freeHeavyKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c,
      ‖freeHeavyKernel γ w ρ m c‖ ≤ C * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨CL, hL⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨Ch, hCh⟩ := exists_norm_iteratedFDeriv_complexHeavyRemainder_le γ w ρ hγ hγγ hw hρ hw0
    (n + 2)
  obtain ⟨C', hC'⟩ := exists_norm_mFourierCoeff_le_of_order (isOpen_complexInvertibleDomain γ w ρ)
    (contDiffOn_complexHeavyRemainder γ w ρ) (n + 2) (α := 0) le_rfl
    (by have := (n.cast_nonneg : (0 : ℝ) ≤ n); push_cast; linarith)
    (by push_cast; linarith) (C := Ch) fun m hm0 hm1 y hy0 hy ↦ by
      obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
      obtain ⟨hS0, hbd⟩ := hCh m hm0 hm1 (fun μ ↦ 2 * Real.pi * y μ) hre ht
      refine ⟨hS0, ?_, ?_⟩
      · have h0 := hbd 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero] at h0
        simpa using h0
      · have h := hbd (n + 2) le_rfl
        rwa [show (-((n + 2 : ℕ) : ℤ)) = 0 - ((n + 2 : ℕ) : ℤ) by ring] at h
  refine ⟨C', fun m hm0 hm1 c ↦ ?_⟩
  set gl := fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)
  set gA := fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)
  set gh := fun x ↦ gA x - lightLift (gl x)
  obtain ⟨hinth, hdec⟩ := hC' m hm0 hm1 gh fun y ↦ by
    simp only [gh, gA, gl, torusChamberSymbol_coe, torusSchurSymbol_coe, complexHeavyRemainder,
      complexLightInverse]
  have hintl := (hL m hm0 hm1).1
  have hintL : Integrable fun x ↦ lightLift (n := n) (gl x) := lightLift.integrable_comp hintl
  have hintA : Integrable gA := by
    have : gA = fun x ↦ gh x + lightLift (gl x) := funext fun x ↦ by simp [gh]
    rw [this]
    exact hinth.add hintL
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

/-- **The bond differences of the light kernel decay as `(1 + |c|)^{-(n+1)}`**:
`G^l(c + σ e_μ) - G^l(c)` is the coefficient of `(e^{2πiσx_μ} - 1) B⁻¹`. -/
theorem exists_norm_freeLightKernel_add_single_sub_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c (σ : ℤˣ) (μ : Fin (n + 1)),
      ‖freeLightKernel γ w ρ m (c + Pi.single μ (σ : ℤ)) - freeLightKernel γ w ρ m c‖ ≤
        C * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨CL, hL⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨Cb, hCb⟩ := exists_norm_iteratedFDeriv_bond_inverse_le γ w ρ hγ hγγ hw hρ hw0 (n + 2)
  obtain ⟨Ch, hCh⟩ := exists_norm_iteratedFDeriv_complexHeavyRemainder_le γ w ρ hγ hγγ hw hρ hw0 0
  have hinv : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  have hT : ∀ (σ : ℤˣ) (μ : Fin (n + 1)), ∃ C', ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ g : UnitAddTorus (Fin (n + 1)) → Matrix (Unit × s) (Unit × s) ℂ,
      (∀ y : Fin (n + 1) → ℝ, g (fun μ ↦ (y μ : UnitAddCircle)) =
        (Complex.exp ((σ : ℂ) * ((2 * Real.pi * y μ : ℝ) : ℂ) * Complex.I) - 1) •
          Ring.inverse (complexSchurSymbol γ w ρ m fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) →
      Integrable g ∧ ∀ c, ‖UnitAddTorus.mFourierCoeff g c‖ ≤
        C' * (1 + ‖c‖) ^ (-((n + 1 : ℝ) + ((0 : ℤ) : ℝ))) := fun σ μ ↦
    exists_norm_mFourierCoeff_le_of_order (F := fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      (Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1) •
        Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (isOpen_complexInvertibleDomain γ w ρ)
      ((by fun_prop : ContDiff ℂ ⊤ fun p : ℂ × (Fin (n + 1) → ℂ) ↦
        Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1).contDiffOn.smul hinv) (n + 2) (α := 0)
      le_rfl (by have := (n.cast_nonneg : (0 : ℝ) ≤ n); push_cast; linarith)
      (by push_cast; linarith) (C := Cb)
      fun m hm0 hm1 y hy0 hy ↦ by
        obtain ⟨hre, ht⟩ := abs_two_pi_mul_le_and_pos hy0 hy m
        refine ⟨(hCh m hm0 hm1 (fun μ ↦ 2 * Real.pi * y μ) hre ht).1, ?_, ?_⟩
        · have h0 := hCb m hm0 hm1 (fun μ ↦ 2 * Real.pi * y μ) hre ht σ μ 0 (Nat.zero_le _)
          rw [norm_iteratedFDeriv_zero] at h0
          simpa using h0
        · have h := hCb m hm0 hm1 (fun μ ↦ 2 * Real.pi * y μ) hre ht σ μ (n + 2) le_rfl
          rwa [show (-((n + 2 : ℕ) : ℤ)) = 0 - ((n + 2 : ℕ) : ℤ) by ring] at h
  choose C' hC' using hT
  refine ⟨∑ σ : ℤˣ, ∑ μ : Fin (n + 1), |C' σ μ|, fun m hm0 hm1 c σ μ ↦ ?_⟩
  set gl := fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)
  set gb := fun x ↦ (UnitAddTorus.mFourier (Pi.single μ (σ : ℤ)) x - 1) • gl x
  obtain ⟨-, hdec⟩ := hC' σ μ m hm0 hm1 gb fun y ↦ by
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
  have e : C' σ μ * (1 + ‖c‖) ^ (-((n + 1 : ℝ) + ((0 : ℤ) : ℝ))) =
      C' σ μ * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
    push_cast
    ring_nf
  refine h.trans (e.le.trans ?_)
  have hC : C' σ μ ≤ ∑ σ : ℤˣ, ∑ μ : Fin (n + 1), |C' σ μ| := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun μ ↦ |C' σ μ|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ μ)).trans (Finset.single_le_sum (f := fun σ ↦ ∑ μ, |C' σ μ|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ σ)))
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- **FBM1 Proposition 2.3 (`prop:free-chamber-kernel`), the split**: for `n ≥ 1` there is `C_G`
such that, for `0 ≤ m ≤ 1` and `c ∈ ℤ^(n+1)`,
`|G_m^l(c)| ≤ C_G (1 + |c|)^{-n}`, `|G_m^l(c ± e_μ) - G_m^l(c)| ≤ C_G (1 + |c|)^{-(n+1)}` and
`|G_m^h(c)| ≤ C_G (1 + |c|)^{-(n+1)}`, with `G_m(c) = J G_m^l(c) J* + G_m^h(c)`
(`freeChamberKernel_eq`). -/
theorem exists_norm_freeKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c : Fin (n + 1) → ℤ,
      ‖freeLightKernel γ w ρ m c‖ ≤ C * (1 + ‖c‖) ^ (-(n : ℝ)) ∧
      (∀ (σ : ℤˣ) (μ : Fin (n + 1)),
        ‖freeLightKernel γ w ρ m (c + Pi.single μ (σ : ℤ)) - freeLightKernel γ w ρ m c‖ ≤
          C * (1 + ‖c‖) ^ (-(n + 1 : ℝ))) ∧
      ‖freeHeavyKernel γ w ρ m c‖ ≤ C * (1 + ‖c‖) ^ (-(n + 1 : ℝ)) := by
  obtain ⟨C1, h1⟩ := exists_norm_freeLightKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨C2, h2⟩ := exists_norm_freeLightKernel_add_single_sub_le γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨C3, h3⟩ := exists_norm_freeHeavyKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨max C1 (max C2 C3), fun m hm0 hm1 c ↦ ⟨?_, fun σ μ ↦ ?_, ?_⟩⟩
  · exact ((h1 m hm0 hm1).2 c).trans (by gcongr; exact le_max_left _ _)
  · exact (h2 m hm0 hm1 c σ μ).trans
      (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 m hm0 hm1 c).trans
      (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

theorem freeChamberKernel_eq (m : ℂ) (c : Fin (n + 1) → ℤ) :
    freeChamberKernel γ w ρ m c = lightLift (freeLightKernel γ w ρ m c) +
      freeHeavyKernel γ w ρ m c := by
  rw [freeHeavyKernel, add_sub_cancel]

/-- **FBM1 Proposition 2.3, the total kernel**: `|G_m(c)| ≤ 2 C_G (1 + |c|)^{-n}`. -/
theorem exists_norm_freeChamberKernel_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c : Fin (n + 1) → ℤ,
      ‖freeChamberKernel γ w ρ m c‖ ≤ 2 * C * (1 + ‖c‖) ^ (-(n : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_norm_freeKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨C, fun m hm0 hm1 c ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := hC m hm0 hm1 c
  have hc : 1 ≤ 1 + ‖c‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (1 + ‖c‖) ^ (-(n + 1 : ℝ)) ≤ (1 + ‖c‖) ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [freeChamberKernel_eq]
  calc ‖lightLift (freeLightKernel γ w ρ m c) + freeHeavyKernel γ w ρ m c‖
      ≤ ‖freeLightKernel γ w ρ m c‖ + ‖freeHeavyKernel γ w ρ m c‖ :=
        (norm_add_le _ _).trans (by gcongr; exact l2_opNorm_lightLift_apply_le _)
    _ ≤ C * (1 + ‖c‖) ^ (-(n : ℝ)) + C * (1 + ‖c‖) ^ (-(n : ℝ)) :=
        add_le_add h1 (h3.trans (mul_le_mul_of_nonneg_left hp hC0))
    _ = 2 * C * (1 + ‖c‖) ^ (-(n : ℝ)) := by ring

end AffineSignedPerm
