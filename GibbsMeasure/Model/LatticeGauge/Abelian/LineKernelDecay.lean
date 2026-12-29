/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFourier
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.SeamDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbolHolder

/-!
# Exponential decay of the straight-line minimiser kernel, uniformly in the block side

For every block side `n`, the kernel of the straight-line Landau minimiser `H = H^{(n)}_1` from
`(ℤ/N)^ι` to `(ℤ/nN)^ι` is `n⁻¹ Re (N^{-d} ∑_p e_p(z - z') K(p̃; r/n))`
(`lineLandauMinimizer_one_single_apply`). Its symbol is holomorphic and bounded on a strip of
fixed width and periodic across the seam (`exists_lineLandauKernelSymbol_strip`), so the kernel
sum decays exponentially (`ZMod.norm_inv_pow_mul_sum_torusChar_mul_le_of_seam`), with constants
independent of `n` and `N`.

* `norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le`: the seam decay in coarse-angle units.
* `exists_abs_lineLandauMinimizer_one_single_le`: `|H(δ_{(z', ν)})(y, μ)| ≤ C n⁻¹ e^{-γ |z - z'|}`,
  `z` the block of `y`.
* `exists_abs_mul_sub_lineLandauMinimizer_one_single_le`: the fine difference,
  `|n (H δ(y + e_α, μ) - H δ(y, μ))| ≤ C n⁻¹ e^{-γ |z - z'|}`, from the kernel of the fine
  difference (`mul_sub_lineLandauMinimizer_one_single_apply`) with the derivative kernel symbol
  (`lineLandauKernelSymbol_add_single_sub`).
* `exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le_forall`: its Hölder difference, for
  `0 ≤ θ < 1` (one rate `γ` for every `θ`) and fine displacements `s` with `|s|₁ ≤ n`,
  `|∂H(y + s) - ∂H(y)| ≤ C n⁻¹ (|s|₁ / n)^θ e^{-γ |z - z'|}` (`lineLandauHolderKernelSymbol`).

In the physical normalisation of the line averages (`A ↦ n A`, `∂ = n (fine difference)`, the
physical length of `s` is `|s|₁ / n`) these are the bounds `|H|, |∂H|, |δ_θ ∂H| ≤ C e^{-γ d}`
uniform in the block side.
-/

@[expose] public section

open Finset Function Complex ZMod
open scoped Real

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Decay

variable {N : ℕ} [NeZero N]

/-- **Seam decay in coarse-angle units**: a symbol holomorphic and bounded by `M` on
`|Re p| ≤ π + δ`, `|Im p| ≤ κ` and `2π`-periodic across the seam has, uniformly in `N`,
`|N^{-d} ∑_p e_p(x) F(p̃)| ≤ M e^{κ/2} (∑_l e^{-κ‖l‖/2}) e^{-κ |x| / 2}`. -/
theorem norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le {F : (ι → ℂ) → ℂ} {κ δ M : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hF : ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
      DifferentiableAt ℂ F p ∧ ‖F p‖ ≤ M ∧
        ∀ σ, |(p σ).re + π| ≤ δ → F (update p σ (p σ + 2 * π)) = F p)
    (x : ι → ZMod N) :
    ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p x * F (coarseAngle N p)‖ ≤
      M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))) *
        Real.exp (-(κ / 2 * ‖fun τ ↦ (x τ).valMinAbs‖)) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set κ' : ℝ := κ / (2 * π)
  set δ' : ℝ := min (δ / (2 * π)) (1 / 4)
  have hκ' : 0 < κ' := div_pos hκ h2π
  have hδ'0 : 0 < δ' := lt_min (div_pos hδ h2π) (by norm_num)
  have hδ'1 : δ' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'δ : 2 * π * δ' ≤ δ := by
    have := min_le_left (δ / (2 * π)) (1 / 4)
    calc 2 * π * δ' ≤ 2 * π * (δ / (2 * π)) := mul_le_mul_of_nonneg_left this h2π.le
      _ = δ := by field_simp
  set K : (ι → ℂ) → ℂ := fun w ↦ F fun τ ↦ 2 * π * w τ
  have hK : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ 1 / 2 + δ') → (∀ τ, |(w τ).im| ≤ κ') →
      DifferentiableAt ℂ K w ∧ ‖K w‖ ≤ M ∧
        ∀ σ, |(w σ).re + 1 / 2| ≤ δ' → K (update w σ (w σ + 1)) = K w := by
    intro w hwr hwi
    have hre : ∀ τ, |((2 * π : ℂ) * w τ).re| = 2 * π * |(w τ).re| := fun τ ↦ by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, abs_mul,
        abs_of_pos h2π]
    have him : ∀ τ, |((2 * π : ℂ) * w τ).im| = 2 * π * |(w τ).im| := fun τ ↦ by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, abs_mul,
        abs_of_pos h2π]
    obtain ⟨hd, hb, hs⟩ := hF (fun τ ↦ 2 * π * w τ)
      (fun τ ↦ by
        rw [hre]
        calc 2 * π * |(w τ).re| ≤ 2 * π * (1 / 2 + δ') := mul_le_mul_of_nonneg_left (hwr τ) h2π.le
          _ = π + 2 * π * δ' := by ring
          _ ≤ π + δ := by linarith)
      (fun τ ↦ by
        rw [him]
        calc 2 * π * |(w τ).im| ≤ 2 * π * κ' := mul_le_mul_of_nonneg_left (hwi τ) h2π.le
          _ = κ := by simp only [κ']; field_simp)
    refine ⟨?_, hb, fun σ hσ ↦ ?_⟩
    · have hc : DifferentiableAt ℂ (fun u : ι → ℂ ↦ fun τ ↦ 2 * π * u τ) w :=
        differentiableAt_pi.2 fun τ ↦ (differentiableAt_apply τ w).const_mul _
      exact hd.comp w hc
    · have h1 : |((2 * π : ℂ) * w σ).re + π| ≤ δ := by
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul,
          show 2 * π * (w σ).re + π = 2 * π * ((w σ).re + 1 / 2) by ring, abs_mul,
          abs_of_pos h2π]
        calc 2 * π * |(w σ).re + 1 / 2| ≤ 2 * π * δ' := mul_le_mul_of_nonneg_left hσ h2π.le
          _ ≤ δ := hδ'δ
      have h2 := hs σ h1
      simp only [K]
      convert h2 using 2
      funext τ
      by_cases hτ : τ = σ
      · subst hτ; simp only [update_self]; ring
      · simp only [update_of_ne hτ]
  have h := ZMod.norm_inv_pow_mul_sum_torusChar_mul_le_of_seam hκ' hδ'0 hδ'1 hK x
  have hval : ∀ p : ι → ZMod N, K (fun τ ↦ ((p τ).valMinAbs : ℂ) / N) = F (coarseAngle N p) :=
    fun p ↦ by
      change F _ = F (fun σ ↦ 2 * π * ((p σ).valMinAbs : ℂ) / N)
      congr 1
      funext τ
      ring
  simp only [hval] at h
  rwa [show π * κ' = κ / 2 by simp only [κ']; field_simp] at h

end Decay

section Kernel

omit [Fintype ι] [LinearOrder ι] in
/-- `|r / n| ≤ 1/2` for the offsets `-⌊n/2⌋ ≤ r < n - ⌊n/2⌋` of a block of side `n`. -/
theorem abs_div_le_of_mem_blockOffsets {n : ℕ} {r : ι → ℤ}
    (hr : ∀ σ, -((n / 2 : ℕ) : ℤ) ≤ r σ ∧ r σ < n - (n / 2 : ℕ)) (σ : ι) :
    |(r σ : ℝ) / n| ≤ 1 / 2 := by
  have h1 := hr σ
  have i1 : 2 * r σ ≤ (n : ℤ) - 1 := by omega
  have i2 : -(2 * r σ) ≤ (n : ℤ) := by omega
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have r1 : 2 * (r σ : ℝ) ≤ n - 1 := by exact_mod_cast i1
  have r2 : -(2 * (r σ : ℝ)) ≤ n := by exact_mod_cast i2
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  constructor <;> linarith

/-- **The straight-line minimiser kernel decays exponentially, uniformly in the block side and
the torus**: there are `C` and `γ > 0` such that for every `n ≠ 0`, every `N`, every coarse link
`(z', ν)` and fine link `(y, μ)`, with `z` the block of `y`,
`|H(δ_{(z', ν)})(y, μ)| ≤ C n⁻¹ e^{-γ |z - z'|}`, `|·|` the sup distance on `(ℤ/N)^ι`. -/
theorem exists_abs_lineLandauMinimizer_one_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N : ℕ) [NeZero n] [NeZero N],
      ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ : ι),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
          C * (n : ℝ)⁻¹ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineLandauKernelSymbol_strip ι
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun n N _ _ z' ν y μ ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets (torusBlockOffset_mem_box y)
  have hrZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((r σ : ℝ) / n) = k := fun σ ↦
    ⟨r σ, by field_simp [(Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0)]⟩
  rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset y,
    lineLandauMinimizer_one_single_apply]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ lineLandauKernelSymbol n p (fun σ ↦ (r σ : ℝ) / n) μ ν)
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK n (NeZero.ne n) _ hr μ ν p hpr hpi
      exact ⟨h1, h2, h3 hrZ⟩) (z - z')
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
  calc (n : ℝ)⁻¹ * |(((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν).re|
      ≤ (n : ℝ)⁻¹ * ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν‖ :=
        mul_le_mul_of_nonneg_left (abs_re_le_norm _) (inv_nonneg.2 hn0.le)
    _ ≤ (n : ℝ)⁻¹ * (M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))) *
        Real.exp (-(κ / 2 * ‖fun σ ↦ ((z - z') σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left hdec (inv_nonneg.2 hn0.le)
    _ = _ := by simp only [Pi.sub_apply]; ring

/-- **One fine step in the kernel symbol**: `K(p; r + e_α / n) - K(p; r) = n⁻¹ K^∂_α(p; r)`,
`K^∂ = lineLandauDiffKernelSymbol`. -/
theorem lineLandauKernelSymbol_add_single_sub {n : ℕ} [NeZero n] (p : ι → ℂ) (r : ι → ℝ)
    (α μ ν : ι) :
    lineLandauKernelSymbol n p (r + Pi.single α ((n : ℝ)⁻¹)) μ ν -
        lineLandauKernelSymbol n p r μ ν =
      (n : ℂ)⁻¹ * lineLandauDiffKernelSymbol n p r α μ ν := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [lineLandauKernelSymbol, lineLandauKernelSymbol, lineLandauDiffKernelSymbol, ← sum_sub_distrib,
    mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hs : ∑ σ, aliasPoint p m σ * (((r + Pi.single α ((n : ℝ)⁻¹) : ι → ℝ) σ : ℝ) : ℂ) =
      ∑ σ, aliasPoint p m σ * (r σ : ℂ) + aliasPoint p m α / n := by
    simp only [Pi.add_apply, ofReal_add, mul_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single α (fun σ _ hσ ↦ by simp [Pi.single_eq_of_ne hσ]) (by simp)]
    simp [div_eq_mul_inv]
  rw [hs, mul_add, Complex.exp_add, fineDiffSymbol,
    show I * (aliasPoint p m α / n) = I * aliasPoint p m α / n by ring]
  field_simp

end Kernel

section Difference

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- **The kernel of the fine difference** of the straight-line minimiser: for every integer offset
`r` from the centre of the block `z`,
`n (H δ(c(z) + r + e_α, μ) - H δ(c(z) + r, μ)) = n⁻¹ Re (N^{-d} ∑_p e_p(z - z') K^∂_α(p̃; r/n))`,
`δ = δ_{(z', ν)}`. -/
theorem mul_sub_lineLandauMinimizer_one_single_apply (z' : ι → ZMod N) (ν : ι)
    (z : ι → ZMod N) (r : ι → ℤ) (μ α : ι) :
    (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(torusBlockCenter n N z +
          (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
      (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ)
          ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))), μ⟩) =
      (n : ℝ)⁻¹ * (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauDiffKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) α μ ν).re := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hy' : torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1 =
      torusBlockCenter n N z + fun σ ↦ ((r + Pi.single α 1 : ι → ℤ) σ : ZMod (n * N)) := by
    funext σ
    by_cases hσ : σ = α
    · subst hσ; simp [add_assoc]
    · simp [Pi.single_eq_of_ne hσ]
  have hr' : (fun σ ↦ (((r + Pi.single α 1 : ι → ℤ) σ : ℤ) : ℝ) / n) =
      (fun σ ↦ (r σ : ℝ) / n) + Pi.single α ((n : ℝ)⁻¹) := by
    funext σ
    by_cases hσ : σ = α
    · subst hσ; simp [add_div]
    · simp [Pi.single_eq_of_ne hσ]
  rw [hy', lineLandauMinimizer_one_single_apply, hr', lineLandauMinimizer_one_single_apply,
    ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul, ← Complex.sub_re, ← mul_sub,
    ← sum_sub_distrib]
  simp only [← mul_sub, lineLandauKernelSymbol_add_single_sub]
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  push_cast
  ring

/-- **The fine difference of the straight-line minimiser kernel decays exponentially, uniformly in
the block side and the torus**: there are `C` and `γ > 0` such that
`|n (H(δ_{(z', ν)})(y + e_α, μ) - H(δ_{(z', ν)})(y, μ))| ≤ C n⁻¹ e^{-γ |z - z'|}`, `z` the block
of `y`. -/
theorem exists_abs_mul_sub_lineLandauMinimizer_one_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N : ℕ) [NeZero n] [NeZero N],
      ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ α : ι),
        |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
          C * (n : ℝ)⁻¹ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineLandauDiffKernelSymbol_strip ι
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun n N _ _ z' ν y μ α ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets (torusBlockOffset_mem_box y)
  have hrZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((r σ : ℝ) / n) = k := fun σ ↦
    ⟨r σ, by field_simp [(Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0)]⟩
  have hy : y = torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N)) :=
    (torusBlockCenter_torusBlockIndex_add_torusBlockOffset y).symm
  rw [hy, mul_sub_lineLandauMinimizer_one_single_apply]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ lineLandauDiffKernelSymbol n p (fun σ ↦ (r σ : ℝ) / n) α μ ν)
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK n (NeZero.ne n) _ hr α μ ν p hpr hpi
      exact ⟨h1, h2, h3 hrZ⟩) (z - z')
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
  calc (n : ℝ)⁻¹ * |(((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauDiffKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) α μ ν).re|
      ≤ (n : ℝ)⁻¹ * ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauDiffKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) α μ ν‖ :=
        mul_le_mul_of_nonneg_left (abs_re_le_norm _) (inv_nonneg.2 hn0.le)
    _ ≤ (n : ℝ)⁻¹ * (M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))) *
        Real.exp (-(κ / 2 * ‖fun σ ↦ ((z - z') σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left hdec (inv_nonneg.2 hn0.le)
    _ = _ := by simp only [Pi.sub_apply]; ring

/-- **The Hölder difference of the fine difference decays exponentially, uniformly in the
block side, the torus and the exponent**: there is `γ > 0` such that for `0 ≤ θ < 1` there is `C`
such that for every fine displacement `s` of physical length `|s|₁ / n ≤ 1`, with
`∂H(x) = n (H δ(x + e_α, μ) - H δ(x, μ))`,
`|∂H(y + s) - ∂H(y)| ≤ C n⁻¹ (|s|₁ / n)^θ e^{-γ |z - z'|}`, `z` the block of `y`. The rate `γ` is
half the width of the strip of `exists_lineLandauHolderKernelSymbol_strip`, independent of `θ`. -/
theorem exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le_forall :
    ∃ γ : ℝ, 0 < γ ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, ∀ (n N : ℕ) [NeZero n] [NeZero N],
      ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (s : ι → ℤ),
        ∑ σ, |(s σ : ℝ)| ≤ n → ∀ μ α : ι,
        |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ)
              ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ)
              ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : ι → ZMod (n * N)), μ⟩) -
          (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
          C * (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, hK⟩ := exists_lineLandauHolderKernelSymbol_strip ι
  refine ⟨κ / 2, half_pos hκ, fun θ hθ0 hθ1 ↦ ?_⟩
  obtain ⟨M, hK⟩ := hK θ hθ0 hθ1
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))),
    fun n N _ _ z' ν y s hs μ α ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets (torusBlockOffset_mem_box y)
  have hrZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((r σ : ℝ) / n) = k := fun σ ↦ ⟨r σ, by field_simp⟩
  have hsZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((s σ : ℝ) / n) = k := fun σ ↦ ⟨s σ, by field_simp⟩
  have hs' : ∑ σ, |(s σ : ℝ) / n| = (∑ σ, |(s σ : ℝ)|) / n := by
    rw [sum_div]
    exact sum_congr rfl fun σ _ ↦ by rw [abs_div, abs_of_pos hn0]
  have hs1 : ∑ σ, |(s σ : ℝ) / n| ≤ 1 := by
    rw [hs', div_le_one hn0]; exact hs
  have hy : y = torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N)) :=
    (torusBlockCenter_torusBlockIndex_add_torusBlockOffset y).symm
  have hys : y + (fun σ ↦ (s σ : ZMod (n * N))) =
      torusBlockCenter n N z + fun σ ↦ ((r + s : ι → ℤ) σ : ZMod (n * N)) := by
    rw [hy]
    funext σ
    simp [add_assoc]
  have hrs : (fun σ ↦ (((r + s : ι → ℤ) σ : ℤ) : ℝ) / n) =
      (fun σ ↦ (r σ : ℝ) / n) + fun σ ↦ (s σ : ℝ) / n := by
    funext σ
    simp [add_div]
  rw [hys, mul_sub_lineLandauMinimizer_one_single_apply, hrs, hy,
    mul_sub_lineLandauMinimizer_one_single_apply, ← mul_sub, ← Complex.sub_re, ← mul_sub,
    ← sum_sub_distrib]
  simp only [← mul_sub, ← lineLandauHolderKernelSymbol_eq_sub]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ lineLandauHolderKernelSymbol n p (fun σ ↦ (r σ : ℝ) / n)
      (fun σ ↦ (s σ : ℝ) / n) α μ ν)
    (M := M * (∑ σ, |(s σ : ℝ) / n|) ^ θ)
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK n (NeZero.ne n) _ _ hr hs1 α μ ν p hpr hpi
      exact ⟨h1, h2, h3 hrZ hsZ⟩) (z - z')
  rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
  calc (n : ℝ)⁻¹ * |(((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauHolderKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n)
          (fun σ ↦ (s σ : ℝ) / n) α μ ν).re|
      ≤ (n : ℝ)⁻¹ * ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauHolderKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n)
          (fun σ ↦ (s σ : ℝ) / n) α μ ν‖ :=
        mul_le_mul_of_nonneg_left (abs_re_le_norm _) (inv_nonneg.2 hn0.le)
    _ ≤ (n : ℝ)⁻¹ * (M * (∑ σ, |(s σ : ℝ) / n|) ^ θ *
        (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))) *
          Real.exp (-(κ / 2 * ‖fun σ ↦ ((z - z') σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left hdec (inv_nonneg.2 hn0.le)
    _ = _ := by rw [hs']; simp only [Pi.sub_apply]; ring

/-- **The Hölder difference of the fine difference decays exponentially** at one exponent
`0 ≤ θ < 1`: the form of `exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le_forall` with
`γ` and `C` chosen together. -/
theorem exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N : ℕ) [NeZero n] [NeZero N],
      ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (s : ι → ℤ),
        ∑ σ, |(s σ : ℝ)| ≤ n → ∀ μ α : ι,
        |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ)
              ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ)
              ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : ι → ZMod (n * N)), μ⟩) -
          (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
          (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
          C * (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨γ, hγ, h⟩ := exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le_forall (ι := ι)
  obtain ⟨C, hC⟩ := h θ hθ0 hθ1
  exact ⟨C, γ, hγ, hC⟩

end Difference

end LatticeGauge.Abelian
