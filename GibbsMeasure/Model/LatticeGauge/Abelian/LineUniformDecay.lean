/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseForm
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineIterate

/-!
# Decay of the `k`-step straight-line kernels, uniformly in `k` and the torus

For odd `L`, the `k`-step straight-line minimiser `H_k` is the one-step minimiser of side `L^k`
relabelled (`lineLandauMinimizer_eq_linkTransport`), and so is its coarse form
(`lineCoarseForm_eq_pow`: `Δ_k = Δ^{(L^k)}_1`). The one-step decay bounds, uniform in the odd block
side, therefore hold uniformly in `k` and in the torus side `N`. With `x̃` the site `x` of
`(ℤ/torusSize L N k)^ι` read in `(ℤ/L^k N)^ι` (`ZMod.ringEquivCongr`) and `z` its block of side
`L^k`, there are `C` and `γ > 0`, depending only on `ι`, such that for all odd `L`, all `k`, `N`:

* `exists_abs_lineLandauMinimizer_single_le`: `|H_k(δ_{(z', ν)})(x, μ)| ≤ C L^{-k} e^{-γ|z - z'|}`;
* `exists_abs_mul_sub_lineLandauMinimizer_single_le`: the fine difference,
  `|L^k (H_k δ(x + e_α, μ) - H_k δ(x, μ))| ≤ C L^{-k} e^{-γ|z - z'|}`;
* `exists_abs_sub_mul_sub_lineLandauMinimizer_single_le`: its Hölder difference, for
  `0 ≤ θ < 1` and fine displacements `s` with `|s|₁ ≤ L^k`, with the factor `(|s|₁ / L^k)^θ`;
* `exists_abs_lineCoarseForm_mulVec_single_le`:
  `|Δ_k(δ_{(z', ν)})(z, μ)| ≤ C L^{k(d-4)} e^{-γ|z - z'|}`.

These are the bounds `|H|, |∂H|, |δ_θ ∂H|, |Δ_k| ≤ C e^{-γ d}` in the physical normalisation
(`A ↦ L^k A`, `∂ = L^k (fine difference)`, plaquettes of area `L^{-2k}`, volume `L^{-dk}`).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

section CoarseForm

/-- **The coarse form of `k` steps is the coarse form of one step of side `L^k`**, odd `L`. -/
theorem lineCoarseForm_eq_pow {N : ℕ} [NeZero N] (hL : Odd L) (k : ℕ) :
    have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
    lineCoarseForm (ι := ι) L N k = lineCoarseForm (L ^ k) N 1 := by
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have h : ∀ B B' : LatticeLink (ι → ZMod N) ι → ℝ,
      B ⬝ᵥ (lineCoarseForm L N k *ᵥ B') = B ⬝ᵥ (lineCoarseForm (L ^ k) N 1 *ᵥ B') := by
    intro B B'
    rw [dotProduct_lineCoarseForm_mulVec, dotProduct_lineCoarseForm_mulVec,
      lineLandauMinimizer_eq_linkTransport hL, lineLandauMinimizer_eq_linkTransport hL,
      sum_curl_mul_curl_linkTransport]
  ext c c'
  simpa [mulVec, dotProduct, Pi.single_apply] using h (Pi.single c 1) (Pi.single c' 1)

end CoarseForm

section Uniform

/-- **`|H_k| ≤ C L^{-k} e^{-γ d}`, uniformly in odd `L`, `k` and the torus.** -/
theorem exists_abs_lineLandauMinimizer_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (μ : ι),
        have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
        |lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
          C * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
            (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
              z' σ).valMinAbs‖)) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  refine ⟨C, γ, hγ, fun L _ hL k N _ z' ν x μ ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  rw [lineLandauMinimizer_apply_eq hL]
  have := h (L ^ k) N (hL.pow) z' ν
    (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) μ
  push_cast at this
  exact this

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- The relabelling of the sites commutes with adding an integer vector. -/
theorem ringEquivCongr_add_intCast {M M' : ℕ} (h : M = M') (x : ι → ZMod M) (s : ι → ℤ) :
    (fun τ ↦ ZMod.ringEquivCongr h ((x + fun σ ↦ (s σ : ZMod M)) τ)) =
      (fun τ ↦ ZMod.ringEquivCongr h (x τ)) + fun σ ↦ (s σ : ZMod M') := by
  funext τ
  simp [map_add, map_intCast]

omit [Fintype ι] [NeZero L] in
/-- The relabelling of the sites commutes with a unit step. -/
theorem ringEquivCongr_add_single {M M' : ℕ} (h : M = M') (x : ι → ZMod M) (α : ι) :
    (fun τ ↦ ZMod.ringEquivCongr h ((x + Pi.single α 1 : ι → ZMod M) τ)) =
      (fun τ ↦ ZMod.ringEquivCongr h (x τ)) + Pi.single α 1 := by
  funext τ
  by_cases hτ : τ = α
  · subst hτ; simp [map_add]
  · simp [Pi.single_eq_of_ne hτ]

/-- **`|L^k ∂H_k| ≤ C L^{-k} e^{-γ d}`, uniformly in odd `L`, `k` and the torus.** -/
theorem exists_abs_mul_sub_lineLandauMinimizer_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (μ α : ι),
        have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
        |(L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩)| ≤
          C * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
            (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
              z' σ).valMinAbs‖)) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  refine ⟨C, γ, hγ, fun L _ hL k N _ z' ν x μ α ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  rw [lineLandauMinimizer_apply_eq hL, lineLandauMinimizer_apply_eq hL,
    ringEquivCongr_add_single]
  have := h (L ^ k) N (hL.pow) z' ν
    (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) μ α
  push_cast at this
  exact this

/-- **The Hölder bound `|δ_s (L^k ∂H_k)| ≤ C L^{-k} (|s|₁ / L^k)^θ e^{-γ d}`**, `0 ≤ θ < 1`, for
fine displacements `|s|₁ ≤ L^k`, uniformly in odd `L`, `k` and the torus. -/
theorem exists_abs_sub_mul_sub_lineLandauMinimizer_single_le {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (s : ι → ℤ),
        ∑ σ, |(s σ : ℝ)| ≤ (L : ℝ) ^ k → ∀ μ α : ι,
        have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
        |(L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1)
              ⟨x + (fun σ ↦ (s σ : ZMod (torusSize L N k))) + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1)
              ⟨x + fun σ ↦ (s σ : ZMod (torusSize L N k)), μ⟩) -
          (L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩)| ≤
          C * ((L : ℝ) ^ k)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / (L : ℝ) ^ k) ^ θ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
              (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
                z' σ).valMinAbs‖)) := by
  obtain ⟨C, γ, hγ, h⟩ :=
    exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le (ι := ι) hθ0 hθ1
  refine ⟨C, γ, hγ, fun L _ hL k N _ z' ν x s hs μ α ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  rw [lineLandauMinimizer_apply_eq hL, lineLandauMinimizer_apply_eq hL,
    lineLandauMinimizer_apply_eq hL, lineLandauMinimizer_apply_eq hL, ringEquivCongr_add_single,
    ringEquivCongr_add_single, ringEquivCongr_add_intCast]
  have := h (L ^ k) N (hL.pow) z' ν
    (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) s (by push_cast; exact hs)
    μ α
  push_cast at this
  exact this

/-- **`|Δ_k| ≤ C L^{k(d-4)} e^{-γ d}`, uniformly in odd `L`, `k` and the torus.** -/
theorem exists_abs_lineCoarseForm_mulVec_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
        |(lineCoarseForm L N k *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
          C * (((L : ℝ) ^ k) ^ Fintype.card ι / ((L : ℝ) ^ k) ^ 4) *
            Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_abs_lineCoarseForm_one_mulVec_single_le (ι := ι)
  refine ⟨C, γ, hγ, fun L _ hL k N _ z' ν z μ ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  rw [lineCoarseForm_eq_pow hL]
  have := h (L ^ k) N (hL.pow) z' ν z μ
  push_cast at this
  exact this

end Uniform

end LatticeGauge.Abelian
