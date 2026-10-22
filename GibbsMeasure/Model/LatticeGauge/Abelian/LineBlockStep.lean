/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineUniformDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockGaussian
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# The straight-line block step

The block step of the Abelian lattice gauge field in the straight-line Landau gauge, assembled
from its parts (the Maxwell block theorem, MBM1 Theorem A, in the straight-line Landau gauge and
basis-free slice coordinates). For odd `L` and `0 ≤ θ < 1` there are `C` and `γ > 0`, depending
only on `d`, `L` and `θ`, such that at every level `k` and on every torus
(`exists_lineBlockStep_bounds`):

* `H_k` (`lineLandauMinimizer`) satisfies `Q_k H_k = 1`, maps constant fields `f ∘ dir` to
  `L^{-k} f ∘ dir` and closed fields to closed fields; its kernel, its `L^k`-scaled first
  differences and their `θ`-Hölder differences over one coarse unit are at most
  `C L^{-k} e^{-γ |z - z'|}`, resp. `C L^{-k} (|s| / L^k)^θ e^{-γ |z - z'|}`, `z` the block of
  the fine output link, `z'` the input link;
* `|Δ_k(b, b')| ≤ C L^{k(d - 4)} e^{-γ |b - b'|}` (`lineCoarseForm`);
* the slice form `Δ̃_k` is coercive on the coordinate space `W = range P` with a constant
  depending only on `L` and `d`, its root `C_k^{1/2}` satisfies `C_k^{1/2} (P Δ̃_k P) C_k^{1/2}
  = P` and decays: `|C_k^{1/2}(l, l')| ≤ C e^{-γ d(l, l')}`;
* the block minimiser `A^min(A')` attains the least value `‖curl H_{k+1} A'‖²` of
  `‖curl H_k A‖²` on the slice `{Q A = A', τ A = 0}`, and
  `⟨A^min(A') + Sq_k ζ, Δ_k (A^min(A') + Sq_k ζ)⟩ = ‖curl H_{k+1} A'‖² + ‖P ζ‖²`.

`H_0 = 1` is `lineLandauMinimizer_zero`; the local gauges of `H_k`, with constants depending also
on the radius, are `exists_localGauge_lineLandauMinimizer` at side `n = L^k`
(`lineLandauMinimizer_apply_eq`). Not assembled here: the dimension count of the coordinate
space, the Gaussian law as the image of the product measure, and the periodic pullback identities
of MBM1 Theorem A.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The straight-line block step, uniformly in the level and the torus** (MBM1 Theorem A in
the straight-line Landau gauge): the algebraic identities of `H_k`, the kernel bounds of `H_k`
(zeroth, first-difference, `θ`-Hölder), the kernel bound of `Δ_k`, the coercivity of the slice
form, the root identity and decay of `C_k^{1/2}`, the variational property of the block minimiser
and the exact Gaussian block decomposition. -/
theorem exists_lineBlockStep_bounds (L : ℕ) [NeZero L] (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (k N : ℕ) [NeZero N],
      have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
      -- the minimiser: `Q_k H_k = 1`, constants, closed fields
      (∀ B : LatticeLink (ι → ZMod N) ι → ℝ,
        iterLineAverage L N k (lineLandauMinimizer L N k B) = B) ∧
      (∀ f : ι → ℝ, lineLandauMinimizer L N k (fun c ↦ f c.dir) =
        fun l ↦ ((L : ℝ) ^ k)⁻¹ * f l.dir) ∧
      (∀ B : LatticeLink (ι → ZMod N) ι → ℝ, curl (Pi.single · 1) B = 0 →
        curl (Pi.single · 1) (lineLandauMinimizer L N k B) = 0) ∧
      -- the kernel of `H_k`
      (∀ (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (μ : ι),
        |lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
          C * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
            (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
              z' σ).valMinAbs‖))) ∧
      -- its first differences
      (∀ (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (μ α : ι),
        |(L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩)| ≤
          C * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
            (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
              z' σ).valMinAbs‖))) ∧
      -- their Hölder differences
      (∀ (z' : ι → ZMod N) (ν : ι) (x : ι → ZMod (torusSize L N k)) (s : ι → ℤ),
        ∑ σ, |(s σ : ℝ)| ≤ (L : ℝ) ^ k → ∀ μ α : ι,
        |(L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1)
              ⟨x + (fun σ ↦ (s σ : ZMod (torusSize L N k))) + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1)
              ⟨x + fun σ ↦ (s σ : ZMod (torusSize L N k)), μ⟩) -
          (L : ℝ) ^ k * (lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x + Pi.single α 1, μ⟩ -
            lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩)| ≤
          C * ((L : ℝ) ^ k)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / (L : ℝ) ^ k) ^ θ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
              (fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)) σ -
                z' σ).valMinAbs‖))) ∧
      -- the coarse form `Δ_k`
      (∀ (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
        |(lineCoarseForm L N k *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
          C * (((L : ℝ) ^ k) ^ Fintype.card ι / ((L : ℝ) ^ k) ^ 4) *
            Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) ∧
      -- the slice form is coercive on `W`
      (∀ w : LatticeLink (ι → ZMod (L * N)) ι → ℝ, sliceProjection ι L N *ᵥ w = w →
        w ⬝ᵥ w ≤ sliceCurlConstant L (Fintype.card ι) * (w ⬝ᵥ (sliceForm ι L N k *ᵥ w))) ∧
      -- the covariance root: identity and decay
      sliceCovarianceRoot ι L N k *
          (sliceProjection ι L N * sliceForm ι L N k * sliceProjection ι L N) *
        sliceCovarianceRoot ι L N k = sliceProjection ι L N ∧
      IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (fun l ↦ l.site)
        (sliceCovarianceRoot ι L N k) C γ ∧
      -- the block minimiser and the Gaussian block decomposition
      (∀ A' : LatticeLink (ι → ZMod N) ι → ℝ,
        IsLeast ((fun A ↦ ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k A) p ^ 2) ''
            {A | torusLineAverage L N A = A' ∧ torusAxialAverage L N A = 0})
          (∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2)) ∧
      (∀ (A' : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℝ),
        (blockMinimizer L N k A' + sliceSqrt ι L N k *ᵥ ζ) ⬝ᵥ
            (lineCoarseForm L (L * N) k *ᵥ (blockMinimizer L N k A' + sliceSqrt ι L N k *ᵥ ζ)) =
          ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2 +
            (sliceProjection ι L N *ᵥ ζ) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ)) := by
  obtain ⟨C₀, γ₀, hγ₀, h₀⟩ := exists_abs_lineLandauMinimizer_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, h₁⟩ := exists_abs_mul_sub_lineLandauMinimizer_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, h₂⟩ := exists_abs_sub_mul_sub_lineLandauMinimizer_single_le (ι := ι) hθ0 hθ1
  obtain ⟨C₃, γ₃, hγ₃, h₃⟩ := exists_abs_lineCoarseForm_mulVec_single_le (ι := ι)
  obtain ⟨C₄, γ₄, hC₄, hγ₄, h₄⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  set C := max (max (max C₀ C₁) (max C₂ C₃)) (max C₄ 0)
  set γ := min (min (min γ₀ γ₁) (min γ₂ γ₃)) γ₄
  have hγ : 0 < γ := lt_min (lt_min (lt_min hγ₀ hγ₁) (lt_min hγ₂ hγ₃)) hγ₄
  have hC : 0 ≤ C := le_max_of_le_right (le_max_right _ _)
  have hC₀ : C₀ ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC₁ : C₁ ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC₂ : C₂ ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hC₃ : C₃ ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hC₄ : C₄ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hγ₀' : γ ≤ γ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₁' : γ ≤ γ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₂' : γ ≤ γ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₃' : γ ≤ γ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ₄' : γ ≤ γ₄ := min_le_right _ _
  have hexp : ∀ {γ' t : ℝ}, γ ≤ γ' → 0 ≤ t → Real.exp (-(γ' * t)) ≤ Real.exp (-(γ * t)) :=
    fun hγ' ht ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hγ' ht))
  have key : ∀ {x C' a γ' t : ℝ}, x ≤ C' * a * Real.exp (-(γ' * t)) → C' ≤ C → 0 ≤ a →
      γ ≤ γ' → 0 ≤ t → x ≤ C * a * Real.exp (-(γ * t)) := fun hx hC' ha hγ' ht ↦
    hx.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC' ha) (hexp hγ' ht) (Real.exp_pos _).le
      (mul_nonneg hC ha))
  refine ⟨C, γ, hγ, fun k N _ ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  refine ⟨iterLineAverage_lineLandauMinimizer k, lineLandauMinimizer_dirConst k,
    fun B hB ↦ curl_lineLandauMinimizer_eq_zero k hB, fun z' ν x μ ↦ ?_, fun z' ν x μ α ↦ ?_,
    fun z' ν x s hs μ α ↦ ?_, fun z' ν z μ ↦ ?_,
    fun w hw ↦ sum_sq_le_dotProduct_sliceForm_mulVec hL k hw,
    sliceCovarianceRoot_mul_conj hL k, fun l l' ↦ ?_, isLeast_blockMinimizer k,
    dotProduct_blockMinimizer_add_sliceSqrt hL k⟩
  · exact key (h₀ L hL k N z' ν x μ) hC₀ (inv_nonneg.2 hLk.le) hγ₀' (norm_nonneg _)
  · exact key (h₁ L hL k N z' ν x μ α) hC₁ (inv_nonneg.2 hLk.le) hγ₁' (norm_nonneg _)
  · have h := h₂ L hL k N z' ν x s hs μ α
    rw [mul_assoc C₂] at h
    rw [mul_assoc C]
    exact key h hC₂ (by positivity) hγ₂' (norm_nonneg _)
  · exact key (h₃ L hL k N z' ν z μ) hC₃ (by positivity) hγ₃' (norm_nonneg _)
  · have h := h₄ k N l l'
    have h' : |sliceCovarianceRoot ι L N k l l'| ≤
        C₄ * 1 * Real.exp (-(γ₄ * torusDist l.site l'.site)) := by rw [mul_one]; exact h
    have := key h' hC₄ zero_le_one hγ₄' (torusDist_nonneg' _ _)
    rw [mul_one] at this
    exact this

end LatticeGauge.Abelian
