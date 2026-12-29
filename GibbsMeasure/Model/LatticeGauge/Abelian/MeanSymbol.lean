/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbolHolder

/-!
# The Fourier symbols of the block-mean minimiser

The block mean of side `n` (every `n ≥ 1`) from a fine torus to the coarse torus is diagonal in
the alias classes `q_m = p + 2π m`, `m ∈ blockOffsets n`, of a coarse momentum `p`: `Q′` has symbol
`U(q_m) = boxMeanSymbol n q_m` and its transpose `Q′ᵀ` the reflected symbol `U(-q_m)`
(`= conj U(q_m)` on the real axis, `= U(q_m)` for odd `n`); the fine Laplacian has symbol
`D(q_m) = fineLapSymbol n q_m`. The minimiser `H ψ = a B⁻¹ (ψ ∘ ⌊·/n⌋)` of the block-mean form
`B = (n∂)ᵀ(n∂) + a n^d Q′ᵀQ′` (`LatticeGauge.Abelian.blockMeanForm`) maps the coarse plane wave
`e_p` to `∑_m h(p, m) ẽ_m`, with

  `h(p, m) = a U(-q_m) / (D(q_m) (1 + a ∑_{m'} U(q_{m'}) U(-q_{m'}) / D(q_{m'})))`.

Multiplying by `D_0 = D(p)` removes the apparent pole at `p = 0`: with
`Z = ∑_{m ≠ 0} U(q_m) U(-q_m) / D(q_m)` (`aliasZ`) and `𝒩_a = D_0 + a U(p) U(-p) + a D_0 Z`
(`meanAliasN`), `h(p, 0) = a U(-p) / 𝒩_a` and `h(p, m) = a U(-q_m) D_0 / (D(q_m) 𝒩_a)` for `m ≠ 0`
(`meanMinimizerSymbol`). The kernel symbols are `K(p; r) = ∑_m e^{i q_m · r} h(p, m)`
(`meanKernelSymbol`), its derivative `K^α` with the factor `d(q_{m,α})`
(`meanDiffKernelSymbol`), and the Hölder symbol `K^{α,s}` with `e^{i q_m · s} - 1`
(`meanHolderKernelSymbol`).

## Main statements

* `meanAliasN_div_fineLapSymbol`, `meanMinimizerSymbol_eq`: the all-alias forms
  `𝒩_a / D_0 = 1 + a ∑_m U(q_m) U(-q_m) / D(q_m)` and `h(p, m) = a U(-q_m) / (D(q_m) 𝒩_a / D_0)`
  where `D_0 ≠ 0`.
* `meanKernelSymbol_zero`: `K(0; r) = 1` (constants are their own minimisers).
* `le_meanAliasN`: `𝒩_a ≥ a (2/π)^{2d}` on the real cube, every `n ≠ 0` (`U(q) U(-q) = |U(q)|²`).
* `exists_meanStrip_bounds`: on a strip `|Re p| ≤ π + δ`, `|Im p| ≤ κ` of fixed width the alias
  bounds hold and `c ≤ |𝒩_a|`, uniformly in `n ≠ 0` and in `a ∈ [a₁, a₂]`, `a₁ > 0`
  (Schwarz's lemma on polydiscs, `half_le_norm_of_le_norm_ofReal`).
* `exists_meanKernelSymbol_strip`, `exists_meanDiffKernelSymbol_strip`,
  `exists_meanHolderKernelSymbol_strip`: on that strip the three kernel symbols are holomorphic,
  bounded (the Hölder symbol by `M |s|_1^θ`, `0 ≤ θ < 1`) and `2π`-periodic across the seam
  `|Re p_σ + π| ≤ δ` when `n r, n s ∈ ℤ^ι`, uniformly in `n ≠ 0` and `a ∈ [a₁, a₂]`.

The nonzero aliases of `h` are `O((∏_σ ⟨m_σ⟩⁻¹) / |m|²)`, those of `d(q_{m,α}) h` are
`O(⟨m_α⟩ (∏_σ ⟨m_σ⟩⁻¹) / |m|²)`, both summable over the alias box uniformly in `n`. No second
derivative is bounded: `d d h` is `O(∏_σ ⟨m_σ⟩⁻¹)`, which is not summable.

## References

* J. Dimock, *The renormalization group according to Balaban I. Small fields*, Rev. Math. Phys.
  25 (2013), Appendix D, Lemma 31 (the kernel of `ℋ_k = a_k G_k Q_kᵀ`).
-/

@[expose] public section

open Finset Complex Function
open scoped Real ComplexOrder

namespace LatticeGauge.Abelian

section Defs

variable (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Z(p) = ∑_{m ≠ 0} U(q_m) U(-q_m) / D(q_m)`. -/
noncomputable def aliasZ (p : ι → ℂ) : ℂ :=
  ∑ m ∈ nonzeroAliases (ι := ι) n, boxMeanSymbol n (aliasPoint p m) *
    boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m)

/-- `𝒩_a(p) = D_0 + a U(p) U(-p) + a D_0 Z`. -/
noncomputable def meanAliasN (a : ℝ) (p : ι → ℂ) : ℂ :=
  fineLapSymbol n p + a * (boxMeanSymbol n p * boxMeanSymbol n (-p)) +
    a * fineLapSymbol n p * aliasZ n p

/-- **The block-mean minimiser symbol** `h(p, m)`: `a U(-p) / 𝒩_a` at the zero alias and
`a U(-q_m) D_0 / (D(q_m) 𝒩_a)` at the others. -/
noncomputable def meanMinimizerSymbol (a : ℝ) (p : ι → ℂ) (m : ι → ℤ) : ℂ :=
  if m = 0 then a * boxMeanSymbol n (-p) / meanAliasN n a p
  else a * boxMeanSymbol n (-aliasPoint p m) * fineLapSymbol n p /
    (fineLapSymbol n (aliasPoint p m) * meanAliasN n a p)

/-- **The kernel symbol** `K(p; r) = ∑_m e^{i q_m · r} h(p, m)`. -/
noncomputable def meanKernelSymbol (a : ℝ) (p : ι → ℂ) (r : ι → ℝ) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) *
    meanMinimizerSymbol n a p m

/-- **The derivative kernel symbol** `K^α(p; r) = ∑_m e^{i q_m · r} d(q_{m,α}) h(p, m)`. -/
noncomputable def meanDiffKernelSymbol (a : ℝ) (p : ι → ℂ) (r : ι → ℝ) (α : ι) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) *
    (fineDiffSymbol n (aliasPoint p m α) * meanMinimizerSymbol n a p m)

/-- **The Hölder kernel symbol**
`K^{α,s}(p; r) = ∑_m e^{i q_m · r} (e^{i q_m · s} - 1) d(q_{m,α}) h(p, m)`. -/
noncomputable def meanHolderKernelSymbol (a : ℝ) (p : ι → ℂ) (r s : ι → ℝ) (α : ι) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) *
    ((cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1) *
      (fineDiffSymbol n (aliasPoint p m α) * meanMinimizerSymbol n a p m))

end Defs

/-! ### The algebra of the symbols -/

section Algebra

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} {p : ι → ℂ}

/-- **The all-alias form of `𝒩_a`**: `𝒩_a / D_0 = 1 + a ∑_m U(q_m) U(-q_m) / D(q_m)`. -/
theorem meanAliasN_div_fineLapSymbol (hn : n ≠ 0) (hD : fineLapSymbol n p ≠ 0) :
    meanAliasN n a p / fineLapSymbol n p = 1 + a * ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint p m) * boxMeanSymbol n (-aliasPoint p m) /
        fineLapSymbol n (aliasPoint p m) := by
  rw [← add_sum_erase _ _ (zero_mem_blockOffsets hn), aliasPoint_zero]
  change _ = 1 + a * (boxMeanSymbol n p * boxMeanSymbol n (-p) / fineLapSymbol n p + aliasZ n p)
  rw [meanAliasN]
  field_simp
  ring

/-- **The all-alias form of `h`**: where `D_0 ≠ 0`, `h(p, m) = a U(-q_m) / (D(q_m) 𝒩_a / D_0)` at
every alias, including `m = 0`. -/
theorem meanMinimizerSymbol_eq (hD : fineLapSymbol n p ≠ 0) (m : ι → ℤ) :
    meanMinimizerSymbol n a p m = a * boxMeanSymbol n (-aliasPoint p m) /
      (fineLapSymbol n (aliasPoint p m) * (meanAliasN n a p / fineLapSymbol n p)) := by
  unfold meanMinimizerSymbol
  split_ifs with hm
  · subst hm
    rw [aliasPoint_zero, mul_div_assoc', mul_div_cancel_left₀ _ hD]
  · rw [mul_div_assoc', div_div_eq_mul_div]

/-- **The alias equation of `h`** (the Euler equation of the minimiser in the alias class): where
`D(q_m) ≠ 0` at every alias and `𝒩_a ≠ 0`,
`D(q_m) h(p, m) + a (∑_{m'} U(q_{m'}) h(p, m') - 1) U(-q_m) = 0`. -/
theorem fineLapSymbol_mul_meanMinimizerSymbol_add (hn : n ≠ 0)
    (hD : ∀ m ∈ blockOffsets (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0)
    (hN : meanAliasN n a p ≠ 0) {m : ι → ℤ} (hm : m ∈ blockOffsets (ι := ι) n) :
    fineLapSymbol n (aliasPoint p m) * meanMinimizerSymbol n a p m +
      a * (∑ m' ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m') *
        meanMinimizerSymbol n a p m' - 1) * boxMeanSymbol n (-aliasPoint p m) = 0 := by
  have hD0 : fineLapSymbol n p ≠ 0 := by
    simpa [aliasPoint_zero] using hD 0 (zero_mem_blockOffsets hn)
  set W : ℂ := ∑ m' ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m') *
    boxMeanSymbol n (-aliasPoint p m') / fineLapSymbol n (aliasPoint p m') with hW
  have hE : meanAliasN n a p / fineLapSymbol n p = 1 + a * W :=
    meanAliasN_div_fineLapSymbol hn hD0
  have hE0 : 1 + a * W ≠ 0 := by rw [← hE]; exact div_ne_zero hN hD0
  simp only [meanMinimizerSymbol_eq hD0, hE]
  have hsum : ∑ m' ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m') *
      (a * boxMeanSymbol n (-aliasPoint p m') /
        (fineLapSymbol n (aliasPoint p m') * (1 + a * W))) = a * W / (1 + a * W) := by
    rw [hW, mul_sum, sum_div]
    refine sum_congr rfl fun m' hm' ↦ ?_
    field_simp [hD m' hm']
  rw [hsum]
  field_simp [hD m hm]
  ring

/-- The Hölder kernel symbol is the difference of the derivative kernel symbol at `r + s` and at
`r`. -/
theorem meanHolderKernelSymbol_eq_sub (p : ι → ℂ) (r s : ι → ℝ) (α : ι) :
    meanHolderKernelSymbol n a p r s α =
      meanDiffKernelSymbol n a p (r + s) α - meanDiffKernelSymbol n a p r α := by
  rw [meanHolderKernelSymbol, meanDiffKernelSymbol, meanDiffKernelSymbol, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  have : I * ∑ σ, aliasPoint p m σ * (((r + s) σ : ℝ) : ℂ) =
      I * ∑ σ, aliasPoint p m σ * r σ + I * ∑ σ, aliasPoint p m σ * s σ := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.add_apply, Complex.ofReal_add]
    ring
  rw [this, Complex.exp_add]
  ring

/-- **At zero momentum the kernel symbol is `1`**: `K(0; r) = 1` for `a ≠ 0`. -/
theorem meanKernelSymbol_zero (hn : n ≠ 0) (ha : a ≠ 0) (r : ι → ℝ) :
    meanKernelSymbol n a 0 r = 1 := by
  have hU : boxMeanSymbol n (0 : ι → ℂ) = 1 := by
    simp [boxMeanSymbol, lineMeanSymbol_zero hn]
  have hD : fineLapSymbol n (0 : ι → ℂ) = 0 := by simp [fineLapSymbol, fineSineSymbol]
  have hN : meanAliasN n a (0 : ι → ℂ) = a := by simp [meanAliasN, hU, hD]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  rw [meanKernelSymbol, sum_eq_single 0 (fun m _ hm ↦ by simp [meanMinimizerSymbol, hm, hD])
    (fun h ↦ absurd (zero_mem_blockOffsets hn) h)]
  simp [meanMinimizerSymbol, hU, hN, ha', aliasPoint_zero]

end Algebra

/-! ### Real positivity -/

section RealPositivity

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Z ≥ 0` on the real cube, for every `n` (`U(q) U(-q) = |U(q)|²` on the real axis). -/
theorem aliasZ_nonneg {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    0 ≤ aliasZ n (fun σ ↦ (p σ : ℂ)) := by
  refine sum_nonneg fun m hm ↦ div_nonneg ?_ (fineLapSymbol_aliasPoint_pos hp hm).le
  rw [aliasPoint_ofReal, boxMeanSymbol_mul_neg_ofReal]
  exact Complex.zero_le_real.2 (by positivity)

/-- **`𝒩_a ≥ a (2/π)^{2d}`** on the real cube, for `a ≥ 0` and every `n ≠ 0`. -/
theorem le_meanAliasN (hn : n ≠ 0) {a : ℝ} (ha : 0 ≤ a) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((a * (2 / π) ^ (2 * Fintype.card ι) : ℝ) : ℂ) ≤ meanAliasN n a (fun σ ↦ (p σ : ℂ)) := by
  have hU2 : (2 / π) ^ (2 * Fintype.card ι) ≤ ‖boxMeanSymbol n (fun σ ↦ (p σ : ℂ))‖ ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) (le_norm_boxMeanSymbol hn hp) 2
  have ha' : (0 : ℂ) ≤ (a : ℂ) := Complex.zero_le_real.2 ha
  have hD := fineLapSymbol_ofReal_nonneg (n := n) p
  have hDZ := mul_nonneg (mul_nonneg ha' hD) (aliasZ_nonneg (n := n) hp)
  rw [meanAliasN, boxMeanSymbol_mul_neg_ofReal]
  calc ((a * (2 / π) ^ (2 * Fintype.card ι) : ℝ) : ℂ)
      ≤ (a : ℂ) * ((‖boxMeanSymbol n (fun σ ↦ (p σ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        exact Complex.real_le_real.2 (mul_le_mul_of_nonneg_left hU2 ha)
    _ ≤ _ := le_add_of_le_of_nonneg (le_add_of_nonneg_left hD) hDZ

end RealPositivity

/-! ### Bounds on the rectangle -/

section Bounds

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}

/-- **`|Z| ≤ C_u^{2d} / c_D · (∑_k ⟨k⟩^{-β})^d`** from the alias bounds. -/
theorem norm_aliasZ_le {Cu cD : ℝ} (hCu : 0 ≤ Cu) (hcD : 0 < cD)
    (hu : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hu' : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) :
    ‖aliasZ n p‖ ≤ Cu ^ (2 * Fintype.card ι) / cD *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ nonzeroAliases (ι := ι) n, ‖boxMeanSymbol n (aliasPoint p m) *
          boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m)‖
      ≤ ∑ m ∈ nonzeroAliases (ι := ι) n, Cu ^ (2 * Fintype.card ι) / cD *
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
        refine sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
        have hU := norm_boxMeanSymbol_le (hu m hmb)
        have hU' := norm_boxMeanSymbol_le (q := -aliasPoint p m) (fun σ ↦ hu' m hmb σ)
        have hDm : cD ≤ ‖fineLapSymbol n (aliasPoint p m)‖ :=
          (le_mul_of_one_le_right hcD.le (one_le_sum_sq hm0)).trans
            ((hD m hm).trans (Complex.re_le_norm _))
        rw [norm_div, norm_mul]
        calc ‖boxMeanSymbol n (aliasPoint p m)‖ * ‖boxMeanSymbol n (-aliasPoint p m)‖ /
              ‖fineLapSymbol n (aliasPoint p m)‖
            ≤ (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) *
                (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / cD := by gcongr
          _ = Cu ^ (2 * Fintype.card ι) / cD * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact prod_inv_sq_le m
    _ = Cu ^ (2 * Fintype.card ι) / cD * ∑ m ∈ nonzeroAliases (ι := ι) n,
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact sum_prod_max_one_abs_rpow_le hβ _

/-- `|𝒩_a| ≤ B_D + a B_U² + a B_D B_Z`. -/
theorem norm_meanAliasN_le {a BU BD BZ : ℝ} (ha : 0 ≤ a) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU) (hD : ‖fineLapSymbol n p‖ ≤ BD)
    (hZ : ‖aliasZ n p‖ ≤ BZ) :
    ‖meanAliasN n a p‖ ≤ BD + a * BU ^ 2 + a * BD * BZ := by
  have hBD : 0 ≤ BD := (norm_nonneg _).trans hD
  rw [meanAliasN]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hD ?_)) ?_)
  · rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hU hU' (norm_nonneg _) ((norm_nonneg _).trans hU)) ha
  · rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD ha) hZ (norm_nonneg _) (by positivity)

/-- `|h(p, 0)| ≤ a₂ B_U / c` from `|U(-p)| ≤ B_U` and `c ≤ |𝒩_a|`. -/
theorem norm_meanMinimizerSymbol_zero_le {a a₂ BU c : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ a₂)
    (hc : 0 < c) (hU : ‖boxMeanSymbol n (-p)‖ ≤ BU) (hN : c ≤ ‖meanAliasN n a p‖) :
    ‖meanMinimizerSymbol n a p 0‖ ≤ a₂ * BU / c := by
  have hBU : 0 ≤ BU := (norm_nonneg _).trans hU
  simp only [meanMinimizerSymbol, ↓reduceIte]
  rw [norm_div, norm_mul, Complex.norm_of_nonneg ha]
  exact div_le_div₀ (by nlinarith) (mul_le_mul ha₂ hU (norm_nonneg _) (ha.trans ha₂)) hc hN

/-- **The alias bound for the minimiser symbol** (`m ≠ 0`), from `|u(-q_{m,σ})| ≤ C_u / ⟨m_σ⟩`:
`|h(p, m)| ≤ a₂ C_u^d B / (c_D c) · (∏_σ ⟨m_σ⟩⁻¹) / |m|²`. -/
theorem norm_meanMinimizerSymbol_le {m : ι → ℤ} (hm : m ≠ 0) {a a₂ Cu cD B c : ℝ}
    (ha : 0 ≤ a) (ha₂ : a ≤ a₂) (hcD : 0 < cD) (hc : 0 < c)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re)
    (hD : ‖fineLapSymbol n p‖ ≤ B) (hN : c ≤ ‖meanAliasN n a p‖) :
    ‖meanMinimizerSymbol n a p m‖ ≤ a₂ * Cu ^ Fintype.card ι * B / (cD * c) *
      ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hU := norm_boxMeanSymbol_le (q := -aliasPoint p m) (fun σ ↦ hu σ)
  have hDn : cD * S ≤ ‖fineLapSymbol n (aliasPoint p m)‖ := hDm.trans (Complex.re_le_norm _)
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  simp only [meanMinimizerSymbol, hm, ↓reduceIte]
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg ha]
  have hUP : 0 ≤ Cu ^ Fintype.card ι * P := (norm_nonneg _).trans hU
  calc a * ‖boxMeanSymbol n (-aliasPoint p m)‖ * ‖fineLapSymbol n p‖ /
        (‖fineLapSymbol n (aliasPoint p m)‖ * ‖meanAliasN n a p‖)
      ≤ a₂ * (Cu ^ Fintype.card ι * P) * B / (cD * S * c) :=
        div_le_div₀ (mul_nonneg (mul_nonneg (ha.trans ha₂) hUP) hB)
          (mul_le_mul (mul_le_mul ha₂ hU (norm_nonneg _) (ha.trans ha₂)) hD (norm_nonneg _)
            (mul_nonneg (ha.trans ha₂) hUP))
          (by positivity) (mul_le_mul hDn hN hc.le (norm_nonneg _))
    _ = _ := by field_simp

/-- **The alias bound for the derivative summand** (`m ≠ 0`):
`|d(q_{m,α}) h(p, m)| ≤ C_d a₂ C_u^d B / (c_D c) · ⟨m_α⟩ (∏_σ ⟨m_σ⟩⁻¹) / |m|²`. -/
theorem norm_fineDiffSymbol_mul_meanMinimizerSymbol_le {m : ι → ℤ} (hm : m ≠ 0)
    {a a₂ Cu Cd cD B c : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ a₂) (hCd : 0 ≤ Cd) (hcD : 0 < cD)
    (hc : 0 < c)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re)
    (hD : ‖fineLapSymbol n p‖ ≤ B) (hN : c ≤ ‖meanAliasN n a p‖) (α : ι) :
    ‖fineDiffSymbol n (aliasPoint p m α) * meanMinimizerSymbol n a p m‖ ≤
      Cd * (a₂ * Cu ^ Fintype.card ι * B / (cD * c)) *
        (max 1 |(m α : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2) := by
  have h := norm_meanMinimizerSymbol_le hm ha ha₂ hcD hc hu hDm hD hN
  rw [norm_mul]
  calc ‖fineDiffSymbol n (aliasPoint p m α)‖ * ‖meanMinimizerSymbol n a p m‖
      ≤ Cd * max 1 |(m α : ℝ)| * (a₂ * Cu ^ Fintype.card ι * B / (cD * c) *
          ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2)) :=
        mul_le_mul (hdm α) h (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [DecidableEq ι] in
/-- `⟨m_α⟩ (∏_σ ⟨m_σ⟩⁻¹) / |m|² ≤ (∏_σ ⟨m_σ⟩⁻¹) / |m|` for `m ≠ 0`. -/
theorem mul_prod_inv_div_sum_sq_le_div_sqrt {m : ι → ℤ} (hm : m ≠ 0) (α : ι) :
    max 1 |(m α : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2 ≤
      (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / Real.sqrt (∑ σ, (m σ : ℝ) ^ 2) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hRR : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt (by linarith)
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by linarith))]
  calc max 1 |(m α : ℝ)| * P * Real.sqrt S ≤ Real.sqrt S * P * Real.sqrt S := by
        gcongr; exact max_one_abs_le_sqrt hm α
    _ = P * (Real.sqrt S * Real.sqrt S) := by ring
    _ = P * S := by rw [hRR]

end Bounds

/-! ### Analyticity -/

section Differentiability

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} {p : ι → ℂ}
  (hD : ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0)
include hD

theorem differentiableAt_aliasZ : DifferentiableAt ℂ (fun q ↦ aliasZ n q) p := by
  unfold aliasZ
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have h1 := (differentiable_boxMeanSymbol_aliasPoint n m).differentiableAt (x := p)
  have h2 := (differentiable_boxMeanSymbol_neg_aliasPoint n m).differentiableAt (x := p)
  have h3 := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
  have h := hD m hm
  fun_prop (disch := exact h)

theorem differentiableAt_meanAliasN : DifferentiableAt ℂ (fun q ↦ meanAliasN n a q) p := by
  unfold meanAliasN
  have hZ := differentiableAt_aliasZ hD
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hU' : DifferentiableAt ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (-q)) p :=
    ((differentiable_boxMeanSymbol n (ι := ι)).comp differentiable_id.neg).differentiableAt
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  fun_prop

variable (hN : meanAliasN n a p ≠ 0)
include hN

theorem differentiableAt_meanMinimizerSymbol {m : ι → ℤ}
    (hDm : m ≠ 0 → fineLapSymbol n (aliasPoint p m) ≠ 0) :
    DifferentiableAt ℂ (fun q ↦ meanMinimizerSymbol n a q m) p := by
  have hNd := differentiableAt_meanAliasN (a := a) hD
  by_cases hm : m = 0
  · have hU : DifferentiableAt ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (-q)) p :=
      ((differentiable_boxMeanSymbol n (ι := ι)).comp differentiable_id.neg).differentiableAt
    simp only [meanMinimizerSymbol, hm, ↓reduceIte]
    fun_prop (disch := assumption)
  · have hU := (differentiable_boxMeanSymbol_neg_aliasPoint n m).differentiableAt (x := p)
    have hL := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
    have hL0 := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
    have h2 : fineLapSymbol n (aliasPoint p m) * meanAliasN n a p ≠ 0 := mul_ne_zero (hDm hm) hN
    simp only [meanMinimizerSymbol, hm, ↓reduceIte]
    fun_prop (disch := assumption)

/-- **The kernel symbol is holomorphic** where the nonzero aliases have `D(q_m) ≠ 0` and
`𝒩_a ≠ 0`. -/
theorem differentiableAt_meanKernelSymbol (r : ι → ℝ) :
    DifferentiableAt ℂ (fun q ↦ meanKernelSymbol n a q r) p := by
  unfold meanKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have hh := differentiableAt_meanMinimizerSymbol hD hN (m := m)
    (fun hm0 ↦ hD m (mem_erase.2 ⟨hm0, hm⟩))
  fun_prop

theorem differentiableAt_meanDiffKernelSymbol (r : ι → ℝ) (α : ι) :
    DifferentiableAt ℂ (fun q ↦ meanDiffKernelSymbol n a q r α) p := by
  unfold meanDiffKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have hh := differentiableAt_meanMinimizerSymbol hD hN (m := m)
    (fun hm0 ↦ hD m (mem_erase.2 ⟨hm0, hm⟩))
  fun_prop

theorem differentiableAt_meanHolderKernelSymbol (r s : ι → ℝ) (α : ι) :
    DifferentiableAt ℂ (fun q ↦ meanHolderKernelSymbol n a q r s α) p := by
  have h : (fun q ↦ meanHolderKernelSymbol n a q r s α) =
      fun q ↦ meanDiffKernelSymbol n a q (r + s) α - meanDiffKernelSymbol n a q r α :=
    funext fun q ↦ meanHolderKernelSymbol_eq_sub q r s α
  rw [h]
  exact (differentiableAt_meanDiffKernelSymbol hD hN (r + s) α).sub
    (differentiableAt_meanDiffKernelSymbol hD hN r α)

end Differentiability

/-! ### Periodicity across the seam -/

section Periodicity

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} {p : ι → ℂ} {σ : ι}

theorem meanAliasN_div_fineLapSymbol_update (hn : n ≠ 0) (hD : fineLapSymbol n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0) :
    meanAliasN n a (update p σ (p σ + 2 * π)) / fineLapSymbol n (update p σ (p σ + 2 * π)) =
      meanAliasN n a p / fineLapSymbol n p := by
  rw [meanAliasN_div_fineLapSymbol hn hD, meanAliasN_div_fineLapSymbol hn hD']
  congr 2
  refine sum_aliasPoint_update_add_two_pi
    (f := fun q ↦ boxMeanSymbol n q * boxMeanSymbol n (-q) / fineLapSymbol n q) (fun q ↦ ?_) p
  rw [boxMeanSymbol_update_add hn, boxMeanSymbol_neg_update_add hn, fineLapSymbol_update_add hn]

/-- **The kernel symbol is `2π`-periodic across the seam** where `D_0` does not vanish at `p` and
at `p + 2π e_σ`, when `n r_τ ∈ ℤ`: shifting `p_σ` by `2π` permutes the alias box modulo `n`, and
the all-alias form of `h` is `2π n`-periodic in the alias point. -/
theorem meanKernelSymbol_update_add_two_pi (hn : n ≠ 0) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) (hD : fineLapSymbol n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0) :
    meanKernelSymbol n a (update p σ (p σ + 2 * π)) r = meanKernelSymbol n a p r := by
  set Φ : ℂ → (ι → ℂ) → ℂ := fun c q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (a * boxMeanSymbol n (-q) / (fineLapSymbol n q * c)) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → meanKernelSymbol n a q r =
      ∑ m ∈ blockOffsets (ι := ι) n, Φ (meanAliasN n a q / fineLapSymbol n q) (aliasPoint q m) :=
    fun q hq ↦ sum_congr rfl fun m _ ↦ by rw [meanMinimizerSymbol_eq hq]
  have hper : ∀ c q, Φ c (update q σ (q σ + 2 * π * n)) = Φ c q := by
    intro c q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_neg_update_add hn, fineLapSymbol_update_add hn]
  rw [hK _ hD', hK p hD, meanAliasN_div_fineLapSymbol_update hn hD hD']
  exact sum_aliasPoint_update_add_two_pi (hper _) p

/-- **The derivative kernel symbol is `2π`-periodic across the seam**. -/
theorem meanDiffKernelSymbol_update_add_two_pi (hn : n ≠ 0) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) (hD : fineLapSymbol n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0) (α : ι) :
    meanDiffKernelSymbol n a (update p σ (p σ + 2 * π)) r α = meanDiffKernelSymbol n a p r α := by
  set Φ : ℂ → (ι → ℂ) → ℂ := fun c q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (fineDiffSymbol n (q α) * (a * boxMeanSymbol n (-q) / (fineLapSymbol n q * c))) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → meanDiffKernelSymbol n a q r α =
      ∑ m ∈ blockOffsets (ι := ι) n, Φ (meanAliasN n a q / fineLapSymbol n q) (aliasPoint q m) :=
    fun q hq ↦ sum_congr rfl fun m _ ↦ by rw [meanMinimizerSymbol_eq hq]
  have hper : ∀ c q, Φ c (update q σ (q σ + 2 * π * n)) = Φ c q := by
    intro c q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_neg_update_add hn, fineLapSymbol_update_add hn,
      comp_update_add_two_pi_mul (φ := fineDiffSymbol n) (fun s ↦ by
        simpa using fineDiffSymbol_add_two_pi_mul hn s 1)]
  rw [hK _ hD', hK p hD, meanAliasN_div_fineLapSymbol_update hn hD hD']
  exact sum_aliasPoint_update_add_two_pi (hper _) p

end Periodicity

/-! ### The strip of fixed width -/

section Strip

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The denominator on a strip of fixed width**, uniformly in `n ≠ 0` and `a ∈ [a₁, a₂]`,
`0 < a₁ ≤ a₂`: there are `κ, δ > 0`, `c > 0` and `C_u, C_d, c_D, B` such that on
`|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the alias bounds of `exists_rectangle_bounds` hold, `D_0 ≠ 0`
when some `|Re p_σ| ≥ π - δ`, `|D_0| ≤ B` and `c ≤ |𝒩_a|`. The lower bound comes from the real cube
(`le_meanAliasN`) by Schwarz's lemma on polydiscs of fixed radius. -/
theorem exists_meanStrip_bounds {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ κ > 0, ∃ δ > 0, ∃ c > 0, ∃ Cu Cd cD B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 < cD ∧ 0 ≤ B ∧
      δ ≤ π / 4 ∧ κ ≤ 1 / 2 ∧
      ∀ a ∈ Set.Icc a₁ a₂, ∀ n, n ≠ 0 → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) →
        (∀ τ, |(p τ).im| ≤ κ) →
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ nonzeroAliases (ι := ι) n,
          cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) ∧
        (∀ σ, π - δ ≤ |(p σ).re| → fineLapSymbol n p ≠ 0) ∧
        ‖fineLapSymbol n p‖ ≤ B ∧ c ≤ ‖meanAliasN n a p‖ := by
  obtain ⟨c₂, hc₂0, hc₂1, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hrect⟩ := exists_rectangle_bounds ι
  set d : ℕ := Fintype.card ι with hd_def
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (d + 1 : ℝ))) with hT_def
  have hT : 0 ≤ T := tsum_nonneg fun k ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  set BZ : ℝ := Cu ^ (2 * d) / cD * T ^ d with hBZ_def
  have hBZ : 0 ≤ BZ := by positivity
  set BN : ℝ := B + a₂ * (Cu ^ d) ^ 2 + a₂ * B * BZ with hBN_def
  have hBN : 0 ≤ BN := by positivity
  set c₀ : ℝ := a₁ * (2 / π) ^ (2 * d) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set ε : ℝ := min (c₂ / 2) (3 * c₀ * c₂ / (8 * (BN + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ c₂ / 2 := min_le_left _ _
  have hε2 : ε ≤ 3 * c₀ * c₂ / (8 * (BN + 1)) := min_le_right _ _
  have hc₂π : c₂ ≤ π / 4 := hc₂1.trans (by linarith [Real.pi_gt_three])
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, c₀ / 2, by positivity, Cu, Cd, cD, B,
    hCu, hCd, hcD, hB, by linarith, by linarith, ?_⟩
  intro a ha n hn p hpr hpi
  have ha0 : 0 ≤ a := ha₁.le.trans ha.1
  have hp5 : ∀ τ, |(p τ).re| ≤ 5 * π / 4 := fun τ ↦ by linarith [hpr τ, Real.pi_gt_three]
  have hpc : ∀ τ, |(p τ).im| ≤ c₂ := fun τ ↦ by linarith [hpi τ]
  obtain ⟨hu, hu', hdd, hD, hD0, -, -, hDn, -, -, -⟩ := hrect n hn p hp5 hpc
  have hopen : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < c₂) →
      ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0 := by
    intro q hq m hm h0
    obtain ⟨-, -, -, hq3, -⟩ := hrect n hn q (fun τ ↦ (hq τ).1.le) (fun τ ↦ (hq τ).2.le)
    have h1 := hq3 m hm
    have h2 := one_le_sum_sq (Finset.mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  have hbox : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ 5 * π / 4 ∧ |(q τ).im| ≤ c₂) →
      ‖meanAliasN n a q‖ ≤ BN := by
    intro q hq
    obtain ⟨huq, huq', -, hDq, -, -, -, hDnq, -, -, -⟩ :=
      hrect n hn q (fun τ ↦ (hq τ).1) (fun τ ↦ (hq τ).2)
    have hU0 : ‖boxMeanSymbol n q‖ ≤ Cu ^ d := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := q) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa [aliasPoint_zero] using huq 0 (zero_mem_blockOffsets hn) σ)
    have hU0' : ‖boxMeanSymbol n (-q)‖ ≤ Cu ^ d := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -q) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa [aliasPoint_zero] using huq' 0 (zero_mem_blockOffsets hn) σ)
    refine (norm_meanAliasN_le ha0 hU0 hU0' hDnq
      (norm_aliasZ_le hCu hcD huq huq' hDq)).trans ?_
    have hB0 : 0 ≤ B := hB
    have h1 : a * (Cu ^ d) ^ 2 ≤ a₂ * (Cu ^ d) ^ 2 :=
      mul_le_mul_of_nonneg_right ha.2 (by positivity)
    have h2 : a * B * BZ ≤ a₂ * B * BZ := by
      have := mul_le_mul_of_nonneg_right ha.2 hB0
      exact mul_le_mul_of_nonneg_right this hBZ
    linarith
  -- the real centre
  set x : ι → ℝ := fun τ ↦ max (-π) (min π (p τ).re) with hx_def
  have hx : ∀ τ, |x τ| ≤ π := fun τ ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  have hpx : ∀ τ, ‖p τ - x τ‖ ≤ ε := by
    intro τ
    have h1 := abs_le.1 (hpr τ)
    have h2 : |(p τ).re - x τ| ≤ ε / 2 := by
      simp only [hx_def]
      rcases le_total (p τ).re π with h | h
      · rw [min_eq_right h]
        rcases le_total (-π) (p τ).re with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]; positivity
        · rw [max_eq_left h', abs_le]; constructor <;> linarith
      · rw [min_eq_left h, max_eq_right (by linarith [Real.pi_pos]), abs_le]
        constructor <;> linarith
    calc ‖p τ - x τ‖ ≤ |(p τ - x τ).re| + |(p τ - x τ).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(p τ).re - x τ| + |(p τ).im| := by simp
      _ ≤ ε / 2 + ε / 2 := add_le_add h2 (hpi τ)
      _ = ε := by ring
  have hreal : ∀ y : ι → ℝ, (∀ τ, |y τ| ≤ π) → c₀ ≤ ‖meanAliasN n a (fun τ ↦ (y τ : ℂ))‖ := by
    intro y hy
    have h1 := (Complex.le_def.1 (le_meanAliasN hn ha0 hy)).1
    rw [Complex.ofReal_re] at h1
    have h2 : c₀ ≤ a * (2 / π) ^ (2 * d) :=
      mul_le_mul_of_nonneg_right ha.1 (by positivity)
    exact h2.trans (h1.trans (Complex.re_le_norm _))
  refine ⟨hu, hu', hdd, hD, fun σ hσ ↦ ?_, hDn,
    half_le_norm_of_le_norm_ofReal hc₂0 hc₂π hc₀0 hBN hε0.le hε1 hε2
      (fun q hq ↦ differentiableAt_meanAliasN (hopen q hq)) hbox hreal hx hpx⟩
  have h1 := hD0 σ (by linarith [Real.pi_gt_three])
  intro h0
  rw [h0, Complex.zero_re] at h1
  linarith

/-- **The kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0` and `a ∈ [a₁, a₂]`: there
are `κ, δ > 0` and `M` such that for every `n ≠ 0`, `a ∈ [a₁, a₂]`, `r` with `|r_σ| ≤ 1/2`, at every
point of `|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the kernel symbol `K(·; r)` is holomorphic,
`|K(p; r)| ≤ M`, and, if `n r_τ ∈ ℤ`, `K(p + 2π e_σ; r) = K(p; r)` when `|Re p_σ + π| ≤ δ`. -/
theorem exists_meanKernelSymbol_strip {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ a ∈ Set.Icc a₁ a₂, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ,
      (∀ σ, |r σ| ≤ 1 / 2) → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ meanKernelSymbol n a q r) p ∧
        ‖meanKernelSymbol n a p r‖ ≤ M ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → ∀ σ, |(p σ).re + π| ≤ δ →
          meanKernelSymbol n a (update p σ (p σ + 2 * π)) r = meanKernelSymbol n a p r) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_meanStrip_bounds ι ha₁ ha₁₂
  set d : ℕ := Fintype.card ι with hd
  set b : ℝ := 1 + 2 / (d + 1 : ℝ) with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / ((d : ℝ) + 1) := by positivity
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  set K : ℝ := a₂ * Cu ^ d * B / (cD * c) with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨κ, hκ, δ, hδ, Real.exp d * (a₂ * Cu ^ d / c + K * T ^ d), ?_⟩
  intro a ha n hn r hr p hpr hpi
  have hn0 : n ≠ 0 := hn
  have ha0 : 0 ≤ a := ha₁.le.trans ha.1
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      meanAliasN n a q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, hNq⟩ := hstrip a ha n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, norm_pos_iff.1 (hc.trans_le hNq)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg⟩ := reg p hpr hpi
  obtain ⟨-, hu, hdd, hDm, hD0, hDn, hN⟩ := hstrip a ha n hn p hpr hpi
  refine ⟨differentiableAt_meanKernelSymbol hDreg hNreg r, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hU0 : ‖boxMeanSymbol n (-p)‖ ≤ Cu ^ d := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa [aliasPoint_zero] using hu 0 h0 σ)
    have hz := norm_meanMinimizerSymbol_zero_le ha0 ha.2 hc hU0 hN
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n, ‖meanMinimizerSymbol n a p m‖ ≤
        K * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine (norm_meanMinimizerSymbol_le hm0 ha0 ha.2 hcD hc (hu m hmb) (hDm m hm) hDn
        hN).trans ?_
      gcongr
      exact prod_inv_div_sum_sq_le hm0
    exact norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb hK hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -⟩ := hstrip a ha n hn _ hp'r hp'i
    exact meanKernelSymbol_update_add_two_pi hn hrZ (hD0 σ hσ1) (hD0' σ hσ2)

/-- **The derivative kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0` and
`a ∈ [a₁, a₂]`: the statement of `exists_meanKernelSymbol_strip` for `K^α`. -/
theorem exists_meanDiffKernelSymbol_strip {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ a ∈ Set.Icc a₁ a₂, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ,
      (∀ σ, |r σ| ≤ 1 / 2) → ∀ α : ι, ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) →
        (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ meanDiffKernelSymbol n a q r α) p ∧
        ‖meanDiffKernelSymbol n a p r α‖ ≤ M ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → ∀ σ, |(p σ).re + π| ≤ δ →
          meanDiffKernelSymbol n a (update p σ (p σ + 2 * π)) r α =
            meanDiffKernelSymbol n a p r α) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_meanStrip_bounds ι ha₁ ha₁₂
  set d : ℕ := Fintype.card ι with hd
  set b : ℝ := 1 + 2 / (d + 1 : ℝ) / 4 with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / ((d : ℝ) + 1) / 4 := by positivity
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  set K : ℝ := Cd * (a₂ * Cu ^ d * B / (cD * c)) with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨κ, hκ, δ, hδ, Real.exp d * (Cd * (a₂ * Cu ^ d / c) + K * T ^ d), ?_⟩
  intro a ha n hn r hr α p hpr hpi
  have hn0 : n ≠ 0 := hn
  have ha0 : 0 ≤ a := ha₁.le.trans ha.1
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      meanAliasN n a q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, hNq⟩ := hstrip a ha n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, norm_pos_iff.1 (hc.trans_le hNq)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg⟩ := reg p hpr hpi
  obtain ⟨-, hu, hdd, hDm, hD0, hDn, hN⟩ := hstrip a ha n hn p hpr hpi
  refine ⟨differentiableAt_meanDiffKernelSymbol hDreg hNreg r α, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hU0 : ‖boxMeanSymbol n (-p)‖ ≤ Cu ^ d := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa [aliasPoint_zero] using hu 0 h0 σ)
    have hd0 : ‖fineDiffSymbol n (aliasPoint p 0 α)‖ ≤ Cd := by
      simpa using hdd 0 h0 α
    have hz : ‖fineDiffSymbol n (aliasPoint p 0 α) * meanMinimizerSymbol n a p 0‖ ≤
        Cd * (a₂ * Cu ^ d / c) := by
      rw [norm_mul]
      exact mul_le_mul hd0 (norm_meanMinimizerSymbol_zero_le ha0 ha.2 hc hU0 hN)
        (norm_nonneg _) hCd
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n,
        ‖fineDiffSymbol n (aliasPoint p m α) * meanMinimizerSymbol n a p m‖ ≤
          K * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine (norm_fineDiffSymbol_mul_meanMinimizerSymbol_le hm0 ha0 ha.2 hCd hcD hc (hu m hmb)
        (hdd m hmb) (hDm m hm) hDn hN α).trans ?_
      gcongr
      exact mul_prod_inv_div_sum_sq_le_rpow hm0 α
    exact norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb hK hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -⟩ := hstrip a ha n hn _ hp'r hp'i
    exact meanDiffKernelSymbol_update_add_two_pi hn hrZ (hD0 σ hσ1) (hD0' σ hσ2) α

/-- **The Hölder kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0` and
`a ∈ [a₁, a₂]`: for `0 ≤ θ < 1` there are `κ, δ > 0` and `M` such that for `|r_σ| ≤ 1/2` and
`|s|_1 ≤ 1` the symbol `K^{α,s}(·; r)` is holomorphic on the strip, `|K^{α,s}(p; r)| ≤ M |s|_1^θ`,
and it is `2π`-periodic across the seam when `n r, n s ∈ ℤ^ι`. -/
theorem exists_meanHolderKernelSymbol_strip {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ a ∈ Set.Icc a₁ a₂, ∀ n : ℕ, n ≠ 0 → ∀ r s : ι → ℝ,
      (∀ σ, |r σ| ≤ 1 / 2) → ∑ σ, |s σ| ≤ 1 → ∀ α : ι, ∀ p : ι → ℂ,
        (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ meanHolderKernelSymbol n a q r s α) p ∧
        ‖meanHolderKernelSymbol n a p r s α‖ ≤ M * (∑ σ, |s σ|) ^ θ ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → (∀ τ, ∃ k : ℤ, (n : ℝ) * s τ = k) →
          ∀ σ, |(p σ).re + π| ≤ δ →
          meanHolderKernelSymbol n a (update p σ (p σ + 2 * π)) r s α =
            meanHolderKernelSymbol n a p r s α) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_meanStrip_bounds ι ha₁ ha₁₂
  set d : ℕ := Fintype.card ι with hd
  set b : ℝ := 1 + 2 / (d + 1 : ℝ) * ((1 - θ) / 2) with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / ((d : ℝ) + 1) * ((1 - θ) / 2) := mul_pos (by positivity) (by linarith)
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  set K : ℝ := Cd * (a₂ * Cu ^ d * B / (cD * c)) with hK_def
  have hK : 0 ≤ K := by positivity
  set A : ℝ := 2 * Real.exp 1 * (4 * π) ^ θ with hA_def
  have hA : 0 ≤ A := by positivity
  set H0 : ℝ := Cd * (a₂ * Cu ^ d / c) with hH0_def
  refine ⟨κ, hκ, δ, hδ, Real.exp d * (A * H0 + A * K * T ^ d), ?_⟩
  intro a ha n hn r s hr hs α p hpr hpi
  have hn0 : n ≠ 0 := hn
  have ha0 : 0 ≤ a := ha₁.le.trans ha.1
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      meanAliasN n a q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, hNq⟩ := hstrip a ha n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, norm_pos_iff.1 (hc.trans_le hNq)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg⟩ := reg p hpr hpi
  obtain ⟨-, hu, hdd, hDm, hD0, hDn, hN⟩ := hstrip a ha n hn p hpr hpi
  refine ⟨differentiableAt_meanHolderKernelSymbol hDreg hNreg r s α, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hp5 : ∀ τ, |(p τ).re| ≤ 5 * π / 4 := fun τ ↦ by linarith [hpr τ]
    have hσs0 : 0 ≤ ∑ σ, |s σ| := sum_nonneg fun σ _ ↦ abs_nonneg _
    have hU0 : ‖boxMeanSymbol n (-p)‖ ≤ Cu ^ d := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa [aliasPoint_zero] using hu 0 h0 σ)
    have hd0 : ‖fineDiffSymbol n (aliasPoint p 0 α)‖ ≤ Cd := by
      simpa using hdd 0 h0 α
    have hz : ‖(cexp (I * ∑ σ, aliasPoint p 0 σ * s σ) - 1) *
        (fineDiffSymbol n (aliasPoint p 0 α) * meanMinimizerSymbol n a p 0)‖ ≤
          A * H0 * (∑ σ, |s σ|) ^ θ := by
      have hE := norm_cexp_sum_aliasPoint_sub_one_le hθ0 hθ1.le hp5 hpi' hs (0 : ι → ℤ)
        (W := 1) (fun σ ↦ by simp)
      rw [mul_one, Real.mul_rpow (by positivity) hσs0] at hE
      have hdh : ‖fineDiffSymbol n (aliasPoint p 0 α) * meanMinimizerSymbol n a p 0‖ ≤ H0 := by
        rw [norm_mul]
        exact mul_le_mul hd0 (norm_meanMinimizerSymbol_zero_le ha0 ha.2 hc hU0 hN)
          (norm_nonneg _) hCd
      rw [norm_mul]
      calc _ ≤ 2 * Real.exp 1 * ((4 * π) ^ θ * (∑ σ, |s σ|) ^ θ) * H0 :=
            mul_le_mul hE hdh (norm_nonneg _) (by positivity)
        _ = A * H0 * (∑ σ, |s σ|) ^ θ := by rw [hA_def]; ring
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n,
        ‖(cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1) *
          (fineDiffSymbol n (aliasPoint p m α) * meanMinimizerSymbol n a p m)‖ ≤
          A * K * (∑ σ, |s σ|) ^ θ * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_cexp_sub_one_mul_le hθ0 hθ1.le hp5 hpi' hs hm0 hK
        ((norm_fineDiffSymbol_mul_meanMinimizerSymbol_le hm0 ha0 ha.2 hCd hcD hc (hu m hmb)
          (hdd m hmb) (hDm m hm) hDn hN α).trans
          (mul_le_mul_of_nonneg_left (mul_prod_inv_div_sum_sq_le_div_sqrt hm0 α) hK))
    have key := norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb
      (by positivity : 0 ≤ A * K * (∑ σ, |s σ|) ^ θ) hz hmb
    refine key.trans_eq ?_
    rw [hT_def]
    ring
  · intro hrZ hsZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -⟩ := hstrip a ha n hn _ hp'r hp'i
    have hrsZ : ∀ τ, ∃ k : ℤ, (n : ℝ) * (r + s) τ = k := fun τ ↦ by
      obtain ⟨k₁, h₁⟩ := hrZ τ
      obtain ⟨k₂, h₂⟩ := hsZ τ
      exact ⟨k₁ + k₂, by rw [Pi.add_apply, mul_add, h₁, h₂]; push_cast; ring⟩
    rw [meanHolderKernelSymbol_eq_sub, meanHolderKernelSymbol_eq_sub,
      meanDiffKernelSymbol_update_add_two_pi hn hrsZ (hD0 σ hσ1) (hD0' σ hσ2) α,
      meanDiffKernelSymbol_update_add_two_pi hn hrZ (hD0 σ hσ1) (hD0' σ hσ2) α]

end Strip

end LatticeGauge.Abelian
