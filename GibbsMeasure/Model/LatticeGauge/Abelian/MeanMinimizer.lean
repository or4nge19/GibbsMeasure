/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanSymbol
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineKernelDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockMeanPropagator
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive

/-!
# The block-mean minimiser and the exponential decay of its kernel

On the fine torus `(ℤ/nN)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `n`, the block-mean
form `B = (n∂)ᵀ(n∂) + a n^d Q′ᵀQ′` (`blockMeanForm`, `Q′ = torusSiteAverage`) is
`Δ^η + a Q′*Q′` in the units of the fine lattice (`η = n⁻¹`). Its minimiser
`H = a n^d B⁻¹ Q′ᵀ` (`meanMinimizer`) takes a coarse field `ψ` to the minimiser of
`n² ‖∇φ‖² + a n^d ‖Q′φ - ψ‖²`; it is `𝓗_k = a_k G_k Q_kᵀ` of the block-spin renormalisation
group in the units of the fine lattice.

* **Euler equation** (`meanMinimizer_mulVec_eq_of_forall`): `H ψ = φ` once
  `n² ⟨∇χ, ∇φ⟩ + a n^d ⟨Q′χ, Q′φ - ψ⟩ = 0` for all `χ`, from the bilinear form of `B`
  (`dotProduct_blockMeanForm_mulVec`).
* **Plane waves**: constants are their own minimisers (`meanMinimizer_mulVec_const`) and, for
  `p ≠ 0`, `H (Re (c e_p)) = Re ∑_m c h(p̃, m) ẽ_m` (`meanMinimizer_mulVec_planeWave`), checked
  alias by alias with the alias equation `fineLapSymbol_mul_meanMinimizerSymbol_add`, the gradient
  pairing of twisted waves (`sum_gradient_mul_sub_of_twist`) and the block mean of alias waves
  (`torusSiteAverage_re_sum_aliasWave`).
* **The kernel** (`meanMinimizer_apply`): at the fine site `n z + ⌊n/2⌋ + r`,
  `H(·, z') = Re (N^{-d} ∑_p e_p(z - z') K(p̃; r / n))`, `K = meanKernelSymbol`; the fine difference
  `n (H(y + e_α, z') - H(y, z'))` has the kernel symbol `K^α = meanDiffKernelSymbol`
  (`mul_sub_meanMinimizer_apply`).

## Main results

Uniformly in odd `n`, in `N` and in `a ∈ [a₁, a₂]`, `0 < a₁ ≤ a₂`, with `z` the block of `y`:

* `exists_abs_meanMinimizer_apply_le`: `|H(y, z')| ≤ C e^{-γ |z - z'|}`;
* `exists_abs_mul_sub_meanMinimizer_apply_le`: `|n (H(y + e_α, z') - H(y, z'))| ≤ C e^{-γ|z - z'|}`;
* `exists_abs_sub_mul_sub_meanMinimizer_apply_le`: for `0 ≤ θ < 1` and `|s|₁ ≤ n`, with
  `∂H(x) = n (H(x + e_α, z') - H(x, z'))`, `|∂H(y + s) - ∂H(y)| ≤ C (|s|₁ / n)^θ e^{-γ |z - z'|}`.

In the physical normalisation (`∂ = n (fine difference)`, the physical length of `s` is `|s|₁ / n`)
these are the bounds `|𝓗|, |∂𝓗|, |δ_θ ∂𝓗| ≤ C e^{-γ d}` of J. Dimock, *The renormalization group
according to Balaban I*, Rev. Math. Phys. 25 (2013), Appendix D, Lemma 31 (there by Fourier series
on the whole lattice), on the torus and uniformly in the coupling. They are the first input of the
pointwise bounds on the Green function `G_k = (Δ + a_k Q_k* Q_k)⁻¹` (T. Bałaban, CMP 99 (1985),
389, (3.42) at `U = 1`, via the scale decomposition `G_k = ∑_j L^{-2(k-j)} 𝓗_j C_j 𝓗_jᵀ`), which
are not treated here.
-/

@[expose] public section

open Finset Matrix Function Complex ZMod
open scoped Real ComplexOrder

namespace LatticeGauge.Abelian

section Minimizer

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (n N ι) in
/-- **The block-mean minimiser** `H = a n^d B⁻¹ Q′ᵀ`: `H ψ` minimises
`n² ‖∇φ‖² + a n^d ‖Q′ φ - ψ‖²`. -/
noncomputable def meanMinimizer (a : ℝ) : Matrix (ι → ZMod (n * N)) (ι → ZMod N) ℝ :=
  (a * (n : ℝ) ^ Fintype.card ι) • ((blockMeanForm n N ι a)⁻¹ *
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ)

/-- **The bilinear form of `B`**: `⟨χ, B φ⟩ = n² ⟨∇χ, ∇φ⟩ + a n^d ⟨Q′χ, Q′φ⟩`. -/
theorem dotProduct_blockMeanForm_mulVec (a : ℝ) (χ φ : (ι → ZMod (n * N)) → ℝ) :
    χ ⬝ᵥ (blockMeanForm n N ι a *ᵥ φ) =
      (n : ℝ) ^ 2 * ∑ l, gradient (Pi.single · 1) χ l * gradient (Pi.single · 1) φ l +
        a * (n : ℝ) ^ Fintype.card ι *
          ∑ z, torusSiteAverage n N χ z * torusSiteAverage n N φ z := by
  rw [blockMeanForm, add_mulVec, dotProduct_add]
  congr 1
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_mulVec, smul_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct]
    ring
  · rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, smul_eq_mul, dotProduct]

/-- **The Euler equation of the minimiser**: `H ψ = φ` once
`n² ⟨∇χ, ∇φ⟩ + a n^d ⟨Q′χ, Q′φ - ψ⟩ = 0` for every `χ`. -/
theorem meanMinimizer_mulVec_eq_of_forall {a : ℝ} (ha : 0 < a) (ψ : (ι → ZMod N) → ℝ)
    (φ : (ι → ZMod (n * N)) → ℝ)
    (h : ∀ χ : (ι → ZMod (n * N)) → ℝ, (n : ℝ) ^ 2 * ∑ l, gradient (Pi.single · 1) χ l *
      gradient (Pi.single · 1) φ l + a * (n : ℝ) ^ Fintype.card ι *
        ∑ z, torusSiteAverage n N χ z * (torusSiteAverage n N φ z - ψ z) = 0) :
    meanMinimizer n N ι a *ᵥ ψ = φ := by
  have hB := posDef_blockMeanForm (ℓ := n) (N := N) (ι := ι) ha
  have hdet : IsUnit (blockMeanForm n N ι a).det := (isUnit_iff_isUnit_det _).1 hB.isUnit
  have key : ∀ χ, χ ⬝ᵥ (blockMeanForm n N ι a *ᵥ φ) = χ ⬝ᵥ ((a * (n : ℝ) ^ Fintype.card ι) •
      ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *ᵥ ψ)) := by
    intro χ
    rw [dotProduct_blockMeanForm_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose,
      LinearMap.toMatrix'_mulVec, smul_eq_mul, dotProduct]
    have := h χ
    simp only [mul_sub, sum_sub_distrib] at this
    linarith
  have hBφ : blockMeanForm n N ι a *ᵥ φ = (a * (n : ℝ) ^ Fintype.card ι) •
      ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *ᵥ ψ) := by
    funext x
    simpa [single_dotProduct] using key (Pi.single x 1)
  rw [meanMinimizer, smul_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← hBφ, mulVec_mulVec,
    nonsing_inv_mul _ hdet, one_mulVec]

/-- **Constants are their own minimisers**. -/
theorem meanMinimizer_mulVec_const {a : ℝ} (ha : 0 < a) (c : ℝ) :
    meanMinimizer n N ι a *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  refine meanMinimizer_mulVec_eq_of_forall ha _ _ fun χ ↦ ?_
  have hg : ∀ l, gradient (Pi.single · 1) (fun _ : ι → ZMod (n * N) ↦ c) l = 0 := fun l ↦ by
    rw [gradient_apply, sub_self]
  have hQ : ∀ z, torusSiteAverage n N (fun _ : ι → ZMod (n * N) ↦ c) z = c := fun z ↦ by
    rw [torusSiteAverage_apply]
    exact sum_blockOffsets_inv_pow c
  simp [hg, hQ]

end Minimizer

/-! ### Alias waves -/

section AliasWaves

variable {ι : Type*} [Fintype ι]

/-- **The gradient pairing of a twisted wave**: for `w(x + e_σ) = t_σ w(x)` and a real `χ`,
`∑_l ∇χ(l) (w(l⁺) - w(l⁻)) = (∑_σ (1 - t_σ)(1 - t_σ⁻¹)) ∑_x w(x) χ(x)`. -/
theorem sum_gradient_mul_sub_of_twist {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)
    {w : X → ℂ} {t : ι → ℂ} (ht : ∀ σ, t σ ≠ 0) (hw : ∀ x σ, w (x + e σ) = t σ * w x)
    (χ : X → ℝ) :
    ∑ l : LatticeLink X ι, (gradient e χ l : ℂ) * (w (l.target e) - w l.site) =
      (∑ σ, (1 - t σ) * (1 - (t σ)⁻¹)) * ∑ x, w x * χ x := by
  rw [sum_latticeLink_eq, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [gradient_apply, LatticeLink.target, hw]
  have h1 := sum_mul_add_of_twist e ht hw σ (fun x ↦ (χ x : ℂ))
  have e1 : ∀ x, ((χ (x + e σ) - χ x : ℝ) : ℂ) * (t σ * w x - w x) =
      (t σ - 1) * (w x * χ (x + e σ)) - (t σ - 1) * (w x * χ x) := fun x ↦ by push_cast; ring
  rw [sum_congr rfl fun x _ ↦ e1 x, sum_sub_distrib, ← mul_sum, ← mul_sum, h1]
  field_simp [ht σ]

variable {n N : ℕ} [NeZero n] [NeZero N] [LinearOrder ι]

/-- **The block mean of an alias combination**:
`Q′ (Re ∑_m c_m ẽ_m)(z) = Re (e_p(z) ∑_m c_m U(q_m))`. -/
theorem torusSiteAverage_re_sum_aliasWave (p : ι → ZMod N) (c : (ι → ℤ) → ℂ)
    (z : ι → ZMod N) :
    torusSiteAverage n N (fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
      c m * aliasWave n N p m x).re) z =
        (torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n,
          c m * boxMeanSymbol n (aliasPoint (coarseAngle N p) m)).re := by
  have hn0 : (n : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  have key : ∑ r ∈ blockOffsets (ι := ι) n, ((n : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ m ∈ blockOffsets (ι := ι) n, c m * aliasWave n N p m
        (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) =
      torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n,
        c m * boxMeanSymbol n (aliasPoint (coarseAngle N p) m) := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    simp only [aliasWave_torusBlockCenter_add]
    refine sum_congr rfl fun m _ ↦ ?_
    calc ∑ r ∈ blockOffsets (ι := ι) n, ((n : ℂ) ^ Fintype.card ι)⁻¹ * (c m *
          (torusChar N p z * cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n)))
        = ((n : ℂ) ^ Fintype.card ι)⁻¹ * (c m * torusChar N p z) *
            ∑ r ∈ blockOffsets (ι := ι) n,
              cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n) := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ ↦ by ring
      _ = _ := by
          rw [sum_blockOffsets_exp]
          field_simp
  rw [torusSiteAverage_apply, ← key, Complex.re_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_zsmul_single_one, show ((n : ℂ) ^ Fintype.card ι)⁻¹ =
    (((n : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) by push_cast; rfl, Complex.re_ofReal_mul]

end AliasWaves

/-! ### The minimiser of a coarse plane wave -/

section PlaneWave

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The block-mean minimiser of a coarse plane wave**: for odd `n`, `a > 0` and `p ≠ 0`,
`H (Re (c e_p)) = Re ∑_m c h(p̃, m) ẽ_m`, `p̃ = coarseAngle N p`. -/
theorem meanMinimizer_mulVec_planeWave (hn : Odd n) {a : ℝ} (ha : 0 < a) {p : ι → ZMod N}
    (hp : p ≠ 0) (c : ℂ) :
    meanMinimizer n N ι a *ᵥ (fun z ↦ (c * torusChar N p z).re) =
      fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
        c * meanMinimizerSymbol n a (coarseAngle N p) m * aliasWave n N p m x).re := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  set pr : ι → ℝ := fun σ ↦ 2 * π * (p σ).valMinAbs / N
  have hpr : ∀ σ, |pr σ| ≤ π := fun σ ↦ abs_two_pi_mul_valMinAbs_div_le (p σ)
  have hP : coarseAngle N p = fun σ ↦ (pr σ : ℂ) := coarseAngle_eq_ofReal p
  have hD : fineLapSymbol n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact (fineLapSymbol_ofReal_pos_of_ne_zero hn hpr
      (two_pi_mul_valMinAbs_div_ne_zero hp)).ne'
  have hDm : ∀ m ∈ blockOffsets (ι := ι) n,
      fineLapSymbol n (aliasPoint (coarseAngle N p) m) ≠ 0 := fun m hm ↦ by
    by_cases h0 : m = 0
    · rw [h0, aliasPoint_zero]; exact hD
    · rw [hP]; exact (fineLapSymbol_aliasPoint_pos hn hpr (mem_erase.2 ⟨h0, hm⟩)).ne'
  have hN : meanAliasN n a (coarseAngle N p) ≠ 0 := by
    rw [hP]
    exact (lt_of_lt_of_le (Complex.zero_lt_real.2 (by positivity))
      (le_meanAliasN hn ha.le hpr)).ne'
  set P := coarseAngle N p with hP_def
  refine meanMinimizer_mulVec_eq_of_forall ha _ _ fun χ ↦ ?_
  set W : (ι → ℤ) → ℂ := fun m ↦ ∑ x, aliasWave n N p m x * χ x with hW
  -- the gradient term
  have h1 : (n : ℝ) ^ 2 * ∑ l, gradient (Pi.single · 1) χ l * gradient (Pi.single · 1)
      (fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
        c * meanMinimizerSymbol n a P m * aliasWave n N p m x).re) l =
      (∑ m ∈ blockOffsets (ι := ι) n, c * meanMinimizerSymbol n a P m *
        fineLapSymbol n (aliasPoint P m) * W m).re := by
    have hg : ∀ l : LatticeLink (ι → ZMod (n * N)) ι, (gradient (Pi.single · 1) χ l : ℝ) *
        gradient (Pi.single · 1) (fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
          c * meanMinimizerSymbol n a P m * aliasWave n N p m x).re) l =
        (∑ m ∈ blockOffsets (ι := ι) n, c * meanMinimizerSymbol n a P m *
          ((gradient (Pi.single · 1) χ l : ℂ) *
            (aliasWave n N p m (l.target (Pi.single · 1)) - aliasWave n N p m l.site))).re := by
      intro l
      simp only [gradient_apply]
      rw [← Complex.sub_re, ← sum_sub_distrib, ← Complex.re_ofReal_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun m _ ↦ by push_cast; ring
    simp only [hg, ← Complex.re_sum]
    rw [← Complex.re_ofReal_mul, sum_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    have ht := sum_gradient_mul_sub_of_twist (Pi.single · 1) (fun σ ↦ Complex.exp_ne_zero _)
      (fun x σ ↦ aliasWave_add_single (n := n) p m x σ) χ
    rw [sum_gaugeCoeff_eq] at ht
    rw [← mul_sum, ht]
    push_cast
    field_simp
    rfl
  -- the averaging term
  set T : ℂ := ∑ m ∈ blockOffsets (ι := ι) n,
    c * meanMinimizerSymbol n a P m * boxMeanSymbol n (aliasPoint P m) - c with hT
  have hS : ∀ z, torusSiteAverage n N (fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
      c * meanMinimizerSymbol n a P m * aliasWave n N p m x).re) z -
        (c * torusChar N p z).re = (torusChar N p z * T).re := fun z ↦ by
    rw [torusSiteAverage_re_sum_aliasWave, ← Complex.sub_re, hT]
    congr 1
    ring
  have hpair := sum_sum_aliasWave_mul hn p χ
  have h2 : a * (n : ℝ) ^ Fintype.card ι * ∑ z, torusSiteAverage n N χ z *
      (torusSiteAverage n N (fun x ↦ (∑ m ∈ blockOffsets (ι := ι) n,
        c * meanMinimizerSymbol n a P m * aliasWave n N p m x).re) z -
          (c * torusChar N p z).re) =
      (a * T * ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint P m) * W m).re := by
    simp only [hS]
    have e1 : ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint P m) * W m =
        (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusSiteAverage n N χ z := by
      rw [← hpair]
      simp only [hW, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun m _ ↦ by ring
    have e2 : ∑ z, torusSiteAverage n N χ z * (torusChar N p z * T).re =
        (T * ∑ z, torusChar N p z * torusSiteAverage n N χ z).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← Complex.re_ofReal_mul]
      congr 1
      ring
    rw [e1, e2, ← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  have hT' : T = c * (∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint P m) * meanMinimizerSymbol n a P m - 1) := by
    rw [hT, mul_sub, mul_one, mul_sum]
    congr 1
    exact sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2, ← Complex.add_re]
  have hsum : ∑ m ∈ blockOffsets (ι := ι) n, c * meanMinimizerSymbol n a P m *
      fineLapSymbol n (aliasPoint P m) * W m +
        a * T * ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint P m) * W m =
      ∑ m ∈ blockOffsets (ι := ι) n, c * (fineLapSymbol n (aliasPoint P m) *
        meanMinimizerSymbol n a P m + a * (∑ m' ∈ blockOffsets (ι := ι) n,
          boxMeanSymbol n (aliasPoint P m') * meanMinimizerSymbol n a P m' - 1) *
            boxMeanSymbol n (aliasPoint P m)) * W m := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hT']
    ring
  rw [hsum, sum_eq_zero fun m hm ↦ by
    rw [fineLapSymbol_mul_meanMinimizerSymbol_add hn0 hDm hN hm, mul_zero, zero_mul],
    Complex.zero_re]

end PlaneWave

/-! ### The kernel -/

section Kernel

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The coarse delta in plane waves**: `δ_{z'} = Re ∑_p N^{-d} \bar e_p(z') e_p`. -/
theorem single_eq_sum_re_torusChar (z' : ι → ZMod N) :
    (Pi.single z' (1 : ℝ) : (ι → ZMod N) → ℝ) =
      ∑ p, fun z ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z') *
        torusChar N p z).re := by
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  funext z
  simp only [Finset.sum_apply, ← Complex.re_sum]
  have h := sum_star_torusChar_mul_torusChar (M := N) z' z
  simp only [torusChar_comm z', torusChar_comm z] at h
  rw [show ∑ p, ((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z') * torusChar N p z =
      ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, star (torusChar N p z') * torusChar N p z by
    rw [Finset.mul_sum]; exact sum_congr rfl fun p _ ↦ by ring, h]
  by_cases hz : z = z'
  · subst hz; simp [hN]
  · simp [hz, Ne.symm hz]

/-- The kernel of the block-mean minimiser at one momentum. -/
theorem meanMinimizer_mulVec_planeWave_apply (hn : Odd n) {a : ℝ} (ha : 0 < a)
    (p z' z : ι → ZMod N) (r : ι → ℤ) :
    (meanMinimizer n N ι a *ᵥ fun z ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ *
        star (torusChar N p z') * torusChar N p z).re)
      (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) =
      (((N : ℂ) ^ Fintype.card ι)⁻¹ * torusChar N p (z - z') *
        meanKernelSymbol n a (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n)).re := by
  have hstar : star (torusChar N p z') * torusChar N p z = torusChar N p (z - z') := by
    rw [torusChar_comm p z', star_torusChar, torusChar_comm, sub_eq_neg_add,
      torusChar_add_right, mul_comm]
  by_cases hp : p = 0
  · subst hp
    have hconst : (fun z : ι → ZMod N ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ *
        star (torusChar N 0 z') * torusChar N 0 z).re) =
        fun _ ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹).re := by
      funext z
      simp [torusChar_zero_left]
    rw [hconst, meanMinimizer_mulVec_const ha, coarseAngle_zero,
      meanKernelSymbol_zero (NeZero.ne n) ha.ne', torusChar_zero_left, mul_one, mul_one]
  rw [show (fun z : ι → ZMod N ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z') *
      torusChar N p z).re) = fun z ↦ ((((N : ℂ) ^ Fintype.card ι)⁻¹ *
        star (torusChar N p z')) * torusChar N p z).re from rfl,
    meanMinimizer_mulVec_planeWave hn ha hp]
  simp only [aliasWave_torusBlockCenter_add]
  congr 1
  rw [meanKernelSymbol, Finset.mul_sum (blockOffsets (ι := ι) n) _
    (((N : ℂ) ^ Fintype.card ι)⁻¹ * torusChar N p (z - z'))]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n) =
      cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * ((r σ : ℝ) / n : ℝ)) := by
    congr 2
    refine sum_congr rfl fun σ _ ↦ ?_
    push_cast
    ring
  rw [he, ← hstar]
  ring

/-- **The kernel of the block-mean minimiser** (odd `n`): at the fine site `n z + ⌊n/2⌋ + r`,
`H(·, z') = Re (N^{-d} ∑_p e_p(z - z') K(p̃; r / n))`, `p̃ = coarseAngle N p`. -/
theorem meanMinimizer_apply (hn : Odd n) {a : ℝ} (ha : 0 < a) (z' z : ι → ZMod N)
    (r : ι → ℤ) :
    meanMinimizer n N ι a (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) z' =
      (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        meanKernelSymbol n a (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n)).re := by
  have h1 : meanMinimizer n N ι a (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) z' =
      (meanMinimizer n N ι a *ᵥ Pi.single z' 1)
        (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) := by
    rw [mulVec_single_one]
    rfl
  rw [h1, single_eq_sum_re_torusChar, mulVec_sum, Finset.sum_apply]
  simp only [meanMinimizer_mulVec_planeWave_apply hn ha]
  rw [← Complex.re_sum, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun p _ ↦ by ring

/-- **One fine step in the kernel symbol**: `K(p; r + e_α / n) - K(p; r) = n⁻¹ K^α(p; r)`. -/
theorem meanKernelSymbol_add_single_sub {a : ℝ} (p : ι → ℂ) (r : ι → ℝ) (α : ι) :
    meanKernelSymbol n a p (r + Pi.single α ((n : ℝ)⁻¹)) - meanKernelSymbol n a p r =
      (n : ℂ)⁻¹ * meanDiffKernelSymbol n a p r α := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [meanKernelSymbol, meanKernelSymbol, meanDiffKernelSymbol, ← sum_sub_distrib,
    Finset.mul_sum]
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

/-- **The kernel of the fine difference** of the block-mean minimiser: for every integer offset
`r` from the centre of the block `z`,
`n (H(c(z) + r + e_α, z') - H(c(z) + r, z')) = Re (N^{-d} ∑_p e_p(z - z') K^α(p̃; r/n))`. -/
theorem mul_sub_meanMinimizer_apply (hn : Odd n) {a : ℝ} (ha : 0 < a) (z' z : ι → ZMod N)
    (r : ι → ℤ) (α : ι) :
    (n : ℝ) * (meanMinimizer n N ι a (torusBlockCenter n N z +
        (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1) z' -
      meanMinimizer n N ι a (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) z') =
      (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        meanDiffKernelSymbol n a (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) α).re := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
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
  rw [hy', meanMinimizer_apply hn ha, hr', meanMinimizer_apply hn ha, ← Complex.sub_re,
    ← mul_sub, ← sum_sub_distrib]
  simp only [← mul_sub, meanKernelSymbol_add_single_sub]
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  push_cast
  field_simp

end Kernel

/-! ### Exponential decay, uniformly in the block side, the torus and the coupling -/

section Decay

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- **The block-mean minimiser kernel decays exponentially, uniformly in the odd block side, the
torus and the coupling**: for `0 < a₁ ≤ a₂` there are `C` and `γ > 0` such that for every
`a ∈ [a₁, a₂]`, odd `n`, `N`, fine site `y` and coarse site `z'`, with `z` the block of `y`,
`|H(y, z')| ≤ C e^{-γ |z - z'|}`, `|·|` the sup distance on `(ℤ/N)^ι`. -/
theorem exists_abs_meanMinimizer_apply_le {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ a ∈ Set.Icc a₁ a₂, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (y : ι → ZMod (n * N)) (z' : ι → ZMod N),
        |meanMinimizer n N ι a y z'| ≤
          C * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_meanKernelSymbol_strip ι ha₁ ha₁₂
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun a ha n N _ _ hn y z' ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets hn (torusBlockOffset_mem_box y)
  have hrZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((r σ : ℝ) / n) = k := fun σ ↦
    ⟨r σ, by field_simp [(Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0)]⟩
  rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset y,
    meanMinimizer_apply hn (ha₁.trans_le ha.1)]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ meanKernelSymbol n a p (fun σ ↦ (r σ : ℝ) / n))
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK a ha n hn _ hr p hpr hpi
      exact ⟨h1, h2, h3 hrZ⟩) (z - z')
  refine (abs_re_le_norm _).trans (hdec.trans_eq ?_)
  simp only [Pi.sub_apply]

/-- **The fine difference of the block-mean minimiser kernel decays exponentially, uniformly**:
`|n (H(y + e_α, z') - H(y, z'))| ≤ C e^{-γ |z - z'|}`, `z` the block of `y`. -/
theorem exists_abs_mul_sub_meanMinimizer_apply_le {a₁ a₂ : ℝ} (ha₁ : 0 < a₁)
    (ha₁₂ : a₁ ≤ a₂) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ a ∈ Set.Icc a₁ a₂, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (y : ι → ZMod (n * N)) (z' : ι → ZMod N) (α : ι),
        |(n : ℝ) * (meanMinimizer n N ι a (y + Pi.single α 1) z' - meanMinimizer n N ι a y z')| ≤
          C * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_meanDiffKernelSymbol_strip ι ha₁ ha₁₂
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun a ha n N _ _ hn y z' α ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets hn (torusBlockOffset_mem_box y)
  have hrZ : ∀ σ, ∃ k : ℤ, (n : ℝ) * ((r σ : ℝ) / n) = k := fun σ ↦
    ⟨r σ, by field_simp [(Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℝ) ≠ 0)]⟩
  have hy : y = torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N)) :=
    (torusBlockCenter_torusBlockIndex_add_torusBlockOffset y).symm
  rw [hy, mul_sub_meanMinimizer_apply hn (ha₁.trans_le ha.1)]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ meanDiffKernelSymbol n a p (fun σ ↦ (r σ : ℝ) / n) α)
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK a ha n hn _ hr α p hpr hpi
      exact ⟨h1, h2, h3 hrZ⟩) (z - z')
  refine (abs_re_le_norm _).trans (hdec.trans_eq ?_)
  simp only [Pi.sub_apply]

/-- **The Hölder difference of the fine difference decays exponentially, uniformly**: for
`0 ≤ θ < 1` there are `C` and `γ > 0` such that for every fine displacement `s` with `|s|₁ ≤ n`,
with `∂H(x) = n (H(x + e_α, z') - H(x, z'))`,
`|∂H(y + s) - ∂H(y)| ≤ C (|s|₁ / n)^θ e^{-γ |z - z'|}`, `z` the block of `y`. -/
theorem exists_abs_sub_mul_sub_meanMinimizer_apply_le {a₁ a₂ : ℝ} (ha₁ : 0 < a₁)
    (ha₁₂ : a₁ ≤ a₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ a ∈ Set.Icc a₁ a₂, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (y : ι → ZMod (n * N)) (z' : ι → ZMod N) (s : ι → ℤ), ∑ σ, |(s σ : ℝ)| ≤ n →
        ∀ α : ι,
        |(n : ℝ) * (meanMinimizer n N ι a (y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1) z' -
            meanMinimizer n N ι a (y + fun σ ↦ (s σ : ZMod (n * N))) z') -
          (n : ℝ) * (meanMinimizer n N ι a (y + Pi.single α 1) z' -
            meanMinimizer n N ι a y z')| ≤
          C * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ *
            Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_meanHolderKernelSymbol_strip ι ha₁ ha₁₂ hθ0 hθ1
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun a ha n N _ _ hn y z' s hs α ↦ ?_⟩
  set z := torusBlockIndex n N y
  set r := torusBlockOffset n N y
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hr : ∀ σ, |(r σ : ℝ) / n| ≤ 1 / 2 :=
    abs_div_le_of_mem_blockOffsets hn (torusBlockOffset_mem_box y)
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
  have ha' : 0 < a := ha₁.trans_le ha.1
  rw [hys, mul_sub_meanMinimizer_apply hn ha', hrs, hy, mul_sub_meanMinimizer_apply hn ha',
    ← Complex.sub_re, ← mul_sub, ← sum_sub_distrib]
  simp only [← mul_sub, ← meanHolderKernelSymbol_eq_sub]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ meanHolderKernelSymbol n a p (fun σ ↦ (r σ : ℝ) / n)
      (fun σ ↦ (s σ : ℝ) / n) α)
    (M := M * (∑ σ, |(s σ : ℝ) / n|) ^ θ)
    (fun p hpr hpi ↦ by
      obtain ⟨h1, h2, h3⟩ := hK a ha n hn _ _ hr hs1 α p hpr hpi
      exact ⟨h1, h2, h3 hrZ hsZ⟩) (z - z')
  refine (abs_re_le_norm _).trans (hdec.trans_eq ?_)
  rw [hs']
  simp only [Pi.sub_apply]
  ring

end Decay

end LatticeGauge.Abelian
