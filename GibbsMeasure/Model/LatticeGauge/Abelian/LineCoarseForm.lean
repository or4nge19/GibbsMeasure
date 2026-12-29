/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineKernelDecay

/-!
# The coarse form of the straight-line minimiser and its decay

The coarse form `Δ_k = H_kᵀ curlᵀ curl H_k` of the `k`-step straight-line minimiser
(`lineCoarseForm`, the `Matrix.coarseForm` of its averaged complex) has
`⟨B, Δ_k B'⟩ = ⟨curl H_k B, curl H_k B'⟩` and is the multiplier of the Euler equation:
`⟨curl H_k B, curl A⟩ = ⟨Δ_k B, Q_k A⟩` (`sum_curl_mul_curl_lineLandauMinimizer`).

For one step of every side `n` it is diagonal in the coarse plane waves with the coarse form symbol:
`Δ (Re (a e_p ε_ν)) = Re (n^{d-4} a Λ_{·ν}(p̃) e_p)` (`lineCoarseForm_one_mulVec_planeWave`), so
its kernel is `Δ(δ_{(z', ν)})(z, μ) = n^{d-4} Re (N^{-d} ∑_p e_p(z - z') Λ_{μν}(p̃))`
(`lineCoarseForm_one_mulVec_single_apply`), and it decays exponentially, uniformly in `n` and
`N` (`exists_abs_lineCoarseForm_one_mulVec_single_le`): `|Δ(δ_{(z', ν)})(z, μ)| ≤
C n^{d-4} e^{-γ |z - z'|}`. In the physical normalisation (`A ↦ n A`, curvature with the area
`n⁻²`, volume `n^{-d}`) this is `|Δ| ≤ C e^{-γ d}` uniform in the block side.
-/

@[expose] public section

open Finset Function Complex ZMod Matrix
open scoped Real ComplexOrder

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section CoarseForm

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The coarse form of the `k`-step straight-line minimiser** `Δ_k = H_kᵀ curlᵀ curl H_k`. -/
noncomputable def lineCoarseForm (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
  coarseForm (curlMatrix ι (towerSize L N k))
    (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
    (LinearMap.toMatrix' (iterLineAverage L N k)) (LinearMap.toMatrix' (iterSiteAverage L N k))

/-- `⟨B, Δ_k B'⟩ = ⟨curl H_k B, curl H_k B'⟩`. -/
theorem dotProduct_lineCoarseForm_mulVec (k : ℕ) (B B' : LatticeLink (ι → ZMod N) ι → ℝ) :
    B ⬝ᵥ (lineCoarseForm L N k *ᵥ B') =
      ∑ P, curl (Pi.single · 1) (lineLandauMinimizer L N k B) P *
        curl (Pi.single · 1) (lineLandauMinimizer L N k B') P := by
  rw [lineCoarseForm]
  conv_lhs => rw [← star_trivial B, dotProduct_coarseForm_mulVec, star_trivial]
  rw [← lineLandauMinimizer_apply, ← lineLandauMinimizer_apply, dotProduct_curlMatrix_mulVec]

/-- **The coarse form is the multiplier of the Euler equation**:
`⟨curl H_k B, curl A⟩ = ⟨Δ_k B, Q_k A⟩`. -/
theorem sum_curl_mul_curl_lineLandauMinimizer (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    ∑ P, curl (Pi.single · 1) (lineLandauMinimizer L N k B) P * curl (Pi.single · 1) A P =
      (lineCoarseForm L N k *ᵥ B) ⬝ᵥ iterLineAverage L N k A := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) (ι := ι)
    k).transpose_mul_mul_landauMinimizer
  have h' := congrArg (· *ᵥ B) h
  simp only [← mulVec_mulVec] at h'
  rw [← dotProduct_curlMatrix_mulVec, lineLandauMinimizer_apply, dotProduct_mulVec,
    ← mulVec_transpose, h', ← LinearMap.toMatrix'_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rfl

end CoarseForm

section PlaneWave

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- **The curl pairing of the minimiser of a coarse plane wave** (every `n`, `p ≠ 0`): for every
real fine field `A`, `⟨curl H (Re (a e_p ε_ν)), curl A⟩ = ⟨Re (n^{d-4} a Λ_{·ν}(p̃) e_p), Q A⟩`.
-/
theorem sum_curl_lineLandauMinimizer_one_planeWave_mul_curl {p : ι → ZMod N}
    (hp : p ≠ 0) (a : ℂ) (ν : ι) (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    ∑ P, curl (X := ι → ZMod (n * N)) (Pi.single · 1) (lineLandauMinimizer n N 1
        (fun l ↦ (a * torusChar N p l.site * if l.dir = ν then 1 else 0).re) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) P * curl (Pi.single · 1) A P =
      (fun c : LatticeLink (ι → ZMod N) ι ↦ ((n : ℂ) ^ Fintype.card ι / n ^ 4 * a *
        lineFormSymbol n (coarseAngle N p) c.dir ν * torusChar N p c.site).re) ⬝ᵥ
          torusLineAverage n N A := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set pr : ι → ℝ := fun σ ↦ 2 * π * (p σ).valMinAbs / N
  have hpr : ∀ σ, |pr σ| ≤ π := fun σ ↦ abs_two_pi_mul_valMinAbs_div_le (p σ)
  have hP : coarseAngle N p = fun σ ↦ (pr σ : ℂ) := coarseAngle_eq_ofReal p
  have hD : fineLapSymbol n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact (fineLapSymbol_ofReal_pos_of_ne_zero (NeZero.ne n) hpr
      (two_pi_mul_valMinAbs_div_ne_zero hp)).ne'
  have hN : ∀ σ, aliasN n (coarseAngle N p) σ ≠ 0 := by
    rw [hP]; exact aliasN_ofReal_ne_zero (NeZero.ne n) hpr
  have hG : aliasNG n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact aliasNG_ofReal_ne_zero (NeZero.ne n) hpr
  have hPi : aliasPi n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact aliasPi_ofReal_ne_zero (NeZero.ne n) hpr
  have hDm : ∀ m ∈ blockOffsets (ι := ι) n,
      fineLapSymbol n (aliasPoint (coarseAngle N p) m) ≠ 0 := fun m hm ↦ by
    by_cases h0 : m = 0
    · rw [h0, aliasPoint_zero]; exact hD
    · rw [hP]; exact (fineLapSymbol_aliasPoint_pos hpr (mem_erase.2 ⟨h0, hm⟩)).ne'
  set P := coarseAngle N p
  set c : (ι → ℤ) → ι → ℂ := fun m μ ↦ a * lineLandauSymbol n P m μ ν / n
  have hterm : ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ,
      fineLapSymbol n (aliasPoint P m) * c m μ - fineDiffSymbol n (aliasPoint P m μ) *
        ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ =
      a / n * lineFormSymbol n P μ ν * (boxMeanSymbol n (-aliasPoint P m) *
        pathMeanSymbol n (-aliasPoint P m μ)) := fun m hm μ ↦ by
    have h := fineLapSymbol_mul_lineLandauSymbol_sub P hD hN hG hPi m (hDm m hm) μ ν
    have hdiv : ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ =
        a / n * ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * lineLandauSymbol n P m σ ν := by
      rw [mul_sum]
      exact sum_congr rfl fun σ _ ↦ by simp only [c]; ring
    rw [hdiv]
    simp only [c]
    linear_combination (a / n) * h
  rw [lineLandauMinimizer_one_planeWave hp, sum_curl_re_aliasField_mul_curl]
  have h1 : ∑ m ∈ blockOffsets (ι := ι) n, ∑ μ, (fineLapSymbol n (aliasPoint P m) * c m μ -
      fineDiffSymbol n (aliasPoint P m μ) *
        ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ) *
          ∑ x, aliasWave n N p m x * A ⟨x, μ⟩ =
      ∑ μ, a / n * lineFormSymbol n P μ ν * ∑ m ∈ blockOffsets (ι := ι) n,
        boxMeanSymbol n (-aliasPoint P m) * pathMeanSymbol n (-aliasPoint P m μ) *
          ∑ x, aliasWave n N p m x * A ⟨x, μ⟩ := by
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [hterm m hm μ]
    ring
  have h2 : ∀ μ, ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
      pathMeanSymbol n (-aliasPoint P m μ) * ∑ x, aliasWave n N p m x * A ⟨x, μ⟩ =
      (n : ℂ) ^ Fintype.card ι / n * ∑ z, torusChar N p z * torusLineAverage n N A ⟨z, μ⟩ :=
    fun μ ↦ by
      have h := sum_sum_aliasWave_mul_link p A μ
      have e : ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
          pathMeanSymbol n (-aliasPoint P m μ) * ∑ x, aliasWave n N p m x * A ⟨x, μ⟩ =
          ∑ y, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
            pathMeanSymbol n (-aliasPoint P m μ) * aliasWave n N p m y) * A ⟨y, μ⟩ := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ by ring
      rw [e]
      field_simp
      linear_combination h
  rw [h1]
  simp only [h2]
  calc (((n : ℂ) ^ 2)⁻¹ * ∑ μ, a / n * lineFormSymbol n P μ ν * ((n : ℂ) ^ Fintype.card ι / n *
        ∑ z, torusChar N p z * torusLineAverage n N A ⟨z, μ⟩)).re
      = (∑ μ, ∑ z, ((n : ℂ) ^ Fintype.card ι / n ^ 4 * a * lineFormSymbol n P μ ν *
          torusChar N p z) * (torusLineAverage n N A ⟨z, μ⟩ : ℂ)).re := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        field_simp
    _ = ∑ μ, ∑ z, ((n : ℂ) ^ Fintype.card ι / n ^ 4 * a * lineFormSymbol n P μ ν *
          torusChar N p z).re * torusLineAverage n N A ⟨z, μ⟩ := by
        rw [Complex.re_sum]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [Complex.re_sum]
        simp only [Complex.re_mul_ofReal]
    _ = _ := by rw [dotProduct, sum_latticeLink_eq]

/-- **The coarse form on a coarse plane wave** (every `n`, `p ≠ 0`):
`Δ (Re (a e_p ε_ν)) = Re (n^{d-4} a Λ_{·ν}(p̃) e_p)`. -/
theorem lineCoarseForm_one_mulVec_planeWave {p : ι → ZMod N} (hp : p ≠ 0) (a : ℂ)
    (ν : ι) :
    lineCoarseForm n N 1 *ᵥ
        (fun l ↦ (a * torusChar N p l.site * if l.dir = ν then 1 else 0).re) =
      fun c : LatticeLink (ι → ZMod N) ι ↦ ((n : ℂ) ^ Fintype.card ι / n ^ 4 * a *
        lineFormSymbol n (coarseAngle N p) c.dir ν * torusChar N p c.site).re := by
  have key : ∀ w : LatticeLink (ι → ZMod N) ι → ℝ,
      (lineCoarseForm n N 1 *ᵥ
        (fun l ↦ (a * torusChar N p l.site * if l.dir = ν then 1 else 0).re)) ⬝ᵥ w =
      (fun c : LatticeLink (ι → ZMod N) ι ↦ ((n : ℂ) ^ Fintype.card ι / n ^ 4 * a *
        lineFormSymbol n (coarseAngle N p) c.dir ν * torusChar N p c.site).re) ⬝ᵥ w := by
    intro w
    obtain ⟨A, rfl⟩ := iterLineAverage_surjective (ι := ι) (L := n) (N := N) 1 w
    rw [← sum_curl_mul_curl_lineLandauMinimizer]
    exact sum_curl_lineLandauMinimizer_one_planeWave_mul_curl hp a ν A
  funext c
  simpa using key (Pi.single c 1)

omit [NeZero n] in
/-- The coarse form symbol vanishes at zero momentum. -/
theorem lineFormSymbol_zero (μ ν : ι) : lineFormSymbol n 0 μ ν = 0 := by
  simp [lineFormSymbol, fineLapSymbol, fineSineSymbol, coarseDiffSymbol]

/-- **The kernel of the coarse form** (every `n`):
`Δ(δ_{(z', ν)})(z, μ) = n^{d-4} Re (N^{-d} ∑_p e_p(z - z') Λ_{μν}(p̃))`. -/
theorem lineCoarseForm_one_mulVec_single_apply (z' : ι → ZMod N) (ν : ι)
    (z : ι → ZMod N) (μ : ι) :
    (lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩ =
      ((n : ℝ) ^ Fintype.card ι / n ^ 4) * (((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ p, torusChar N p (z - z') * lineFormSymbol n (coarseAngle N p) μ ν).re := by
  have hstar : ∀ p : ι → ZMod N,
      star (torusChar N p z') * torusChar N p z = torusChar N p (z - z') := fun p ↦ by
    rw [torusChar_comm p z', star_torusChar, torusChar_comm, sub_eq_neg_add,
      torusChar_add_right, mul_comm]
  rw [single_eq_sum_planeWave, mulVec_sum, Finset.sum_apply]
  have hterm : ∀ p : ι → ZMod N, (lineCoarseForm n N 1 *ᵥ fun l : LatticeLink (ι → ZMod N) ι ↦
      (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z') * torusChar N p l.site *
        if l.dir = ν then 1 else 0).re) ⟨z, μ⟩ =
      ((n : ℝ) ^ Fintype.card ι / n ^ 4) * (((N : ℂ) ^ Fintype.card ι)⁻¹ *
        (torusChar N p (z - z') * lineFormSymbol n (coarseAngle N p) μ ν)).re := fun p ↦ by
    by_cases hp : p = 0
    · subst hp
      rw [coarseAngle_zero, lineFormSymbol_zero, mul_zero, mul_zero, Complex.zero_re, mul_zero]
      -- the constant field is killed by the coarse form
      set f : ι → ℝ := fun μ ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ * if μ = ν then 1 else 0).re
      have hconst : (fun l : LatticeLink (ι → ZMod N) ι ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ *
          star (torusChar N 0 z') * torusChar N 0 l.site * if l.dir = ν then 1 else 0).re) =
          fun l ↦ f l.dir := by
        funext l
        simp [f]
      have hH := lineLandauMinimizer_dirConst (L := n) (N := N) (ι := ι) 1 f
      have h0 : ∀ w : LatticeLink (ι → ZMod N) ι → ℝ,
          w ⬝ᵥ (lineCoarseForm n N 1 *ᵥ fun l : LatticeLink (ι → ZMod N) ι ↦ f l.dir) = 0 :=
        fun w ↦ by
          have hc := curl_dirConst (X := ι → ZMod (towerSize n N 1)) (Pi.single · 1)
            (fun μ ↦ ((n : ℝ) ^ 1)⁻¹ * f μ)
          rw [dotProduct_lineCoarseForm_mulVec, hH, hc]
          simp
      rw [hconst]
      simpa using h0 (Pi.single ⟨z, μ⟩ 1)
    · rw [show (fun l : LatticeLink (ι → ZMod N) ι ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ *
          star (torusChar N p z') * torusChar N p l.site * if l.dir = ν then 1 else 0).re) =
          fun l ↦ ((((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z')) *
            torusChar N p l.site * if l.dir = ν then 1 else 0).re from rfl,
        lineCoarseForm_one_mulVec_planeWave hp, ← Complex.re_ofReal_mul]
      rw [← hstar p]
      push_cast
      ring_nf
  simp only [hterm]
  rw [← mul_sum, ← Complex.re_sum, mul_sum]

/-- **The coarse form decays exponentially, uniformly in the block side and the torus**:
there are `C` and `γ > 0` such that `|Δ(δ_{(z', ν)})(z, μ)| ≤ C n^{d-4} e^{-γ |z - z'|}`. -/
theorem exists_abs_lineCoarseForm_one_mulVec_single_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N : ℕ) [NeZero n] [NeZero N],
      ∀ (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (μ : ι),
        |(lineCoarseForm n N 1 *ᵥ Pi.single ⟨z', ν⟩ 1) ⟨z, μ⟩| ≤
          C * ((n : ℝ) ^ Fintype.card ι / n ^ 4) *
            Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineFormSymbol_strip ι
  refine ⟨M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))), κ / 2,
    half_pos hκ, fun n N _ _ z' ν z μ ↦ ?_⟩
  rw [lineCoarseForm_one_mulVec_single_apply]
  have hdec := norm_inv_pow_mul_sum_torusChar_mul_coarseAngle_le hκ hδ
    (F := fun p ↦ lineFormSymbol n p μ ν)
    (fun p hpr hpi ↦ hK n (NeZero.ne n) μ ν p hpr hpi) (z - z')
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ Fintype.card ι / n ^ 4 := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  calc (n : ℝ) ^ Fintype.card ι / n ^ 4 * |(((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ p, torusChar N p (z - z') * lineFormSymbol n (coarseAngle N p) μ ν).re|
      ≤ (n : ℝ) ^ Fintype.card ι / n ^ 4 * ‖((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ p, torusChar N p (z - z') * lineFormSymbol n (coarseAngle N p) μ ν‖ :=
        mul_le_mul_of_nonneg_left (abs_re_le_norm _) hc
    _ ≤ (n : ℝ) ^ Fintype.card ι / n ^ 4 *
        (M * (Real.exp (κ / 2) * ∑' l : ι → ℤ, Real.exp (-(κ / 2 * ‖l‖))) *
          Real.exp (-(κ / 2 * ‖fun σ ↦ ((z - z') σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left hdec hc
    _ = _ := by simp only [Pi.sub_apply]; ring

end PlaneWave

end LatticeGauge.Abelian
