/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.TraceClass
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Products
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Powers of `T† T` and the traces of the trace Hölder inequality

* `LinearMap.singularValues_eq_of_norm_apply_sq_eq_sum`: in finite dimensions, if
  `‖T x‖² = ∑ᵢ μᵢ² |⟪uᵢ, x⟫|²` for an orthonormal basis `uᵢ` and a nonincreasing `μ ≥ 0`, then
  `sⱼ(T) = μⱼ`. Hence `sⱼ((T† T)^N) = sⱼ(T)^{2N}`
  (`LinearMap.singularValues_adjoint_comp_self_pow`).
* `sⱼ((R† R)^N) = sⱼ(R)^{2N}` for compact `R` on Hilbert spaces
  (`ContinuousLinearMap.approximationNumber_adjoint_comp_self_pow`), through finite-rank
  compressions.
* **`tr ((R† R)^N) = ‖R‖_{2N}^{2N}`** for compact `R` between complex Hilbert spaces, `N ≥ 1`,
  in every Hilbert basis of its domain
  (`ContinuousLinearMap.tsum_enorm_inner_adjoint_comp_pow_apply_eq`). So the trace Hölder
  inequality with equal even exponents of
  `Specification/ReflectionPositivity/TraceHolder.lean`,
  `|tr (Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr ((Yⱼ† Yⱼ)^N)`, is the case `pⱼ = 2N` of
  `ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_le`
  (`ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_pow_le`).
-/

@[expose] public section

open Filter Topology Finset Module ENNReal Submodule
open scoped InnerProduct InnerProductSpace

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- **Singular values from a spectral form**: if `‖T x‖² = ∑ᵢ μᵢ² |⟪uᵢ, x⟫|²` for an orthonormal
basis `u` and a nonincreasing `μ ≥ 0`, then `sⱼ(T) = μⱼ`. -/
theorem singularValues_eq_of_norm_apply_sq_eq_sum (T : V →ₗ[𝕜] W) {n : ℕ}
    (u : OrthonormalBasis (Fin n) 𝕜 V) {μ : Fin n → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ : Antitone μ)
    (hT : ∀ x, ‖T x‖ ^ 2 = ∑ i, μ i ^ 2 * ‖⟪u i, x⟫_𝕜‖ ^ 2) (j : Fin n) :
    T.singularValues j = μ j := by
  classical
  have hn : finrank 𝕜 V = n := by rw [finrank_eq_card_basis u.toBasis, Fintype.card_fin]
  refine le_antisymm ?_ ?_
  · set S : Finset (Fin n) := {i | i < j}
    refine T.singularValues_le_of_forall_mem (W := (span 𝕜 (u '' S))ᗮ) (hμ0 j) ?_ fun x hx ↦ ?_
    · have hS : #S ≤ j := by
        have : #S ≤ #(Finset.Iio j) := card_le_card fun i hi ↦ by simpa [S] using hi
        rwa [Fin.card_Iio] at this
      have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑u) S
      omega
    have h0 : ∀ i, i < j → ⟪u i, x⟫_𝕜 = 0 := fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hx
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hμ0 j) (norm_nonneg x))
      two_ne_zero).1 ?_
    rw [hT, mul_pow, ← u.sum_sq_norm_inner_right x, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i < j
    · simp [h0 i hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ0 i) (hμ (not_lt.1 hi)) 2)
        (by positivity)
  · set S : Finset (Fin n) := {i | j < i}
    refine T.le_singularValues_of_forall_mem (V := (span 𝕜 (u '' S))ᗮ) ?_ fun x hx ↦ ?_
    · have hS : #S + (j + 1) ≤ n := by
        have : #S ≤ #(Finset.Ioi j) := card_le_card fun i hi ↦ by simpa [S] using hi
        rw [Fin.card_Ioi] at this
        omega
      have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑u) S
      omega
    have h0 : ∀ i, j < i → ⟪u i, x⟫_𝕜 = 0 := fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hx
    refine (pow_le_pow_iff_left₀ (mul_nonneg (hμ0 j) (norm_nonneg x)) (norm_nonneg _)
      two_ne_zero).1 ?_
    rw [hT, mul_pow, ← u.sum_sq_norm_inner_right x, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : j < i
    · simp [h0 i hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ0 j) (hμ (not_lt.1 hi)) 2)
        (by positivity)

/-- `sⱼ((T† T)^N) = sⱼ(T)^{2N}` in finite dimensions, `N ≥ 1`. -/
theorem singularValues_adjoint_comp_self_pow (T : V →ₗ[𝕜] W) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    ((adjoint T ∘ₗ T) ^ N).singularValues j = T.singularValues j ^ (2 * N) := by
  set S := adjoint T ∘ₗ T
  set hS := T.isSymmetric_adjoint_comp_self
  set u := hS.eigenvectorBasis rfl
  set lam := hS.eigenvalues rfl
  have hlam0 : ∀ i, 0 ≤ lam i := T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl
  by_cases hj : j < finrank 𝕜 V
  swap
  · push Not at hj
    rw [singularValues_of_finrank_le _ hj, singularValues_of_finrank_le _ hj,
      zero_pow (by positivity)]
  have hpow : ∀ i, (S ^ N) (u i) = ((lam i ^ N : ℝ) : 𝕜) • u i := fun i ↦ by
    induction N with
    | zero => simp
    | succ M ih =>
      rcases eq_or_ne M 0 with rfl | hM
      · simp [S, u, lam, hS.apply_eigenvectorBasis]
      rw [pow_succ', Module.End.mul_apply, ih hM, map_smul, hS.apply_eigenvectorBasis, smul_smul]
      change (((lam i ^ M : ℝ) : 𝕜) * (lam i : 𝕜)) • u i = ((lam i ^ (M + 1) : ℝ) : 𝕜) • u i
      push_cast
      ring_nf
  have hsymm := hS.pow N
  have hT : ∀ x, ‖(S ^ N) x‖ ^ 2 = ∑ i, (lam i ^ N) ^ 2 * ‖⟪u i, x⟫_𝕜‖ ^ 2 := fun x ↦ by
    rw [← u.sum_sq_norm_inner_right ((S ^ N) x)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hsymm (u i) x, hpow i, inner_smul_left, norm_mul, RCLike.conj_ofReal,
      RCLike.norm_ofReal, mul_pow, sq_abs]
  have h := singularValues_eq_of_norm_apply_sq_eq_sum (S ^ N) u
    (fun i ↦ pow_nonneg (hlam0 i) N)
    (fun a b hab ↦ pow_le_pow_left₀ (hlam0 b) (hS.eigenvalues_antitone rfl hab) N) hT ⟨j, hj⟩
  rw [h, pow_mul, T.sq_singularValues_of_lt rfl hj]

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- The compression of a power of an operator preserving `V` is the power of the compression. -/
theorem compress_pow {T : E →L[𝕜] E} {V : Submodule 𝕜 E} [V.HasOrthogonalProjection]
    (hV : LinearMap.range (T : E →ₗ[𝕜] E) ≤ V) (N : ℕ) :
    (T ^ (N + 1)).compress V V = (T.compress V V) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, pow_succ _ (M + 1), ← ih]
    ext v
    have hmem : T v ∈ V := hV ⟨_, rfl⟩
    have hproj : (V.orthogonalProjectionOnto (T v) : E) = T v := by
      rw [← starProjection_apply, (starProjection_eq_self_iff (K := V)).2 hmem]
    simp only [compress, comp_apply, subtypeL_apply, mul_apply_eq_comp, hproj]

/-- `sⱼ((R† R)^N) = sⱼ(R)^{2N}` for `R` of finite rank, `N ≥ 1`. -/
theorem approximationNumber_adjoint_comp_self_pow_of_rank_lt {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    ((R† ∘L R) ^ N).approximationNumber j = R.approximationNumber j ^ (2 * N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set V := LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  set W := LinearMap.range (R : E →ₗ[𝕜] F)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_adjoint_of_rank_lt hR
  have : FiniteDimensional 𝕜 W := finiteDimensional_range_of_rank_lt hR
  have hV : Vᗮ ≤ LinearMap.ker (R : E →ₗ[𝕜] F) := (orthogonal_range_adjoint R).le
  have hVV : LinearMap.range ((R† ∘L R : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R x, rfl⟩
  have hVVN : LinearMap.range (((R† ∘L R) ^ (M + 1) : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤ V := by
    rintro _ ⟨x, rfl⟩
    rw [coe_coe, pow_succ', mul_apply_eq_comp]
    exact hVV ⟨_, rfl⟩
  have hVk : Vᗮ ≤ LinearMap.ker (((R† ∘L R) ^ (M + 1) : E →L[𝕜] E) : E →ₗ[𝕜] E) :=
    fun x hx ↦ by
      have := hV hx
      simp only [LinearMap.mem_ker, coe_coe] at this ⊢
      rw [pow_succ, mul_apply_eq_comp, comp_apply, this, map_zero, map_zero]
  set R' := R.compress V W
  have hc : (R† ∘L R).compress V V = R'† ∘L R' := by
    have hadj : R'† = (R†).compress W V := by
      simp only [R', compress, adjoint_comp, Submodule.adjoint_subtypeL,
        Submodule.adjoint_orthogonalProjectionOnto, comp_assoc]
    rw [hadj]
    ext v
    have hRv : W.starProjection (R v) = R v := (starProjection_eq_self_iff (K := W)).2 ⟨v, rfl⟩
    have hRv' : (W.orthogonalProjectionOnto (R v) : F) = R v := by
      rw [← starProjection_apply, hRv]
    simp only [compress, R', comp_apply, subtypeL_apply, hRv']
  rw [approximationNumber_eq_compress hVVN hVk, compress_pow hVV, hc,
    approximationNumber_eq_singularValues, approximationNumber_eq_compress le_rfl hV,
    approximationNumber_eq_singularValues, toLinearMap_pow, toLinearMap_comp,
    ← adjoint_toLinearMap]
  exact LinearMap.singularValues_adjoint_comp_self_pow _ (Nat.succ_ne_zero M) j

/-- `sⱼ((R† R)^N) = sⱼ(R)^{2N}` for compact `R`, `N ≥ 1`. -/
theorem approximationNumber_adjoint_comp_self_pow {R : E →L[𝕜] F}
    (hR : Tendsto R.approximationNumber atTop (𝓝 0)) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    ((R† ∘L R) ^ N).approximationNumber j = R.approximationNumber j ^ (2 * N) := by
  obtain ⟨S, hS, hSR⟩ := exists_tendsto_of_tendsto_approximationNumber hR
  have h1 : Tendsto (fun m ↦ ((S m)† ∘L S m) ^ N) atTop (𝓝 ((R† ∘L R) ^ N)) := by
    have hadj : Tendsto (fun m ↦ (S m)†) atTop (𝓝 (R†)) :=
      ((adjoint (𝕜 := 𝕜) (E := E) (F := F)).continuous.tendsto R).comp hSR
    have hcomp : Tendsto (fun m ↦ (S m)† ∘L S m) atTop (𝓝 (R† ∘L R)) :=
      (isBoundedBilinearMap_comp.continuous.tendsto ((R†), R)).comp (hadj.prodMk_nhds hSR)
    exact hcomp.pow N
  refine tendsto_nhds_unique (((continuous_approximationNumber j).tendsto _).comp h1) ?_
  have h2 := (((continuous_approximationNumber j).tendsto _).comp hSR).pow (2 * N)
  refine h2.congr fun m ↦ ?_
  exact (approximationNumber_adjoint_comp_self_pow_of_rank_lt (hS m) hN j).symm

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **`tr ((R† R)^N) = ‖R‖_{2N}^{2N}`** for compact rectangular `R` and `N ≥ 1`,
in every Hilbert basis of its domain. -/
theorem tsum_enorm_inner_adjoint_comp_pow_apply_eq {ι : Type*} (b : HilbertBasis ι ℂ E)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {R : E →L[ℂ] F} (hR : Tendsto R.approximationNumber atTop (𝓝 0)) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ‖⟪b i, ((R† ∘L R) ^ N) (b i)⟫_ℂ‖ₑ = R.eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) := by
  have hpos : 0 ≤ (R† ∘L R) ^ N := by
    have h0 : 0 ≤ R† ∘L R :=
      nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self R)
    exact CStarAlgebra.pow_nonneg _ N h0
  have h2N : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    have : 0 < 2 * N := by omega
    exact_mod_cast this
  rw [tsum_enorm_inner_apply_eq_eSchattenNorm_one b hpos]
  push_cast at h2N ⊢
  rw [eSchattenNorm_rpow h2N]
  simp only [eSchattenNorm, inv_one, ENNReal.rpow_one]
  refine tsum_congr fun j ↦ ?_
  have := approximationNumber_adjoint_comp_self_pow hR hN j
  rw [this, ENNReal.ofReal_pow (approximationNumber_nonneg _ j), ← ENNReal.rpow_natCast]
  push_cast
  ring_nf

/-- Square-operator form of `tsum_enorm_inner_adjoint_comp_pow_apply_eq`. -/
theorem tsum_enorm_inner_adjoint_mul_pow_apply_eq {ι : Type*} (b : HilbertBasis ι ℂ E)
    {R : E →L[ℂ] E} (hR : Tendsto R.approximationNumber atTop (𝓝 0)) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ‖⟪b i, ((R† * R) ^ N) (b i)⟫_ℂ‖ₑ = R.eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) :=
  tsum_enorm_inner_adjoint_comp_pow_apply_eq b hR hN

/-- **The trace Hölder inequality with equal even exponents**, from the Schatten Hölder
inequality: for compact `Yⱼ`, `|tr (Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr ((Yⱼ† Yⱼ)^N)`, the inequality
of `Specification/ReflectionPositivity/TraceHolder.lean` (`norm_tsum_inner_prod_ofFn_pow_le`). -/
theorem enorm_tsum_inner_prod_ofFn_pow_le {ι : Type*} (b : HilbertBasis ι ℂ E) {N : ℕ}
    (hN : N ≠ 0) (Y : Fin (2 * N) → E →L[ℂ] E)
    (hY : ∀ j, Tendsto (Y j).approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (List.ofFn Y).prod (b i)⟫_ℂ‖ₑ ^ (2 * N) ≤
      ∏ j, ∑' i, ‖⟪b i, (((Y j)† * Y j) ^ N) (b i)⟫_ℂ‖ₑ := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * N = k + 1 := ⟨2 * N - 1, by omega⟩
  have h2N : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    have : 0 < 2 * N := by omega
    exact_mod_cast this
  simp only [mul_def, tsum_enorm_inner_adjoint_comp_pow_apply_eq b (hY _) hN]
  have hhold := enorm_tsum_inner_prod_ofFn_le b (k := k) (fun j ↦ Y (Fin.cast hk.symm j))
    (p := fun _ ↦ ((2 * N : ℕ) : ℝ)) (fun _ ↦ h2N) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hk]
      field_simp)
  rw [← List.ofFn_congr hk Y] at hhold
  have hpow := pow_le_pow_left₀ (by positivity) hhold (2 * N)
  refine hpow.trans_eq ?_
  rw [← Finset.prod_pow, Fin.prod_congr' (fun j ↦ (Y j).eSchattenNorm ((2 * N : ℕ) : ℝ) ^ (2 * N))
    hk.symm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.rpow_natCast]
  push_cast
  rfl

end ContinuousLinearMap
