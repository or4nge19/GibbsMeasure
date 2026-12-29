/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylRealization

/-!
# Gaussian normal forms on finite Euclidean spaces

Positive operators and their matrices give the same Gaussian symbols. Consequently every
member of the Weyl normal-form algebra has a finite presentation by matrix Gaussian symbols,
with its original grading. No additional presentation is assumed of an algebra element.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex BoundedContinuousFunction Matrix
open scoped RealInnerProductSpace

namespace BoundedContinuousFunction

/-- A Gaussian symbol evaluated at the Fourier frequency is the matrix Gaussian of the same
positive operator in the standard orthonormal basis. -/
theorem IsGaussianSymbol.exists_eq_scaledGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι →ᵇ ℂ} (hg : IsGaussianSymbol g) :
    ∃ (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (a : ℂ), Q.PosSemidef ∧
      ∀ ξ, g ((2 * Real.pi) • ξ) = a * EuclideanSpace.scaledGaussian Q lam ξ := by
  classical
  obtain ⟨T, a, b, c, hT, hg⟩ := hg
  let B := EuclideanSpace.basisFun ι ℝ
  let Q := T.toMatrix B.toBasis B.toBasis
  have hQ : Q.PosSemidef := (LinearMap.posSemidef_toMatrix_iff B).2 hT
  have hmul (x : EuclideanSpace ℝ ι) : Q *ᵥ x.ofLp = (T x).ofLp :=
    T.toMatrix_mulVec_repr B.toBasis B.toBasis x
  have hlin (x : EuclideanSpace ℝ ι) :
      (fun i ↦ (T a i : ℂ) + (T b i : ℂ) * I) ⬝ᵥ (ofReal ∘ x.ofLp) =
        (inner ℝ (T a) x : ℂ) + (inner ℝ (T b) x : ℂ) * I := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Function.comp_apply]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨Q, fun i ↦ (T a i : ℂ) + (T b i : ℂ) * I, c, hQ, fun ξ ↦ ?_⟩
  rw [hg, EuclideanSpace.scaledGaussian, gaussianExponent,
    show (2 * Real.pi) • ξ.ofLp = ((2 * Real.pi) • ξ).ofLp from rfl, hlin]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hmul, dotProduct_comm]
  ring

end BoundedContinuousFunction

namespace MeasureTheory.Lp

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

omit [DecidableEq ι] in
/-- Every element of the Weyl normal-form algebra is a finite sum of normal-form terms with
positive semidefinite matrix Gaussian symbols. Zero Fock coefficients can be given exponent
zero, so their exponents introduce no artificial charge restrictions. -/
theorem exists_eq_sum_weyl_mul_gaussian
    {C : EuclideanSpace ℝ ι → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
    {hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ)}
    {x : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hx : x ∈ (weylPair (EuclideanSpace ℝ ι) F).subalgebra C hC) :
    ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ ι) (Q : Fin n → Matrix ι ι ℝ)
      (lam : Fin n → ι → ℂ) (a : Fin n → ℂ) (Υ : Fin n → F →L[ℂ] F)
      (u : Fin n → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)),
      (∀ j, (Q j).PosSemidef) ∧ (∀ j, Υ j ∈ C (δ j)) ∧
      (∀ j, Υ j = 0 → δ j = 0) ∧
      (∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j) ∧
      x = ∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j) := by
  classical
  refine WeylPair.subalgebra_induction _
    (p := fun z ↦
    ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ ι) (Q : Fin n → Matrix ι ι ℝ)
      (lam : Fin n → ι → ℂ) (a : Fin n → ℂ) (Υ : Fin n → F →L[ℂ] F)
      (u : Fin n → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)),
      (∀ j, (Q j).PosSemidef) ∧ (∀ j, Υ j ∈ C (δ j)) ∧
      (∀ j, Υ j = 0 → δ j = 0) ∧
      (∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j) ∧
      z = ∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j))
    (fun δ g Υ hg hΥ h0 ↦ ?_)
    (fun x _ y _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hx
  · obtain ⟨Q, lam, a, hQ, hg⟩ := hg.exists_eq_scaledGaussian
    refine ⟨1, fun _ ↦ δ, fun _ ↦ Q, fun _ ↦ lam, fun _ ↦ a, fun _ ↦ Υ,
      fun _ ↦ (g • const _ Υ).compContinuous twoPiSMul, fun _ ↦ hQ, fun _ ↦ hΥ,
      fun _ ↦ h0, fun _ ξ ↦ ?_, ?_⟩
    · change g ((2 * Real.pi) • ξ) • Υ = _
      rw [hg]
    · rw [Fin.sum_univ_one]
      rfl
  · obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, hΥ, h0, hu, rfl⟩ := hx
    obtain ⟨m, δ', Q', lam', a', Υ', u', hQ', hΥ', h0', hu', rfl⟩ := hy
    refine ⟨n + m, Fin.append δ δ', Fin.append Q Q', Fin.append lam lam', Fin.append a a',
      Fin.append Υ Υ', Fin.append u u', Fin.addCases (by simpa using hQ) (by simpa using hQ'),
      Fin.addCases (by simpa using hΥ) (by simpa using hΥ'),
      Fin.addCases (by simpa using h0) (by simpa using h0'),
      Fin.addCases (by simpa using hu) (by simpa using hu'), ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  · obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, hΥ, h0, hu, rfl⟩ := hx
    refine ⟨n, δ, Q, lam, fun j ↦ c * a j, Υ, fun j ↦ c • u j, hQ, hΥ, h0,
      fun j ξ ↦ ?_, ?_⟩
    · simp only [BoundedContinuousFunction.smul_apply, hu, smul_smul, mul_assoc]
    · simp only [map_smul, mul_smul_comm, Finset.smul_sum]


/-- In a diagonal gauge action, a matrix coefficient's gauge grade is the corresponding
row/column character identity. This extracts the grade on the native Euclidean carrier. -/
theorem entry_of_toEuclideanCLM_mem_gaugeGrading {κ G V : Type*} [Fintype κ]
    [DecidableEq κ] [AddCommGroup G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : G → κ → ℂ} {d : G →+ V} {δ : V} {M : Matrix κ κ ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈
      gaugeGrading (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (u a))) d δ)
    (a : G) (i j : κ) :
    u a i * M i j = cexp ((inner ℝ δ (d a) : ℂ) * I) * (M i j * u a j) := by
  have h := congrArg (fun T ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := κ)).symm T i j) (hM a)
  simpa only [map_mul, map_smul, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] using h

/-- Diagonal factors preserve every grade of a diagonal gauge action. In particular, the
spin factors used when reversing a crossing do not alter its local charge constraint. -/
theorem diagonal_mul_mem_gaugeGrading {κ G V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : G → κ → ℂ} {d : G →+ V} {δ : V} {M : Matrix κ κ ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈
      gaugeGrading (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (u a))) d δ)
    (l r : κ → ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal l * M * Matrix.diagonal r) ∈
      gaugeGrading (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (u a))) d δ := by
  intro a
  have h : Matrix.diagonal (u a) * (Matrix.diagonal l * M * Matrix.diagonal r) =
      cexp ((inner ℝ δ (d a) : ℂ) * I) •
        (Matrix.diagonal l * M * Matrix.diagonal r * Matrix.diagonal (u a)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    have h := entry_of_toEuclideanCLM_mem_gaugeGrading hM a i j
    linear_combination l i * r j * h
  simpa only [map_mul, map_smul] using congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) h

omit [CompleteSpace F] in
/-- The regularised normal-form kernel is jointly continuous in its two potentials. -/
theorem continuous_regularizedKernel (t : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ)
    (a : ℂ) (δ : EuclideanSpace ℝ ι) (M : F →L[ℂ] F) :
    Continuous (Function.uncurry (regularizedKernel t Q lam a δ M)) := by
  have hκ : Continuous (regularizedDensity t Q lam a δ) :=
    continuous_const.mul ((EuclideanSpace.continuous_gaussianKernel _ _).comp continuous_neg)
  convert
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cexp ((inner ℝ δ p.1 : ℝ) * I)).mul
        (hκ.comp (continuous_snd.sub continuous_fst))).smul (continuous_const (y := M)) using 1
  funext p
  exact regularizedKernel_eq t Q lam a δ M p.1 p.2

/-- Every matrix entry of a regularised normal-form kernel has strict Gaussian decay in
the electric difference, uniformly in the two Fock indices. -/
theorem exists_norm_regularizedKernel_entry_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {t : ℝ} (ht : 0 < t) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (lam : ι → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ ι) (M : Matrix κ κ ℂ) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ (x y : EuclideanSpace ℝ ι) (i j : κ),
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (regularizedKernel t Q lam a δ (Matrix.toEuclideanCLM (𝕜 := ℂ) M) x y) i j‖ ≤
        C * Real.exp (-(ε * ∑ σ, (x σ - y σ) ^ 2)) := by
  obtain ⟨C, ε, hε, hC⟩ := exists_norm_regularizedDensity_le ht hQ lam a δ
  refine ⟨max C 0 * ∑ i, ∑ j, ‖M i j‖, ε, hε, fun x y i j ↦ ?_⟩
  have hM : ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ :=
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (M i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (M i j))
        (Finset.mem_univ i))
  have hsq : (∑ σ, (y - x) σ ^ 2) = ∑ σ, (x σ - y σ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro σ _
    change (y σ - x σ) ^ 2 = (x σ - y σ) ^ 2
    ring
  have hκ := (hC (y - x)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.exp_pos _).le)
  rw [hsq] at hκ
  simp only [regularizedKernel_eq, map_smul, StarAlgEquiv.symm_apply_apply,
    Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ (max C 0 * Real.exp (-(ε * ∑ σ, (x σ - y σ) ^ 2))) *
        ∑ i, ∑ j, ‖M i j‖ := mul_le_mul hκ hM (norm_nonneg _) (by positivity)
    _ = _ := by ring


/-- A finite family of regularised kernels has a common strict Gaussian majorant, including
an empty family. The majorant therefore applies to every finite normal-form presentation. -/
theorem exists_norm_sum_regularizedKernel_entry_le {κ J : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype J] {t : ℝ} (ht : 0 < t) {Q : J → Matrix ι ι ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : J → ι → ℂ) (a : J → ℂ)
    (δ : J → EuclideanSpace ℝ ι) (M : J → Matrix κ κ ℂ) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ (x y : EuclideanSpace ℝ ι) (i i' : κ),
      ‖∑ j, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (regularizedKernel t (Q j) (lam j) (a j) (δ j)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) x y) i i'‖ ≤
        C * Real.exp (-(ε * ∑ σ, (x σ - y σ) ^ 2)) := by
  classical
  choose C ε hε hC using fun j ↦
    exists_norm_regularizedKernel_entry_le ht (hQ j) (lam j) (a j) (δ j) (M j)
  have hlower (s : Finset J) : ∃ b : ℝ, 0 < b ∧ ∀ j ∈ s, b ≤ ε j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨b, hb, hle⟩ := ih
      refine ⟨min (ε j) b, lt_min (hε j) hb, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle k hk)
  obtain ⟨b, hb, hle⟩ := hlower Finset.univ
  refine ⟨∑ j, max (C j) 0, b, hb, fun x y i i' ↦ ?_⟩
  calc _ ≤ ∑ j, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (regularizedKernel t (Q j) (lam j) (a j) (δ j)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) x y) i i'‖ := norm_sum_le _ _
    _ ≤ ∑ j, max (C j) 0 * Real.exp (-(b * ∑ σ, (x σ - y σ) ^ 2)) := by
      refine Finset.sum_le_sum fun j _ ↦ (hC j x y i i').trans ?_
      apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (le_max_right _ _)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (hle j (Finset.mem_univ j)) (Finset.sum_nonneg fun σ _ ↦ sq_nonneg _)))
    _ = _ := (Finset.sum_mul ..).symm

end MeasureTheory.Lp
