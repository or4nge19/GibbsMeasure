/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.TorusHeatKernel
public import GibbsMeasure.Model.LatticeGauge.TruncatedHeatKernel

/-!
# Domination of the covariant Dirichlet heat semigroup by the flat heat kernel

On a finite additive group `X` with unit steps `e : ι → X`, let `U` be a gauge field with values in
the unitaries of `𝔼 →L[ℂ] 𝔼`, `𝔼 = EuclideanSpace ℂ κ`, `D` the covariant difference matrix
(`covariantDiffMatrix`) and `S` a set of sites. With `P = diag 1_S`, the Dirichlet covariant
Laplacian `P Dᴴ D P` generates a heat semigroup whose kernel is dominated, pointwise in the fibre
norm, by the kernel of the flat heat semigroup `exp (-t Δ)` on all of `X`:

* `norm_euclideanField_exp_smul_mulVec_le_of_pow`: if the powers of a matrix `M` on `Y × κ` are
  dominated at `y` by the powers of a real operator `A` on `Y → ℝ` applied to `f`, then
  `‖(exp (t M) v)(y)‖ ≤ (exp (t A) f)(y)` for `t ≥ 0` (the exponential series of the matrix,
  `Matrix.exp_series_hasSum_exp'`, term by term);
* `norm_euclideanField_dirichlet_neighbourSum_mulVec_le`: `2 d - P Dᴴ D P` maps fields supported in
  `S` to fields supported in `S`, and is dominated by the flat neighbour sum: at a site of `S` it
  is the sum of the `2 d` transported neighbours
  (`euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec`), each an isometry;
* `norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_le`: for a field `v` supported in
  `S` and `t ≥ 0`, `‖(exp (-t P Dᴴ D P) v)(y)‖ ≤ (exp (-t Δ) ‖v‖)(y)`, `Δ` the flat Laplacian at
  unit spacing (`exp (-t P Dᴴ D P) = e^{-2 d t} exp (t (2 d - P Dᴴ D P))`, `Δ = 2 d - S`);
* on the torus `(ℤ/n)^ι`, `norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le`:
  the heat kernel of the Dirichlet covariant Laplacian from a site `x ∈ S` is bounded by the torus
  heat kernel, `‖(exp (-t P Dᴴ D P) δ_x c)(y)‖ ≤ K_t(x - y) ‖c‖` (`torusHeatKernel`,
  `LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply`), and
  `norm_euclideanField_exp_neg_dirichlet_covariantLaplacian_single_le_pow` gives
  `≤ (5 (t + 1)^{-1/2})^d ‖c‖` for `t ≤ n²` (`torusHeatKernel_le_pow`);
  `sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le`: the weighted `L²` bound
  `∑_y e^{s |y - x|} ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖² ≤ (5 (t + 1)^{-1/2})^d M_s(t) ‖c‖²` with the
  exponential moment `M_s(t) = (2 exp (t (e^s + e^{-s} - 2)))^d` of the torus kernel
  (`sum_torusHeatKernel_mul_exp_torusDist_le`, and the symmetry `torusHeatKernel_neg`).

No smallness or regularity of the connection is assumed, and the bounds do not depend on the fibre
dimension: the transports are isometries of the fibre. Loops and repeated neighbours on small tori
are counted with their multiplicities, as in the neighbour sum.
-/

@[expose] public section

open Finset Matrix

/-- **Symmetry of the cycle heat kernel**: `P_τ(-a) = P_τ(a)` (`latticeHeatKernel_neg` on the
classes modulo `n`). -/
theorem cycleHeatKernel_neg {n : ℕ} (τ : ℝ) (a : ZMod n) :
    cycleHeatKernel n τ (-a) = cycleHeatKernel n τ a := by
  unfold cycleHeatKernel
  let e : ((↑) : ℤ → ZMod n) ⁻¹' {a} ≃ ((↑) : ℤ → ZMod n) ⁻¹' {-a} :=
    { toFun := fun k ↦ ⟨-k.1, by
        have hk := k.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk ⊢
        rw [Int.cast_neg, hk]⟩
      invFun := fun k ↦ ⟨-k.1, by
        have hk := k.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk ⊢
        rw [Int.cast_neg, hk, neg_neg]⟩
      left_inv := fun k ↦ Subtype.ext (neg_neg k.1)
      right_inv := fun k ↦ Subtype.ext (neg_neg k.1) }
  rw [← e.tsum_eq]
  exact tsum_congr fun k ↦ latticeHeatKernel_neg τ k.1

/-- **Symmetry of the torus heat kernel**: `K_τ(-z) = K_τ(z)`. -/
theorem torusHeatKernel_neg {ι : Type*} [Fintype ι] {n : ℕ} (τ : ℝ) (z : ι → ZMod n) :
    torusHeatKernel n τ (-z) = torusHeatKernel n τ z := by
  unfold torusHeatKernel
  exact Finset.prod_congr rfl fun ν _ ↦ cycleHeatKernel_neg τ (z ν)

namespace LatticeGauge.Multiscale

/-- **Domination of a matrix exponential by its powers**: for a matrix `M` on `Y × κ`, a real
operator `A` on `Y → ℝ`, `f : Y → ℝ` and a site `y`, if `‖(M^m v)(y)‖ ≤ (A^m f)(y)` for every
`m`, then `‖(exp (t M) v)(y)‖ ≤ (exp (t A) f)(y)` for every `t ≥ 0`. Proof: both exponential series
converge (`Matrix.exp_series_hasSum_exp'`, `NormedSpace.exp_series_hasSum_exp'`), and the reading
`N ↦ (N v)(y)` is linear and continuous, so the term-by-term bound passes to the sums
(`HasSum.norm_le_of_bounded`). -/
theorem norm_euclideanField_exp_smul_mulVec_le_of_pow {Y κ : Type*} [Fintype Y]
    [DecidableEq Y] [Fintype κ] [DecidableEq κ] (M : Matrix (Y × κ) (Y × κ) ℂ)
    (A : (Y → ℝ) →L[ℝ] (Y → ℝ)) {t : ℝ} (ht : 0 ≤ t) (v : Y × κ → ℂ) (f : Y → ℝ) (y : Y)
    (hpow : ∀ m : ℕ, ‖euclideanField ((M ^ m) *ᵥ v) y‖ ≤ (A ^ m) f y) :
    ‖euclideanField (NormedSpace.exp (t • M) *ᵥ v) y‖ ≤ NormedSpace.exp (t • A) f y := by
  have hA := (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ (Y → ℝ) f)).mapL
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ ℝ) y))
  let Φ : Matrix (Y × κ) (Y × κ) ℂ →ₗ[ℝ] EuclideanSpace ℂ κ :=
    { toFun := fun N ↦ euclideanField (N *ᵥ v) y
      map_add' := fun N N' ↦ by
        ext i
        simp [euclideanField, Matrix.add_mulVec]
      map_smul' := fun c N ↦ by
        ext i
        simp [euclideanField, Matrix.smul_mulVec] }
  have hM := (Matrix.exp_series_hasSum_exp' (t • M)).map Φ Φ.continuous_of_finiteDimensional
  refine hM.norm_le_of_bounded hA fun m ↦ ?_
  have hc : 0 ≤ (m.factorial⁻¹ : ℝ) * t ^ m := by positivity
  have hL : Φ ((m.factorial⁻¹ : ℚ) • (t • M) ^ m) =
      ((m.factorial⁻¹ : ℝ) * t ^ m) • euclideanField ((M ^ m) *ᵥ v) y := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, smul_pow, smul_smul, map_smul]
    push_cast
    rfl
  have hR : (((m.factorial⁻¹ : ℝ) • (t • A) ^ m) f) y =
      ((m.factorial⁻¹ : ℝ) * t ^ m) * (A ^ m) f y := by
    rw [smul_pow, smul_smul]
    rfl
  change ‖Φ ((m.factorial⁻¹ : ℚ) • (t • M) ^ m)‖ ≤ (((m.factorial⁻¹ : ℝ) • (t • A) ^ m) f) y
  rw [hL, hR, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hpow m) hc

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The Dirichlet transported shift is dominated by the flat neighbour sum**: with `P = diag 1_S`
and `H = Dᴴ D`, if `w` is supported in `S` and `‖w(z)‖ ≤ g(z)` for every `z`, then
`(2 d - P H P) w` is supported in `S` and `‖((2 d - P H P) w)(z)‖ ≤ ∑_μ (g(z + e μ) + g(z - e μ))`
for every `z`: at `z ∈ S` the vector is `∑_μ (U(z, μ) w(z + e μ) + U(z - e μ, μ)⋆ w(z - e μ))`
(`euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec`), a sum of isometric images.
Repeated neighbours and loops are counted with their multiplicities. -/
theorem norm_euclideanField_dirichlet_neighbourSum_mulVec_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) (w : X × κ → ℂ) (g : X → ℝ)
    (hw : ∀ p, p.1 ∉ S → w p = 0) (hg : ∀ z, ‖euclideanField w z‖ ≤ g z) :
    (∀ p, p.1 ∉ S → (((2 * Fintype.card ι : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ) -
        diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *
          diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)) *ᵥ w) p = 0) ∧
      ∀ z, ‖euclideanField (((2 * Fintype.card ι : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ) -
        diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *
          diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)) *ᵥ w) z‖ ≤
        LatticeResolvent.neighbourSumCLM ℝ e g z := by
  set P : Matrix (X × κ) (X × κ) ℂ := diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)
    with hP
  set H := (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U
    with hH
  have hPu : ∀ (u : X × κ → ℂ) z, euclideanField (P *ᵥ u) z =
      if z ∈ S then euclideanField u z else 0 := by
    intro u z
    ext i
    by_cases hz : z ∈ S <;> simp [euclideanField, hP, mulVec_diagonal, hz]
  have hPw : P *ᵥ w = w := by
    funext p
    rw [hP, mulVec_diagonal]
    by_cases hp : p.1 ∈ S
    · simp [hp]
    · simp [hp, hw p hp]
  have hwz : ∀ z, z ∉ S → euclideanField w z = 0 := fun z hz ↦ by
    ext i
    simp [euclideanField, hw (z, i) hz]
  have hlin : ∀ (a b : X × κ → ℂ) (c : ℝ) z,
      euclideanField (c • a - b) z = c • euclideanField a z - euclideanField b z := by
    intro a b c z
    ext i
    simp [euclideanField]
  have hMw : ∀ z, euclideanField (((2 * Fintype.card ι : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ) -
      P * H * P) *ᵥ w) z = (2 * Fintype.card ι : ℝ) • euclideanField w z -
        (if z ∈ S then euclideanField (H *ᵥ w) z else 0) := by
    intro z
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hPw, Matrix.smul_mulVec, one_mulVec, hlin,
      hPu]
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ (norm_nonneg _).trans (hg z)
  have hA : ∀ z, LatticeResolvent.neighbourSumCLM ℝ e g z =
      ∑ μ, (g (z + e μ) + g (z + -e μ)) := by
    intro z
    simp [LatticeResolvent.neighbourSumCLM, LatticeResolvent.translateCLM_apply]
  refine ⟨fun p hp ↦ ?_, fun z ↦ ?_⟩
  · have h1 := congrArg (fun φ : 𝔼 ↦ φ p.2) (hMw p.1)
    simp only [hp, ite_false, hwz p.1 hp, smul_zero, sub_zero] at h1
    simpa [euclideanField] using h1
  · rw [hA]
    by_cases hz : z ∈ S
    · rw [hMw]
      simp only [hz, ↓reduceIte]
      rw [hH, euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec]
      have hid : (2 * Fintype.card ι : ℝ) • euclideanField w z - ∑ μ, (2 • euclideanField w z -
          (U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (z + e μ)) -
          star (U ⟨z - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (z - e μ))) =
          ∑ μ, ((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (z + e μ)) +
            star (U ⟨z - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (z - e μ))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        push_cast
        module
      rw [hid]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Unitary.norm_map]
        exact hg _
      · rw [← Unitary.coe_star, Unitary.norm_map, sub_eq_add_neg]
        exact hg _
    · rw [hMw]
      simp only [hz, ↓reduceIte, hwz z hz, smul_zero, sub_zero, norm_zero]
      exact Finset.sum_nonneg fun μ _ ↦ add_nonneg (hg0 _) (hg0 _)

/-- **Domination of the Dirichlet covariant heat semigroup**: for a field `v` supported in `S` and
`t ≥ 0`, `‖(exp (-t P Dᴴ D P) v)(y)‖ ≤ (exp (-t Δ) ‖v‖)(y)` at every site `y`, `P = diag 1_S`,
`Δ` the flat Laplacian at unit spacing on `X → ℝ`, `‖v‖` the field of fibre norms. Proof:
`-t P H P = -2 d t + t (2 d - P H P)`, so `exp (-t P H P) = e^{-2 d t} exp (t (2 d - P H P))`, and
`exp (-t Δ) = e^{-2 d t} exp (t S)`, `S` the neighbour sum; the powers of `2 d - P H P` preserve
the support in `S` and are dominated by the powers of `S`
(`norm_euclideanField_dirichlet_neighbourSum_mulVec_le`), so
`norm_euclideanField_exp_smul_mulVec_le_of_pow` applies. No assumption on `U` or `S`. -/
theorem norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) {t : ℝ} (ht : 0 ≤ t)
    (v : X × κ → ℂ) (hv : ∀ p, p.1 ∉ S → v p = 0) (y : X) :
    ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *
          diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v) y‖ ≤
      NormedSpace.exp ((-t) • LatticeResolvent.latticeLaplacianCLM ℝ e 1)
        (fun z ↦ ‖euclideanField v z‖) y := by
  set P : Matrix (X × κ) (X × κ) ℂ := diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)
    with hP
  set H := (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U
    with hH
  set M : Matrix (X × κ) (X × κ) ℂ :=
    (2 * Fintype.card ι : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ) - P * H * P with hM
  set A := LatticeResolvent.neighbourSumCLM ℝ e with hAdef
  set f : X → ℝ := fun z ↦ ‖euclideanField v z‖ with hf
  have hpow : ∀ m : ℕ, (∀ p, p.1 ∉ S → ((M ^ m) *ᵥ v) p = 0) ∧
      ∀ z, ‖euclideanField ((M ^ m) *ᵥ v) z‖ ≤ (A ^ m) f z := by
    intro m
    induction m with
    | zero => exact ⟨fun p hp ↦ by simp [hv p hp], fun z ↦ by simp [hf]⟩
    | succ m ih =>
      have h := norm_euclideanField_dirichlet_neighbourSum_mulVec_le e U S _ _ ih.1 ih.2
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨h.1, h.2⟩
  have hdom := norm_euclideanField_exp_smul_mulVec_le_of_pow M A ht v f y fun m ↦ (hpow m).2 y
  have hdiag : ∀ c : ℝ, c • (1 : Matrix (X × κ) (X × κ) ℂ) = diagonal fun _ ↦ (c : ℂ) := by
    intro c
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hexp1 : ∀ c : ℝ, NormedSpace.exp (c • (1 : Matrix (X × κ) (X × κ) ℂ)) =
      Real.exp c • (1 : Matrix (X × κ) (X × κ) ℂ) := by
    intro c
    rw [hdiag, hdiag, exp_diagonal, Pi.exp_def]
    congr 1
    funext p
    simp only [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  have hsplit : (-t) • (P * H * P) =
      ((-t) * (2 * Fintype.card ι) : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ) + t • M := by
    rw [hM]
    module
  have hcomm : Commute (((-t) * (2 * Fintype.card ι) : ℝ) • (1 : Matrix (X × κ) (X × κ) ℂ))
      (t • M) := (Commute.one_left _).smul_left _
  have hsm : ∀ (c : ℝ) (a : X × κ → ℂ), euclideanField (c • a) y = c • euclideanField a y := by
    intro c a
    ext i
    simp [euclideanField]
  have hL : (-t) • LatticeResolvent.latticeLaplacianCLM ℝ e 1 =
      ((-t) * (2 * Fintype.card ι) : ℝ) • (1 : (X → ℝ) →L[ℝ] (X → ℝ)) + t • A := by
    rw [LatticeResolvent.latticeLaplacianCLM, hAdef, ← ContinuousLinearMap.one_def]
    simp only [one_pow, inv_one, one_smul]
    module
  have hcommA : Commute (((-t) * (2 * Fintype.card ι) : ℝ) • (1 : (X → ℝ) →L[ℝ] (X → ℝ)))
      (t • A) := (Commute.one_left _).smul_left _
  have hexpA : ∀ c : ℝ, NormedSpace.exp (c • (1 : (X → ℝ) →L[ℝ] (X → ℝ))) =
      Real.exp c • (1 : (X → ℝ) →L[ℝ] (X → ℝ)) := by
    intro c
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ),
      Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  let +nondep : NormedAlgebra ℚ ((X → ℝ) →L[ℝ] (X → ℝ)) := .restrictScalars ℚ ℝ _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, smul_one_mul, Matrix.smul_mulVec, hsm,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hL,
    NormedSpace.exp_add_of_commute hcommA, hexpA, smul_one_mul]
  exact mul_le_mul_of_nonneg_left hdom (Real.exp_pos _).le

/-- **The Dirichlet covariant heat kernel is dominated by the torus heat kernel**: on `(ℤ/n)^ι`,
for `x ∈ S`, a colour vector `c` and `t ≥ 0`, the heat semigroup of `P Dᴴ D P` applied to the
field `δ_x c` satisfies `‖(exp (-t P Dᴴ D P) δ_x c)(y)‖ ≤ K_t(x - y) ‖c‖` at every site `y`, with
the torus heat kernel `K_t = torusHeatKernel n t`, for every unitary gauge field `U` and every
`S`. -/
theorem norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le [DecidableEq ι]
    {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {t : ℝ} (ht : 0 ≤ t) {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ)
    (y : ι → ZMod n) :
    ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ≤
      torusHeatKernel n t (x - y) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
  have hv : ∀ p : (ι → ZMod n) × κ, p.1 ∉ S → (if p.1 = x then c p.2 else 0) = 0 :=
    fun p hp ↦ ite_eq_right_iff.2 fun h ↦ (hp (h ▸ hx)).elim
  refine (norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_le
    (Pi.single · 1 : ι → ι → ZMod n) U S ht _ hv y).trans_eq ?_
  have hf : (fun z ↦ ‖euclideanField (fun p : (ι → ZMod n) × κ ↦
      if p.1 = x then c p.2 else 0) z‖) = ‖(WithLp.toLp 2 c : 𝔼)‖ • Pi.single x (1 : ℝ) := by
    funext z
    by_cases hz : z = x
    · subst hz
      have h1 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = z then c p.2 else 0) z =
          WithLp.toLp 2 c := by
        ext i
        simp [euclideanField]
      simp [h1]
    · have h1 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) z = 0 := by
        ext i
        simp [euclideanField, hz]
      simp [h1, Pi.single_eq_of_ne hz]
  rw [hf, map_smul, Pi.smul_apply, smul_eq_mul,
    LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply, one_pow, inv_one, mul_one,
    mul_comm]

/-- **The scalar sup bound for the Dirichlet covariant heat kernel**: for `0 ≤ t ≤ n²`, under the
hypotheses of `norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le`,
`‖(exp (-t P Dᴴ D P) δ_x c)(y)‖ ≤ (5 (t + 1)^{-1/2})^d ‖c‖` (`torusHeatKernel_le_pow`). -/
theorem norm_euclideanField_exp_neg_dirichlet_covariantLaplacian_single_le_pow
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) (y : ι → ZMod n) :
    ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ≤
      (5 * (√(t + 1))⁻¹) ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ :=
  (norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le U S ht hx c y).trans
    (mul_le_mul_of_nonneg_right (torusHeatKernel_le_pow ht htn _) (norm_nonneg _))

/-- **The domination is beyond the contraction bound**: at `t = 99` on a torus of side `n ≥ 10`,
for every unitary gauge field `U` (curved or not), every set `S ∋ x` and every colour vector `c`,
the Dirichlet covariant heat kernel from `x` is at most `‖c‖ / 2` at every site; a bound by the
norm of the initial field, as for a contraction, would only give `‖c‖`. -/
example [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n] (hn : 10 ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset (ι → ZMod n))
    {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ) (y : ι → ZMod n) :
    ‖euclideanField (NormedSpace.exp ((-99 : ℝ) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ≤ 2⁻¹ * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  refine (norm_euclideanField_exp_neg_dirichlet_covariantLaplacian_single_le_pow U S
    (t := 99) (by norm_num) (by nlinarith only [hn']) hx c y).trans ?_
  have h100 : √((99 : ℝ) + 1) = 10 := by
    rw [show (99 : ℝ) + 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h100, show (5 : ℝ) * 10⁻¹ = 2⁻¹ by norm_num]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact pow_le_of_le_one (by norm_num) (by norm_num) Fintype.card_pos.ne'

/-- **The weighted `L²` bound of the Dirichlet covariant heat kernel**: for `0 ≤ t ≤ n²`, `s ≥ 0`,
`x ∈ S` and a colour vector `c`,
`∑_y e^{s |y - x|} ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖² ≤ (5 (t + 1)^{-1/2})^d M_s(t) ‖c‖²`, with
`M_s(t) = (2 exp (t (e^s + e^{-s} - 2)))^d` and `|y - x| = torusDist x y`: square the domination
(`norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le`), bound one kernel factor
by its supremum (`torusHeatKernel_le_pow`) and sum the other against the exponential weight
(`sum_torusHeatKernel_mul_exp_torusDist_le`). For every unitary gauge field `U` and every `S`. -/
theorem sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ y, Real.exp (s * torusDist x y) * ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ^ 2 ≤
      (5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
        (2 * Real.exp (t * (Real.exp s + Real.exp (-s) - 2))) ^ Fintype.card ι *
          ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
  set K : (ι → ZMod n) → ℝ := fun y ↦ torusHeatKernel n t (y - x) with hK
  have hK0 : ∀ y, 0 ≤ K y := fun y ↦ torusHeatKernel_nonneg ht _
  have hKsup : ∀ y, K y ≤ (5 * (√(t + 1))⁻¹) ^ Fintype.card ι := fun y ↦
    torusHeatKernel_le_pow ht htn _
  have hp : ∀ y, ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ≤ K y * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    intro y
    have h := norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le U S ht hx c y
    rwa [← neg_sub, torusHeatKernel_neg] at h
  have hmom := sum_torusHeatKernel_mul_exp_torusDist_le (n := n) (ι := ι) ht hs x
  set B := (5 * (√(t + 1))⁻¹) ^ Fintype.card ι with hB
  have hB0 : 0 ≤ B := by positivity
  set N := ‖(WithLp.toLp 2 c : 𝔼)‖ with hN
  calc _ ≤ ∑ y, Real.exp (s * torusDist x y) * (B * (K y * N ^ 2)) := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 := hp y
        have h2 : (K y * N) ^ 2 ≤ B * (K y * N ^ 2) := by
          rw [mul_pow, sq (K y)]
          have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
          calc K y * K y * N ^ 2 ≤ B * K y * N ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKsup y) (hK0 y)) hN2
            _ = B * (K y * N ^ 2) := by ring
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    _ = B * N ^ 2 * ∑ y, K y * Real.exp (s * torusDist x y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ B * N ^ 2 * (2 * Real.exp (t * (Real.exp s + Real.exp (-s) - 2))) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = _ := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_exp_smul_mulVec_le_of_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_exp_smul_mulVec_le_of_pow

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_dirichlet_neighbourSum_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_dirichlet_neighbourSum_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_exp_neg_dirichlet_covariantLaplacian_single_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_exp_neg_dirichlet_covariantLaplacian_single_le_pow

/-- info:
'cycleHeatKernel_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  cycleHeatKernel_neg

/-- info:
'torusHeatKernel_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  torusHeatKernel_neg

/-- info:
'LatticeGauge.Multiscale.sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le
