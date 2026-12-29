/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoercive
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A gauge slice from a weak slice

Let `X : Λ → V` be the derivative of the gauge directions, `C : V → P` a curvature and
`Q : V → B` an averaging with weights `W ≥ 0`, as in
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`, and `N` a subspace of gauge functions. The
hypothesis `hP` of that lemma, **the slice**,

  `∀ A, ∃ μ ∈ N, ‖A - X μ‖²_Γ ≤ c_P (‖C (A - X μ)‖² + ∑ W ‖Q (A - X μ)‖²)`,

follows from a **weak slice** whose right-hand side is read at `A` itself and carries an error
`δ ‖A‖²_Γ`,

  `∀ A, ∃ μ ∈ N, ‖A - X μ‖²_Γ ≤ K (‖C A‖² + ∑ W ‖Q A‖²) + δ ‖A‖²_Γ`,

when the curvature and the averages see the gauge directions of `N` only up to small defects
(`‖C X μ‖² ≤ e ‖μ‖²_{Γ₂}`, `∑ W ‖Q X μ‖² ≤ e' ‖μ‖²_{Γ₂}`), `N` has a Poincaré inequality
`‖μ‖²_{Γ₂} ≤ c_N ‖X μ‖²_Γ`, and `8 K c_N (e + e') + δ ≤ 1/2`; then `c_P = 4 K`
(`exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`). The weak slice is applied at **the
`Γ`-minimal representative** `A₀ = A - X μ₀` of `A + X N`
(`exists_mem_forall_sum_mul_norm_sub_mulVec_sq_le`, the orthogonal projection after the scaling
`a ↦ (√Γ_v a_v)_v` into the Euclidean space), whose norm is at most that of every other
representative: the error `δ ‖A₀‖²_Γ` and the defects of the gauge direction `X μ₁` it uses are
then absorbed on the slice element `A₀ - X μ₁` itself.

In the application (the multiscale slice of the `1`-forms at a gauge field `U ≠ 1`, T. Bałaban,
CMP 99 (1985), 389, (3.21)–(3.26)), the weak slice is what the local gauges give: the errors of the
comparison with the flat slice are relative to the form `A`, not to the slice element.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {V Λ P B : Type*} [Fintype V] [Fintype Λ] [Fintype P]
  [Fintype B]

omit [Fintype V] in
/-- `‖a + b‖² ≤ 2 (‖a‖² + ‖b‖²)` in a weighted sum of squares. -/
theorem sum_mul_norm_add_sq_le {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b : I → 𝕜) :
    ∑ i, w i * ‖(a + b) i‖ ^ 2 ≤ 2 * (∑ i, w i * ‖a i‖ ^ 2 + ∑ i, w i * ‖b i‖ ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h : ‖a i + b i‖ ≤ ‖a i‖ + ‖b i‖ := norm_add_le _ _
  have h2 : ‖a i + b i‖ ^ 2 ≤ 2 * (‖a i‖ ^ 2 + ‖b i‖ ^ 2) := by
    nlinarith [norm_nonneg (a i + b i), norm_nonneg (a i), norm_nonneg (b i),
      sq_nonneg (‖a i‖ - ‖b i‖)]
  have := mul_le_mul_of_nonneg_left h2 (hw i)
  rw [Pi.add_apply]
  linarith

/-- **The `Γ`-minimal representative**: for a subspace `N` of gauge functions and weights
`Γ ≥ 0`, some `μ₀ ∈ N` minimises `μ ↦ ∑_v Γ_v ‖(A - X μ)_v‖²` over `N` (the orthogonal projection
of `(√Γ_v A_v)_v` onto the scaled image of `N`, `exists_norm_eq_iInf_of_complete_subspace`). -/
theorem exists_mem_forall_sum_mul_norm_sub_mulVec_sq_le (X : Matrix V Λ 𝕜) (Γ : V → ℝ)
    (hΓ : ∀ v, 0 ≤ Γ v) (N : Submodule 𝕜 (Λ → 𝕜)) (A : V → 𝕜) :
    ∃ μ₀ ∈ N, ∀ μ ∈ N,
      ∑ v, Γ v * ‖(A - X *ᵥ μ₀) v‖ ^ 2 ≤ ∑ v, Γ v * ‖(A - X *ᵥ μ) v‖ ^ 2 := by
  classical
  let S : (V → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 V :=
    { toFun := fun a ↦ WithLp.toLp 2 fun v ↦ ((Real.sqrt (Γ v) : ℝ) : 𝕜) * a v
      map_add' := fun a b ↦ by
        ext v
        simp only [Pi.add_apply, PiLp.add_apply, mul_add]
      map_smul' := fun c a ↦ by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
        ring }
  have hnorm : ∀ a : V → 𝕜, ‖S a‖ ^ 2 = ∑ v, Γ v * ‖a v‖ ^ 2 := by
    intro a
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun v _ ↦ ?_
    have hS : S a v = ((Real.sqrt (Γ v) : ℝ) : 𝕜) * a v := rfl
    rw [hS, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt (hΓ v)]
  set K : Submodule 𝕜 (EuclideanSpace 𝕜 V) := (N.map (Matrix.mulVecLin X)).map S with hK
  obtain ⟨u, hu, hmin⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace K
    (Submodule.isComplete_of_finiteDimensional K) (S A)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨μ₀, hμ₀, rfl⟩ := Submodule.mem_map.1 hy
  refine ⟨μ₀, hμ₀, fun μ hμ ↦ ?_⟩
  have hmem : S (X *ᵥ μ) ∈ K :=
    Submodule.mem_map.2 ⟨X *ᵥ μ, Submodule.mem_map.2 ⟨μ, hμ, rfl⟩, rfl⟩
  have hle : ‖S A - S (Matrix.mulVecLin X μ₀)‖ ≤ ‖S A - S (X *ᵥ μ)‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩
      (⟨S (X *ᵥ μ), hmem⟩ : (K : Set (EuclideanSpace 𝕜 V)))
  rw [Matrix.mulVecLin_apply, ← map_sub, ← map_sub] at hle
  rw [← hnorm, ← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **A gauge slice from a weak slice**: if every `A` is, up to a gauge direction of `N`, within
`K (‖C A‖² + ∑ W ‖Q A‖²) + δ ‖A‖²_Γ` of the slice, the curvature and the averages see the gauge
directions of `N` up to the defects `e`, `e'` in the norm `Γ₂`, `N` has the Poincaré inequality
`‖μ‖²_{Γ₂} ≤ c_N ‖X μ‖²_Γ`, and `8 K c_N (e + e') + δ ≤ 1/2`, then every `A` has a slice element
`A - X μ`, `μ ∈ N`, with `‖A - X μ‖²_Γ ≤ 4 K (‖C (A - X μ)‖² + ∑ W ‖Q (A - X μ)‖²)`: the
hypothesis `hP` of `sum_mul_norm_sq_le_gaugeFixed_of_defect` with `c_P = 4 K`. -/
theorem exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak (X : Matrix V Λ 𝕜) (C : Matrix P V 𝕜)
    (Q : Matrix B V 𝕜) (W : B → ℝ) (hW : ∀ b, 0 ≤ W b) (Γ : V → ℝ) (hΓ : ∀ v, 0 ≤ Γ v)
    (Γ₂ : Λ → ℝ) (N : Submodule 𝕜 (Λ → 𝕜)) {K δ cN e e' : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hcN : 0 ≤ cN) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hweak : ∀ A, ∃ μ ∈ N, ∑ v, Γ v * ‖(A - X *ᵥ μ) v‖ ^ 2 ≤
      K * (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2) +
        δ * ∑ v, Γ v * ‖A v‖ ^ 2)
    (hpoinc : ∀ μ ∈ N, ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ cN * ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2)
    (hQX : ∀ μ ∈ N, ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤ e' * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hCX : ∀ μ ∈ N, ∑ p, ‖(C *ᵥ (X *ᵥ μ)) p‖ ^ 2 ≤ e * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hsmall : 8 * K * cN * (e + e') + δ ≤ 1 / 2) (A : V → 𝕜) :
    ∃ μ ∈ N, ∑ v, Γ v * ‖(A - X *ᵥ μ) v‖ ^ 2 ≤
      4 * K * (∑ p, ‖(C *ᵥ (A - X *ᵥ μ)) p‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ (A - X *ᵥ μ)) b‖ ^ 2) := by
  obtain ⟨μ₀, hμ₀, hmin⟩ := exists_mem_forall_sum_mul_norm_sub_mulVec_sq_le X Γ hΓ N A
  obtain ⟨μ₁, hμ₁, hw⟩ := hweak (A - X *ᵥ μ₀)
  refine ⟨μ₀ + μ₁, N.add_mem hμ₀ hμ₁, ?_⟩
  set A₀ := A - X *ᵥ μ₀ with hA₀
  set s := A₀ - X *ᵥ μ₁ with hs
  have hss : A - X *ᵥ (μ₀ + μ₁) = s := by
    rw [hs, hA₀, mulVec_add]
    abel
  rw [hss]
  set G : (V → 𝕜) → ℝ := fun a ↦ ∑ v, Γ v * ‖a v‖ ^ 2 with hG
  set c : (V → 𝕜) → ℝ := fun a ↦ ∑ p, ‖(C *ᵥ a) p‖ ^ 2 with hc
  set q : (V → 𝕜) → ℝ := fun a ↦ ∑ b, W b * ‖(Q *ᵥ a) b‖ ^ 2 with hq
  set m := ∑ x, Γ₂ x * ‖μ₁ x‖ ^ 2 with hm
  have hGs : 0 ≤ G s := sum_nonneg fun v _ ↦ mul_nonneg (hΓ v) (sq_nonneg _)
  have hcs : 0 ≤ c s := sum_nonneg fun p _ ↦ sq_nonneg _
  have hqs : 0 ≤ q s := sum_nonneg fun b _ ↦ mul_nonneg (hW b) (sq_nonneg _)
  -- the minimal representative
  have h1 : G A₀ ≤ G s := by
    have := hmin (μ₀ + μ₁) (N.add_mem hμ₀ hμ₁)
    rwa [hss] at this
  have hsplit : A₀ = s + X *ᵥ μ₁ := by rw [hs]; abel
  have hXs : X *ᵥ μ₁ = A₀ + -s := by rw [hs]; abel
  -- the gauge direction `X μ₁` and its parameter
  have hGX : G (X *ᵥ μ₁) ≤ 4 * G s := by
    have h := sum_mul_norm_add_sq_le hΓ A₀ (-s)
    simp only [Pi.neg_apply, norm_neg] at h
    have e1 : G (X *ᵥ μ₁) = ∑ v, Γ v * ‖(A₀ + -s) v‖ ^ 2 := by rw [hG, hXs]
    rw [e1]
    have e2 : G A₀ = ∑ v, Γ v * ‖A₀ v‖ ^ 2 := rfl
    have e3 : G s = ∑ v, Γ v * ‖s v‖ ^ 2 := rfl
    linarith
  have hmX : m ≤ 4 * cN * G s := by
    have h := hpoinc μ₁ hμ₁
    have : cN * G (X *ᵥ μ₁) ≤ cN * (4 * G s) := mul_le_mul_of_nonneg_left hGX hcN
    have e1 : G (X *ᵥ μ₁) = ∑ v, Γ v * ‖(X *ᵥ μ₁) v‖ ^ 2 := rfl
    rw [← e1] at h
    linarith
  -- the curvature and the averages of `A₀`
  have hcA : c A₀ ≤ 2 * c s + 2 * (e * m) := by
    have h := sum_mul_norm_add_sq_le (w := fun _ : P ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (C *ᵥ s) (C *ᵥ (X *ᵥ μ₁))
    simp only [one_mul] at h
    have e1 : c A₀ = ∑ p, ‖(C *ᵥ s + C *ᵥ (X *ᵥ μ₁)) p‖ ^ 2 := by
      rw [hc]; dsimp only; rw [hsplit, mulVec_add]
    have h2 := hCX μ₁ hμ₁
    rw [e1]
    have e2 : c s = ∑ p, ‖(C *ᵥ s) p‖ ^ 2 := rfl
    linarith
  have hqA : q A₀ ≤ 2 * q s + 2 * (e' * m) := by
    have h := sum_mul_norm_add_sq_le hW (Q *ᵥ s) (Q *ᵥ (X *ᵥ μ₁))
    have e1 : q A₀ = ∑ b, W b * ‖(Q *ᵥ s + Q *ᵥ (X *ᵥ μ₁)) b‖ ^ 2 := by
      rw [hq]; dsimp only; rw [hsplit, mulVec_add]
    have h2 := hQX μ₁ hμ₁
    rw [e1]
    have e2 : q s = ∑ b, W b * ‖(Q *ᵥ s) b‖ ^ 2 := rfl
    linarith
  -- the weak slice at `A₀`
  have hw' : G s ≤ K * (c A₀ + q A₀) + δ * G A₀ := hw
  have h3 : K * (c A₀ + q A₀) ≤ 2 * K * (c s + q s) + 2 * K * (e + e') * m := by
    have := mul_le_mul_of_nonneg_left (add_le_add hcA hqA) hK
    nlinarith
  have h4 : 2 * K * (e + e') * m ≤ 8 * K * cN * (e + e') * G s := by
    have hKe : 0 ≤ 2 * K * (e + e') := by positivity
    have := mul_le_mul_of_nonneg_left hmX hKe
    nlinarith
  have h5 : δ * G A₀ ≤ δ * G s := mul_le_mul_of_nonneg_left h1 hδ
  have h6 : (8 * K * cN * (e + e') + δ) * G s ≤ 1 / 2 * G s :=
    mul_le_mul_of_nonneg_right hsmall hGs
  have h7 : G s ≤ 2 * K * (c s + q s) + (8 * K * cN * (e + e') + δ) * G s := by
    nlinarith
  have h8 : G s ≤ 4 * K * (c s + q s) := by nlinarith
  exact h8

end Matrix
