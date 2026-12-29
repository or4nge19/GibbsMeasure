/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FourierEmbedding

/-!
# Sampled multiplications in the common Fourier space

[QED3], proof of `prop:response-fourth`, *The sampled vertices*: a multiplication operator
`D_φ = diag φ(x)` on the chamber torus `(ℤ/N)^(n+1)` (acting on every label `(g, α)`), carried to
the common Fourier space `ℋ_R` by the embedding `ι` (`AffineSignedPerm.fourierEmbedding`), has the
matrix elements of a discrete Fourier coefficient of `φ`:

* `ofLp_adjoint_fourierEmbedding_single`: `ι* (δ_{k(P)} ⊗ w)` is the plane wave
  `N^{-(n+1)/2} e_P(x) w(g, α)`;
* `inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single`:
  `⟪δ_{k(P)} ⊗ v, ι D_φ ι* (δ_{k(P')} ⊗ w)⟫ = N^{-(n+1)} (∑_x \bar e_P(x) e_{P'}(x) φ(x)) ⟪v, w⟫`,
  the Riemann sum "with weights `η³/48`" of the source (here sites and labels carry the counting
  measure and `ι` carries `N^{-(n+1)/2}`, see `AffineSignedPerm.fourierEmbedding`);
* `adjoint_fourierEmbedding_comp_diagonal_comp_adjoint` (`(ι D_φ ι*)* = ι D_{\bar φ} ι*`) and
  `fourierEmbedding_comp_diagonal_comp_adjoint_comp` (`(ι D_ψ ι*)(ι D_φ ι*) = ι D_{ψφ} ι*`);
* `norm_fourierEmbedding_comp_diagonal_comp_adjoint_single_sq`: "the squared norm of the sampled
  product with `u`", `‖ι D_φ ι* (δ_{k(P)} ⊗ w)‖² = N^{-(n+1)} (∑_x |φ(x)|²) ‖w‖²`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16014–16017.
-/

@[expose] public section

open Finset Matrix ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **`ι*` of a single momentum is a plane wave**:
`(ι* (δ_{k(P)} ⊗ w))((x, g), α) = N^{-(n+1)/2} e_P(x) w((∗, g), α)`. -/
theorem ofLp_adjoint_fourierEmbedding_single {N : ℕ} [NeZero N] (P : Fin (n + 1) → ZMod N)
    (w : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s))
    (c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (adjoint (fourierEmbedding (n := n) (s := s) N)
        (lp.single 2 (fun μ ↦ antiperiodicRep N (P μ)) w)).ofLp c =
      ((Real.sqrt ((N : ℝ) ^ (n + 1)))⁻¹ : ℂ) * ZMod.torusChar N P c.1.1 *
        w.ofLp (((), c.1.2), c.2) := by
  rw [ofLp_adjoint_fourierEmbedding_apply]
  simp only [mulVec, dotProduct]
  refine (Fintype.sum_eq_single ((((), c.1.2), c.2), P) fun r hr ↦ ?_).trans ?_
  · by_cases hP : r.2 = P
    · have h : ¬(c.1.2 = r.1.1.2 ∧ c.2 = r.1.2) := fun h ↦ hr (by
        obtain ⟨⟨⟨u, g⟩, α⟩, P'⟩ := r
        simp only at h hP
        rw [h.1, h.2, hP])
      simp [conjTranspose_apply, cellBlochMatrix, blochMatrix, h]
    · rw [lp.single_apply_ne 2 _ _ fun h ↦ hP (funext fun μ ↦
        antiperiodicRep_injective (congrFun h μ))]
      simp
  · rw [lp.single_apply_self]
    simp [conjTranspose_apply, cellBlochMatrix, blochMatrix, Complex.conj_ofReal]

/-- `N^{-(n+1)/2}` squared. -/
theorem star_inv_sqrt_mul_inv_sqrt (N : ℕ) :
    star ((Real.sqrt ((N : ℝ) ^ (n + 1)))⁻¹ : ℂ) * ((Real.sqrt ((N : ℝ) ^ (n + 1)))⁻¹ : ℂ) =
      ((N : ℂ) ^ (n + 1))⁻¹ := by
  rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- **The matrix elements of a sampled multiplication** ([QED3], proof of
`prop:response-fourth`, L16014–16017): for `D_φ = diag φ(x)` on the chamber torus,
`⟪δ_{k(P)} ⊗ v, ι D_φ ι* (δ_{k(P')} ⊗ w)⟫ = N^{-(n+1)} (∑_x \bar e_P(x) e_{P'}(x) φ(x)) ⟪v, w⟫`. -/
theorem inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single {N : ℕ} [NeZero N]
    (φ : (Fin (n + 1) → ZMod N) → ℂ) (P P' : Fin (n + 1) → ZMod N)
    (v w : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s)) :
    ⟪(lp.single 2 (fun μ ↦ antiperiodicRep N (P μ)) v :
        lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s)) 2),
      (fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)) (lp.single 2 (fun μ ↦ antiperiodicRep N (P' μ)) w)⟫_ℂ =
      ((N : ℂ) ^ (n + 1))⁻¹ * (∑ x, star (ZMod.torusChar N P x) * ZMod.torusChar N P' x * φ x) *
        ⟪v, w⟫_ℂ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← adjoint_inner_left,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [ofLp_toEuclideanCLM, mulVec_diagonal, ofLp_adjoint_fourierEmbedding_single,
    RCLike.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, g]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := star_inv_sqrt_mul_inv_sqrt (n := n) N
  simp only [Complex.star_def] at h ⊢
  simp only [map_mul, PUnit.default_eq_unit]
  linear_combination (starRingEnd ℂ (ZMod.torusChar N P x) * ZMod.torusChar N P' x * φ x *
    (w.ofLp (((), g), α) * starRingEnd ℂ (v.ofLp (((), g), α)))) * h

/-- **The adjoint of a sampled multiplication**: `(ι D_φ ι*)* = ι D_{\bar φ} ι*`. -/
theorem adjoint_fourierEmbedding_comp_diagonal_comp_adjoint {N : ℕ} [NeZero N]
    (φ : (Fin (n + 1) → ZMod N) → ℂ) :
    adjoint (fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)) =
      fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          star (φ c.1.1)) ∘L adjoint (fourierEmbedding N) := by
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_eq_conjTranspose, diagonal_conjTranspose, ContinuousLinearMap.comp_assoc]
  rfl

/-- **Sampled multiplications compose**: `(ι D_ψ ι*)(ι D_φ ι*) = ι D_{ψφ} ι*`, from `ι* ι = 1`. -/
theorem fourierEmbedding_comp_diagonal_comp_adjoint_comp {N : ℕ} [NeZero N]
    (ψ φ : (Fin (n + 1) → ZMod N) → ℂ) :
    (fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ ψ c.1.1) ∘L
        adjoint (fourierEmbedding N)) ∘L
      (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)) =
      fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          ψ c.1.1 * φ c.1.1) ∘L adjoint (fourierEmbedding N) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h := congrArg (fun L ↦ L (toEuclideanCLM (𝕜 := ℂ)
    (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1)
      (adjoint (fourierEmbedding N) u)))
    (adjoint_fourierEmbedding_comp_fourierEmbedding (n := n) (s := s) (N := N))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h ⊢
  rw [h]
  congr 1
  refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
  simp only [ofLp_toEuclideanCLM, mulVec_diagonal, mul_assoc]

/-- **The norms of a sampled multiplication on a single momentum**:
`‖ι D_φ ι* (δ_{k(P)} ⊗ w)‖² = N^{-(n+1)} (∑_x |φ(x)|²) ‖w‖²`. -/
theorem norm_fourierEmbedding_comp_diagonal_comp_adjoint_single_sq {N : ℕ} [NeZero N]
    (φ : (Fin (n + 1) → ZMod N) → ℂ) (P : Fin (n + 1) → ZMod N)
    (w : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s)) :
    ‖(fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)) (lp.single 2 (fun μ ↦ antiperiodicRep N (P μ)) w)‖ ^ 2 =
      ((N : ℝ) ^ (n + 1))⁻¹ * (∑ x, ‖φ x‖ ^ 2) * ‖w‖ ^ 2 := by
  have h1 := inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single (n := n) (s := s)
    (fun x ↦ star (φ x) * φ x) P P w w
  rw [← fourierEmbedding_comp_diagonal_comp_adjoint_comp (fun x ↦ star (φ x)) φ,
    ← adjoint_fourierEmbedding_comp_diagonal_comp_adjoint, ContinuousLinearMap.comp_apply,
    adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ x, star (ZMod.torusChar N P x) * ZMod.torusChar N P x * (star (φ x) * φ x) =
      ((‖φ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [ZMod.star_torusChar_mul_self, one_mul, RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have h3 : ((N : ℂ) ^ (n + 1))⁻¹ = ((((N : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  simp only [h2, h3, RCLike.ofReal_eq_complex_ofReal] at h1
  exact_mod_cast h1

end AffineSignedPerm
