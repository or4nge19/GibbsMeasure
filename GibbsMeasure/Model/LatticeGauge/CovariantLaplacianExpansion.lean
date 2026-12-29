/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePerturbation
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.LatticeHeatIntegral

/-!
# The covariant Laplacian as a perturbation of the flat Laplacian

The existing covariant difference matrix on a finite additive group is compared with the
componentwise heat generator `LatticeResolvent.latticeLaplacianCLM`. Unitarity groups the
zeroth-order coefficient into the divergence of the links and a quadratic remainder.
Grouped around a divergence instead
(`euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add`), `D* D = Δ + ∑_μ D_μ^* K_μ + Z`
with no difference of the field outside the divergence.
The covariant difference reads `(D v)(y, μ) = U(y, μ) v(y + e μ) - v(y)`
(`euclideanField_covariantDiffMatrix_mulVec`); on a bond field bounded by `H` the adjoint is bounded
by `2 d H` (`norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le`); on a cutoff times a
fixed vector, `‖D v‖ ≤ (α + A₁) ‖z‖` and `‖D* D v‖ ≤ (A₂ + β + 2 d α (α + A₁) + 3 d α²) ‖z‖`
(`norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul`,
`norm_euclideanField_covariantLaplacian_le_of_smul`).
This is the coefficient expansion needed in the parity-free scalar heat bootstrap and in
rs17 (52.11); the mixed Landau endpoints remain owed in Divergences row REG-X.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The adjoint covariant difference is the incoming transported field minus the outgoing
field. This holds on every finite additive group, including repeated steps and loops. -/
theorem euclideanField_conjTranspose_covariantDiffMatrix_mulVec
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (w : (X × ι) × κ → ℂ) (x : X) :
    euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ w) x =
      ∑ μ, (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x - e μ, μ)) -
        euclideanField w (x, μ)) := by
  ext i
  have hcoord (μ : ι) :
      (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x - e μ, μ))) i =
        ∑ j, star (((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (EuclideanSpace.single i 1)) j) * w ((x - e μ, μ), j) := by
    have hi : (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w (x - e μ, μ))) i = inner ℂ (EuclideanSpace.single i (1 : ℂ))
          (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x - e μ, μ))) := by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hi, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply]
    simp [RCLike.inner_apply, euclideanField, mul_comm]
  change ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ w) (x, i) = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply]
  simp_rw [hcoord]
  simp only [euclideanField, PiLp.toLp_apply]
  simp only [mulVec, dotProduct, conjTranspose_apply, covariantDiffMatrix, of_apply, ite_true,
    star_sub, sub_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [sum_sub_distrib]
  congr 1
  · rw [sum_eq_single (x - e μ)]
    · simp
    · intro y _ hy
      have hne : x ≠ y + e μ := by intro h; apply hy; rw [h]; abel
      simp [hne]
    · simp
  · simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Prod.mk.injEq, ite_and]
    simp

omit [Fintype ι] in
/-- **The covariant difference of a field**, read through `euclideanField`:
`(D v)(y, μ) = U(y, μ) v(y + e μ) - v(y)`. -/
theorem euclideanField_covariantDiffMatrix_mulVec
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (y : X) (μ : ι) :
    euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, μ) =
      (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (y + e μ)) - euclideanField v y := by
  ext i
  simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]

/-- **The adjoint covariant difference of a bounded bond field is bounded**: if the incoming
and the outgoing bonds of `x` carry `‖w‖ ≤ H`, then `‖(D* w)(x)‖ ≤ 2 d H`, `d = #ι`, for every
unitary gauge field (`euclideanField_conjTranspose_covariantDiffMatrix_mulVec`). No difference
of `w` enters. -/
theorem norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (X × ι) × κ → ℂ) (x : X)
    {H : ℝ} (hin : ∀ μ, ‖euclideanField w (x - e μ, μ)‖ ≤ H)
    (hout : ∀ μ, ‖euclideanField w (x, μ)‖ ≤ H) :
    ‖euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ w) x‖ ≤
      Fintype.card ι * (2 * H) := by
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec]
  have hterm : ∀ μ, ‖star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x - e μ, μ)) -
      euclideanField w (x, μ)‖ ≤ 2 * H := fun μ ↦ by
    have hs1 : ‖star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ 1 := by
      refine (_root_.norm_star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)).le.trans ?_
      rcases subsingleton_or_nontrivial (𝔼 →L[ℂ] 𝔼) with hA | hA
      · rw [Subsingleton.elim (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) 0, norm_zero]
        exact zero_le_one
      · exact (CStarRing.norm_coe_unitary _).le
    have h1 := (ContinuousLinearMap.le_opNorm (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼))
      (euclideanField w (x - e μ, μ))).trans
        (mul_le_mul hs1 (hin μ) (norm_nonneg _) zero_le_one)
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 1 * H + H := add_le_add h1 (hout μ)
      _ = 2 * H := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum fun μ _ ↦ hterm μ).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The defect of the adjoint covariant difference reads incoming source values only. -/
theorem euclideanField_conjTranspose_covariantDiffMatrix_sub
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (h : (X × ι) × κ → ℂ) (x : X) :
    euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ h) x -
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) 1)ᴴ *ᵥ h) x =
      ∑ μ, (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField h (x - e μ, μ)) := by
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec,
    euclideanField_conjTranspose_covariantDiffMatrix_mulVec, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [Pi.one_apply, Submonoid.coe_one, _root_.star_one, one_apply_eq_self, _root_.sub_apply]
  abel

/-- Link smallness controls the adjoint defect without a derivative of the source. -/
theorem norm_euclideanField_conjTranspose_covariantDiffMatrix_sub_le
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (h : (X × ι) × κ → ℂ) (x : X) {α H : ℝ} (hα : 0 ≤ α)
    (hU : ∀ μ, ‖(U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hh : ∀ μ, ‖euclideanField h (x - e μ, μ)‖ ≤ H) :
    ‖euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ h) x -
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) 1)ᴴ *ᵥ h) x‖ ≤
        Fintype.card ι * α * H := by
  rw [euclideanField_conjTranspose_covariantDiffMatrix_sub]
  calc
    _ ≤ ∑ μ, α * H := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)
      have hstar : ‖star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α := by
        have hs := _root_.star_sub (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (1 : 𝔼 →L[ℂ] 𝔼)
        have hn := _root_.norm_star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        rw [hs, _root_.star_one] at hn
        exact hn.le.trans (hU μ)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hstar (hh μ) (norm_nonneg _) hα)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- A cutoff moves inside the flat source divergence with an incoming cutoff commutator
and the covariant adjoint defect. No difference of the source occurs in either error. -/
theorem euclideanField_smul_conjTranspose_covariantDiffMatrix
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (χ : X → ℝ) (h : (X × ι) × κ → ℂ) (x : X) :
    χ x • euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ h) x =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) 1)ᴴ *ᵥ
        (fun b ↦ (χ b.1.1 : ℂ) * h b)) x +
      (∑ μ, (χ x - χ (x - e μ)) • euclideanField h (x - e μ, μ)) +
      χ x • (∑ μ, (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField h (x - e μ, μ))) := by
  have heq (y : X × ι) :
      euclideanField (fun b : (X × ι) × κ ↦ (χ b.1.1 : ℂ) * h b) y =
        χ y.1 • euclideanField h y := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul]
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec,
    euclideanField_conjTranspose_covariantDiffMatrix_mulVec]
  simp only [heq, Pi.one_apply, Submonoid.coe_one, _root_.star_one, one_apply_eq_self,
    smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [_root_.sub_apply, one_apply_eq_self, smul_sub, sub_smul]
  abel
/-- The covariant Laplacian at a site is the sum of its forward and backward transports.
Repeated steps and loops are counted with their multiplicities. -/
theorem euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) :
    euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x =
      ∑ μ, (2 • euclideanField v x -
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + e μ)) -
        star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x - e μ))) := by
  rw [← mulVec_mulVec, euclideanField_conjTranspose_covariantDiffMatrix_mulVec]
  have hdiff (y : X) (μ : ι) :
      euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, μ) =
        (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (y + e μ)) - euclideanField v y := by
    ext i
    simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [hdiff, hdiff, sub_add_cancel, map_sub]
  have hu := congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T (euclideanField v x))
    (Unitary.star_mul_self_of_mem (U ⟨x - e μ, μ⟩).2)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
  rw [hu, two_smul ℕ]
  abel

/-- The unitary coefficient expansion of the covariant Laplacian relative to the flat heat
operator. The only first difference of the connection is its divergence; the remaining
zeroth-order term is quadratic in `U - 1`. This is rs17 (52.11), grouped by derivative order. -/
theorem euclideanField_covariantLaplacian_sub_eq
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) :
    euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x -
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x =
      (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x) (euclideanField v x) +
        ∑ μ, (-((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x + e μ) - euclideanField v x) +
          ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x - e μ) - euclideanField v x) +
          (star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
            ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField v (x - e μ))) := by
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
    LatticeResolvent.latticeLaplacianCLM_apply, divergence_apply,
    _root_.sum_apply, ← sum_add_distrib]
  simp only [one_pow, inv_one, one_smul, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hu := congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T (euclideanField v (x - e μ)))
    (Unitary.star_mul_self_of_mem (U ⟨x - e μ, μ⟩).2)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
  have hs := _root_.star_sub (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
  rw [hs, _root_.star_one]
  simp only [_root_.sub_apply, one_apply_eq_self, map_sub,
    mul_apply_eq_comp, two_smul ℕ, two_smul ℝ]
  rw [hu]
  abel

/-- The coefficient grouping with the quadratic value term at the observation site.
The backward first difference has the adjoint link coefficient. This is the algebra
behind rs60 (3.5); it applies on every finite additive group, before compression. -/
theorem euclideanField_covariantLaplacian_sub_eq_backward_star
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) :
    euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x -
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x =
      (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x) (euclideanField v x) +
        ∑ μ, (-((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x + e μ) - euclideanField v x) -
          star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x - e μ) - euclideanField v x) +
          (star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
            ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField v x)) := by
  rw [euclideanField_covariantLaplacian_sub_eq]
  congr 1
  apply sum_congr rfl
  intro μ _
  have hu (z : 𝔼) := congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T z)
    (Unitary.star_mul_self_of_mem (U ⟨x - e μ, μ⟩).2)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
  have hs := _root_.star_sub (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
  simp only [hs, _root_.star_one, _root_.sub_apply,
    one_apply_eq_self, map_sub, mul_apply_eq_comp, hu]
  abel

/-- **The covariant Laplacian as the flat Laplacian plus a divergence and a zeroth-order term**:
with `B_μ(y) = U(y, μ) - 1`, `(D* D u)(x) = Δ u(x) + ∑_μ D_μ^* K_μ(x) + Z(x) u(x)` with the flux
`K_μ(y) = B_μ(y) u(y + e μ) - B_μ(y)* u(y)` and
`Z(x) = (div U)(x)* + ∑_μ B_μ(x - e μ)* B_μ(x - e μ)`, `Δ` and `D_μ^*` at unit spacing. Unitarity
(`B + B* + B* B = 0`) cancels every other value term, so no difference of `u` appears outside the
divergence: amplitude and link-divergence bounds of `U` with values of `u` control the perturbation.
It holds on every finite additive group, with repeated steps and loops. -/
theorem euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) :
    euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x =
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x +
        ∑ μ, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 μ
          (fun y ↦ ((U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + e μ)) -
            star ((U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v y)) x +
        (star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x) +
          ∑ μ, star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) * ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1))
          (euclideanField v x) := by
  have hstar : star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x) =
      ∑ μ, (star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - star (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)) := by
    rw [divergence_apply]
    refine (star_sum univ fun μ ↦ ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - U ⟨x, μ⟩)).trans
      (sum_congr rfl fun μ _ ↦ ?_)
    exact star_sub _ _
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
    LatticeResolvent.latticeLaplacianCLM_apply, hstar, ← sum_add_distrib, _root_.sum_apply]
  simp only [LatticeResolvent.latticeDerivCLM_apply, Pi.neg_apply, ← sub_eq_add_neg,
    sub_add_cancel, one_pow, inv_one, one_smul]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hu := congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T (euclideanField v x))
    (Unitary.star_mul_self_of_mem (U ⟨x - e μ, μ⟩).2)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
  have hs := _root_.star_sub (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
  have hs' := _root_.star_sub (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
  rw [hs, hs', _root_.star_one]
  simp only [_root_.sub_apply, _root_.add_apply, one_apply_eq_self, map_sub, mul_apply_eq_comp,
    two_smul ℕ, two_smul ℝ, hu]
  abel

/-- The local defect with separate forward and backward gradient bounds. Its value
bound is read only at `x`, so the quadratic term incurs no incoming weight loss. -/
theorem norm_euclideanField_covariantLaplacian_sub_le_separate
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) {α β A Bp Bm : ℝ} (hα : 0 ≤ α)
    (hU : ∀ μ, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
      ‖(U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ β)
    (hv : ‖euclideanField v x‖ ≤ A)
    (hDp : ∀ μ, ‖euclideanField v (x + e μ) - euclideanField v x‖ ≤ Bp)
    (hDm : ∀ μ, ‖euclideanField v (x - e μ) - euclideanField v x‖ ≤ Bm) :
    ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x -
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x‖ ≤
      β * A + Fintype.card ι * (α * Bp + α * Bm + α ^ 2 * A) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hv
  rw [euclideanField_covariantLaplacian_sub_eq_backward_star]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdiv hv (norm_nonneg _) ((norm_nonneg _).trans hdiv))
  · refine (norm_sum_le _ _).trans ((sum_le_sum
      (g := fun _ : ι ↦ α * Bp + α * Bm + α ^ 2 * A) fun μ _ ↦ ?_).trans_eq ?_)
    · have hp : ‖-((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x + e μ) - euclideanField v x)‖ ≤ α * Bp := by
        rw [norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hU μ).1 (hDp μ) (norm_nonneg _) hα)
      have hm : ‖star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x - e μ) - euclideanField v x)‖ ≤ α * Bm := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [_root_.norm_star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)]
        exact mul_le_mul (hU μ).2 (hDm μ) (norm_nonneg _) hα
      have hq : ‖(star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
            ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) : 𝔼 →L[ℂ] 𝔼)
              (euclideanField v x)‖ ≤ α ^ 2 * A := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [CStarRing.norm_star_mul_self
          (x := (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1), ← sq]
        gcongr
        exact (hU μ).2
      exact ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add hp hm)) hq))
    · rw [sum_const, card_univ, nsmul_eq_mul]

/-- A local perturbation bound using only the link defect, its divergence and first differences
of the field. The hypotheses read exactly the nearest neighbours of the observation site. -/
theorem norm_euclideanField_covariantLaplacian_sub_le
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) {α β A B : ℝ} (hα : 0 ≤ α)
    (hU : ∀ μ, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
      ‖(U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ β)
    (hv : ‖euclideanField v x‖ ≤ A)
    (hv' : ∀ μ, ‖euclideanField v (x - e μ)‖ ≤ A)
    (hDv : ∀ μ, ‖euclideanField v (x + e μ) - euclideanField v x‖ ≤ B ∧
      ‖euclideanField v (x - e μ) - euclideanField v x‖ ≤ B) :
    ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x -
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x‖ ≤
      β * A + Fintype.card ι * (2 * α * B + α ^ 2 * A) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hv
  rw [euclideanField_covariantLaplacian_sub_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdiv hv (norm_nonneg _) ((norm_nonneg _).trans hdiv))
  · refine (norm_sum_le _ _).trans ?_
    calc
      ∑ μ, ‖-((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField v (x + e μ) - euclideanField v x) +
        ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          (euclideanField v (x - e μ) - euclideanField v x) +
        (star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
          ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField v (x - e μ))‖
        ≤ ∑ _μ : ι, (2 * α * B + α ^ 2 * A) := by
        refine sum_le_sum fun μ _ ↦ ?_
        have hp : ‖-((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x + e μ) - euclideanField v x)‖ ≤ α * B := by
          rw [norm_neg]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hU μ).1 (hDv μ).1 (norm_nonneg _) hα)
        have hm : ‖((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (x - e μ) - euclideanField v x)‖ ≤ α * B :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hU μ).2 (hDv μ).2 (norm_nonneg _) hα)
        have hq : ‖(star ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) *
            ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) : 𝔼 →L[ℂ] 𝔼)
              (euclideanField v (x - e μ))‖ ≤ α ^ 2 * A := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          have hn := CStarRing.norm_star_mul_self
            (x := (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
          rw [hn, ← sq]
          gcongr
          · exact (hU μ).2
          · exact hv' μ
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hp hm)) hq)).trans (le_of_eq (by ring))
      _ = Fintype.card ι * (2 * α * B + α ^ 2 * A) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- The local Laplacian defect in terms of covariant first differences. Each flat difference
costs one additional `‖U - 1‖ ‖v‖`; the quadratic coefficient is therefore `3 d`. -/
theorem norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (x : X) {α β A B : ℝ} (hα : 0 ≤ α)
    (hU : ∀ μ, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
      ‖(U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ β)
    (hv : ‖euclideanField v x‖ ≤ A)
    (hv' : ∀ μ, ‖euclideanField v (x + e μ)‖ ≤ A ∧
      ‖euclideanField v (x - e μ)‖ ≤ A)
    (hDv : ∀ μ,
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤ B ∧
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x - e μ, μ)‖ ≤ B) :
    ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) x -
      LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) x‖ ≤
      β * A + 2 * Fintype.card ι * α * B + 3 * Fintype.card ι * α ^ 2 * A := by
  have hdiff (y : X) (μ : ι) :
      euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, μ) =
        (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (y + e μ)) - euclideanField v y := by
    ext i
    simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]
  have hflat (μ : ι) :
      ‖euclideanField v (x + e μ) - euclideanField v x‖ ≤ B + α * A ∧
        ‖euclideanField v (x - e μ) - euclideanField v x‖ ≤ B + α * A := by
    constructor
    · have heq : euclideanField v (x + e μ) - euclideanField v x =
          euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ) -
            ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + e μ)) := by
        rw [hdiff, _root_.sub_apply, one_apply_eq_self]
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add (hDv μ).1
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hU μ).1 (hv' μ).1 (norm_nonneg _) hα)))
    · have heq : euclideanField v (x - e μ) - euclideanField v x =
          -euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x - e μ, μ) +
            ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v x) := by
        rw [hdiff, sub_add_cancel, _root_.sub_apply, one_apply_eq_self]
        abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using (hDv μ).2)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hU μ).2 hv (norm_nonneg _) hα)))
  exact (norm_euclideanField_covariantLaplacian_sub_le e U v x hα hU hdiv hv
    (fun μ ↦ (hv' μ).2) hflat).trans (le_of_eq (by ring))

omit [Fintype ι] in
/-- **The covariant difference of a cutoff times a fixed vector**: if `v(y) = χ(y) z` with
`|χ| ≤ 1` and `|χ(y + e μ) - χ(y)| ≤ A₁`, and every link is within `α` of `1`, then
`‖(D v)(y, μ)‖ ≤ (α + A₁) ‖z‖`: `D v = (U - 1) v(· + e μ) + (χ(· + e μ) - χ) z`. -/
theorem norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (χ : X → ℝ) (z : 𝔼)
    (hv : ∀ y, euclideanField v y = χ y • z) {α A₁ : ℝ} (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ μ y, |χ (y + e μ) - χ y| ≤ A₁) (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (y : X) (μ : ι) :
    ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, μ)‖ ≤ (α + A₁) * ‖z‖ := by
  have hα : 0 ≤ α := (norm_nonneg _).trans (hU ⟨y, μ⟩)
  rw [euclideanField_covariantDiffMatrix_mulVec, hv, hv]
  have heq : (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (χ (y + e μ) • z) - χ y • z =
      ((U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (χ (y + e μ) • z) + (χ (y + e μ) - χ y) • z := by
    rw [_root_.sub_apply, one_apply_eq_self, sub_smul]
    abel
  rw [heq, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hU _) ?_ (norm_nonneg _) hα)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hDχ μ y) (norm_nonneg _)

/-- **The covariant Laplacian of a cutoff times a fixed vector**: under the hypotheses of
`norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul`, with `|Δ χ| ≤ A₂` at unit spacing
and the link divergence at most `β` at `y`,
`‖(D* D v)(y)‖ ≤ (A₂ + β + 2 d α (α + A₁) + 3 d α²) ‖z‖`, from `Δ (χ z) = (Δ χ) z` and
`norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff`. -/
theorem norm_euclideanField_covariantLaplacian_le_of_smul
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (χ : X → ℝ) (z : 𝔼)
    (hv : ∀ y, euclideanField v y = χ y • z) {α β A₁ A₂ : ℝ} (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ μ y, |χ (y + e μ) - χ y| ≤ A₁)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ A₂)
    (hα : 0 ≤ α) (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α) (y : X)
    (hdiv : ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ β) :
    ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤
      (A₂ + β + 2 * Fintype.card ι * α * (α + A₁) + 3 * Fintype.card ι * α ^ 2) * ‖z‖ := by
  have hz : ∀ y', ‖euclideanField v y'‖ ≤ ‖z‖ := fun y' ↦ by
    rw [hv, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ y')
  have hD := norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul e U v χ z hv hχ hDχ hU
  have h1 := norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff e U v y
    (α := α) (β := β) (A := ‖z‖) (B := (α + A₁) * ‖z‖) hα (fun μ ↦ ⟨hU _, hU _⟩) hdiv (hz y)
    (fun μ ↦ ⟨hz _, hz _⟩) (fun μ ↦ ⟨hD _ _, hD _ _⟩)
  have hΔ : ‖LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) y‖ ≤ A₂ * ‖z‖ := by
    have hfun : euclideanField v = fun y' ↦ χ y' • z := funext hv
    have hsm : LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (fun y' ↦ χ y' • z) y =
        LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y • z := by
      simp only [LatticeResolvent.latticeLaplacianCLM_apply, Finset.sum_smul, sub_smul,
        smul_assoc]
    rw [hfun, hsm, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hΔχ y) (norm_nonneg _)
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hΔ h1).trans_eq ?_)
  ring

/-- The localized mixed residual is controlled by incoming source values, the actual cell
mass, link divergence and first covariant differences. No derivative of the source is used. -/
theorem norm_cutoff_smul_conjTranspose_residual_le
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix (X × κ) (X × κ) ℂ) (W : X → ℝ) (χ : X → ℝ)
    (u : X × κ → ℂ) (h : (X × ι) × κ → ℂ)
    {α β A B H V : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hχ : ∀ z, |χ z| ≤ 1)
    (hU : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
        ‖(U ⟨z - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ∀ z, χ z ≠ 0 →
      ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) z‖ ≤ β)
    (hv : ∀ z, χ z ≠ 0 → ‖euclideanField u z‖ ≤ A)
    (hv' : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖euclideanField u (z + e μ)‖ ≤ A ∧ ‖euclideanField u (z - e μ)‖ ≤ A)
    (hDv : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) (z, μ)‖ ≤ B ∧
        ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) (z - e μ, μ)‖ ≤ B)
    (hh : ∀ z, χ z ≠ 0 → ∀ μ, ‖euclideanField h (z - e μ, μ)‖ ≤ H)
    (hmass : ∀ z, χ z ≠ 0 →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    let D := covariantDiffMatrix e (fun _ _ ↦ True) U
    let D₀ := covariantDiffMatrix e (fun _ _ ↦ True)
      (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    let Δ := LatticeResolvent.latticeLaplacianCLM 𝔼 e 1
    ‖χ • (euclideanField (Dᴴ *ᵥ h) - euclideanField (D₀ᴴ *ᵥ h) -
      euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) -
      (euclideanField ((Dᴴ * D) *ᵥ u) - Δ (euclideanField u)))‖ ≤
        Fintype.card ι * α * H + V + β * A +
          2 * Fintype.card ι * α * B + 3 * Fintype.card ι * α ^ 2 * A := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro z
  by_cases hz : χ z = 0
  · simp only [Pi.smul_apply', hz, zero_smul, norm_zero]
    positivity
  have hadj := norm_euclideanField_conjTranspose_covariantDiffMatrix_sub_le e U h z hα
    (fun μ ↦ (hU z hz μ).2) (hh z hz)
  have hdefect := norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff e U u z hα
    (hU z hz) (hdiv z hz) (hv z hz) (hv' z hz) (hDv z hz)
  rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (hχ z) (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hadj (hmass z hz)) hdefect).trans_eq (by ring))

omit [Fintype ι] in
/-- Flat first-difference energy is bounded by covariant energy and link smallness times
the shifted value energy. The source set and its shift are retained, so a local gauge suffices. -/
theorem sqrt_sum_norm_sq_latticeDerivCLM_le_of_covariantDiff
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (S : Finset X) (μ : ι) {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ x ∈ S, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α) :
    Real.sqrt (∑ x ∈ S,
        ‖LatticeResolvent.latticeDerivCLM 𝔼 e 1 μ (euclideanField v) x‖ ^ 2) ≤
      Real.sqrt (∑ x ∈ S,
        ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ^ 2) +
        α * Real.sqrt (∑ x ∈ S, ‖euclideanField v (x + e μ)‖ ^ 2) := by
  let a (x : X) := ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖
  let b (x : X) := ‖euclideanField v (x + e μ)‖
  have hpoint (x : X) (hx : x ∈ S) :
      ‖LatticeResolvent.latticeDerivCLM 𝔼 e 1 μ (euclideanField v) x‖ ≤ a x + α * b x := by
    have hdiff : euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ) =
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + e μ)) - euclideanField v x := by
      ext i
      simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]
    have heq : LatticeResolvent.latticeDerivCLM 𝔼 e 1 μ (euclideanField v) x =
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + e μ)) := by
      rw [hdiff, LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul,
        _root_.sub_apply, one_apply_eq_self]
      abel
    rw [heq]
    have hsmall : ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField v (x + e μ))‖ ≤ α * b x := by
      calc
        _ ≤ ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖euclideanField v (x + e μ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hU x hx) (norm_nonneg _)
    exact (norm_sub_le
      (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ))
      (((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + e μ)))).trans
        (add_le_add (le_refl (a x)) hsmall)
  have hsum := sum_le_sum (fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) 2)
  have heq : ∑ x ∈ S, (a x + α * b x) ^ 2 =
      ∑ x ∈ S, a x ^ 2 + 2 * α * ∑ x ∈ S, a x * b x + α ^ 2 * ∑ x ∈ S, b x ^ 2 := by
    simp_rw [show ∀ x, (a x + α * b x) ^ 2 =
      a x ^ 2 + 2 * α * (a x * b x) + α ^ 2 * b x ^ 2 from fun x ↦ by ring]
    rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
  rw [heq] at hsum
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S a b
  have ha2 := Real.sq_sqrt (sum_nonneg (fun x (_ : x ∈ S) ↦ sq_nonneg (a x)))
  have hb2 := Real.sq_sqrt (sum_nonneg (fun x (_ : x ∈ S) ↦ sq_nonneg (b x)))
  apply (Real.sqrt_le_left (show 0 ≤ Real.sqrt (∑ x ∈ S, a x ^ 2) +
      α * Real.sqrt (∑ x ∈ S, b x ^ 2) by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * α by positivity)]

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_le_of_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_le_of_smul
