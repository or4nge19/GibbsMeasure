/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.BilinearTsum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Moments of discrete convolutions of absolutely summable kernels

For kernels `f : Z → E`, `g : Z → F` on an additive group, paired by a continuous bilinear map
`P`, the **discrete convolution** is `(f ⋆_P g)(z) = ∑' w, P (f w) (g (z - w))`
(`ContinuousLinearMap.discreteConv`; for `P` the composition of operators, the product of
translation-covariant kernels with finite fibres). For an additive weight `φ : Z →+ 𝕜` (a
coordinate of `ℤ^d`), with `(1 + ‖φ‖) ‖f‖` and `(1 + ‖φ‖) ‖g‖` summable:

* `ContinuousLinearMap.tsum_discreteConv`: the **total mass** is multiplicative,
  `∑' z, (f ⋆ g) z = P (∑' f) (∑' g)`;
* `ContinuousLinearMap.tsum_smul_discreteConv`: the **first moment** obeys the Leibniz rule,
  `∑' z, φ z • (f ⋆ g) z = P (∑' φ • f) (∑' g) + P (∑' f) (∑' φ • g)`;
* `ContinuousLinearMap.summable_one_add_mul_norm_discreteConv`: the convolution again has a
  summable first absolute moment, so the rules iterate;
* `ContinuousLinearMap.tsum_discreteConv_eq_zero_and_tsum_smul_discreteConv_eq_zero`: the
  **double zero**: if both factors have total mass zero, the convolution has vanishing total mass
  and first moment.

These are the value and the gradient at `0` of the symbol of a product, `Ŝ(0)` and `∂Ŝ(0)`,
without Fourier analysis. For `S = A† ⋆ c ⋆ A ⋆ R` with `Â(0) = 0` (the curl of a direction-
constant field vanishes) both moments of `S` vanish
(`ContinuousLinearMap.tsum_eq_zero_and_tsum_smul_eq_zero_of_double_factor`, the repair of
[CA]'s affine reproduction in the research note RS10 §7).
-/

@[expose] public section

namespace ContinuousLinearMap

variable {Z 𝕜 E F G : Type*} [AddCommGroup Z] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The discrete convolution** `(f ⋆_P g)(z) = ∑' w, P (f w) (g (z - w))` of two kernels on an
additive group, paired by a continuous bilinear map `P`. -/
noncomputable def discreteConv (P : E →L[𝕜] F →L[𝕜] G) (f : Z → E) (g : Z → F) (z : Z) : G :=
  ∑' w, P (f w) (g (z - w))

/-- The reindexing `(w, u) ↦ (w + u, w)` of the pairs of a convolution. -/
def convEquiv (Z : Type*) [AddCommGroup Z] : Z × Z ≃ Z × Z where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by simp
  right_inv q := by simp

@[simp]
theorem convEquiv_apply (p : Z × Z) : convEquiv Z p = (p.1 + p.2, p.1) :=
  rfl

variable (P : E →L[𝕜] F →L[𝕜] G) {f : Z → E} {g : Z → F}

/-- The terms `(z, w) ↦ P (f w) (g (z - w))` of a convolution are absolutely summable. -/
theorem summable_norm_discreteConv_terms (hf : Summable fun w ↦ ‖f w‖)
    (hg : Summable fun u ↦ ‖g u‖) :
    Summable fun q : Z × Z ↦ ‖P (f q.2) (g (q.1 - q.2))‖ := by
  rw [← (convEquiv Z).summable_iff]
  simpa [Function.comp_def] using P.summable_norm_prod_apply_apply hf hg

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- **The total mass of a convolution** is `P (∑' f) (∑' g)`. -/
theorem tsum_discreteConv (hf : Summable fun w ↦ ‖f w‖) (hg : Summable fun u ↦ ‖g u‖) :
    ∑' z, discreteConv P f g z = P (∑' w, f w) (∑' u, g u) := by
  have hs := (P.summable_norm_discreteConv_terms hf hg).of_norm
  simp only [discreteConv]
  rw [← hs.tsum_prod, ← (convEquiv Z).tsum_eq]
  simpa using P.tsum_prod_apply_apply hf hg

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_smul_le_one_add_mul (φ : Z →+ 𝕜) (x : E) (w : Z) :
    ‖φ w • x‖ ≤ (1 + ‖φ w‖) * ‖x‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem summable_norm_smul (φ : Z →+ 𝕜) (hf : Summable fun w ↦ (1 + ‖φ w‖) * ‖f w‖) :
    Summable fun w ↦ ‖φ w • f w‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ norm_smul_le_one_add_mul φ (f w) w)
    hf

omit [NormedSpace 𝕜 E] [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem summable_norm_of_one_add_mul (φ : Z →+ 𝕜) (hf : Summable fun w ↦ (1 + ‖φ w‖) * ‖f w‖) :
    Summable fun w ↦ ‖f w‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun w ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (φ w)])) hf

/-- **The first moment of a convolution** (the Leibniz rule): for an additive weight `φ`,
`∑' z, φ z • (f ⋆ g) z = P (∑' φ • f) (∑' g) + P (∑' f) (∑' φ • g)`. -/
theorem tsum_smul_discreteConv (φ : Z →+ 𝕜) (hf : Summable fun w ↦ (1 + ‖φ w‖) * ‖f w‖)
    (hg : Summable fun u ↦ (1 + ‖φ u‖) * ‖g u‖) :
    ∑' z, φ z • discreteConv P f g z =
      P (∑' w, φ w • f w) (∑' u, g u) + P (∑' w, f w) (∑' u, φ u • g u) := by
  have hf₀ := summable_norm_of_one_add_mul φ hf
  have hg₀ := summable_norm_of_one_add_mul φ hg
  have hf₁ := summable_norm_smul φ hf
  have hg₁ := summable_norm_smul φ hg
  -- the two Leibniz pieces on the pairs `(w, u)`
  have h₁ := (P.summable_norm_prod_apply_apply hf₁ hg₀).of_norm
  have h₂ := (P.summable_norm_prod_apply_apply hf₀ hg₁).of_norm
  set K : Z × Z → G := fun q ↦ φ q.1 • P (f q.2) (g (q.1 - q.2))
  have hK : K ∘ convEquiv Z = fun p ↦ P (φ p.1 • f p.1) (g p.2) + P (f p.1) (φ p.2 • g p.2) := by
    funext p
    simp only [K, Function.comp_apply, convEquiv_apply, map_add, add_sub_cancel_left, map_smul,
      smul_apply, add_smul]
  have hKs : Summable K := by
    rw [← (convEquiv Z).summable_iff, hK]
    exact h₁.add h₂
  have hz : ∀ z, φ z • discreteConv P f g z = ∑' w, K (z, w) := fun z ↦ by
    simp only [discreteConv, K]
    exact ((P.summable_norm_discreteConv_terms hf₀ hg₀).of_norm.prod_factor z).tsum_const_smul
      (φ z) |>.symm
  simp_rw [hz]
  rw [← hKs.tsum_prod, ← (convEquiv Z).tsum_eq]
  change ∑' c, (K ∘ convEquiv Z) c = _
  rw [hK, h₁.tsum_add h₂, P.tsum_prod_apply_apply hf₁ hg₀, P.tsum_prod_apply_apply hf₀ hg₁]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
/-- **The convolution has a summable first absolute moment**: with `(1 + ‖φ‖) ‖f‖` and
`(1 + ‖φ‖) ‖g‖` summable, so is `(1 + ‖φ‖) ‖f ⋆ g‖`. -/
theorem summable_one_add_mul_norm_discreteConv (φ : Z →+ 𝕜)
    (hf : Summable fun w ↦ (1 + ‖φ w‖) * ‖f w‖) (hg : Summable fun u ↦ (1 + ‖φ u‖) * ‖g u‖) :
    Summable fun z ↦ (1 + ‖φ z‖) * ‖discreteConv P f g z‖ := by
  set N : Z × Z → ℝ := fun q ↦ ‖P‖ * (((1 + ‖φ q.2‖) * ‖f q.2‖) *
    ((1 + ‖φ (q.1 - q.2)‖) * ‖g (q.1 - q.2)‖))
  have hN0 : ∀ q, 0 ≤ N q := fun q ↦ by positivity
  have hNs : Summable N := by
    rw [← (convEquiv Z).summable_iff]
    have := (hf.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left ‖P‖
    refine this.congr fun p ↦ ?_
    simp [N]
  have hterm : ∀ z w, ‖P (f w) (g (z - w))‖ ≤ ‖P‖ * (‖f w‖ * ‖g (z - w)‖) := fun z w ↦ by
    rw [← mul_assoc]
    exact P.le_opNorm₂ _ _
  have hf₀ := summable_norm_of_one_add_mul φ hf
  have hg₀ := summable_norm_of_one_add_mul φ hg
  have hslice : ∀ z, Summable fun w ↦ ‖P (f w) (g (z - w))‖ := fun z ↦
    (P.summable_norm_discreteConv_terms hf₀ hg₀).prod_factor z
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hNs.prod
  calc (1 + ‖φ z‖) * ‖discreteConv P f g z‖
      ≤ (1 + ‖φ z‖) * ∑' w, ‖P (f w) (g (z - w))‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hslice z)) (by positivity)
    _ = ∑' w, (1 + ‖φ z‖) * ‖P (f w) (g (z - w))‖ := ((hslice z).tsum_mul_left _).symm
    _ ≤ ∑' w, N (z, w) := by
        refine (hslice z |>.mul_left _).tsum_le_tsum (fun w ↦ ?_) (hNs.prod_factor z)
        have hw : 1 + ‖φ z‖ ≤ (1 + ‖φ w‖) * (1 + ‖φ (z - w)‖) := by
          have e : φ z = φ w + φ (z - w) := by rw [← map_add, add_sub_cancel]
          rw [e]
          nlinarith [norm_add_le (φ w) (φ (z - w)), norm_nonneg (φ w), norm_nonneg (φ (z - w))]
        calc (1 + ‖φ z‖) * ‖P (f w) (g (z - w))‖
            ≤ (1 + ‖φ w‖) * (1 + ‖φ (z - w)‖) * (‖P‖ * (‖f w‖ * ‖g (z - w)‖)) :=
              mul_le_mul hw (hterm z w) (norm_nonneg _) (by positivity)
          _ = N (z, w) := by simp only [N]; ring

/-- **The double zero**: if both factors have total mass zero, the convolution has vanishing total
mass and first moment (`Ŝ(0) = 0`, `∂Ŝ(0) = 0` for `S = f ⋆ g`, `f̂(0) = ĝ(0) = 0`). -/
theorem tsum_discreteConv_eq_zero_and_tsum_smul_discreteConv_eq_zero (φ : Z →+ 𝕜)
    (hf : Summable fun w ↦ (1 + ‖φ w‖) * ‖f w‖) (hg : Summable fun u ↦ (1 + ‖φ u‖) * ‖g u‖)
    (hf0 : ∑' w, f w = 0) (hg0 : ∑' u, g u = 0) :
    ∑' z, discreteConv P f g z = 0 ∧ ∑' z, φ z • discreteConv P f g z = 0 := by
  refine ⟨?_, ?_⟩
  · rw [P.tsum_discreteConv (summable_norm_of_one_add_mul φ hf)
      (summable_norm_of_one_add_mul φ hg), hf0, map_zero, zero_apply]
  · rw [P.tsum_smul_discreteConv φ hf hg, hf0, hg0, map_zero, map_zero, zero_apply, add_zero]

end ContinuousLinearMap

/-! ### Products of operator kernels -/

namespace ContinuousLinearMap

variable {Z 𝕜 U V X X' Y : Type*} [AddCommGroup Z] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace V] [CompleteSpace X] [CompleteSpace X']
  [CompleteSpace Y]

omit [CompleteSpace V] [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] in
theorem summable_one_add_mul_norm_comp (φ : Z →+ 𝕜) (c : X →L[𝕜] X') {A : Z → V →L[𝕜] X}
    (hA : Summable fun z ↦ (1 + ‖φ z‖) * ‖A z‖) :
    Summable fun z ↦ (1 + ‖φ z‖) * ‖c ∘L A z‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hA.mul_left ‖c‖)
  calc (1 + ‖φ z‖) * ‖c ∘L A z‖ ≤ (1 + ‖φ z‖) * (‖c‖ * ‖A z‖) := by
        gcongr
        exact opNorm_comp_le _ _
    _ = ‖c‖ * ((1 + ‖φ z‖) * ‖A z‖) := by ring

omit [CompleteSpace V] [CompleteSpace X'] [CompleteSpace Y] in
theorem tsum_comp (φ : Z →+ 𝕜) (c : X →L[𝕜] X') {A : Z → V →L[𝕜] X}
    (hA : Summable fun z ↦ (1 + ‖φ z‖) * ‖A z‖) : ∑' z, c ∘L A z = c ∘L ∑' z, A z :=
  ((compL 𝕜 V X X' c).map_tsum (summable_norm_of_one_add_mul φ hA).of_norm).symm

/-- **The double factor** (the research note RS10 (7.4)–(7.5)): for kernels
`B : Z → (X' →L Y)`, `A : Z → (V →L X)`, `R : Z → (U →L V)` with summable first absolute
moments and an operator `c : X →L X'` (a finite-fibre local factor), if `∑' B = 0` and
`∑' A = 0`, then `S = B ⋆ (c A) ⋆ R` has vanishing total mass and first moment. -/
theorem tsum_eq_zero_and_tsum_smul_eq_zero_of_double_factor [CompleteSpace U] (φ : Z →+ 𝕜)
    (c : X →L[𝕜] X') {B : Z → X' →L[𝕜] Y} {A : Z → V →L[𝕜] X} {R : Z → U →L[𝕜] V}
    (hB : Summable fun z ↦ (1 + ‖φ z‖) * ‖B z‖) (hA : Summable fun z ↦ (1 + ‖φ z‖) * ‖A z‖)
    (hR : Summable fun z ↦ (1 + ‖φ z‖) * ‖R z‖) (hB0 : ∑' z, B z = 0) (hA0 : ∑' z, A z = 0) :
    ∑' z, discreteConv (compL 𝕜 U X' Y) B
        (discreteConv (compL 𝕜 U V X') (fun z ↦ c ∘L A z) R) z = 0 ∧
      ∑' z, φ z • discreteConv (compL 𝕜 U X' Y) B
        (discreteConv (compL 𝕜 U V X') (fun z ↦ c ∘L A z) R) z = 0 := by
  have hcA := summable_one_add_mul_norm_comp φ c hA
  have hK := (compL 𝕜 U V X').summable_one_add_mul_norm_discreteConv φ hcA hR
  have hK0 : ∑' z, discreteConv (compL 𝕜 U V X') (fun z ↦ c ∘L A z) R z = 0 := by
    rw [(compL 𝕜 U V X').tsum_discreteConv (summable_norm_of_one_add_mul φ hcA)
      (summable_norm_of_one_add_mul φ hR), tsum_comp φ c hA, hA0, comp_zero, map_zero,
      zero_apply]
  exact (compL 𝕜 U X' Y).tsum_discreteConv_eq_zero_and_tsum_smul_discreteConv_eq_zero φ hB hK
    hB0 hK0

end ContinuousLinearMap

/-! ### The adjoint kernel -/

namespace ContinuousLinearMap

variable {Z 𝕜 E F : Type*} [AddCommGroup Z] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

/-- **The total mass of the adjoint kernel** `A†(z) = A(-z)†` is the adjoint of the total mass:
`Â(0) = 0` gives `Â†(0) = 0`. -/
theorem tsum_adjoint_neg (A : Z → E →L[𝕜] F) :
    ∑' z, adjoint (A (-z)) = adjoint (∑' z, A z) := by
  have h := (adjoint : (E →L[𝕜] F) ≃ₗᵢ⋆[𝕜] (F →L[𝕜] E)).toContinuousLinearEquiv.map_tsum
    (f := A) (L := SummationFilter.unconditional Z)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [h, ← (Equiv.neg Z).tsum_eq]
  simp

/-- The adjoint kernel has the same weighted absolute moments for an additive weight. -/
theorem summable_one_add_mul_norm_adjoint_neg (φ : Z →+ 𝕜) {A : Z → E →L[𝕜] F}
    (hA : Summable fun z ↦ (1 + ‖φ z‖) * ‖A z‖) :
    Summable fun z ↦ (1 + ‖φ z‖) * ‖adjoint (A (-z))‖ := by
  rw [← (Equiv.neg Z).summable_iff]
  refine hA.congr fun z ↦ ?_
  simp

end ContinuousLinearMap
