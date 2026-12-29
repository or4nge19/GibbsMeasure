/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Matrix.MulVecExtend
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurComplement
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# Principal covariances and zero-extended Dirichlet inverses

An upper bound on a positive definite matrix gives the reciprocal lower bound
on every principal submatrix of its inverse. Eliminating that complementary
covariance gives the inverse of a compression, extended to every output row.
In particular the Schur correction cancels all omitted output rows.
-/

@[expose] public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R]

/-- The inverse of a principal compression, extended by zero to every output
row, is the full covariance minus its complementary Schur correction.
The identity includes omitted output rows and allows empty index sets. -/
theorem extend_inv_submatrix_eq_sub {K : Matrix ι ι R} (e : κ → ι)
    [dec : DecidablePred (fun x ↦ x ∈ Set.range e)]
    (he : Function.Injective e) (hK : IsUnit K)
    (hF : IsUnit (K⁻¹.submatrix
      (Subtype.val : {x // x ∉ Set.range e} → ι)
        (Subtype.val : {x // x ∉ Set.range e} → ι))) :
    (fun x y ↦ Function.extend e (fun z ↦ (K.submatrix e e)⁻¹ z y) 0 x) =
      K⁻¹.submatrix id e -
        K⁻¹.submatrix id (Subtype.val : {x // x ∉ Set.range e} → ι) *
          (K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → ι)
        (Subtype.val : {x // x ∉ Set.range e} → ι))⁻¹ *
            K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → ι) e := by
  classical
  let : Fintype {x // x ∈ Set.range e} := Subtype.fintype _
  let r : κ ≃ {x // x ∈ Set.range e} := Equiv.ofInjective e he
  have hKe : K.submatrix e e =
      (K.submatrix (Subtype.val : {x // x ∈ Set.range e} → ι)
        (Subtype.val : {x // x ∈ Set.range e} → ι)).submatrix r r := rfl
  ext x y
  by_cases hx : x ∈ Set.range e
  · obtain ⟨z, rfl⟩ := hx
    rw [he.extend_apply _ _ z, hKe, inv_submatrix_equiv]
    simpa only [submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, r, Equiv.ofInjective_apply,
        id_eq] using
      congrFun (congrFun
        (inv_submatrix_eq_schur_inv (fun x ↦ x ∈ Set.range e) hK hF) (r z)) (r y)
  · rw [Function.extend_apply' _ _ _ hx]
    let F : Matrix {x // x ∉ Set.range e} {x // x ∉ Set.range e} R :=
      K⁻¹.submatrix Subtype.val Subtype.val
    let B : Matrix {x // x ∉ Set.range e} κ R := K⁻¹.submatrix Subtype.val e
    change 0 = B ⟨x, hx⟩ y - (F * F⁻¹ * B) ⟨x, hx⟩ y
    have hc : F * F⁻¹ * B = B := by
      rw [mul_nonsing_inv F ((isUnit_iff_isUnit_det _).1 hF), Matrix.one_mul]
    rw [hc, sub_self]

section RCLike

open Finset RCLike
open scoped ComplexOrder NNReal

variable {𝕜 : Type*} [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
/-- Restricting coordinates and refining a pair of block fibres cannot
increase their Hilbert operator norm. Empty fibres are allowed. -/
theorem l2_blockNorm_submatrix_le_of_fiber_subset
    {m n m' n' Y Y' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq n] [DecidableEq n'] [DecidableEq Y] [DecidableEq Y']
    (A : Matrix m n 𝕜) (p : m → Y) (q : n → Y) (p' : m' → Y') (q' : n' → Y')
    {e : m' → m} {f : n' → n} (he : Function.Injective e) (hf : Function.Injective f)
    {y z : Y} {y' z' : Y'} (hp : ∀ i, p' i = y' → p (e i) = y)
    (hq : ∀ j, q' j = z' → q (f j) = z) :
    blockNorm p' q' (A.submatrix e f) y' z' ≤ blockNorm p q A y z := by
  classical
  let B := blockIndicator p q A y z
  have hblock : blockIndicator p' q' (A.submatrix e f) y' z' =
      blockIndicator p' q' (B.submatrix e f) y' z' := by
    ext i j
    simp only [blockIndicator_apply, submatrix_apply, B]
    by_cases h : p' i = y' ∧ q' j = z'
    · simp [h, hp i h.1, hq j h.2]
    · simp [h]
  change ‖blockIndicator p' q' (A.submatrix e f) y' z'‖ ≤ ‖B‖
  rw [hblock]
  exact (l2_blockNorm_le_l2_opNorm p' q' (B.submatrix e f) y' z').trans
    (l2_opNorm_submatrix_le B he hf)

open scoped Matrix.Norms.L2Operator in
/-- A rectangular observation of the zero-extended inverse has the same Schur correction
as the observed full covariance. The weights may differ at both intermediate products;
in particular the observation can include all components of a differential. -/
theorem l2_blockSchurNorm_mul_extend_inv_submatrix_le
    {m Y : Type*} [Fintype m] [Fintype Y] [DecidableEq Y]
    {w u v z : Y → Y → ℝ≥0} (r : m → Y) (p : ι → Y) (e : κ → ι)
    [DecidablePred (fun x ↦ x ∈ Set.range e)]
    (hwu : ∀ i j k, w i k ≤ u i j * z j k)
    (huv : ∀ i j k, u i k ≤ w i j * v j k)
    (D : Matrix m ι 𝕜) {K : Matrix ι ι 𝕜}
    (he : Function.Injective e) (hK : IsUnit K)
    (hF : IsUnit (K⁻¹.submatrix
      (Subtype.val : {x // x ∉ Set.range e} → ι)
      (Subtype.val : {x // x ∉ Set.range e} → ι))) :
    let F : Matrix {x : ι // x ∉ Set.range e} {x : ι // x ∉ Set.range e} 𝕜 :=
      K⁻¹.submatrix Subtype.val Subtype.val
    let E : Matrix ι κ 𝕜 :=
      fun x y ↦ Function.extend e (fun t ↦ (K.submatrix e e)⁻¹ t y) 0 x
    (blockSchurNorm w r (p ∘ e) (D * E) : ℝ) ≤
      (blockSchurNorm w r p (D * K⁻¹) : ℝ) *
        (1 + (blockSchurNorm v (p ∘ Subtype.val) (p ∘ Subtype.val) F⁻¹ : ℝ) *
          (blockSchurNorm z p p K⁻¹ : ℝ)) := by
  classical
  dsimp only
  rw [extend_inv_submatrix_eq_sub e he hK hF, Matrix.mul_sub]
  let O := {x : ι // x ∉ Set.range e}
  have hA : blockSchurNorm w r (p ∘ e) ((D * K⁻¹).submatrix id e) ≤
      blockSchurNorm w r p (D * K⁻¹) := by
    apply weightedSchurNorm_mono_of_nnnorm_le
    intro y t
    change ‖blockNorm r (p ∘ e) ((D * K⁻¹).submatrix id e) y t‖₊ ≤
      ‖blockNorm r p (D * K⁻¹) y t‖₊
    exact nnnorm_le_nnnorm_of_nonneg_of_le
      (blockNorm_nonneg norm_nonneg _ _ _ y t)
      (l2_blockNorm_submatrix_le_of_fiber_subset (D * K⁻¹) r p r (p ∘ e)
        (e := id) (f := e) Function.injective_id he
        (fun _ h ↦ h) (fun _ h ↦ h))
  have hB : blockSchurNorm w r (p ∘ (Subtype.val : O → ι))
      ((D * K⁻¹).submatrix id (Subtype.val : O → ι)) ≤
      blockSchurNorm w r p (D * K⁻¹) := by
    apply weightedSchurNorm_mono_of_nnnorm_le
    intro y t
    change ‖blockNorm r (p ∘ (Subtype.val : O → ι))
      ((D * K⁻¹).submatrix id (Subtype.val : O → ι)) y t‖₊ ≤
        ‖blockNorm r p (D * K⁻¹) y t‖₊
    exact nnnorm_le_nnnorm_of_nonneg_of_le
      (blockNorm_nonneg norm_nonneg _ _ _ y t)
      (l2_blockNorm_submatrix_le_of_fiber_subset (D * K⁻¹) r p r (p ∘ Subtype.val)
        (e := id) (f := (Subtype.val : O → ι)) Function.injective_id Subtype.val_injective
        (fun _ h ↦ h) (fun _ h ↦ h))
  have hC : blockSchurNorm z (p ∘ (Subtype.val : O → ι)) (p ∘ e)
      (K⁻¹.submatrix (Subtype.val : O → ι) e) ≤ blockSchurNorm z p p K⁻¹ := by
    apply weightedSchurNorm_mono_of_nnnorm_le
    intro y t
    change ‖blockNorm (p ∘ (Subtype.val : O → ι)) (p ∘ e)
      (K⁻¹.submatrix (Subtype.val : O → ι) e) y t‖₊ ≤ ‖blockNorm p p K⁻¹ y t‖₊
    exact nnnorm_le_nnnorm_of_nonneg_of_le
      (blockNorm_nonneg norm_nonneg _ _ _ y t)
      (l2_blockNorm_submatrix_le_of_fiber_subset K⁻¹ p p (p ∘ Subtype.val) (p ∘ e)
        (e := (Subtype.val : O → ι)) (f := e) Subtype.val_injective he
        (fun _ h ↦ h) (fun _ h ↦ h))
  simp only [← Matrix.mul_assoc]
  change (blockSchurNorm w r (p ∘ e)
    ((D * K⁻¹).submatrix id e -
      (D * K⁻¹).submatrix id (Subtype.val : O → ι) *
        (K⁻¹.submatrix (Subtype.val : O → ι) (Subtype.val : O → ι))⁻¹ *
        K⁻¹.submatrix (Subtype.val : O → ι) e) : ℝ) ≤ _
  have hprod := l2_blockSchurNorm_mul_le hwu r (p ∘ Subtype.val) (p ∘ e)
    ((D * K⁻¹).submatrix id (Subtype.val : O → ι) *
      (K⁻¹.submatrix (Subtype.val : O → ι) (Subtype.val : O → ι))⁻¹)
    (K⁻¹.submatrix (Subtype.val : O → ι) e)
  have hleft := l2_blockSchurNorm_mul_le huv r (p ∘ Subtype.val) (p ∘ Subtype.val)
    ((D * K⁻¹).submatrix id (Subtype.val : O → ι))
    (K⁻¹.submatrix (Subtype.val : O → ι) (Subtype.val : O → ι))⁻¹
  have hbound := (l2_blockSchurNorm_sub_le r (p ∘ e) _ _).trans
    (add_le_add hA (hprod.trans (mul_le_mul'
      (hleft.trans (mul_le_mul' hB le_rfl)) hC)))
  exact_mod_cast hbound.trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- Compatible weights bound the full zero-extended inverse of a principal compression by
its covariance and its complementary Schur correction. This is the identity observation
case of `l2_blockSchurNorm_mul_extend_inv_submatrix_le`. -/
theorem l2_blockSchurNorm_extend_inv_submatrix_le
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    {w u v : Y → Y → ℝ≥0} (p : ι → Y) (e : κ → ι)
    [DecidablePred (fun x ↦ x ∈ Set.range e)]
    (hwu : ∀ i j k, w i k ≤ u i j * w j k)
    (huv : ∀ i j k, u i k ≤ w i j * v j k)
    {K : Matrix ι ι 𝕜} (he : Function.Injective e) (hK : IsUnit K)
    (hF : IsUnit (K⁻¹.submatrix
      (Subtype.val : {x // x ∉ Set.range e} → ι)
      (Subtype.val : {x // x ∉ Set.range e} → ι))) :
    let F : Matrix {x : ι // x ∉ Set.range e} {x : ι // x ∉ Set.range e} 𝕜 :=
      K⁻¹.submatrix Subtype.val Subtype.val
    (blockSchurNorm w p (p ∘ e)
      (fun x y ↦ Function.extend e (fun z ↦ (K.submatrix e e)⁻¹ z y) 0 x) : ℝ) ≤
      blockSchurNorm w p p K⁻¹ + (blockSchurNorm w p p K⁻¹ : ℝ) ^ 2 *
        blockSchurNorm v (p ∘ Subtype.val) (p ∘ Subtype.val) F⁻¹ := by
  have h := l2_blockSchurNorm_mul_extend_inv_submatrix_le
    (ι := ι) (κ := κ) (𝕜 := 𝕜) (m := ι) (Y := Y) (w := w) (u := u) (v := v)
    (z := w) p p e hwu huv (1 : Matrix ι ι 𝕜) (K := K) he hK hF
  dsimp only at h ⊢
  let E : Matrix ι κ 𝕜 :=
    fun x y ↦ Function.extend e (fun t ↦ (K.submatrix e e)⁻¹ t y) 0 x
  change (blockSchurNorm w p (p ∘ e) ((1 : Matrix ι ι 𝕜) * E) : ℝ) ≤ _ at h
  simp only [Matrix.one_mul] at h
  have halg (x y : ℝ) : x * (1 + y * x) = x + x ^ 2 * y := by ring
  exact h.trans_eq (halg _ _)

omit [DecidableEq κ] in
/-- An upper bound on a positive definite operator gives the reciprocal
lower bound on every principal covariance, including an empty compression. -/
theorem inv_mul_sum_norm_sq_le_re_inv_submatrix_mulVec {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) {C : ℝ} (hC : 0 < C)
    (hle : ∀ v, re (star v ⬝ᵥ (B *ᵥ v)) ≤ C * re (star v ⬝ᵥ v))
    (e : κ → ι) (he : Function.Injective e) (f : κ → 𝕜) :
    C⁻¹ * ∑ i, ‖f i‖ ^ 2 ≤ re (star f ⬝ᵥ (B⁻¹.submatrix e e *ᵥ f)) := by
  have hlower (v : ι → 𝕜) :
      ∑ i, C⁻¹ * ‖v i‖ ^ 2 ≤ re (star v ⬝ᵥ (B⁻¹ *ᵥ v)) := by
    rw [← mul_sum, ← re_star_dotProduct_self]
    apply (inv_mul_le_iff₀ hC).2
    simpa only [one_mul] using
      mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec hB.isHermitian
        hB.posSemidef.re_dotProduct_nonneg hB.isUnit zero_lt_one hC
        (fun w ↦ by simpa only [one_mul] using hle w) v
  simpa only [← mul_sum] using sum_mul_norm_sq_le_re_submatrix he hlower f

open scoped Matrix.Norms.L2Operator in
/-- Zero extension along an injection preserves the norm on each selected
colour fibre. Empty fibres have norm zero. -/
theorem norm_toLp_extend_fiber_eq {X η J : Type*}
    [DecidableEq X] [Fintype η] [Fintype J] {e : J → X × η}
    (he : Function.Injective e) (v : J → 𝕜) (x : X) :
    ‖WithLp.toLp 2 (fun j ↦ Function.extend e v 0 (x, j))‖ =
      √(∑ i ∈ univ.filter (fun i ↦ (e i).1 = x), ‖v i‖ ^ 2) := by
  classical
  let s := univ.filter fun i ↦ (e i).1 = x
  have hp (i : J) (hi : i ∈ s) : (e i).1 = x := (mem_filter.1 hi).2
  have hinj : ∀ i ∈ s, ∀ j ∈ s, (e i).2 = (e j).2 → i = j :=
    fun i hi j hj hij ↦ he (Prod.ext ((hp i hi).trans (hp j hj).symm) hij)
  rw [EuclideanSpace.norm_eq]
  change √(∑ j, ‖Function.extend e v 0 (x, j)‖ ^ 2) = _
  congr 1
  rw [← sum_subset (subset_univ (s.image fun i ↦ (e i).2)) fun j _ hj ↦ ?_,
    sum_image hinj]
  · exact sum_congr rfl fun i hi ↦ by
      rw [show (x, (e i).2) = e i from Prod.ext (hp i hi).symm rfl,
        he.extend_apply]
  · have hn : (x, j) ∉ Set.range e := by
      rintro ⟨i, hi⟩
      have hi' : i ∈ s := mem_filter.2 ⟨mem_univ _, congrArg Prod.fst hi⟩
      exact hj (mem_image.2 ⟨i, hi', congrArg Prod.snd hi⟩)
    simp only [Function.extend_apply' _ _ _ hn, Pi.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

open scoped Matrix.Norms.L2Operator in
/-- Restricting a vector to selected coordinates decreases each fibre norm. -/
theorem sqrt_sum_norm_sq_restrict_fiber_le {X η J : Type*}
    [DecidableEq X] [Fintype η] [Fintype J] {e : J → X × η}
    (he : Function.Injective e) (v : X × η → 𝕜) (x : X) :
    √(∑ i ∈ univ.filter (fun i ↦ (e i).1 = x), ‖v (e i)‖ ^ 2) ≤
      ‖WithLp.toLp 2 (fun j ↦ v (x, j))‖ := by
  classical
  rw [← norm_toLp_extend_fiber_eq he (fun i ↦ v (e i)) x, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq]
  change √(∑ j, ‖Function.extend e (fun i ↦ v (e i)) 0 (x, j)‖ ^ 2) ≤
    √(∑ j, ‖v (x, j)‖ ^ 2)
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun j _ ↦ ?_
  by_cases h : (x, j) ∈ Set.range e
  · obtain ⟨i, hi⟩ := h
    rw [← hi, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

end RCLike

end Matrix
