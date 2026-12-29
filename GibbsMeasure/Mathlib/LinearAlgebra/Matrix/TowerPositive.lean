/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerNormaliser
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.EquivariantSplit

/-!
# The regulated tower identity from one positivity

The hypotheses `hC` (the compressions of the precisions of every level to the kernels of the steps
are nondegenerate) and `hAL` of `Matrix.towerLogNormaliser_eq_regulated` both follow from the
positivity of the regulated form `A + σ_totᵀ σ_tot + Q_kᵀ Q_k` of the composed slice:

* `Matrix.isUnit_det_compression_of_forall_pos`: a form positive on `ker Q` has nondegenerate
  compression to `ker Q`;
* `Matrix.transpose_marginalPrecision`, `Matrix.exists_dotProduct_marginalPrecision`: for a
  symmetric form positive on `ker Q` the marginal precision is symmetric and its value at `y` is
  the value of the form at the constrained minimiser `x`, `Q x = y`;
* `Matrix.isUnit_det_compression_towerPrecision_of_pos`: **`hC` from positivity on `ker Q_k`** of
  `P + ∑_{j<k} Q_{j+1}ᵀ S_j Q_{j+1}`, by induction along the tower: the marginal precision at `y`
  is the form at the minimiser, which lies in `ker Q_k`;
* `Matrix.towerLogNormaliser_eq_regulated_of_posDef`: **the regulated tower identity with the
  composed slice as one-shot slice**, under `hq`, `hA`, `hAD`, `hQD`, `hσD` and the single
  positivity `(A + σ_totᵀ σ_tot + Q_kᵀ S Q_k).PosDef` for a regulator `S` (`S = 1` in CMP-ID);
* `Matrix.posDef_add_of_forall_exists_sub_mulVec`,
  `Matrix.posDef_add_add_smul_of_forall_exists_sub_mulVec` (with the weight),
  `Matrix.towerLogNormaliser_eq_regulated_of_coercive`: **that positivity from coercivity modulo
  gauge**, `∀ x, ∃ v ∈ V, ∑ Γ (x - v)² ≤ K (xᵀ A x + w ‖Q_k x‖²)` with `Γ > 0`, `K > 0`, any
  weight `w` (the regulator `w • 1` of the identity, the source form `w = 1`), and the
  null directions of `V` gauge directions `D ω`: the shape of a gauge-fixed coercivity estimate (a
  multiscale slice theorem with the Hessian bounding the curl), with `V` the range of `D` or the
  unrestricted gauge directions;
* `Matrix.forall_exists_sub_le_of_gaugeFixed`: **gauge-fixed coercivity gives coercivity modulo
  gauge** (the Landau gauge `R Xᵀ (x - X μ) = 0`, reached within the gauge functions `N` whose
  Laplacians `R` fixes); `Matrix.exists_projection_laplacian`: such an `R` exists, the orthogonal
  projection onto `XᵀX N`;
* `LinearMap.forall_exists_sub_le_of_eq_sub_comp`: **coercivity modulo gauge passes from the
  block-sum average to the root average with the same constant** (the change of variables
  `ω ↦ ω - (block mean - root value)` of T. Bałaban, CMP 98 (1985), 17, (88), linearised), given
  the exact identities `Q^B = Q - D̄ Λ`, `Q^B D = D̄ Q'`, `Λ D = ρ - Q'` and `Q'` onto on `ker ρ`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-! ### Forms positive on the kernel of a constraint -/

section Kernel

variable {Q : Matrix m n ℝ} {P : Matrix n n ℝ}

omit [DecidableEq n] in
/-- `x ⬝ (Aᵀ B A) x = (A x) ⬝ B (A x)`. -/
theorem dotProduct_transpose_mul_mul_mulVec {k : Type*} [Fintype k] (F : Matrix n k ℝ)
    (B : Matrix n n ℝ) (v : k → ℝ) :
    v ⬝ᵥ ((Fᵀ * B * F) *ᵥ v) = (F *ᵥ v) ⬝ᵥ (B *ᵥ (F *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **A form positive on `ker Q` has nondegenerate compression to `ker Q`.** -/
theorem isUnit_det_compression_of_forall_pos (hQ : IsUnit (Q * Qᵀ).det)
    (hP : ∀ x, Q *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) :
    IsUnit (compression (kernelProj Q) P).det := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  have hFinj : Function.Injective F.mulVec := fun v w h ↦ by
    have h' := congrArg (Fᵀ *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hF)) h'
  have hG : IsUnit (Fᵀ * P * F).det := by
    refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w hvw ↦ ?_)
    by_contra hne
    have hd : v - w ≠ 0 := sub_ne_zero.2 hne
    have h0 : (Fᵀ * P * F) *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
    have hx : F *ᵥ (v - w) ≠ 0 := fun h ↦ hd (hFinj (by rw [h, mulVec_zero]))
    have hQx : Q *ᵥ (F *ᵥ (v - w)) = 0 := by rw [mulVec_mulVec, hQF, zero_mulVec]
    have h₁ := hP _ hQx hx
    rw [← dotProduct_transpose_mul_mul_mulVec, h0, dotProduct_zero] at h₁
    exact lt_irrefl _ h₁
  have h := det_compression_kernelProj_mul e hQF hQ P
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, zero_mul] at h
  exact hG.ne_zero h.symm

/-- **The marginal precision of a symmetric form is symmetric.** -/
theorem transpose_marginalPrecision (hPs : Pᵀ = P) :
    (marginalPrecision P Q)ᵀ = marginalPrecision P Q := by
  have hC : (compression (kernelProj Q) P)ᵀ = compression (kernelProj Q) P := by
    rw [compression, transpose_add, transpose_sub, transpose_one, transpose_mul, transpose_mul,
      transpose_kernelProj, hPs, Matrix.mul_assoc]
  rw [marginalPrecision]
  set H := Qᵀ * (Q * Qᵀ)⁻¹
  set X := kernelProj Q * (compression (kernelProj Q) P)⁻¹ * kernelProj Q with hXdef
  have hX : Xᵀ = X := by
    rw [hXdef, transpose_mul, transpose_mul, transpose_kernelProj, transpose_nonsing_inv, hC,
      Matrix.mul_assoc]
  simp only [transpose_sub, transpose_mul, transpose_transpose, hPs, hX, Matrix.mul_assoc]

/-- **The marginal precision is the form at the constrained minimiser**: for a symmetric form
positive on `ker Q` and every `y`, some `x` with `Q x = y` has `x ⬝ P x = y ⬝ M(P, Q) y`. -/
theorem exists_dotProduct_marginalPrecision (hQ : IsUnit (Q * Qᵀ).det) (hPs : Pᵀ = P)
    (hP : ∀ x, Q *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) (y : m → ℝ) :
    ∃ x, Q *ᵥ x = y ∧ x ⬝ᵥ (P *ᵥ x) = y ⬝ᵥ (marginalPrecision P Q *ᵥ y) := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  set H := Qᵀ * (Q * Qᵀ)⁻¹ with hH
  set G := Fᵀ * P * F with hGdef
  have hGu : IsUnit G.det := by
    have h := det_compression_kernelProj_mul e hQF hQ P
    rw [← hGdef] at h
    rw [← h]
    exact (isUnit_det_compression_of_forall_pos hQ hP).mul hF
  have hGs : Gᵀ = G := by
    rw [hGdef, transpose_mul, transpose_mul, transpose_transpose, hPs, Matrix.mul_assoc]
  have hGis : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGs]
  have hQH : Q * H = 1 := by rw [hH, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ]
  set X := H - F * G⁻¹ * Fᵀ * P * H with hX
  have hQX : Q * X = 1 := by
    rw [hX, Matrix.mul_sub, hQH]
    simp only [← Matrix.mul_assoc, hQF, Matrix.zero_mul, sub_zero]
  have hGG : G⁻¹ * G = 1 := nonsing_inv_mul _ hGu
  have hXPX : Xᵀ * P * X = marginalPrecision P Q := by
    rw [marginalPrecision_eq e hQF hF hQ (P := P) hGu, ← hH, hX]
    have hFt : (F * G⁻¹ * Fᵀ * P * H)ᵀ = Hᵀ * P * F * G⁻¹ * Fᵀ := by
      simp only [transpose_mul, transpose_transpose, hPs, hGis, Matrix.mul_assoc]
    have hmid : Hᵀ * P * F * G⁻¹ * Fᵀ * P * (F * G⁻¹ * Fᵀ * P * H) =
        Hᵀ * P * F * G⁻¹ * Fᵀ * P * H := by
      have : Hᵀ * P * F * G⁻¹ * Fᵀ * P * (F * G⁻¹ * Fᵀ * P * H) =
          Hᵀ * P * F * (G⁻¹ * (Fᵀ * P * F) * G⁻¹) * Fᵀ * P * H := by
        simp only [Matrix.mul_assoc]
      rw [this, ← hGdef, hGG, Matrix.one_mul]
    rw [transpose_sub, hFt, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hmid]
    have h₁ : Hᵀ * P * (F * G⁻¹ * Fᵀ * P * H) = Hᵀ * P * F * G⁻¹ * Fᵀ * P * H := by
      simp only [Matrix.mul_assoc]
    have h₂ : Hᵀ * P * F * G⁻¹ * Fᵀ * P * H = Hᵀ * P * F * G⁻¹ * Fᵀ * P * H := rfl
    rw [h₁]
    abel
  refine ⟨X *ᵥ y, by rw [mulVec_mulVec, hQX, one_mulVec], ?_⟩
  rw [← hXPX, ← dotProduct_transpose_mul_mul_mulVec]

omit [DecidableEq n] in
/-- `x ⬝ (Fᵀ F) x = (F x) ⬝ (F x)`. -/
theorem dotProduct_transpose_mul_self_mulVec {k : Type*} [Fintype k] (F : Matrix k n ℝ)
    (v : n → ℝ) : v ⬝ᵥ ((Fᵀ * F) *ᵥ v) = (F *ᵥ v) ⬝ᵥ (F *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]


omit [DecidableEq n] [DecidableEq m] in
/-- **Positivity of the regulated form from coercivity modulo gauge** (the shape of a gauge-fixed
coercivity estimate, e.g. a multiscale slice theorem): for `A` symmetric, if every `Y` is within
`K (Yᵀ A Y + ‖Q Y‖²)`, `K > 0`, of a direction `v ∈ V` in the norm weighted by `Γ > 0`, the
directions of `V` on which `Yᵀ A Y + ‖Q Y‖²` vanishes are gauge directions `D ω`, and the slice
`σ` has `σ D` invertible, then `A + σᵀ σ + Qᵀ Q` is positive definite. With `V` the range of `D`
the second hypothesis is trivial; with `V` the unrestricted gauge directions it is the root
renormalisation of the gauge functions. -/
theorem posDef_add_of_forall_exists_sub_mulVec {G : Type*} [Fintype G] [DecidableEq G]
    {A : Matrix n n ℝ} (hA : Aᵀ = A) (σ : Matrix G n ℝ) {D : Matrix n G ℝ}
    (hσD : IsUnit (σ * D).det) (Γ : n → ℝ) (hΓ : ∀ i, 0 < Γ i) {K : ℝ} (hK : 0 < K)
    (V : Set (n → ℝ)) (hV : ∀ v ∈ V, v ⬝ᵥ (A *ᵥ v) + (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 → ∃ ω, v = D *ᵥ ω)
    (hcoer : ∀ Y, ∃ v ∈ V, ∑ i, Γ i * (Y - v) i ^ 2 ≤
      K * (Y ⬝ᵥ (A *ᵥ Y) + (Q *ᵥ Y) ⬝ᵥ (Q *ᵥ Y))) :
    (A + σᵀ * σ + Qᵀ * Q).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_add, hA,
      transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]
  rw [star_trivial, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_transpose_mul_self_mulVec, dotProduct_transpose_mul_self_mulVec]
  obtain ⟨v, hvV, hω⟩ := hcoer x
  have hΓ0 : 0 ≤ ∑ i, Γ i * (x - v) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _)
  have ha : 0 ≤ x ⬝ᵥ (A *ᵥ x) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) :=
    nonneg_of_mul_nonneg_right (hΓ0.trans hω) hK
  have hb : 0 ≤ (σ *ᵥ x) ⬝ᵥ (σ *ᵥ x) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  by_contra hle
  push Not at hle
  have ha0 : x ⬝ᵥ (A *ᵥ x) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by linarith
  have hb0 : (σ *ᵥ x) ⬝ᵥ (σ *ᵥ x) = 0 := by linarith
  rw [ha0, mul_zero] at hω
  have hxv : x = v := by
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hΓ i).le (sq_nonneg ((x - v) i))).1 (le_antisymm hω hΓ0) i
      (Finset.mem_univ i)
    have h' := (mul_eq_zero.1 h).resolve_left (hΓ i).ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this
  obtain ⟨ω, hvD⟩ := hV v hvV (hxv ▸ ha0)
  have hxD : x = D *ᵥ ω := hxv.trans hvD
  have hσx : σ *ᵥ x = 0 := dotProduct_self_eq_zero.1 hb0
  have hω0 : ω = 0 := by
    have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hσD)
    refine hinj ?_
    rw [← mulVec_mulVec, ← hxD, hσx, mulVec_zero]
  exact hx (by rw [hxD, hω0, mulVec_zero])

omit [DecidableEq n] [DecidableEq m] in
/-- **Positivity of the regulated form from weighted coercivity modulo gauge**:
`posDef_add_of_forall_exists_sub_mulVec` with a weight `w` of the constraint penalty, of any sign:
for `A` symmetric, if every `Y` is within `K (Yᵀ A Y + w ‖Q Y‖²)`, `K > 0`, of a direction
`v ∈ V` in the norm weighted by `Γ > 0`, the directions of `V` on which `Yᵀ A Y + w ‖Q Y‖²`
vanishes are gauge directions `D ω`, and the slice `σ` has `σ D` invertible, then
`A + σᵀ σ + w Qᵀ Q` is positive definite. -/
theorem posDef_add_add_smul_of_forall_exists_sub_mulVec {G : Type*} [Fintype G] [DecidableEq G]
    {A : Matrix n n ℝ} (hA : Aᵀ = A) (σ : Matrix G n ℝ) {D : Matrix n G ℝ}
    (hσD : IsUnit (σ * D).det) (Γ : n → ℝ) (hΓ : ∀ i, 0 < Γ i) {K : ℝ} (hK : 0 < K)
    (V : Set (n → ℝ)) (w : ℝ)
    (hV : ∀ v ∈ V, v ⬝ᵥ (A *ᵥ v) + w * ((Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)) = 0 → ∃ ω, v = D *ᵥ ω)
    (hcoer : ∀ Y, ∃ v ∈ V, ∑ i, Γ i * (Y - v) i ^ 2 ≤
      K * (Y ⬝ᵥ (A *ᵥ Y) + w * ((Q *ᵥ Y) ⬝ᵥ (Q *ᵥ Y)))) :
    (A + σᵀ * σ + w • (Qᵀ * Q)).PosDef := by
  have hAw : (A + w • (Qᵀ * Q))ᵀ = A + w • (Qᵀ * Q) := by
    rw [transpose_add, hA, transpose_smul, transpose_mul, transpose_transpose]
  have hval (v : n → ℝ) : v ⬝ᵥ ((A + w • (Qᵀ * Q)) *ᵥ v) +
      ((0 : Matrix m n ℝ) *ᵥ v) ⬝ᵥ ((0 : Matrix m n ℝ) *ᵥ v) =
      v ⬝ᵥ (A *ᵥ v) + w * ((Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)) := by
    rw [zero_mulVec, zero_dotProduct, add_zero, add_mulVec, dotProduct_add, smul_mulVec,
      dotProduct_smul, dotProduct_transpose_mul_self_mulVec, smul_eq_mul]
  have hPD := posDef_add_of_forall_exists_sub_mulVec (Q := (0 : Matrix m n ℝ)) hAw σ hσD Γ hΓ hK
    V (fun v hv h ↦ hV v hv (by rwa [hval] at h))
    (fun x ↦ (hcoer x).imp fun v hv ↦ ⟨hv.1, by rw [hval]; exact hv.2⟩)
  rw [add_right_comm]
  simpa only [transpose_zero, Matrix.zero_mul, add_zero] using hPD

end Kernel

/-! ### `hC` along a tower -/

section Tower

universe u v

/-- **`hC` from positivity on `ker Q_k`**: for symmetric `P` and `S_j` and surjective steps, if
`P + ∑_{j<k} Q_{j+1}ᵀ S_j Q_{j+1}` is positive on `ker Q_k`, the compression of every precision
`P_j`, `j < k`, to `ker q_j` is nondegenerate. -/
theorem isUnit_det_compression_towerPrecision_of_pos : ∀ (k : ℕ) {Y : ℕ → Type u}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : Matrix (Y 0) (Y 0) ℝ),
    (∀ j, (S j)ᵀ = S j) → Pᵀ = P → (∀ j < k, IsUnit (q j * (q j)ᵀ).det) →
    (∀ x, towerConstraint q k *ᵥ x = 0 → x ≠ 0 →
      0 < x ⬝ᵥ ((P + towerPullback q S k) *ᵥ x)) →
    ∀ j < k, IsUnit (compression (kernelProj (q j)) (towerPrecision q S P j)).det
  | 0, _, _, _, _, _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, Y, _, _, q, S, P, hS, hPs, hq, hpos, j, hj => by
    have hq0 := hq 0 (Nat.succ_pos k)
    have hP0 : ∀ x, q 0 *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx hx0 ↦ by
      have h := hpos x (by rw [towerConstraint_succ, ← mulVec_mulVec, hx, mulVec_zero]) hx0
      have hpb : towerPullback q S (k + 1) *ᵥ x = 0 := by
        change ((q 0)ᵀ * (S 0 + towerPullback (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1))
          (fun j ↦ S (j + 1)) k) * q 0) *ᵥ x = 0
        rw [← mulVec_mulVec, hx, mulVec_zero]
      rwa [add_mulVec, hpb, add_zero] at h
    rcases j with _ | j
    · rw [towerPrecision_zero]
      exact isUnit_det_compression_of_forall_pos hq0 hP0
    · rw [towerPrecision_succ]
      refine isUnit_det_compression_towerPrecision_of_pos k (Y := fun j ↦ Y (j + 1))
        (fun j ↦ q (j + 1)) (fun j ↦ S (j + 1)) _ (fun j ↦ hS (j + 1)) ?_
        (fun j hj ↦ hq (j + 1) (by omega)) ?_ j (by omega)
      · rw [transpose_add, transpose_marginalPrecision hPs, hS 0]
      · intro y hy hy0
        obtain ⟨x, hxy, hxP⟩ := exists_dotProduct_marginalPrecision hq0 hPs hP0 y
        have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [← hxy, h, mulVec_zero])
        have h := hpos x (by rw [towerConstraint_succ, ← mulVec_mulVec, hxy]; exact hy) hx0
        change 0 < x ⬝ᵥ ((P + (q 0)ᵀ * (S 0 + towerPullback (Y := fun j ↦ Y (j + 1))
          (fun j ↦ q (j + 1)) (fun j ↦ S (j + 1)) k) * q 0) *ᵥ x) at h
        rw [add_mulVec, dotProduct_add, hxP, dotProduct_transpose_mul_mul_mulVec, hxy,
          ← dotProduct_add, ← add_mulVec] at h
        rwa [add_assoc]

end Tower

/-! ### The regulated identity with the composed slice -/

section Regulated

universe u v

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v}
  [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- **The regulated tower identity from one positivity** (CMP-ID, exact form, with the composed
slice as one-shot slice): for a tower with surjective steps, a symmetric fine form `A` with
`A D = 0` for the gauge directions `D` in the kernel of `Q_k`, a composed slice with
`|det (σ_tot D)| = 1`, and a regulator `S` with the regulated form
`A + σ_totᵀ σ_tot + Q_kᵀ S Q_k` positive definite:
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + σ_totᵀ σ_tot + Q_kᵀ S Q_k)
  + ½ log det (S + M(A + σ_totᵀ σ_tot, Q_k))`. The source form is `S = 1`. -/
theorem towerLogNormaliser_eq_regulated_of_posDef (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (S : Matrix (Y k) (Y k) ℝ) (hPD : (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
      (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k =
      ((Fintype.card (Y 0) : ℝ) - Fintype.card (Y k)) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
          (towerConstraint q k)ᵀ * S * towerConstraint q k).det / 2 +
        Real.log (S + marginalPrecision (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k)
          (towerConstraint q k)).det / 2 := by
  have hσDu : IsUnit (towerSlice q σ₀ σ k * D).det :=
    isUnit_iff_ne_zero.2 fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD
  have hC : ∀ j < k, IsUnit (compression (kernelProj (q j))
      (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j)).det := by
    refine isUnit_det_compression_towerPrecision_of_pos k q _ _
      (fun j ↦ by rw [transpose_mul, transpose_transpose])
      (by rw [transpose_add, hA, transpose_mul, transpose_transpose]) hq fun x hx hx0 ↦ ?_
    have h := hPD.dotProduct_mulVec_pos hx0
    have hQ : ((towerConstraint q k)ᵀ * S * towerConstraint q k) *ᵥ x = 0 := by
      rw [← mulVec_mulVec, hx, mulVec_zero]
    rw [add_mulVec _ _ x, hQ, add_zero, star_trivial] at h
    rwa [add_assoc, ← transpose_towerSlice_mul_self]
  rw [towerLogNormaliser_eq_regulated q hA σ₀ σ k hq hAD hQD hσD hC _ hσDu S hPD, hσD,
    Real.log_one, add_zero]

/-- **The regulated tower identity from coercivity modulo gauge**, with any weight `w` of the
constraint penalty: the hypothesis `hPD` of `towerLogNormaliser_eq_regulated_of_posDef` for the
regulator `S = w • 1` from a weighted coercivity of `A + w Q_kᵀ Q_k` modulo directions `V` whose
null directions are gauge directions `D ω` (`posDef_add_of_forall_exists_sub_mulVec` for the form
`A + w Q_kᵀ Q_k`):
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + σ_totᵀ σ_tot + w Q_kᵀ Q_k)
  + ½ log det (w + M(A + σ_totᵀ σ_tot, Q_k))`. The source form is `w = 1`. -/
theorem towerLogNormaliser_eq_regulated_of_coercive (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (Γ : Y 0 → ℝ) (hΓ : ∀ i, 0 < Γ i) {K : ℝ} (hK : 0 < K) (V : Set (Y 0 → ℝ)) (w : ℝ)
    (hV : ∀ v ∈ V, v ⬝ᵥ (A *ᵥ v) +
      w * ((towerConstraint q k *ᵥ v) ⬝ᵥ (towerConstraint q k *ᵥ v)) = 0 → ∃ ω, v = D *ᵥ ω)
    (hcoer : ∀ x, ∃ v ∈ V, ∑ i, Γ i * (x - v) i ^ 2 ≤
      K * (x ⬝ᵥ (A *ᵥ x) + w * ((towerConstraint q k *ᵥ x) ⬝ᵥ (towerConstraint q k *ᵥ x)))) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k =
      ((Fintype.card (Y 0) : ℝ) - Fintype.card (Y k)) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
          w • ((towerConstraint q k)ᵀ * towerConstraint q k)).det / 2 +
        Real.log (w • 1 + marginalPrecision (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k)
          (towerConstraint q k)).det / 2 := by
  have hσDu : IsUnit (towerSlice q σ₀ σ k * D).det :=
    isUnit_iff_ne_zero.2 fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD
  have e : (towerConstraint q k)ᵀ * (w • (1 : Matrix (Y k) (Y k) ℝ)) * towerConstraint q k =
      w • ((towerConstraint q k)ᵀ * towerConstraint q k) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← e]
  refine towerLogNormaliser_eq_regulated_of_posDef q hA σ₀ σ k hq hAD hQD hσD _ ?_
  rw [e]
  exact posDef_add_add_smul_of_forall_exists_sub_mulVec hA (towerSlice q σ₀ σ k) hσDu Γ hΓ hK V w
    hV hcoer

end Regulated

section GaugeFixed

/-- **Gauge-fixed coercivity gives coercivity modulo gauge** (the Landau gauge, the first step of
`Matrix.sum_mul_norm_sq_le_gaugeFixed`): if every `x` satisfies the gauge-fixed bound
`∑ Γ x² ≤ K (xᵀ A x + ‖R Xᵀ x‖² + w ‖Q x‖²)`, any weight `w` (the form of the flat coercivity
`Multiscale.exists_sum_mul_norm_sq_le_gaugeFixed_one`), `R` fixes the Laplacians `XᵀX μ` of the
gauge functions `μ ∈ N` and every `R f` is one, `A` is symmetric and annihilates the gauge
directions, and `Q` kills those of `N`, then every `x` is within `K (xᵀ A x + w ‖Q x‖²)` of a
gauge direction `X μ`, `μ ∈ N`: `μ` with `XᵀX μ = R Xᵀ x` puts `x - X μ` in the Landau gauge. -/
theorem forall_exists_sub_le_of_gaugeFixed {V Λ B : Type*} [Fintype V] [Fintype Λ] [Fintype B]
    (X : Matrix V Λ ℝ) (R : Matrix Λ Λ ℝ) {A : Matrix V V ℝ} (hA : Aᵀ = A) (Q : Matrix B V ℝ)
    (N : Set (Λ → ℝ)) (Γ : V → ℝ) (K w : ℝ)
    (hRN : ∀ μ ∈ N, R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ ∈ N, Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) (hAX : ∀ μ, A *ᵥ (X *ᵥ μ) = 0)
    (hQX : ∀ μ ∈ N, Q *ᵥ (X *ᵥ μ) = 0)
    (hfix : ∀ x, ∑ i, Γ i * x i ^ 2 ≤ K * (x ⬝ᵥ (A *ᵥ x) + ∑ g, (R *ᵥ (Xᵀ *ᵥ x)) g ^ 2 +
      w * ((Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)))) (x : V → ℝ) :
    ∃ μ ∈ N, ∑ i, Γ i * (x - X *ᵥ μ) i ^ 2 ≤
      K * (x ⬝ᵥ (A *ᵥ x) + w * ((Q *ᵥ x) ⬝ᵥ (Q *ᵥ x))) := by
  obtain ⟨μ, hμ, hXX⟩ := hsol (Xᵀ *ᵥ x)
  refine ⟨μ, hμ, ?_⟩
  have hR : R *ᵥ (Xᵀ *ᵥ (x - X *ᵥ μ)) = 0 := by
    rw [mulVec_sub, mulVec_sub, hRN μ hμ, hXX, sub_self]
  have hAx : (x - X *ᵥ μ) ⬝ᵥ (A *ᵥ (x - X *ᵥ μ)) = x ⬝ᵥ (A *ᵥ x) := by
    have h₁ : (X *ᵥ μ) ⬝ᵥ (A *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA, hAX, zero_dotProduct]
    rw [mulVec_sub, hAX, sub_zero, sub_dotProduct, h₁, sub_zero]
  have hQx : Q *ᵥ (x - X *ᵥ μ) = Q *ᵥ x := by
    rw [mulVec_sub, hQX μ hμ, sub_zero]
  have h := hfix (x - X *ᵥ μ)
  rw [hR, hAx, hQx] at h
  simpa only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] using h

/-- **The orthogonal projection onto the Laplacians of `N`** (the witness of the hypotheses on `R`
of `Matrix.forall_exists_sub_le_of_gaugeFixed`, the Landau projection of the flat coercivity): for
every `X` and every submodule `N`, the orthogonal projection `R` onto `XᵀX N` fixes the Laplacians
`XᵀX μ`, `μ ∈ N`, every `R f` is one of them, and `R` kills the vectors orthogonal to them
(`Matrix.exists_projection_commute` for the empty family). -/
theorem exists_projection_laplacian {V Λ : Type*} [Fintype V] [Fintype Λ]
    (X : Matrix V Λ ℝ) (N : Submodule ℝ (Λ → ℝ)) :
    ∃ R : Matrix Λ Λ ℝ, R * R = R ∧ (∀ μ ∈ N, R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
      (∀ f, ∃ μ ∈ N, Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
      ∀ v, (∀ μ ∈ N, v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0 := by
  classical
  obtain ⟨R, hfix, hmem, hkill, -⟩ := exists_projection_commute (σ := fun e : Empty ↦ e.elim)
    (N.map (Matrix.toLin' (Xᵀ * X))) (fun e ↦ e.elim) (fun e ↦ e.elim)
  have hXX (μ : Λ → ℝ) : Xᵀ *ᵥ (X *ᵥ μ) = Matrix.toLin' (Xᵀ * X) μ := by
    rw [Matrix.toLin'_apply, mulVec_mulVec]
  refine ⟨R, ?_, fun μ hμ ↦ ?_, fun f ↦ ?_, fun v hv ↦ hkill v fun w hw ↦ ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun f ↦ ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
    exact hfix _ (hmem f)
  · rw [hXX]
    exact hfix _ (Submodule.mem_map_of_mem hμ)
  · obtain ⟨μ, hμ, he⟩ := Submodule.mem_map.1 (hmem f)
    exact ⟨μ, hμ, by rw [hXX, he]⟩
  · obtain ⟨μ, hμ, rfl⟩ := Submodule.mem_map.1 hw
    rw [← hXX]
    exact hv μ hμ

end GaugeFixed

end Matrix

namespace LinearMap

/-- **Coercivity modulo gauge passes from the block-sum average to the root average** (exit (i) of
the transfer, with the same constant): let `D : Ω → X` be the gauge directions, `Q` the root
average and `Q^B = Q - D̄ Λ` the block-sum average, with `Q^B D = D̄ Q'` and `Λ D = ρ - Q'`
(T. Bałaban, CMP 99 (1985), 389, (3.114)–(3.115); CMP 98 (1985), 17, (88), linearised), `Q'` onto
on `ker ρ`, and an energy `a` invariant along the gauge directions. If every `x` is within
`K (a x + E (Q^B x))` of a gauge direction in a gauge `n`, so it is within `K (a x + E (Q x))`.
For `x' = x - D ω₁`, `ρ ω₁ = 0`, `Q' ω₁ = -Λ x`: `Λ x' = 0`, `Q D ω₁ = D̄ ρ ω₁ = 0`, hence
`Q^B x' = Q x` and `a x' = a x`. -/
theorem forall_exists_sub_le_of_eq_sub_comp {R X Y Ω Ωc : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Ω] [Module R Ω]
    [AddCommGroup Ωc] [Module R Ωc] {Q QB : X →ₗ[R] Y} {D : Ω →ₗ[R] X} {Dbar : Ωc →ₗ[R] Y}
    {Λ : X →ₗ[R] Ωc} {Q' ρ : Ω →ₗ[R] Ωc} (hQB : QB = Q - Dbar ∘ₗ Λ) (hQBD : QB ∘ₗ D = Dbar ∘ₗ Q')
    (hΛD : Λ ∘ₗ D = ρ - Q') (hQ' : ∀ z, ∃ ω, ρ ω = 0 ∧ Q' ω = z) {a : X → ℝ}
    (ha : ∀ x ω, a (x - D ω) = a x) (n : X → ℝ) (E : Y → ℝ) (K : ℝ)
    (hB : ∀ x, ∃ ω, n (x - D ω) ≤ K * (a x + E (QB x))) :
    ∀ x, ∃ ω, n (x - D ω) ≤ K * (a x + E (Q x)) := by
  intro x
  obtain ⟨ω₁, hρ, hq⟩ := hQ' (-Λ x)
  have hΛ : Λ (x - D ω₁) = 0 := by
    have h := congrArg (· ω₁) hΛD
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, hρ, hq, zero_sub] at h
    rw [map_sub, h, sub_neg_eq_add, add_neg_cancel]
  have hQD : Q (D ω₁) = 0 := by
    have h₁ := congrArg (· ω₁) hQBD
    have h₂ := congrArg (· ω₁) hΛD
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, hQB, hρ, zero_sub] at h₁ h₂
    rw [h₂, map_neg, sub_neg_eq_add] at h₁
    exact add_eq_right.1 h₁
  have hx : QB (x - D ω₁) = Q x := by
    rw [hQB, LinearMap.sub_apply, LinearMap.comp_apply, hΛ, map_zero, sub_zero, map_sub, hQD,
      sub_zero]
  obtain ⟨ω₂, h⟩ := hB (x - D ω₁)
  refine ⟨ω₁ + ω₂, ?_⟩
  rw [ha, hx] at h
  rwa [map_add, ← sub_sub]

end LinearMap

/-! ### Axiom guards -/

/-- info:
'Matrix.posDef_add_add_smul_of_forall_exists_sub_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_add_add_smul_of_forall_exists_sub_mulVec
