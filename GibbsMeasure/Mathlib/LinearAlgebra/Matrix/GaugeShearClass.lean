/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeShearLandau
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerClassDiagonal
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# One class of a class-diagonal Gaussian tower with a gauge slice

Each index of the matrices of a Gaussian tower with a gauge slice carries a class (a proposition),
and every matrix is class-diagonal: an entry vanishes when the classes of its row and of its
column differ. Then the shear identities, the invertibility of `q qᵀ`, the Landau projection and
the positivity of the Landau form, hypotheses of the Landau form of the tower normaliser
(`Matrix.towerLogNormaliser_eq_landau`), restrict to the indices of one class. The hypothesis
`|det (σ_tot X C_R)| = 1` does not: the restricted `|det (σ_tot' X' C_R')| = 1` does not follow
from the full one, and it is ASSUMED for the restricted tower
(`Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff`).

* `Matrix.abs_det_toSquareBlockProp_eq_one_of_blockTriangular`: a class-diagonal block-triangular
  matrix whose diagonal blocks, and their parts of the other class, have `|det| = 1` has
  `|det| = 1` on one class (`Matrix.twoBlockTriangular_det` on each block);
* `Matrix.abs_det_submatrix_eq_one_of_blockTriangular`: the same for the matrix reindexed by an
  injection onto the class;
* `Matrix.landauProjection_submatrix_eq_of_not_iff`: the Landau projection restricts to the Landau
  projection of the restricted data (it fixes `Δ (ker T)` and kills its orthogonal complement,
  `Matrix.eq_landauProjection_of_forall_fix`);
* `Matrix.shear_submatrix_of_not_iff`: the shear identities and the frame restrict;
* `Matrix.isUnit_det_submatrix_mul_transpose_of_not_iff`: `q qᵀ` invertible restricts;
* `Matrix.posDef_landau_submatrix_of_not_iff`: the Landau form restricts to the Landau form of the
  restricted data, which is positive definite with the full one;
* `Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff`: the Landau form of the normaliser of
  the restricted tower, for every basis of the kernel of the restricted constraint (one exists),
  given `|det (σ_tot X C_R)| = 1` for the restricted slice.
-/

@[expose] public section

namespace Matrix

universe u v

/-- **One class of a class-diagonal block-triangular matrix**: if `M` is block triangular for
`β`, does not couple the class `p` and its complement, and every diagonal block of `M` and every
part of a diagonal block outside the class `p` has determinant of absolute value `1`, then the
restriction of `M` to the class `p` has `|det| = 1`: it is block triangular, and the determinant
of each of its blocks is that of the block of `M` divided by that of its part outside `p`
(`Matrix.twoBlockTriangular_det`). -/
theorem abs_det_toSquareBlockProp_eq_one_of_blockTriangular {m α R : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix m m R} {β : m → α} (hM : M.BlockTriangular β) (p : m → Prop) [DecidablePred p]
    (hp : ∀ i j, ¬(p i ↔ p j) → M i j = 0)
    (hblock : ∀ i, |(M.toSquareBlock β (β i)).det| = 1)
    (hcompl : ∀ i, |(M.toSquareBlockProp fun c ↦ β c = β i ∧ ¬p c).det| = 1) :
    |(M.toSquareBlockProp p).det| = 1 := by
  have hMP : (M.toSquareBlockProp p).BlockTriangular (β ∘ Subtype.val) := hM.submatrix
  rw [hMP.det, Finset.abs_prod]
  refine Finset.prod_eq_one fun v hv ↦ ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
  have h2 := twoBlockTriangular_det (M.toSquareBlock β (β x.1)) (fun c ↦ p c.1)
    fun i hi j hj ↦ hp i.1 j.1 fun h ↦ hi (h.2 hj)
  let e' : {z : {g // β g = β x.1} // ¬p z.1} ≃ {g // β g = β x.1 ∧ ¬p g} :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h5 : (M.toSquareBlock β (β x.1)).toSquareBlockProp (fun c ↦ ¬p c.1) =
      (M.toSquareBlockProp fun c ↦ β c = β x.1 ∧ ¬p c).submatrix e' e' := by
    ext i j
    rfl
  have h6 := hcompl x.1
  rw [← det_submatrix_equiv_self e', ← h5] at h6
  have h3 := hblock x.1
  rw [h2, abs_mul, h6, mul_one] at h3
  let e : {y : {g // p g} // (β ∘ Subtype.val) y = (β ∘ Subtype.val) x} ≃
      {z : {g // β g = β x.1} // p z.1} :=
    { toFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      invFun := fun z ↦ ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h4 : (M.toSquareBlockProp p).toSquareBlock (β ∘ Subtype.val) ((β ∘ Subtype.val) x) =
      ((M.toSquareBlock β (β x.1)).toSquareBlockProp fun c ↦ p c.1).submatrix e e := by
    ext i j
    rfl
  rw [h4, det_submatrix_equiv_self]
  exact h3

/-- **The Landau projection of one class**: if `X` and `T` do not couple the classes of their
rows and columns, `C_B` spans `ker T` with `Kᵀ K` invertible, `K = Xᵀ X C_B`, and `C_B'` spans
the kernel of the restriction `T'` of `T` with `K'ᵀ K'` invertible, `K' = X'ᵀ X' C_B'`, then
the restriction of `K (Kᵀ K)⁻¹ Kᵀ` to the class is `K' (K'ᵀ K')⁻¹ K'ᵀ`: the restriction fixes
`X'ᵀ X' μ` for `μ ∈ ker T'` and kills the vectors orthogonal to them (extend by zero and use
the fixing and killing properties of the full projection,
`Matrix.eq_landauProjection_of_forall_fix`). -/
theorem landauProjection_submatrix_eq_of_not_iff {e l c g g' : Type*} [Fintype e] [Fintype l]
    [Fintype g] [Fintype g'] [DecidableEq g] [DecidableEq g']
    {fe : e → Prop} [DecidablePred fe] {fl : l → Prop} [DecidablePred fl] {fc : c → Prop}
    {X : Matrix e l ℝ} {T : Matrix c l ℝ} {CB : Matrix l g ℝ}
    (hXf : ∀ i x, ¬(fe i ↔ fl x) → X i x = 0) (hTf : ∀ y x, ¬(fc y ↔ fl x) → T y x = 0)
    (hTCB : T * CB = 0) (hker : ∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ)
    (hK : IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det)
    (X' : Matrix {i // fe i} {x // fl x} ℝ) (hX' : X' = X.submatrix Subtype.val Subtype.val)
    (T' : Matrix {y // fc y} {x // fl x} ℝ) (hT' : T' = T.submatrix Subtype.val Subtype.val)
    {CB' : Matrix {x // fl x} g' ℝ} (hTCB' : T' * CB' = 0)
    (hker' : ∀ μ, T' *ᵥ μ = 0 → ∃ w, CB' *ᵥ w = μ)
    (hK' : IsUnit ((X'ᵀ * X' * CB')ᵀ * (X'ᵀ * X' * CB')).det) :
    (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ).submatrix Subtype.val
        Subtype.val =
      X'ᵀ * X' * CB' * ((X'ᵀ * X' * CB')ᵀ * (X'ᵀ * X' * CB'))⁻¹ * (X'ᵀ * X' * CB')ᵀ := by
  classical
  set R := Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ with hR
  -- the full projection fixes `Δ (ker T)` and kills its orthogonal complement
  have hRK : R * (Xᵀ * X * CB) = Xᵀ * X * CB := by
    rw [hR, Matrix.mul_assoc (Xᵀ * X * CB * _), Matrix.mul_assoc (Xᵀ * X * CB),
      nonsing_inv_mul _ hK, Matrix.mul_one]
  have fixR : ∀ μ, T *ᵥ μ = 0 → R *ᵥ ((Xᵀ * X) *ᵥ μ) = (Xᵀ * X) *ᵥ μ := by
    intro μ hμ
    obtain ⟨w, rfl⟩ := hker μ hμ
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc R, hRK]
  have killR : ∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ ((Xᵀ * X) *ᵥ μ) = 0) → R *ᵥ v = 0 := by
    intro v hv
    have hKv : (Xᵀ * X * CB)ᵀ *ᵥ v = 0 := by
      funext j
      have hT0 : T *ᵥ (CB *ᵥ Pi.single j 1) = 0 := by rw [mulVec_mulVec, hTCB, zero_mulVec]
      have h := hv _ hT0
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one] at h
      exact h
    rw [hR, ← mulVec_mulVec, hKv, mulVec_zero]
  -- extension by zero from the class `fl`
  let ext : ({x // fl x} → ℝ) → l → ℝ := fun v x ↦ if h : fl x then v ⟨x, h⟩ else 0
  have hext : ∀ (v : {x // fl x} → ℝ) (t : {x // fl x}), ext v t.1 = v t := fun v t ↦ by
    simp [ext, t.2]
  have hsum : ∀ (v : {x // fl x} → ℝ) (F : l → ℝ),
      ∑ x, F x * ext v x = ∑ t : {x // fl x}, F t.1 * v t := by
    intro v F
    have h0 : ∀ x : {x // ¬fl x}, F x.1 * ext v x.1 = 0 := fun x ↦ by simp [ext, x.2]
    rw [← Fintype.sum_subtype_add_sum_subtype fl (fun x ↦ F x * ext v x),
      Finset.sum_eq_zero fun x _ ↦ h0 x, add_zero]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hext]
  have hΔc : ∀ x x', ¬(fl x ↔ fl x') → (Xᵀ * X) x x' = 0 :=
    mul_apply_eq_zero_of_not_iff (f := fl) (g := fe) (h := fl)
      (fun x i h ↦ by rw [transpose_apply]; exact hXf i x fun h' ↦ h h'.symm) hXf
  have hΔ' : (Xᵀ * X).submatrix (Subtype.val : {x // fl x} → l) Subtype.val = X'ᵀ * X' := by
    rw [submatrix_mul_of_not_iff (f := fl) (g := fe) X
      (fun x i h ↦ by rw [transpose_apply]; exact hXf i x fun h' ↦ h h'.symm) (fun t ↦ t.2)
      Subtype.val, hX', transpose_submatrix]
  -- the four vector identities
  have V1 : ∀ μ', T' *ᵥ μ' = 0 → T *ᵥ ext μ' = 0 := by
    intro μ' hμ
    funext y
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [hsum μ' (T y)]
    by_cases hy : fc y
    · have h := congrFun hμ ⟨y, hy⟩
      rw [hT'] at h
      simpa [mulVec, dotProduct] using h
    · exact Finset.sum_eq_zero fun t _ ↦ by rw [hTf y t.1 (fun h ↦ hy (h.2 t.2)), zero_mul]
  have V2 : ∀ u, (Xᵀ * X) *ᵥ ext u = ext ((X'ᵀ * X') *ᵥ u) := by
    intro u
    funext x
    simp only [mulVec, dotProduct]
    rw [hsum u ((Xᵀ * X) x)]
    by_cases hx : fl x
    · simp only [ext, hx, dite_true]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← hΔ']
      rfl
    · simp only [ext, hx, dite_false]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [hΔc x t.1 (fun h ↦ hx (h.2 t.2)), zero_mul]
  have V3 : ∀ (M : Matrix l l ℝ) (u : {x // fl x} → ℝ) (t : {x // fl x}),
      (M.submatrix Subtype.val Subtype.val *ᵥ u) t = (M *ᵥ ext u) t.1 := by
    intro M u t
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [hsum u (M t.1)]
  have V5 : ∀ μ : l → ℝ, T *ᵥ μ = 0 → T' *ᵥ (fun t : {x // fl x} ↦ μ t.1) = 0 := by
    intro μ hμ
    funext y
    have h := congrFun hμ y.1
    simp only [mulVec, dotProduct, Pi.zero_apply] at h ⊢
    have h0 : ∀ x : {x // ¬fl x}, T y.1 x.1 * μ x.1 = 0 := fun x ↦ by
      rw [hTf y.1 x.1 (fun h' ↦ x.2 (h'.1 y.2)), zero_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype fl (fun x ↦ T y.1 x * μ x),
      Finset.sum_eq_zero fun x _ ↦ h0 x, add_zero] at h
    rw [hT']
    exact h
  have V6 : ∀ (v' : {x // fl x} → ℝ) (μ : l → ℝ),
      ext v' ⬝ᵥ ((Xᵀ * X) *ᵥ μ) = v' ⬝ᵥ ((X'ᵀ * X') *ᵥ fun t ↦ μ t.1) := by
    intro v' μ
    rw [dotProduct_comm]
    simp only [dotProduct]
    rw [hsum v' ((Xᵀ * X) *ᵥ μ)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
    congr 1
    simp only [mulVec, dotProduct]
    have h0 : ∀ x : {x // ¬fl x}, (Xᵀ * X) t.1 x.1 * μ x.1 = 0 := fun x ↦ by
      rw [hΔc t.1 x.1 (fun h ↦ x.2 (h.1 t.2)), zero_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype fl (fun x ↦ (Xᵀ * X) t.1 x * μ x),
      Finset.sum_eq_zero fun x _ ↦ h0 x, add_zero, ← hΔ']
    rfl
  exact eq_landauProjection_of_forall_fix (Δ := X'ᵀ * X') (R := R.submatrix Subtype.val
      Subtype.val) (C := CB') (S := fun μ ↦ T' *ᵥ μ = 0)
    (fun w ↦ by rw [mulVec_mulVec, hTCB', zero_mulVec]) hker' hK'
    (fun μ' hμ' ↦ by
      have h1 := fixR (ext μ') (V1 μ' hμ')
      rw [V2] at h1
      funext t
      rw [V3, h1, hext])
    (fun v' hv' ↦ by
      have h1 : R *ᵥ ext v' = 0 := killR (ext v') fun μ hμ ↦ by
        rw [V6]
        exact hv' _ (V5 μ hμ)
      funext t
      rw [V3, h1]
      rfl)

/-- **The shear identities of one class**: for a tower whose steps, Hessian `A`, coarse gauge
directions `X_c`, restriction `ρ`, constraint `T`, potential `Λ` and coordinate frame `C_R` do
not couple the classes, and an equivalence `e_g : g ⊕ c ≃ l` of classes, the identities
`A X = 0`, `Q_k X = X_c ρ`, `Λ X = ρ - T`, `Q^B = Q_k - X_c Λ`, `ρ E = T E = 1`, `ρ C_R = 0`,
`C_Rᵀ C_R = 1`, `ρ ρᵀ = 1` hold for the restrictions to one class (`Q_k` of the restricted steps,
`Matrix.towerConstraint_submatrix_val_of_not_iff`), and `e_g` restricts to an equivalence of the
classes. -/
theorem shear_submatrix_of_not_iff {Y : ℕ → Type u} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] {G : ℕ → Type v} [∀ j, DecidableEq (G j)]
    {l c : Type*} [Fintype l] [Fintype c] [DecidableEq c]
    (f : ∀ j, Y j → Prop) [∀ j, DecidablePred (f j)] (g : ∀ j, G j → Prop)
    (fl : l → Prop) [DecidablePred fl] (fc : c → Prop) [DecidablePred fc]
    (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (hqf : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0)
    {A : Matrix (Y 0) (Y 0) ℝ} (hAf : ∀ i i', ¬(f 0 i ↔ f 0 i') → A i i' = 0) (k : ℕ)
    (eg : (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ⊕ c ≃ l)
    (heg : ∀ x, fl (eg x) ↔
      Sum.elim (Sum.elim (g 0) fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) fc x)
    {X : Matrix (Y 0) l ℝ} {Xc : Matrix (Y k) c ℝ} {QB : Matrix (Y k) (Y 0) ℝ}
    {ρ T : Matrix c l ℝ} {Λ : Matrix c (Y 0) ℝ} {E : Matrix l c ℝ}
    {CR : Matrix l (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ}
    (hAX : A * X = 0) (hQX : towerConstraint q k * X = Xc * ρ) (hΛX : Λ * X = ρ - T)
    (hQB : QB = towerConstraint q k - Xc * Λ) (hρE : ρ * E = 1) (hTE : T * E = 1)
    (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hXcf : ∀ i x, ¬(f k i ↔ fc x) → Xc i x = 0) (hρf : ∀ x y, ¬(fc x ↔ fl y) → ρ x y = 0)
    (hTf : ∀ x y, ¬(fc x ↔ fl y) → T x y = 0) (hΛf : ∀ x i, ¬(fc x ↔ f 0 i) → Λ x i = 0)
    (hCRf : ∀ x r, ¬(fl x ↔
      Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) r) → CR x r = 0)
    (A' : Matrix {x // f 0 x} {x // f 0 x} ℝ) (hA' : A' = A.submatrix Subtype.val Subtype.val)
    (X' : Matrix {x // f 0 x} {x // fl x} ℝ) (hX' : X' = X.submatrix Subtype.val Subtype.val)
    (Xc' : Matrix {x // f k x} {x // fc x} ℝ) (hXc' : Xc' = Xc.submatrix Subtype.val Subtype.val)
    (QB' : Matrix {x // f k x} {x // f 0 x} ℝ) (hQB' : QB' = QB.submatrix Subtype.val Subtype.val)
    (ρ' T' : Matrix {x // fc x} {x // fl x} ℝ) (hρ' : ρ' = ρ.submatrix Subtype.val Subtype.val)
    (hT' : T' = T.submatrix Subtype.val Subtype.val)
    (Λ' : Matrix {x // fc x} {x // f 0 x} ℝ) (hΛ' : Λ' = Λ.submatrix Subtype.val Subtype.val)
    (E' : Matrix {x // fl x} {x // fc x} ℝ) (hE' : E' = E.submatrix Subtype.val Subtype.val)
    (CR' : Matrix {x // fl x} ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) ℝ)
    (hCR' : CR' = CR.submatrix Subtype.val
      (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))) :
    Nonempty ((({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) ⊕ {x // fc x}) ≃
      {x // fl x}) ∧ A' * X' = 0 ∧
    towerConstraint (Y := fun j ↦ {x // f j x}) (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
      k * X' = Xc' * ρ' ∧ Λ' * X' = ρ' - T' ∧
    QB' = towerConstraint (Y := fun j ↦ {x // f j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k - Xc' * Λ' ∧
    ρ' * E' = 1 ∧ T' * E' = 1 ∧ ρ' * CR' = 0 ∧ CR'ᵀ * CR' = 1 ∧ ρ' * ρ'ᵀ = 1 := by
  classical
  have hQc := towerConstraint_apply_eq_zero_of_not_iff f q hqf k
  have hQ' := towerConstraint_submatrix_val_of_not_iff f q hqf k
  have hCRT : ∀ r x, ¬(Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) r ↔
      fl x) → CRᵀ r x = 0 := fun r x h ↦ by
    rw [transpose_apply]
    exact hCRf x r fun h' ↦ h h'.symm
  have hcl : ∀ r : {x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x},
      Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) r) := by
    rintro (r | ⟨j, r⟩)
    · exact r.2
    · exact r.2
  have hinj : Function.Injective (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
      ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) → G 0 ⊕ Σ j : Fin k, G (j + 1)) :=
    Subtype.val_injective.sumMap (Function.injective_id.sigma_map fun _ ↦ Subtype.val_injective)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have eS : {r : Σ j : Fin k, G (j + 1) // g (r.1 + 1) r.2} ≃
        Σ j : Fin k, {x // g (j + 1) x} :=
      { toFun := fun r ↦ ⟨r.1.1, ⟨r.1.2, r.2⟩⟩
        invFun := fun r ↦ ⟨⟨r.1, r.2.1⟩, r.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨((Equiv.subtypeSum (p := fun x ↦ Sum.elim (Sum.elim (g 0)
      fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) fc x)).trans
        (Equiv.sumCongr ((Equiv.subtypeSum (p := fun x ↦ Sum.elim (g 0)
          (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) x)).trans
            (Equiv.sumCongr (Equiv.refl _) eS)) (Equiv.refl _))).symm.trans
        (eg.subtypeEquiv fun x ↦ (heg x).symm)⟩
  · rw [hA', hX', ← submatrix_mul_of_not_iff X hAf (fun i ↦ i.2) Subtype.val, hAX]
    rfl
  · rw [hQ', hX', hXc', hρ', ← submatrix_mul_of_not_iff X hQc (fun i ↦ i.2) Subtype.val, hQX,
      submatrix_mul_of_not_iff ρ hXcf (fun i ↦ i.2) Subtype.val]
  · rw [hΛ', hX', hρ', hT', ← submatrix_mul_of_not_iff X hΛf (fun i ↦ i.2) Subtype.val, hΛX]
    rfl
  · rw [hQB', hQ', hXc', hΛ', hQB, ← submatrix_mul_of_not_iff Λ hXcf
      (r := (Subtype.val : {x // f k x} → Y k)) (fun i ↦ i.2) Subtype.val]
    rfl
  · rw [hρ', hE', ← submatrix_mul_of_not_iff E hρf (fun i ↦ i.2) Subtype.val, hρE,
      submatrix_one _ Subtype.val_injective]
  · rw [hT', hE', ← submatrix_mul_of_not_iff E hTf (fun i ↦ i.2) Subtype.val, hTE,
      submatrix_one _ Subtype.val_injective]
  · rw [hρ', hCR', ← submatrix_mul_of_not_iff CR hρf (fun i ↦ i.2) _, hρC]
    rfl
  · rw [hCR', transpose_submatrix, ← submatrix_mul_of_not_iff CR hCRT hcl _, hCR,
      submatrix_one _ hinj]
  · rw [hρ', transpose_submatrix, ← submatrix_mul_of_not_iff ρᵀ hρf (fun i ↦ i.2) Subtype.val,
      hρ, submatrix_one _ Subtype.val_injective]

/-- **`q qᵀ` invertible on one class**: if `q` does not couple the classes of its rows and
columns and `q qᵀ` is invertible, so is `q' q'ᵀ` for the restriction `q'` of `q` to one class:
`det (q qᵀ)` is the product of the determinants of its two class blocks
(`Matrix.twoBlockTriangular_det`). -/
theorem isUnit_det_submatrix_mul_transpose_of_not_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {fm : m → Prop} [DecidablePred fm] {fn : n → Prop} [DecidablePred fn]
    {q : Matrix m n ℝ} (hqf : ∀ i i', ¬(fm i ↔ fn i') → q i i' = 0)
    (hq : IsUnit (q * qᵀ).det) :
    IsUnit (q.submatrix (Subtype.val : {x // fm x} → m) (Subtype.val : {x // fn x} → n) *
      (q.submatrix (Subtype.val : {x // fm x} → m) (Subtype.val : {x // fn x} → n))ᵀ).det := by
  have h1 : q.submatrix (Subtype.val : {x // fm x} → m) (Subtype.val : {x // fn x} → n) *
      (q.submatrix (Subtype.val : {x // fm x} → m) (Subtype.val : {x // fn x} → n))ᵀ =
      (q * qᵀ).toSquareBlockProp fm := by
    rw [transpose_submatrix, ← submatrix_mul_of_not_iff _ hqf (fun i ↦ i.2)]
    rfl
  have h2 := twoBlockTriangular_det (q * qᵀ) fm fun i hi i' hi' ↦
    mul_apply_eq_zero_of_not_iff hqf (fun a b h ↦ hqf b a fun h' ↦ h h'.symm) i i'
      fun h ↦ hi (h.2 hi')
  rw [h2] at hq
  rw [h1]
  exact isUnit_of_mul_isUnit_left hq

/-- **The Landau form of one class**: under the hypotheses of
`Matrix.landauProjection_submatrix_eq_of_not_iff`, with `Q^B` not coupling the classes,
the restriction of `A + X R Xᵀ + Q^Bᵀ Q^B` to the class is the Landau form of the restricted
data; in particular it is positive definite when the full form is (`Matrix.PosDef.submatrix`). -/
theorem posDef_landau_submatrix_of_not_iff {e l c f' g g' : Type*} [Fintype e] [Fintype l]
    [Fintype f'] [Fintype g] [Fintype g'] [DecidableEq g] [DecidableEq g'] {fe : e → Prop}
    [DecidablePred fe] {fl : l → Prop} [DecidablePred fl]
    {fc : c → Prop} {ff : f' → Prop} [DecidablePred ff]
    {A : Matrix e e ℝ} {X : Matrix e l ℝ} {T : Matrix c l ℝ} {QB : Matrix f' e ℝ}
    {CB : Matrix l g ℝ}
    (hXf : ∀ i x, ¬(fe i ↔ fl x) → X i x = 0) (hTf : ∀ y x, ¬(fc y ↔ fl x) → T y x = 0)
    (hQBf : ∀ i j, ¬(ff i ↔ fe j) → QB i j = 0)
    (hTCB : T * CB = 0) (hker : ∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ)
    (hK : IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det)
    (hL : (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
      QBᵀ * QB).PosDef)
    (A' : Matrix {i // fe i} {i // fe i} ℝ) (hA' : A' = A.submatrix Subtype.val Subtype.val)
    (X' : Matrix {i // fe i} {x // fl x} ℝ) (hX' : X' = X.submatrix Subtype.val Subtype.val)
    (T' : Matrix {y // fc y} {x // fl x} ℝ) (hT' : T' = T.submatrix Subtype.val Subtype.val)
    (QB' : Matrix {i // ff i} {i // fe i} ℝ) (hQB' : QB' = QB.submatrix Subtype.val Subtype.val)
    {CB' : Matrix {x // fl x} g' ℝ} (hTCB' : T' * CB' = 0)
    (hker' : ∀ μ, T' *ᵥ μ = 0 → ∃ w, CB' *ᵥ w = μ)
    (hK' : IsUnit ((X'ᵀ * X' * CB')ᵀ * (X'ᵀ * X' * CB')).det) :
    (A' + X' * (X'ᵀ * X' * CB' * ((X'ᵀ * X' * CB')ᵀ * (X'ᵀ * X' * CB'))⁻¹ *
      (X'ᵀ * X' * CB')ᵀ) * X'ᵀ + QB'ᵀ * QB').PosDef := by
  classical
  have hR := landauProjection_submatrix_eq_of_not_iff hXf hTf hTCB hker hK X' hX' T' hT' hTCB'
    hker' hK'
  set R := Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ with hRdef
  have hQBT : ∀ i j, ¬(fe i ↔ ff j) → QBᵀ i j = 0 := fun i j h ↦ by
    rw [transpose_apply]
    exact hQBf j i fun h' ↦ h h'.symm
  have hQQ : (QBᵀ * QB).submatrix (Subtype.val : {i // fe i} → e) Subtype.val = QB'ᵀ * QB' := by
    rw [submatrix_mul_of_not_iff QB hQBT (fun i ↦ i.2) Subtype.val, hQB', transpose_submatrix]
  have h2 : (X * Rᵀ).submatrix (Subtype.val : {i // fe i} → e) (Subtype.val : {x // fl x} → l) =
      X.submatrix Subtype.val Subtype.val * Rᵀ.submatrix Subtype.val Subtype.val :=
    submatrix_mul_of_not_iff Rᵀ hXf (fun i ↦ i.2) Subtype.val
  have h1 : (R * Xᵀ).submatrix (Subtype.val : {x // fl x} → l) (Subtype.val : {i // fe i} → e) =
      R.submatrix Subtype.val Subtype.val * X'ᵀ := by
    have h3 := congrArg Matrix.transpose h2
    simp only [transpose_submatrix, transpose_mul, transpose_transpose] at h3
    rw [h3, hX', transpose_submatrix]
  have hXRX : (X * R * Xᵀ).submatrix (Subtype.val : {i // fe i} → e) Subtype.val =
      X' * R.submatrix Subtype.val Subtype.val * X'ᵀ := by
    rw [Matrix.mul_assoc X R Xᵀ, submatrix_mul_of_not_iff (R * Xᵀ) hXf (fun i ↦ i.2) Subtype.val,
      h1, ← hX', Matrix.mul_assoc X' (R.submatrix Subtype.val Subtype.val) X'ᵀ]
  have key : (A + X * R * Xᵀ + QBᵀ * QB).submatrix (Subtype.val : {i // fe i} → e)
      Subtype.val = A' + X' * (X'ᵀ * X' * CB' * ((X'ᵀ * X' * CB')ᵀ * (X'ᵀ * X' * CB'))⁻¹ *
        (X'ᵀ * X' * CB')ᵀ) * X'ᵀ + QB'ᵀ * QB' := by
    have hsplit : (A + X * R * Xᵀ + QBᵀ * QB).submatrix (Subtype.val : {i // fe i} → e)
        (Subtype.val : {i // fe i} → e) =
        A.submatrix (Subtype.val : {i // fe i} → e) (Subtype.val : {i // fe i} → e) +
          (X * R * Xᵀ).submatrix (Subtype.val : {i // fe i} → e) (Subtype.val : {i // fe i} → e) +
          (QBᵀ * QB).submatrix (Subtype.val : {i // fe i} → e)
            (Subtype.val : {i // fe i} → e) := rfl
    rw [hsplit, hXRX, hQQ, hR, hA']
  rw [← key]
  exact hL.submatrix Subtype.val_injective

/-- **One class of a class-diagonal block-triangular matrix, reindexed**: under the hypotheses of
`Matrix.abs_det_toSquareBlockProp_eq_one_of_blockTriangular`, for an injection `e` onto the class
`p`, `|det (M.submatrix e e)| = 1` (`Matrix.det_submatrix_equiv_self`). -/
theorem abs_det_submatrix_eq_one_of_blockTriangular {m m' α R : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] [LinearOrder α] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : Matrix m m R} {β : m → α} (hM : M.BlockTriangular β)
    (p : m → Prop) [DecidablePred p] (hp : ∀ i j, ¬(p i ↔ p j) → M i j = 0)
    (hblock : ∀ i, |(M.toSquareBlock β (β i)).det| = 1)
    (hcompl : ∀ i, |(M.toSquareBlockProp fun c ↦ β c = β i ∧ ¬p c).det| = 1) {e : m' → m}
    (he : Function.Injective e) (hep : ∀ r, p (e r)) (hsurj : ∀ x, p x → ∃ r, e r = x) :
    |(M.submatrix e e).det| = 1 := by
  let ε : m' ≃ {x // p x} := Equiv.ofBijective (fun r ↦ ⟨e r, hep r⟩)
    ⟨fun r r' h ↦ he (congrArg Subtype.val h),
      fun x ↦ (hsurj x.1 x.2).imp fun r hr ↦ Subtype.ext hr⟩
  have h : M.submatrix e e = (M.toSquareBlockProp p).submatrix ε ε := rfl
  rw [h, det_submatrix_equiv_self]
  exact abs_det_toSquareBlockProp_eq_one_of_blockTriangular hM p hp hblock hcompl

/-- **The Landau form of the normaliser of one class of a class-diagonal tower**: for a tower
with the shear data of `Matrix.towerLogNormaliser_eq_landau` whose steps `q_j`, Hessian `A`, gauge
directions `X`, `X_c`, restriction `ρ`, constraint `T`, potential `Λ`, corrected average `Q^B`
and coordinate frame `C_R` do not couple the classes, whose Landau form is positive definite for
a basis `C_B₀` of `ker T` with invertible Gram matrix, and whose slice restricted to the class has
`|det (σ_tot' X' C_R')| = 1`: a basis of the kernel of the restricted constraint `T'` with
invertible Gram matrix exists, and for every such basis `C_B` and every `a > 0` the normaliser of
the restricted tower (steps, slices and Hessian restricted to the class) is
`(n_0' - n_k')/2 log 2π - ½ log det (A' + X' R' X'ᵀ + Q^B'ᵀ Q^B')
  + ½ log det (1 + M(A' + X' R' X'ᵀ, Q^B')) + log det P_s' + ½ log det K_s'`
for the restricted data (`Matrix.shear_submatrix_of_not_iff`, `Matrix.exists_kernelBasis_of_shear`,
`Matrix.isUnit_det_landauGram_of_shear`, `Matrix.posDef_landau_submatrix_of_not_iff`,
`Matrix.isUnit_det_submatrix_mul_transpose_of_not_iff`,
`Matrix.landauProjection_eq_of_forall_span`). -/
theorem towerLogNormaliser_submatrix_eq_landau_of_not_iff {Y : ℕ → Type u}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v} [∀ j, Fintype (G j)]
    [∀ j, DecidableEq (G j)] {l c g₀ g' : Type*} [Fintype l] [Fintype c] [Fintype g₀]
    [Fintype g'] [DecidableEq l] [DecidableEq c] [DecidableEq g₀] [DecidableEq g']
    (f : ∀ j, Y j → Prop) [∀ j, DecidablePred (f j)] (g : ∀ j, G j → Prop)
    [∀ j, DecidablePred (g j)] (fl : l → Prop) [DecidablePred fl] (fc : c → Prop)
    [DecidablePred fc] (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (hqf : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0) {A : Matrix (Y 0) (Y 0) ℝ}
    (hA : Aᵀ = A) (hAf : ∀ i i', ¬(f 0 i ↔ f 0 i') → A i i' = 0) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) (eg : (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ⊕ c ≃ l)
    (heg : ∀ x, fl (eg x) ↔
      Sum.elim (Sum.elim (g 0) fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) fc x)
    {X : Matrix (Y 0) l ℝ} {Xc : Matrix (Y k) c ℝ} {QB : Matrix (Y k) (Y 0) ℝ}
    {ρ T : Matrix c l ℝ} {Λ : Matrix c (Y 0) ℝ} {E : Matrix l c ℝ}
    {CR : Matrix l (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} {CB₀ : Matrix l g₀ ℝ}
    (hAX : A * X = 0) (hQX : towerConstraint q k * X = Xc * ρ) (hΛX : Λ * X = ρ - T)
    (hQB : QB = towerConstraint q k - Xc * Λ) (hρE : ρ * E = 1) (hTE : T * E = 1)
    (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hXf : ∀ i x, ¬(f 0 i ↔ fl x) → X i x = 0) (hXcf : ∀ i x, ¬(f k i ↔ fc x) → Xc i x = 0)
    (hρf : ∀ x y, ¬(fc x ↔ fl y) → ρ x y = 0) (hTf : ∀ x y, ¬(fc x ↔ fl y) → T x y = 0)
    (hΛf : ∀ x i, ¬(fc x ↔ f 0 i) → Λ x i = 0) (hQBf : ∀ i j, ¬(f k i ↔ f 0 j) → QB i j = 0)
    (hCRf : ∀ x r, ¬(fl x ↔
      Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) r) → CR x r = 0)
    (hTCB₀ : T * CB₀ = 0) (hker₀ : ∀ μ, T *ᵥ μ = 0 → ∃ w, CB₀ *ᵥ w = μ)
    (hK₀ : IsUnit ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀)).det)
    (hL : (A + X * (Xᵀ * X * CB₀ * ((Xᵀ * X * CB₀)ᵀ * (Xᵀ * X * CB₀))⁻¹ * (Xᵀ * X * CB₀)ᵀ) *
      Xᵀ + QBᵀ * QB).PosDef)
    (A' : Matrix {x // f 0 x} {x // f 0 x} ℝ) (hA' : A' = A.submatrix Subtype.val Subtype.val)
    (X' : Matrix {x // f 0 x} {x // fl x} ℝ) (hX' : X' = X.submatrix Subtype.val Subtype.val)
    (T' : Matrix {x // fc x} {x // fl x} ℝ) (hT' : T' = T.submatrix Subtype.val Subtype.val)
    (QB' : Matrix {x // f k x} {x // f 0 x} ℝ) (hQB' : QB' = QB.submatrix Subtype.val Subtype.val)
    (hσD : |(towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
        (X' * CR.submatrix Subtype.val
          (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val)))).det| = 1) :
    (∃ CB : Matrix {x // fl x} ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) ℝ,
      T' * CB = 0 ∧ (∀ μ, T' *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
        IsUnit ((X'ᵀ * X' * CB)ᵀ * (X'ᵀ * X' * CB)).det) ∧
    ∀ CB : Matrix {x // fl x} g' ℝ, T' * CB = 0 → (∀ μ, T' *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((X'ᵀ * X' * CB)ᵀ * (X'ᵀ * X' * CB)).det → ∀ a : ℝ, 0 < a →
      towerLogNormaliser (Y := fun j ↦ {x // f j x})
          (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
          (fun j ↦ ((σ j).submatrix (Subtype.val : {x // g (j + 1) x} → G (j + 1))
            Subtype.val)ᵀ * (σ j).submatrix Subtype.val Subtype.val)
          (A' + (σ₀.submatrix (Subtype.val : {x // g 0 x} → G 0) Subtype.val)ᵀ *
            σ₀.submatrix Subtype.val Subtype.val) k =
        ((Fintype.card {x // f 0 x} : ℝ) - Fintype.card {x // f k x}) / 2 *
            Real.log (2 * Real.pi) -
          Real.log (A' + X' * (X'ᵀ * X' * CB * ((X'ᵀ * X' * CB)ᵀ * (X'ᵀ * X' * CB))⁻¹ *
            (X'ᵀ * X' * CB)ᵀ) * X'ᵀ + QB'ᵀ * QB').det / 2 +
          Real.log (1 + marginalPrecision (A' + X' * (X'ᵀ * X' * CB *
            ((X'ᵀ * X' * CB)ᵀ * (X'ᵀ * X' * CB))⁻¹ * (X'ᵀ * X' * CB)ᵀ) * X'ᵀ) QB').det / 2 +
          Real.log (X'ᵀ * X' + a • (T'ᵀ * T')).det +
          Real.log (T' * ((X'ᵀ * X' + a • (T'ᵀ * T'))⁻¹ * (X'ᵀ * X' + a • (T'ᵀ * T'))⁻¹) *
            T'ᵀ).det / 2 := by
  obtain ⟨⟨eg'⟩, hAX', hQX', hΛX', hQB'', hρE', hTE', hρC', hCRR', hρρ'⟩ :=
    shear_submatrix_of_not_iff f g fl fc q hqf hAf k eg heg hAX hQX hΛX hQB hρE hTE hρC hCR hρ
      hXcf hρf hTf hΛf hCRf A' hA' X' hX' _ rfl QB' hQB' _ T' rfl hT' _ rfl _ rfl _ rfl
  obtain ⟨CB₁, hΦC', hTCB₁, hker₁⟩ := exists_kernelBasis_of_shear eg' hρE' hTE' hρC' hCRR' hρρ'
  have hσu := isUnit_iff_ne_zero.2 (abs_pos.1 (lt_of_lt_of_eq one_pos hσD.symm))
  have hGram₁ := isUnit_det_landauGram_of_shear eg' hΛX' hρE' hTE' hρC' hCRR' hρρ' hΦC' hσu
  have hL' := posDef_landau_submatrix_of_not_iff hXf hTf hQBf hTCB₀ hker₀ hK₀ hL A' hA' X' hX'
    T' hT' QB' hQB' hTCB₁ hker₁ hGram₁
  have hq' : ∀ j < k, IsUnit ((q j).submatrix (Subtype.val : {x // f (j + 1) x} → Y (j + 1))
      (Subtype.val : {x // f j x} → Y j) * ((q j).submatrix Subtype.val Subtype.val)ᵀ).det :=
    fun j hj ↦ isUnit_det_submatrix_mul_transpose_of_not_iff (hqf j) (hq j hj)
  have hA'' : A'ᵀ = A' := by rw [hA', transpose_submatrix, hA]
  refine ⟨⟨CB₁, hTCB₁, hker₁, hGram₁⟩, fun CB hTCB hker hGram a ha ↦ ?_⟩
  rw [landauProjection_eq_of_forall_span (Δ := X'ᵀ * X') (C := CB₁) (C' := CB)
    (S := fun μ ↦ T' *ᵥ μ = 0)
    (fun w ↦ show T' *ᵥ (CB₁ *ᵥ w) = 0 by rw [mulVec_mulVec, hTCB₁, zero_mulVec]) hker₁
    (fun w ↦ show T' *ᵥ (CB *ᵥ w) = 0 by rw [mulVec_mulVec, hTCB, zero_mulVec]) hker
    hGram₁ hGram]
  exact towerLogNormaliser_eq_landau (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
    (fun j ↦ (q j).submatrix Subtype.val Subtype.val) hA'' (σ₀.submatrix Subtype.val Subtype.val)
    (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k hq' eg' ha hAX' hQX' hΛX' hQB'' hρE'
    hTE' hρC' hCRR' hρρ' hΦC' hσD hL'

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.abs_det_toSquareBlockProp_eq_one_of_blockTriangular' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.abs_det_toSquareBlockProp_eq_one_of_blockTriangular

/-- info:
'Matrix.landauProjection_submatrix_eq_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.landauProjection_submatrix_eq_of_not_iff

/-- info:
'Matrix.shear_submatrix_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.shear_submatrix_of_not_iff

/-- info:
'Matrix.isUnit_det_submatrix_mul_transpose_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_det_submatrix_mul_transpose_of_not_iff

/-- info:
'Matrix.posDef_landau_submatrix_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_landau_submatrix_of_not_iff

/-- info:
'Matrix.abs_det_submatrix_eq_one_of_blockTriangular' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.abs_det_submatrix_eq_one_of_blockTriangular

/-- info:
'Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_submatrix_eq_landau_of_not_iff
