/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Equivariant quadratic forms split along the fixed vectors of an orthogonal family

Let `ρ g` (`g ∈ Θ`) be orthogonal real matrices, `(ρ g)ᵀ ρ g = 1`. A vector is *fixed* if every
`ρ g` fixes it; a vector is *orthogonal to the fixed vectors* if its scalar product with each of
them vanishes. Equivariant matrices respect this splitting:

* `Matrix.mulVec_eq_of_mul_eq`: if `T ρ g = π g T` for every `g`, `T` maps fixed vectors to fixed
  vectors;
* `Matrix.transpose_mul_eq_of_mul_eq`: if `T ρ = π T` with `ρ`, `π` orthogonal, then
  `Tᵀ π = ρ Tᵀ`;
* `Matrix.add_dotProduct_mulVec_add_of_mul_eq`: **a matrix commuting with every `ρ g` splits its
  quadratic form**, `(x + y)ᵀ M (x + y) = xᵀ M x + yᵀ M y` for `x` fixed and `y` orthogonal to
  the fixed vectors; `Matrix.add_dotProduct_add_of_mul_eq`: so does `‖T ·‖²` for an equivariant
  `T`;
* `Matrix.exists_mem_forall_sub_dotProduct_eq_zero`: every vector is a vector of a subspace plus
  a vector orthogonal to it (the orthogonal projection of `EuclideanSpace`);
* `Matrix.exists_projection_commute`: the orthogonal projection onto a subspace invariant under
  `σ g` and `(σ g)ᵀ` commutes with every `σ g`;
* `Matrix.exists_projection_laplacian_commute`: an orthogonal projection onto `XᵀX (ker P)`
  commuting with the family, for equivariant `X` and `P`;
* `Matrix.forall_le_gaugeFixed_of_fix_of_perp`: **an equivariant gauge-fixed form is coercive as
  soon as it is coercive on the fixed fields and on the fields orthogonal to them**, with the same
  constant.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {Θ m n : Type*} [Fintype m] [Fintype n]

/-- **An equivariant matrix maps fixed vectors to fixed vectors**: if `T ρ g = π g T` and every
`ρ g` fixes `x`, every `π g` fixes `T x`. -/
theorem mulVec_eq_of_mul_eq {R : Type*} [CommSemiring R] {T : Matrix m n R}
    {ρ : Θ → Matrix n n R} {π : Θ → Matrix m m R} (h : ∀ g, T * ρ g = π g * T) {x : n → R}
    (hx : ∀ g, ρ g *ᵥ x = x) (g : Θ) : π g *ᵥ (T *ᵥ x) = T *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hx]

variable [DecidableEq m] [DecidableEq n]

/-- **The transpose of an equivariant matrix is equivariant**: if `T ρ = π T` with `ρ` and `π`
orthogonal, then `Tᵀ π = ρ Tᵀ`. -/
theorem transpose_mul_eq_of_mul_eq {R : Type*} [CommRing R] {T : Matrix m n R}
    {ρ : Matrix n n R} {π : Matrix m m R} (hρ : ρᵀ * ρ = 1) (hπ : πᵀ * π = 1)
    (h : T * ρ = π * T) : Tᵀ * π = ρ * Tᵀ := by
  have hρ' : ρ * ρᵀ = 1 := mul_eq_one_comm.1 hρ
  have h₁ : πᵀ * T * ρ = T := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hπ, Matrix.one_mul]
  have h₂ : ρᵀ * (Tᵀ * π) = Tᵀ := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h₁
  calc Tᵀ * π = ρ * (ρᵀ * (Tᵀ * π)) := by
        rw [← Matrix.mul_assoc, hρ', Matrix.one_mul]
    _ = ρ * Tᵀ := by rw [h₂]

/-- **A matrix commuting with an orthogonal family splits its quadratic form** along the fixed
vectors: `(x + y)ᵀ M (x + y) = xᵀ M x + yᵀ M y` for `x` fixed by every `ρ g` and `y` orthogonal
to the fixed vectors. -/
theorem add_dotProduct_mulVec_add_of_mul_eq {M : Matrix n n ℝ} {ρ : Θ → Matrix n n ℝ}
    (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hM : ∀ g, M * ρ g = ρ g * M) {x y : n → ℝ}
    (hx : ∀ g, ρ g *ᵥ x = x) (hy : ∀ v, (∀ g, ρ g *ᵥ v = v) → y ⬝ᵥ v = 0) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) = x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
  have h₁ : y ⬝ᵥ (M *ᵥ x) = 0 := hy _ (mulVec_eq_of_mul_eq hM hx)
  have hMt (g : Θ) : Mᵀ * ρ g = ρ g * Mᵀ := transpose_mul_eq_of_mul_eq (hρ g) (hρ g) (hM g)
  have h₂ : x ⬝ᵥ (M *ᵥ y) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    exact hy _ (mulVec_eq_of_mul_eq hMt hx)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h₁, h₂]
  ring

/-- **An equivariant matrix maps the vectors orthogonal to the fixed vectors to vectors orthogonal
to the fixed vectors**, for orthogonal families: `(T y) ⬝ w = y ⬝ (Tᵀ w)` and `Tᵀ` is
equivariant. -/
theorem mulVec_dotProduct_eq_zero_of_mul_eq {T : Matrix m n ℝ} {ρ : Θ → Matrix n n ℝ}
    {π : Θ → Matrix m m ℝ} (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hπ : ∀ g, (π g)ᵀ * π g = 1)
    (hT : ∀ g, T * ρ g = π g * T) {y : n → ℝ} (hy : ∀ v, (∀ g, ρ g *ᵥ v = v) → y ⬝ᵥ v = 0)
    (w : m → ℝ) (hw : ∀ g, π g *ᵥ w = w) : (T *ᵥ y) ⬝ᵥ w = 0 := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec]
  exact hy _ (mulVec_eq_of_mul_eq (fun g ↦ transpose_mul_eq_of_mul_eq (hρ g) (hπ g) (hT g)) hw)

/-- **The square length of an equivariant image splits** along the fixed vectors: if
`T ρ g = π g T` with `ρ`, `π` orthogonal, `‖T (x + y)‖² = ‖T x‖² + ‖T y‖²` for `x` fixed and `y`
orthogonal to the fixed vectors. -/
theorem add_dotProduct_add_of_mul_eq {T : Matrix m n ℝ} {ρ : Θ → Matrix n n ℝ}
    {π : Θ → Matrix m m ℝ} (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hπ : ∀ g, (π g)ᵀ * π g = 1)
    (hT : ∀ g, T * ρ g = π g * T) {x y : n → ℝ} (hx : ∀ g, ρ g *ᵥ x = x)
    (hy : ∀ v, (∀ g, ρ g *ᵥ v = v) → y ⬝ᵥ v = 0) :
    (T *ᵥ (x + y)) ⬝ᵥ (T *ᵥ (x + y)) = (T *ᵥ x) ⬝ᵥ (T *ᵥ x) + (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := by
  have hsq (v : n → ℝ) : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ ((Tᵀ * T) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  have hM (g : Θ) : Tᵀ * T * ρ g = ρ g * (Tᵀ * T) := by
    rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, transpose_mul_eq_of_mul_eq (hρ g) (hπ g) (hT g),
      Matrix.mul_assoc]
  rw [hsq, hsq, hsq]
  exact add_dotProduct_mulVec_add_of_mul_eq hρ hM hx hy

section Projection

omit [DecidableEq m] [DecidableEq n]

/-- **Orthogonal decomposition**: every vector is a vector `v` of a subspace `V` plus a vector
orthogonal to `V` (the orthogonal projection of `EuclideanSpace ℝ n`). -/
theorem exists_mem_forall_sub_dotProduct_eq_zero (V : Submodule ℝ (n → ℝ)) (x : n → ℝ) :
    ∃ v ∈ V, ∀ u ∈ V, (x - v) ⬝ᵥ u = 0 := by
  set V' : Submodule ℝ (EuclideanSpace ℝ n) := V.comap (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  refine ⟨WithLp.ofLp (V'.starProjection (WithLp.toLp 2 x)), V'.starProjection_apply_mem _,
    fun u hu ↦ ?_⟩
  have h := V'.starProjection_inner_eq_zero (WithLp.toLp 2 x) (WithLp.toLp 2 u) hu
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm]
  simpa using h

/-- **Every vector is a fixed vector plus a vector orthogonal to the fixed vectors** of a family
`ρ g`. -/
theorem exists_fix_add_perp (ρ : Θ → Matrix n n ℝ) (x : n → ℝ) :
    ∃ v y, (∀ g, ρ g *ᵥ v = v) ∧ (∀ u, (∀ g, ρ g *ᵥ u = u) → y ⬝ᵥ u = 0) ∧ x = v + y := by
  let V : Submodule ℝ (n → ℝ) :=
    { carrier := {v | ∀ g, ρ g *ᵥ v = v}
      add_mem' := fun {a b} ha hb g ↦ show ρ g *ᵥ (a + b) = a + b by
        rw [mulVec_add, ha g, hb g]
      zero_mem' := fun g ↦ mulVec_zero _
      smul_mem' := fun c v hv g ↦ show ρ g *ᵥ (c • v) = c • v by rw [mulVec_smul, hv g] }
  obtain ⟨v, hv, hperp⟩ := exists_mem_forall_sub_dotProduct_eq_zero V x
  exact ⟨v, x - v, hv, fun u hu ↦ hperp u hu, by abel⟩

/-- **The orthogonal projection onto an invariant subspace is equivariant**: for a subspace `W`
mapped into itself by every `σ g` and every `(σ g)ᵀ`, there is a matrix `P` fixing `W`, with range
in `W` and killing the vectors orthogonal to `W`, and it commutes with every `σ g`. -/
theorem exists_projection_commute {σ : Θ → Matrix n n ℝ} (W : Submodule ℝ (n → ℝ))
    (hW : ∀ g, ∀ w ∈ W, σ g *ᵥ w ∈ W) (hWt : ∀ g, ∀ w ∈ W, (σ g)ᵀ *ᵥ w ∈ W) :
    ∃ P : Matrix n n ℝ, (∀ w ∈ W, P *ᵥ w = w) ∧ (∀ f, P *ᵥ f ∈ W) ∧
      (∀ v, (∀ w ∈ W, v ⬝ᵥ w = 0) → P *ᵥ v = 0) ∧ ∀ g, P * σ g = σ g * P := by
  classical
  set W' : Submodule ℝ (EuclideanSpace ℝ n) := W.comap (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  set p : (n → ℝ) →ₗ[ℝ] n → ℝ := (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap ∘ₗ
    W'.starProjection.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hp (f : n → ℝ) : LinearMap.toMatrix' p *ᵥ f =
      WithLp.ofLp (W'.starProjection (WithLp.toLp 2 f)) := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hfix (w : n → ℝ) (hw : w ∈ W) : LinearMap.toMatrix' p *ᵥ w = w := by
    rw [hp, W'.starProjection_eq_self_iff.2 (show WithLp.toLp 2 w ∈ W' from hw)]
  have hmem (f : n → ℝ) : LinearMap.toMatrix' p *ᵥ f ∈ W := by
    rw [hp]
    exact W'.starProjection_apply_mem (WithLp.toLp 2 f)
  have hkill (v : n → ℝ) (hv : ∀ w ∈ W, v ⬝ᵥ w = 0) : LinearMap.toMatrix' p *ᵥ v = 0 := by
    rw [hp, (W'.starProjection_apply_eq_zero_iff).2 ?_]
    · rfl
    · rw [Submodule.mem_orthogonal]
      intro w hw
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hv _ hw
  refine ⟨LinearMap.toMatrix' p, hfix, hmem, hkill, fun g ↦ ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun f ↦ ?_)
  obtain ⟨v, hv, hperp⟩ := exists_mem_forall_sub_dotProduct_eq_zero W f
  obtain ⟨u, rfl⟩ : ∃ u, f = v + u := ⟨f - v, by abel⟩
  rw [add_sub_cancel_left] at hperp
  have hσperp : ∀ w ∈ W, (σ g *ᵥ u) ⬝ᵥ w = 0 := fun w hw ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    exact hperp _ (hWt g w hw)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_add, mulVec_add, hfix v hv, hkill u hperp, hfix _ (hW g v hv), hkill _ hσperp,
    add_zero, add_zero]

end Projection

section GaugeFixed

variable {Λ B : Type*} [Fintype Λ] [Fintype B] [DecidableEq Λ] [DecidableEq B]

/-- **Coercivity of an equivariant gauge-fixed form from its fixed and orthogonal parts**: let
`ρ g`, `σ g`, `π g` be orthogonal on the fields, the gauge functions and the averages, and let
the weight `G`, the form `A`, the gauge directions `X`, the projection `R` and the average `Q` be
equivariant. If `xᵀ G x ≤ K (xᵀ A x + ‖R Xᵀ x‖² + w ‖Q x‖²)` holds for the fixed fields and for
the fields orthogonal to them, it holds for every field, with the same `K`: the four terms split
(`add_dotProduct_mulVec_add_of_mul_eq`, `add_dotProduct_add_of_mul_eq`). -/
theorem forall_le_gaugeFixed_of_fix_of_perp {ρ : Θ → Matrix n n ℝ} {σ : Θ → Matrix Λ Λ ℝ}
    {π : Θ → Matrix B B ℝ} (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hσ : ∀ g, (σ g)ᵀ * σ g = 1)
    (hπ : ∀ g, (π g)ᵀ * π g = 1) {G A : Matrix n n ℝ} {X : Matrix n Λ ℝ} {R : Matrix Λ Λ ℝ}
    {Q : Matrix B n ℝ} (hG : ∀ g, G * ρ g = ρ g * G) (hA : ∀ g, A * ρ g = ρ g * A)
    (hX : ∀ g, X * σ g = ρ g * X) (hR : ∀ g, R * σ g = σ g * R) (hQ : ∀ g, Q * ρ g = π g * Q)
    (K w : ℝ)
    (hfix : ∀ x, (∀ g, ρ g *ᵥ x = x) → x ⬝ᵥ (G *ᵥ x) ≤ K * (x ⬝ᵥ (A *ᵥ x) +
      (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) + w * ((Q *ᵥ x) ⬝ᵥ (Q *ᵥ x))))
    (hperp : ∀ y, (∀ v, (∀ g, ρ g *ᵥ v = v) → y ⬝ᵥ v = 0) → y ⬝ᵥ (G *ᵥ y) ≤ K * (y ⬝ᵥ (A *ᵥ y) +
      (R *ᵥ (Xᵀ *ᵥ y)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ y)) + w * ((Q *ᵥ y) ⬝ᵥ (Q *ᵥ y)))) (x : n → ℝ) :
    x ⬝ᵥ (G *ᵥ x) ≤ K * (x ⬝ᵥ (A *ᵥ x) +
      (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) + w * ((Q *ᵥ x) ⬝ᵥ (Q *ᵥ x))) := by
  obtain ⟨v, y, hv, hy, rfl⟩ := exists_fix_add_perp ρ x
  have hRX (g : Θ) : R * Xᵀ * ρ g = σ g * (R * Xᵀ) := by
    rw [Matrix.mul_assoc, transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX g), ← Matrix.mul_assoc,
      hR, Matrix.mul_assoc]
  have e₃ := add_dotProduct_add_of_mul_eq hρ hσ hRX hv hy
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e₃
  rw [add_dotProduct_mulVec_add_of_mul_eq hρ hG hv hy,
    add_dotProduct_mulVec_add_of_mul_eq hρ hA hv hy, e₃,
    add_dotProduct_add_of_mul_eq hρ hπ hQ hv hy]
  linear_combination hfix v hv + hperp y hy

/-- **An equivariant projection onto the Laplacians of a kernel** (the equivariant form of
`Matrix.exists_projection_laplacian`): if the gauge directions `X` and the average `P` of the gauge
functions are equivariant for orthogonal families, the orthogonal projection `R` onto
`XᵀX (ker P)` fixes the Laplacians `XᵀX μ`, `P μ = 0`, every `R f` is one of them, `R` kills the
vectors orthogonal to them, and `R` commutes with every `σ g`. -/
theorem exists_projection_laplacian_commute {ρ : Θ → Matrix n n ℝ} {σ : Θ → Matrix Λ Λ ℝ}
    {π : Θ → Matrix B B ℝ} (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hσ : ∀ g, (σ g)ᵀ * σ g = 1)
    (hπ : ∀ g, (π g)ᵀ * π g = 1) {X : Matrix n Λ ℝ} {P : Matrix B Λ ℝ}
    (hX : ∀ g, X * σ g = ρ g * X) (hP : ∀ g, P * σ g = π g * P) :
    ∃ R : Matrix Λ Λ ℝ, (∀ μ, P *ᵥ μ = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
      (∀ f, ∃ μ, P *ᵥ μ = 0 ∧ Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
      (∀ v, (∀ μ, P *ᵥ μ = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
      ∀ g, R * σ g = σ g * R := by
  have hXX (g : Θ) : Xᵀ * X * σ g = σ g * (Xᵀ * X) := by
    rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX g),
      Matrix.mul_assoc]
  have hXXt (g : Θ) : Xᵀ * X * (σ g)ᵀ = (σ g)ᵀ * (Xᵀ * X) := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using (congrArg Matrix.transpose (hXX g)).symm
  have hPt (g : Θ) : P * (σ g)ᵀ = (π g)ᵀ * P := by
    simpa [Matrix.transpose_mul] using
      (congrArg Matrix.transpose (transpose_mul_eq_of_mul_eq (hσ g) (hπ g) (hP g))).symm
  set W : Submodule ℝ (Λ → ℝ) := (LinearMap.ker (Matrix.toLin' P)).map (Matrix.toLin' (Xᵀ * X))
  have hmemW {w : Λ → ℝ} : w ∈ W ↔ ∃ μ, P *ᵥ μ = 0 ∧ (Xᵀ * X) *ᵥ μ = w := by
    simp [W, Matrix.toLin'_apply]
  have hinv {S : Matrix Λ Λ ℝ} {S' : Matrix B B ℝ} (hS : Xᵀ * X * S = S * (Xᵀ * X))
      (hS' : P * S = S' * P) : ∀ w ∈ W, S *ᵥ w ∈ W := by
    intro w hw
    obtain ⟨μ, hμ, rfl⟩ := hmemW.1 hw
    refine hmemW.2 ⟨S *ᵥ μ, ?_, ?_⟩
    · rw [mulVec_mulVec, hS', ← mulVec_mulVec, hμ, mulVec_zero]
    · rw [mulVec_mulVec, mulVec_mulVec, hS]
  obtain ⟨R, hfix, hmem, hkill, hcomm⟩ := exists_projection_commute W
    (fun g ↦ hinv (hXX g) (hP g)) (fun g ↦ hinv (hXXt g) (hPt g))
  refine ⟨R, fun μ hμ ↦ ?_, fun f ↦ ?_, fun v hv ↦ hkill v fun w hw ↦ ?_, hcomm⟩
  · have h := hfix _ (hmemW.2 ⟨μ, hμ, rfl⟩)
    rwa [← mulVec_mulVec] at h
  · obtain ⟨μ, hμ, he⟩ := hmemW.1 (hmem f)
    exact ⟨μ, hμ, by rw [mulVec_mulVec, he]⟩
  · obtain ⟨μ, hμ, rfl⟩ := hmemW.1 hw
    rw [← mulVec_mulVec]
    exact hv μ hμ

omit [DecidableEq n] [DecidableEq Λ] [Fintype B] [DecidableEq B] in
/-- **`v - R v` is orthogonal to `XᵀX (ker P)`** for a projection `R` fixing `XᵀX (ker P)` and
killing its orthogonal. -/
theorem sub_mulVec_dotProduct_laplacian_eq_zero {X : Matrix n Λ ℝ} {P : Matrix B Λ ℝ}
    {R : Matrix Λ Λ ℝ} (hRN : ∀ μ, P *ᵥ μ = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hkill : ∀ v, (∀ μ, P *ᵥ μ = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) (v : Λ → ℝ)
    {ν : Λ → ℝ} (hν : P *ᵥ ν = 0) : (v - R *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ ν)) = 0 := by
  classical
  let W : Submodule ℝ (Λ → ℝ) := (LinearMap.ker (Matrix.toLin' P)).map
    (Matrix.toLin' (Xᵀ * X))
  have hmemW {w : Λ → ℝ} : w ∈ W ↔ ∃ μ, P *ᵥ μ = 0 ∧ (Xᵀ * X) *ᵥ μ = w := by
    simp [W, Matrix.toLin'_apply]
  obtain ⟨w, hw, hperp⟩ := exists_mem_forall_sub_dotProduct_eq_zero W v
  obtain ⟨μ, hμ, rfl⟩ := hmemW.1 hw
  have h1 : R *ᵥ ((Xᵀ * X) *ᵥ μ) = (Xᵀ * X) *ᵥ μ := by
    rw [← mulVec_mulVec]
    exact hRN μ hμ
  have h2 : R *ᵥ (v - (Xᵀ * X) *ᵥ μ) = 0 := hkill _ fun μ' hμ' ↦ by
    rw [mulVec_mulVec]
    exact hperp _ (hmemW.2 ⟨μ', hμ', rfl⟩)
  have hRv : R *ᵥ v = (Xᵀ * X) *ᵥ μ := by
    have h := congrArg₂ (· + ·) h1 h2
    simp only [← mulVec_add, add_sub_cancel, add_zero] at h
    exact h
  rw [hRv, mulVec_mulVec]
  exact hperp _ (hmemW.2 ⟨ν, hν, rfl⟩)

/-- **Equivariant matrices agreeing on the fixed vectors have transposes agreeing on the fixed
vectors**, for orthogonal families: `z = Xᵀ y - X'ᵀ y` is fixed and
`z ⬝ z = y ⬝ (X z - X' z) = 0`. -/
theorem transpose_mulVec_eq_of_fix {ρ : Θ → Matrix n n ℝ} {σ : Θ → Matrix Λ Λ ℝ}
    (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hσ : ∀ g, (σ g)ᵀ * σ g = 1) {X X' : Matrix n Λ ℝ}
    (hX : ∀ g, X * σ g = ρ g * X) (hX' : ∀ g, X' * σ g = ρ g * X')
    (hXX' : ∀ μ, (∀ g, σ g *ᵥ μ = μ) → X *ᵥ μ = X' *ᵥ μ) {y : n → ℝ} (hy : ∀ g, ρ g *ᵥ y = y) :
    Xᵀ *ᵥ y = X'ᵀ *ᵥ y := by
  obtain ⟨z, hz⟩ : ∃ z, z = Xᵀ *ᵥ y - X'ᵀ *ᵥ y := ⟨_, rfl⟩
  have hzf : ∀ g, σ g *ᵥ z = z := fun g ↦ by
    rw [hz, mulVec_sub,
      mulVec_eq_of_mul_eq (fun g ↦ transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX g)) hy,
      mulVec_eq_of_mul_eq (fun g ↦ transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX' g)) hy]
  have h0 : z ⬝ᵥ z = 0 := by
    calc z ⬝ᵥ z = (Xᵀ *ᵥ y - X'ᵀ *ᵥ y) ⬝ᵥ z := by rw [← hz]
      _ = y ⬝ᵥ (X *ᵥ z) - y ⬝ᵥ (X' *ᵥ z) := by
        rw [sub_dotProduct, dotProduct_comm (Xᵀ *ᵥ y), dotProduct_transpose_mulVec,
          dotProduct_comm (X'ᵀ *ᵥ y), dotProduct_transpose_mulVec]
      _ = 0 := by rw [hXX' z hzf, sub_self]
  rw [← sub_eq_zero, ← hz]
  exact dotProduct_self_eq_zero.1 h0

/-- **An orthogonal projection onto the Laplacians of a kernel is determined on the fixed vectors
by the data on the fixed vectors**: let `R` be an equivariant orthogonal projection onto
`XᵀX (ker P)` (it fixes that space, has range in it and kills its orthogonal) and `R'` an
orthogonal projection onto `X'ᵀX' (ker P')`, for equivariant `X`, `P`, `X'`, `P'` agreeing on the
fixed gauge functions. Then `R v = R' v` for every fixed `v`: the Laplacians agree on the fixed
gauge functions (`transpose_mulVec_eq_of_fix`), and the orthogonal parts of a kernel vector have
Laplacians orthogonal to the fixed vectors. -/
theorem projection_laplacian_mulVec_eq_of_fix {ρ : Θ → Matrix n n ℝ} {σ : Θ → Matrix Λ Λ ℝ}
    {π : Θ → Matrix B B ℝ} (hρ : ∀ g, (ρ g)ᵀ * ρ g = 1) (hσ : ∀ g, (σ g)ᵀ * σ g = 1)
    (hπ : ∀ g, (π g)ᵀ * π g = 1) {X X' : Matrix n Λ ℝ} {P P' : Matrix B Λ ℝ}
    (hX : ∀ g, X * σ g = ρ g * X) (hP : ∀ g, P * σ g = π g * P)
    (hX' : ∀ g, X' * σ g = ρ g * X') (hP' : ∀ g, P' * σ g = π g * P')
    (hXX' : ∀ μ, (∀ g, σ g *ᵥ μ = μ) → X *ᵥ μ = X' *ᵥ μ)
    (hPP' : ∀ μ, (∀ g, σ g *ᵥ μ = μ) → P *ᵥ μ = P' *ᵥ μ) {R R' : Matrix Λ Λ ℝ}
    (hRN : ∀ μ, P *ᵥ μ = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ, P *ᵥ μ = 0 ∧ Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hkill : ∀ v, (∀ μ, P *ᵥ μ = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (hR : ∀ g, R * σ g = σ g * R)
    (hRN' : ∀ μ, P' *ᵥ μ = 0 → R' *ᵥ (X'ᵀ *ᵥ (X' *ᵥ μ)) = X'ᵀ *ᵥ (X' *ᵥ μ))
    (hkill' : ∀ v, (∀ μ, P' *ᵥ μ = 0 → v ⬝ᵥ (X'ᵀ *ᵥ (X' *ᵥ μ)) = 0) → R' *ᵥ v = 0)
    {v : Λ → ℝ} (hv : ∀ g, σ g *ᵥ v = v) : R *ᵥ v = R' *ᵥ v := by
  have hL (g : Θ) : Xᵀ * X * σ g = σ g * (Xᵀ * X) := by
    rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX g),
      Matrix.mul_assoc]
  have hL' (g : Θ) : X'ᵀ * X' * σ g = σ g * (X'ᵀ * X') := by
    rw [Matrix.mul_assoc, hX', ← Matrix.mul_assoc,
      transpose_mul_eq_of_mul_eq (hσ g) (hρ g) (hX' g), Matrix.mul_assoc]
  -- the Laplacians agree on the fixed gauge functions
  have hLL (μ : Λ → ℝ) (hμ : ∀ g, σ g *ᵥ μ = μ) : Xᵀ *ᵥ (X *ᵥ μ) = X'ᵀ *ᵥ (X' *ᵥ μ) := by
    rw [← hXX' μ hμ]
    exact transpose_mulVec_eq_of_fix hρ hσ hX hX' hXX' (mulVec_eq_of_mul_eq hX hμ)
  -- a kernel vector has a kernel fixed part
  have hker {Q : Matrix B Λ ℝ} (hQ : ∀ g, Q * σ g = π g * Q) {f p : Λ → ℝ}
      (hf : ∀ g, σ g *ᵥ f = f) (hp : ∀ u, (∀ g, σ g *ᵥ u = u) → p ⬝ᵥ u = 0)
      (hμ : Q *ᵥ (f + p) = 0) : Q *ᵥ f = 0 := by
    have hfp : Q *ᵥ f = -(Q *ᵥ p) := by
      rw [mulVec_add] at hμ
      exact eq_neg_of_add_eq_zero_left hμ
    have h2 := mulVec_dotProduct_eq_zero_of_mul_eq hσ hπ hQ hp _ (mulVec_eq_of_mul_eq hQ hf)
    refine dotProduct_self_eq_zero.1 ?_
    conv_lhs => arg 1; rw [hfp]
    rw [neg_dotProduct, h2, neg_zero]
  -- `v - R v` is orthogonal to `XᵀX (ker P)`
  have hRperp (ν : Λ → ℝ) (hν : P *ᵥ ν = 0) :=
    sub_mulVec_dotProduct_laplacian_eq_zero hRN hkill v hν
  -- `R v` is the Laplacian of a fixed kernel vector, for both data
  obtain ⟨μ, hμ, hμu⟩ := hsol v
  obtain ⟨μf, μp, hμf, hμp, rfl⟩ := exists_fix_add_perp σ μ
  have hPf : P *ᵥ μf = 0 := hker hP hμf hμp hμ
  have hRvf (g : Θ) : σ g *ᵥ (R *ᵥ v) = R *ᵥ v := mulVec_eq_of_mul_eq hR hv g
  have hLf (g : Θ) : σ g *ᵥ (Xᵀ *ᵥ (X *ᵥ μf)) = Xᵀ *ᵥ (X *ᵥ μf) := by
    rw [mulVec_mulVec μf]
    exact mulVec_eq_of_mul_eq hL hμf g
  have hLp0 : Xᵀ *ᵥ (X *ᵥ μp) = 0 := by
    have e : Xᵀ *ᵥ (X *ᵥ μp) = R *ᵥ v - Xᵀ *ᵥ (X *ᵥ μf) := by
      rw [← hμu, mulVec_add, mulVec_add]
      abel
    refine dotProduct_self_eq_zero.1 ?_
    conv_lhs => arg 2; rw [e]
    rw [mulVec_mulVec μp]
    exact mulVec_dotProduct_eq_zero_of_mul_eq hσ hσ hL hμp _ fun g ↦ by
      rw [mulVec_sub, hRvf, hLf]
  have hu' : R *ᵥ v = X'ᵀ *ᵥ (X' *ᵥ μf) := by
    rw [← hLL μf hμf, ← hμu, mulVec_add, mulVec_add, hLp0, add_zero]
  have hR'u : R' *ᵥ (R *ᵥ v) = R *ᵥ v := by
    rw [hu']
    exact hRN' μf (by rw [← hPP' μf hμf]; exact hPf)
  -- `v - R v` is orthogonal to `X'ᵀX' (ker P')`
  have hvu (g : Θ) : σ g *ᵥ (v - R *ᵥ v) = v - R *ᵥ v := by rw [mulVec_sub, hv, hRvf]
  have hperpW : ∀ ν, P' *ᵥ ν = 0 → (v - R *ᵥ v) ⬝ᵥ (X'ᵀ *ᵥ (X' *ᵥ ν)) = 0 := by
    intro ν hν
    obtain ⟨νf, νp, hνf, hνp, rfl⟩ := exists_fix_add_perp σ ν
    have hP'f : P' *ᵥ νf = 0 := hker hP' hνf hνp hν
    have hp : (v - R *ᵥ v) ⬝ᵥ (X'ᵀ *ᵥ (X' *ᵥ νp)) = 0 := by
      rw [dotProduct_comm, mulVec_mulVec νp]
      exact mulVec_dotProduct_eq_zero_of_mul_eq hσ hσ hL' hνp _ hvu
    rw [mulVec_add, mulVec_add, dotProduct_add, hp, add_zero, ← hLL νf hνf]
    exact hRperp νf (by rw [hPP' νf hνf]; exact hP'f)
  have h0 := hkill' _ hperpW
  rw [mulVec_sub, sub_eq_zero, hR'u] at h0
  exact h0.symm

end GaugeFixed

end Matrix
