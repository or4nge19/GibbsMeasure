/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# Criticality on the fibre of a linear constraint, the Landau slice and the gauge directions

`v` is *critical on the fibre* of `Q` if `⟨δ, v⟩ = 0` for `δ ∈ ker Q`. Gauge data: directions `D`,
an averaging `T`, a projection `R` with range `Dᴴ D (ker T)` (the Landau projection of T. Bałaban,
CMP 99 (1985) 389, (3.21)–(3.25)), `Q D = 0` on `ker T`. Equation numbers: CMP 102 (1985) 277.

* `forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub`: `T A + g ⊥ ker Q` iff
  `A = H (Q A) - G̃ g` ((128)–(133), (143); `P₀ = 1 - H Q`, `G P₀* = G̃`).
* `forall_star_dotProduct_eq_zero_iff_exists_eq_conjTranspose_mulVec`: `(ker Q)^⊥ = range Qᴴ`;
  `exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero`, `mulVec_eq_zero_of_landau_mulVec_eq_zero`:
  `ker Q = (ker Q ∩ ker R Dᴴ) ⊕ D (ker T)` (the linear (123)–(125)).
* `forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge` ((126)–(127)); the Landau
  multiplier: `landau_mulVec_eq_zero_of_forall_star_dotProduct_eq_zero`,
  `exists_eq_conjTranspose_mulVec_add_of_forall_landau`.
* `forall_star_dotProduct_eq_zero_iff_landau_mulVec_eq_zero` (p. 300): (128) gives (127) iff
  `R Dᴴ x = 0`; counter-model `not_forall_star_dotProduct_eq_zero_of_gauge_direction`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι κ σ τ K : Type*} [Fintype ι] [RCLike K]

/-! ### Orthogonality to the kernel of a constraint -/

section Orthogonal

variable [Fintype κ]

/-- **`Qᴴ ω` is orthogonal to `ker Q`**: `⟨δ, Qᴴ ω⟩ = ⟨Q δ, ω⟩ = 0`. -/
theorem star_dotProduct_conjTranspose_mulVec_eq_zero {Q : Matrix κ ι K} {δ : ι → K}
    (hδ : Q *ᵥ δ = 0) (ω : κ → K) : star δ ⬝ᵥ (Qᴴ *ᵥ ω) = 0 := by
  rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, hδ, star_zero, zero_dotProduct]

/-- **A vector orthogonal to the range of `P` is killed by `Pᴴ`**. -/
theorem conjTranspose_mulVec_eq_zero_of_forall_star_dotProduct [Fintype τ] {P : Matrix ι τ K}
    {v : ι → K}
    (h : ∀ x, star (P *ᵥ x) ⬝ᵥ v = 0) : Pᴴ *ᵥ v = 0 := by
  have h1 := h (Pᴴ *ᵥ v)
  rw [star_mulVec, ← dotProduct_mulVec] at h1
  exact dotProduct_star_self_eq_zero.1 h1

variable [DecidableEq ι] [DecidableEq κ]

/-- **Criticality on the fibre is the fixed-point equation of the constrained Green operator**
((128)–(133), (143)): for `T` Hermitian invertible, `Q T⁻¹ Qᴴ` invertible, `H = T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹`
and `G̃ = (1 - H Q) T⁻¹`, `T A + g ⊥ ker Q` iff `A = H (Q A) - G̃ g` (`⇒`: `P₀ = 1 - H Q`,
`Q P₀ = 0`, `T⁻¹ P₀ᴴ = G̃`; `⇐`: `T A + g = Qᴴ ((Q T⁻¹ Qᴴ)⁻¹ Q A + Hᴴ g)`). -/
theorem forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub {T : Matrix ι ι K}
    {Q : Matrix κ ι K} (hT : T.IsHermitian) (hTu : IsUnit T.det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (A g : ι → K) :
    (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ (T *ᵥ A + g) = 0) ↔
      A = constrainedMinimizer T⁻¹ Q *ᵥ (Q *ᵥ A) -
        ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *ᵥ g := by
  constructor
  · intro h
    have hP : (1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ *ᵥ (T *ᵥ A + g) = 0 :=
      conjTranspose_mulVec_eq_zero_of_forall_star_dotProduct fun x ↦ h _ (by
        rw [mulVec_mulVec, mul_one_sub_constrainedMinimizer_mul hS, zero_mulVec])
    have hkey : T⁻¹ * (1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ =
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_constrainedMinimizer hT.inv, Matrix.mul_sub, Matrix.mul_one,
        one_sub_constrainedMinimizer_mul_mul]
      simp only [Matrix.mul_assoc]
    have h0 : ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *ᵥ (T *ᵥ A + g) = 0 := by
      rw [← hkey, ← mulVec_mulVec, hP, mulVec_zero]
    rw [mulVec_add, mulVec_mulVec A, nonsing_inv_mul_cancel_right _ _ hTu, sub_mulVec,
      one_mulVec, ← mulVec_mulVec] at h0
    linear_combination h0
  · intro hA δ hδ
    have hTH : T * constrainedMinimizer T⁻¹ Q = Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
      rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hTu, Matrix.one_mul]
    have hTG : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
        1 - Qᴴ * (constrainedMinimizer T⁻¹ Q)ᴴ := by
      rw [conjTranspose_constrainedMinimizer hT.inv, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, mul_nonsing_inv _ hTu, constrainedMinimizer]
      congr 1
      simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hTu, Matrix.one_mul]
    have e : T *ᵥ A + g = Qᴴ *ᵥ ((Q * T⁻¹ * Qᴴ)⁻¹ *ᵥ (Q *ᵥ A) +
        (constrainedMinimizer T⁻¹ Q)ᴴ *ᵥ g) := by
      conv_lhs => rw [hA]
      rw [mulVec_sub, mulVec_mulVec (Q *ᵥ A), hTH, mulVec_mulVec g, hTG, sub_mulVec, one_mulVec,
        mulVec_add, mulVec_mulVec (Q *ᵥ A), mulVec_mulVec g]
      abel
    rw [e]
    exact star_dotProduct_conjTranspose_mulVec_eq_zero hδ _

omit [DecidableEq ι] in
/-- **`(ker Q)^⊥ = range Qᴴ` for independent rows** (matrix `LinearMap.orthogonal_ker`):
`v ⊥ ker Q` iff `v = Qᴴ ω` for some `ω`, and then `v = Qᴴ ((Q Qᴴ)⁻¹ Q v)`. -/
theorem forall_star_dotProduct_eq_zero_iff_exists_eq_conjTranspose_mulVec {Q : Matrix κ ι K}
    (hQ : Function.Injective Q.vecMul) (v : ι → K) :
    ((∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) ↔ ∃ ω, v = Qᴴ *ᵥ ω) ∧
      ((∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) → v = Qᴴ *ᵥ ((Q * Qᴴ)⁻¹ *ᵥ (Q *ᵥ v))) := by
  classical
  have hS : IsUnit (Q * (1 : Matrix ι ι K)⁻¹ * Qᴴ).det :=
    PosDef.one.isUnit_det_mul_inv_mul_conjTranspose hQ
  have key : (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) → v = Qᴴ *ᵥ ((Q * Qᴴ)⁻¹ *ᵥ (Q *ᵥ v)) := by
    intro h
    have h1 := (forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub
      isHermitian_one (by simp) hS 0 v).1 (fun δ hδ ↦ by simpa using h δ hδ)
    simp only [inv_one, Matrix.mul_one, mulVec_zero, zero_sub, sub_mulVec, one_mulVec] at h1
    rw [constrainedMinimizer, Matrix.one_mul, Matrix.mul_one] at h1
    have e : Qᴴ *ᵥ ((Q * Qᴴ)⁻¹ *ᵥ (Q *ᵥ v)) = (Qᴴ * (Q * Qᴴ)⁻¹ * Q) *ᵥ v := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    linear_combination h1
  exact ⟨⟨fun h ↦ ⟨_, key h⟩, fun ⟨ω, hω⟩ δ hδ ↦ hω ▸
    star_dotProduct_conjTranspose_mulVec_eq_zero hδ ω⟩, key⟩

end Orthogonal

/-! ### The Landau slice and the gauge directions -/

section Slice

variable [Fintype σ] {D : Matrix ι σ K} {R : Matrix σ σ K} {T : Matrix τ σ K} {Q : Matrix κ ι K}

/-- `⟨u, M w⟩ = ⟨Mᴴ u, w⟩`. -/
theorem star_dotProduct_mulVec_eq (M : Matrix ι σ K) (u : ι → K) (w : σ → K) :
    star u ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- `⟨u, Mᴴ w⟩ = ⟨M u, w⟩`. -/
theorem star_dotProduct_conjTranspose_mulVec_eq (M : Matrix σ ι K) (u : ι → K) (w : σ → K) :
    star u ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

/-- **The Landau decomposition** (the linear (124)–(125)): for `R` idempotent with fixed vectors
`Dᴴ D l`, `T l = 0`: `δ = (δ - D l) + D l`, `T l = 0`, `Dᴴ D l = R Dᴴ δ`, `R Dᴴ (δ - D l) = 0`. -/
theorem exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f) (δ : ι → K) :
    ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = R *ᵥ (Dᴴ *ᵥ δ) ∧ R *ᵥ (Dᴴ *ᵥ (δ - D *ᵥ l)) = 0 := by
  have hf : R *ᵥ (R *ᵥ (Dᴴ *ᵥ δ)) = R *ᵥ (Dᴴ *ᵥ δ) := by rw [mulVec_mulVec, hRR]
  obtain ⟨l, hl, hDl⟩ := (hrange _).1 hf
  refine ⟨l, hl, hDl, ?_⟩
  rw [mulVec_sub, mulVec_sub, hDl, hf, sub_self]

/-- **The Landau decomposition is direct**: a gauge direction `D l`, `T l = 0`, with
`R Dᴴ (D l) = 0` vanishes, since `Dᴴ D l` is fixed by `R` and `‖D l‖² = ⟨l, Dᴴ D l⟩`. -/
theorem mulVec_eq_zero_of_landau_mulVec_eq_zero
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f) {l : σ → K}
    (hl : T *ᵥ l = 0) (h : R *ᵥ (Dᴴ *ᵥ (D *ᵥ l)) = 0) : D *ᵥ l = 0 := by
  have h0 : Dᴴ *ᵥ (D *ᵥ l) = 0 := ((hrange _).2 ⟨l, hl, rfl⟩).symm.trans h
  have h1 : star (D *ᵥ l) ⬝ᵥ (D *ᵥ l) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, h0, dotProduct_zero]
  exact dotProduct_star_self_eq_zero.1 h1

/-- **Criticality on the fibre is criticality on the Landau slice plus orthogonality to the
gauge directions** (the linear (126)–(127)): for `R` idempotent with range `Dᴴ D (ker T)` and
`Q D = 0` on `ker T`, `v ⊥ ker Q` iff `v ⊥ ker Q ∩ ker R Dᴴ` and `v ⊥ D (ker T)`. -/
theorem forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f)
    (hQD : ∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) (v : ι → K) :
    (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) ↔
      (∀ δ, Q *ᵥ δ = 0 → R *ᵥ (Dᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ v = 0) ∧
        ∀ l, T *ᵥ l = 0 → star (D *ᵥ l) ⬝ᵥ v = 0 := by
  refine ⟨fun h ↦ ⟨fun δ hδ _ ↦ h δ hδ, fun l hl ↦ h _ (hQD l hl)⟩, fun ⟨hs, hg⟩ δ hδ ↦ ?_⟩
  obtain ⟨l, hl, -, hR⟩ := exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero hRR hrange δ
  have hQ : Q *ᵥ (δ - D *ᵥ l) = 0 := by rw [mulVec_sub, hδ, hQD l hl, sub_zero]
  have e : star δ ⬝ᵥ v = star (δ - D *ᵥ l) ⬝ᵥ v + star (D *ᵥ l) ⬝ᵥ v := by
    rw [← add_dotProduct, ← star_add, sub_add_cancel]
  rw [e, hs _ hQ hR, hg l hl, add_zero]

/-- **The Landau multiplier vanishes on the fibre** (the linear (123)–(127)): in that setting,
`Qᴴ ω + D R μ ⊥ ker Q` gives `R μ = 0` (pair with `D l`, `T l = 0`, `Dᴴ D l = R μ`). -/
theorem landau_mulVec_eq_zero_of_forall_star_dotProduct_eq_zero [Fintype κ] (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f)
    (hQD : ∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) {ω : κ → K} {μ : σ → K}
    (h : ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ (Qᴴ *ᵥ ω + D *ᵥ (R *ᵥ μ)) = 0) : R *ᵥ μ = 0 := by
  have hf : R *ᵥ (R *ᵥ μ) = R *ᵥ μ := by rw [mulVec_mulVec, hRR]
  obtain ⟨l, hl, hDl⟩ := (hrange _).1 hf
  have h1 := h _ (hQD l hl)
  rw [dotProduct_add, star_dotProduct_conjTranspose_mulVec_eq_zero (hQD l hl), zero_add,
    star_dotProduct_mulVec_eq, hDl] at h1
  exact dotProduct_star_self_eq_zero.1 h1

/-- **A solution of the gauge-fixed equation is critical on the fibre iff it is in the Landau
gauge** (p. 300, after (143)): in that setting, if `(H + D R Dᴴ + Qᴴ W Q) x + g ⊥ ker Q` (128), then
`H x + g ⊥ ker Q` (127) iff `R Dᴴ x = 0`. -/
theorem forall_star_dotProduct_eq_zero_iff_landau_mulVec_eq_zero [Fintype κ] (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f)
    (hQD : ∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) (H : Matrix ι ι K) (Wc : Matrix κ κ K)
    {x g : ι → K}
    (h : ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ ((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ x + g) = 0) :
    (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ (H *ᵥ x + g) = 0) ↔ R *ᵥ (Dᴴ *ᵥ x) = 0 := by
  have e : ∀ δ : ι → K, star δ ⬝ᵥ ((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ x + g) =
      star δ ⬝ᵥ (H *ᵥ x + g) +
        star δ ⬝ᵥ (Qᴴ *ᵥ (Wc *ᵥ (Q *ᵥ x)) + D *ᵥ (R *ᵥ (Dᴴ *ᵥ x))) := fun δ ↦ by
    rw [← dotProduct_add]
    congr 1
    simp only [add_mulVec, ← mulVec_mulVec]
    abel
  refine ⟨fun h' ↦ landau_mulVec_eq_zero_of_forall_star_dotProduct_eq_zero hRR hrange hQD
    (ω := Wc *ᵥ (Q *ᵥ x)) fun δ hδ ↦ ?_, fun hR δ hδ ↦ ?_⟩
  · have h1 := h δ hδ
    rw [e, h' δ hδ, zero_add] at h1
    exact h1
  · have h1 := h δ hδ
    rw [e, hR, mulVec_zero, add_zero, star_dotProduct_conjTranspose_mulVec_eq_zero hδ,
      add_zero] at h1
    exact h1

/-- **(128) or (143) does not give (127)** (p. 300): for `x = D l ≠ 0`, `T l = 0`, and
`g = -(H + D R Dᴴ + Qᴴ W Q) x`, (128) holds on `ker Q` and `H x + g` is not orthogonal to it. -/
theorem not_forall_star_dotProduct_eq_zero_of_gauge_direction [Fintype κ] (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f)
    (hQD : ∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) (H : Matrix ι ι K) (Wc : Matrix κ κ K)
    {l : σ → K} (hl : T *ᵥ l = 0) (hDl : D *ᵥ l ≠ 0) :
    (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ ((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ (D *ᵥ l) +
      -((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ (D *ᵥ l))) = 0) ∧
    ¬ ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ (H *ᵥ (D *ᵥ l) +
      -((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ (D *ᵥ l))) = 0 := by
  have h : ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ ((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ (D *ᵥ l) +
      -((H + D * R * Dᴴ + Qᴴ * Wc * Q) *ᵥ (D *ᵥ l))) = 0 := fun δ _ ↦ by
    rw [add_neg_cancel, dotProduct_zero]
  refine ⟨h, fun hc ↦ hDl (mulVec_eq_zero_of_landau_mulVec_eq_zero hrange hl ?_)⟩
  exact (forall_star_dotProduct_eq_zero_iff_landau_mulVec_eq_zero hRR hrange hQD H Wc h).1 hc

variable [Fintype κ] [Fintype τ] [DecidableEq σ]

/-- **Criticality on the Landau slice is the multiplier form** ((111), (127)–(128)): for a star
projection `R` with range `Dᴴ D (ker T)`, `Q D = 0` on `ker T`, independent rows of `Q` and a Green
function `Dᴴ D G = 1 - Tᴴ Y`, `v ⊥ ker Q ∩ ker R Dᴴ` gives `v = Qᴴ ω + D R (G Dᴴ v)`. -/
theorem exists_eq_conjTranspose_mulVec_add_of_forall_landau (hQ : Function.Injective Q.vecMul)
    (hRh : Rᴴ = R) (hRR : R * R = R)
    (hrange : ∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f)
    (hQD : ∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) {G : Matrix σ σ K} {Y : Matrix τ σ K}
    (hG : Dᴴ * D * G = 1 - Tᴴ * Y) {v : ι → K}
    (h : ∀ δ, Q *ᵥ δ = 0 → R *ᵥ (Dᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ v = 0) :
    ∃ ω, v = Qᴴ *ᵥ ω + D *ᵥ (R *ᵥ (G *ᵥ (Dᴴ *ᵥ v))) := by
  classical
  have hcrit : ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ (v - D *ᵥ (R *ᵥ (G *ᵥ (Dᴴ *ᵥ v)))) = 0 := by
    intro δ hδ
    obtain ⟨l, hl, hDl, hR⟩ := exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero hRR hrange δ
    have hQl : Q *ᵥ (δ - D *ᵥ l) = 0 := by rw [mulVec_sub, hδ, hQD l hl, sub_zero]
    have e : star δ ⬝ᵥ v = star (δ - D *ᵥ l) ⬝ᵥ v + star (D *ᵥ l) ⬝ᵥ v := by
      rw [← add_dotProduct, ← star_add, sub_add_cancel]
    have e1 : star δ ⬝ᵥ v = star (D *ᵥ l) ⬝ᵥ v := by rw [e, h _ hQl hR, zero_add]
    have e2 : star δ ⬝ᵥ (D *ᵥ (R *ᵥ (G *ᵥ (Dᴴ *ᵥ v)))) = star (D *ᵥ l) ⬝ᵥ v :=
      calc star δ ⬝ᵥ (D *ᵥ (R *ᵥ (G *ᵥ (Dᴴ *ᵥ v))))
          = star (Dᴴ *ᵥ δ) ⬝ᵥ (R *ᵥ (G *ᵥ (Dᴴ *ᵥ v))) := star_dotProduct_mulVec_eq D δ _
        _ = star (Rᴴ *ᵥ (Dᴴ *ᵥ δ)) ⬝ᵥ (G *ᵥ (Dᴴ *ᵥ v)) := star_dotProduct_mulVec_eq R _ _
        _ = star (Dᴴ *ᵥ (D *ᵥ l)) ⬝ᵥ (G *ᵥ (Dᴴ *ᵥ v)) := by rw [hRh, hDl]
        _ = star (D *ᵥ l) ⬝ᵥ (D *ᵥ (G *ᵥ (Dᴴ *ᵥ v))) := (star_dotProduct_mulVec_eq D _ _).symm
        _ = star l ⬝ᵥ (Dᴴ *ᵥ (D *ᵥ (G *ᵥ (Dᴴ *ᵥ v)))) :=
            (star_dotProduct_conjTranspose_mulVec_eq D l _).symm
        _ = star l ⬝ᵥ (Dᴴ *ᵥ v) := by
            rw [mulVec_mulVec (G *ᵥ (Dᴴ *ᵥ v)) Dᴴ D, mulVec_mulVec (Dᴴ *ᵥ v) (Dᴴ * D) G, hG,
              sub_mulVec, one_mulVec, ← mulVec_mulVec (Dᴴ *ᵥ v) Tᴴ Y, dotProduct_sub,
              star_dotProduct_conjTranspose_mulVec_eq_zero hl, sub_zero]
        _ = star (D *ᵥ l) ⬝ᵥ v := star_dotProduct_conjTranspose_mulVec_eq D l v
    rw [dotProduct_sub, e1, e2, sub_self]
  obtain ⟨ω, hω⟩ :=
    ((forall_star_dotProduct_eq_zero_iff_exists_eq_conjTranspose_mulVec hQ _).1.1 hcrit)
  exact ⟨ω, by rw [← hω, sub_add_cancel]⟩

end Slice

/-- **Witness of `not_forall_star_dotProduct_eq_zero_of_gauge_direction`** (`K = ℝ`, two bonds,
one site, `H = 0`, `W = 1`): `D = (1, 1)ᵀ`, `T = 0`, `R = 1`, `Q = (1, -1)`, `l = 1`.
Exercises: (i) the premises hold jointly; (iii) `Q ≠ 0` and `D l ≠ 0`. -/
theorem exists_gauge_direction_not_forall_star_dotProduct_witness :
    ∃ (D : Matrix (Fin 2) (Fin 1) ℝ) (R T : Matrix (Fin 1) (Fin 1) ℝ)
      (Q : Matrix (Fin 1) (Fin 2) ℝ) (l : Fin 1 → ℝ),
      R * R = R ∧ (∀ f, R *ᵥ f = f ↔ ∃ l, T *ᵥ l = 0 ∧ Dᴴ *ᵥ (D *ᵥ l) = f) ∧
      (∀ l, T *ᵥ l = 0 → Q *ᵥ (D *ᵥ l) = 0) ∧ T *ᵥ l = 0 ∧ D *ᵥ l ≠ 0 ∧ Q ≠ 0 ∧
      (∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ
        ((0 + D * R * Dᴴ + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q) *ᵥ (D *ᵥ l) +
          -((0 + D * R * Dᴴ + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q) *ᵥ (D *ᵥ l))) = 0) ∧
      ¬ ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (D *ᵥ l) +
        -((0 + D * R * Dᴴ + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q) *ᵥ (D *ᵥ l))) = 0 := by
  have hrange : ∀ f : Fin 1 → ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ f = f ↔
      ∃ l, (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ l = 0 ∧
        (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 2) (Fin 1) ℝ)ᴴ *ᵥ
          ((of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ l) = f := fun f ↦ by
    refine ⟨fun _ ↦ ⟨fun _ ↦ f 0 / 2, zero_mulVec _, funext fun j ↦ ?_⟩, fun _ ↦ one_mulVec f⟩
    rw [Subsingleton.elim j 0]
    simp [mulVec, dotProduct]
    ring
  have hQD : ∀ l : Fin 1 → ℝ, (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ l = 0 →
      (of fun _ i ↦ if i = 0 then (1 : ℝ) else -1 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ
        ((of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ l) = 0 := fun l _ ↦ by
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hDl : (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ (fun _ ↦ 1) ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    simp [mulVec, dotProduct] at h1
  have hQ : (of fun _ i ↦ if i = 0 then (1 : ℝ) else -1 : Matrix (Fin 1) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h 0) 0
    simp at h1
  exact ⟨_, 1, 0, _, fun _ ↦ 1, mul_one 1, hrange, hQD, zero_mulVec _, hDl, hQ,
    not_forall_star_dotProduct_eq_zero_of_gauge_direction (mul_one 1) hrange hQD 0 1
      (zero_mulVec _) hDl⟩

end Matrix

/-- info:
'Matrix.forall_star_dotProduct_eq_zero_iff_landau_mulVec_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.forall_star_dotProduct_eq_zero_iff_landau_mulVec_eq_zero

/-- info:
'Matrix.not_forall_star_dotProduct_eq_zero_of_gauge_direction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.not_forall_star_dotProduct_eq_zero_of_gauge_direction

/-- info:
'Matrix.exists_gauge_direction_not_forall_star_dotProduct_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_gauge_direction_not_forall_star_dotProduct_witness
