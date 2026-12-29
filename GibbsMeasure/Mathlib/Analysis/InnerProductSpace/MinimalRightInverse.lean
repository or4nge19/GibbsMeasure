/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The minimal right inverse of a surjective map between inner product spaces

For `Q : E →L G` between complete inner product spaces, the **minimal right inverse** is
`h = Q† (Q Q†)⁻¹` (`ContinuousLinearMap.minimalRightInverse`). If `Q` is surjective and `G` is
finite-dimensional:

* `ContinuousLinearMap.comp_minimalRightInverse`: `Q h = 1`;
* `ContinuousLinearMap.inner_minimalRightInverse_apply_eq_zero`: the range of `h` is orthogonal to
  `ker Q`;
* `ContinuousLinearMap.norm_minimalRightInverse_apply_le`: `‖h y‖ ≤ ‖g y‖` for every right
  inverse `g` (Pythagoras: `g y - h y ∈ ker Q`), so a norm bound on any right inverse bounds `h`;
* `ContinuousLinearMap.eq_minimalRightInverse`: `h` is the only right inverse with range
  orthogonal to `ker Q`;
* `ContinuousLinearMap.minimalRightInverse_comp_eq`: **equivariance**: if `Q' R = ρ Q` for
  linear isometry equivalences `R`, `ρ`, then `h' ρ = R h`.

This is the canonical right inverse `h_W = Q_W† (Q_W Q_W†)⁻¹` of the averaging constraint in the
research note RS10 (8.5)–(8.5a): it is chosen without coordinates, it is covariant under the gauge
action, and it inherits the bound of any right inverse.

**Weighted lower bound** (`ContinuousLinearMap.le_inner_comp_inverse_adjoint_of_rightInverse`,
RS17 (7.10) ⇒ (14.15)): for `T` positive and invertible, a right inverse `J` of `B` with
`⟨J y, T J y⟩ ≤ C ‖y‖²` gives `‖y‖² ≤ C ⟨y, B T⁻¹ B† y⟩`: the coarse coercivity of `Q G Q*` from an
energy bound on one lift (CMP 99 (1985), 389, Proposition 2.7). Matrix forms:
`Matrix.sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec` and, in a coarse norm
weighted by `ω > 0`,
`Matrix.sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`:
`∑ ω ‖y‖² ≤ C ⟨ω y, B T⁻¹ Bᴴ (ω y)⟩`.

**Approximate lifts** (`ContinuousLinearMap.sq_mul_norm_sq_le_inner_comp_inverse_adjoint`): the
same bound for one vector `x` with `θ ‖y‖² ≤ re ⟨y, B x⟩` and `⟨x, T x⟩ ≤ C ‖y‖²` gives
`θ² ‖y‖² ≤ C ⟨y, B T⁻¹ B† y⟩`; the right inverse is the case `θ = 1`. Matrix forms
`Matrix.sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`, weighted
`Matrix.sq_mul_sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`, and the
defect form `Matrix.one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct`
(`∑ ω ‖B x - y‖² ≤ ε² ∑ ω ‖y‖²` gives `θ = 1 - ε`): the reduction of the coarse lower bound of
`Q G Q*` at a background where the lift of the flat constraint is only an approximate lift of the
actual one (research note RS17 (14.15) at `U ≠ 1`) to the defect of that lift.

Searched (pin `d13f23b7`): `pseudoInverse`, `moorePenrose`: no Moore–Penrose inverse of
operators.
-/

@[expose] public section

open InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **The minimal right inverse** `Q† (Q Q†)⁻¹` of `Q`. -/
noncomputable def minimalRightInverse (Q : E →L[𝕜] G) : G →L[𝕜] E :=
  adjoint Q ∘L Ring.inverse (Q ∘L adjoint Q)

variable {Q : E →L[𝕜] G}

/-- For surjective `Q`, `Q Q†` is injective. -/
theorem injective_comp_adjoint (hQ : Function.Surjective Q) :
    Function.Injective (Q ∘L adjoint Q) := by
  refine (injective_iff_map_eq_zero (Q ∘L adjoint Q)).2 fun y hy ↦ ?_
  have h1 : ⟪adjoint Q y, adjoint Q y⟫ = 0 := by
    rw [adjoint_inner_left]
    have : (Q ∘L adjoint Q) y = 0 := hy
    rw [comp_apply] at this
    rw [this, inner_zero_right]
  have h2 : adjoint Q y = 0 := inner_self_eq_zero.1 h1
  obtain ⟨x, rfl⟩ := hQ y
  have h3 : ⟪Q x, Q x⟫ = 0 := by
    rw [← adjoint_inner_right, h2, inner_zero_right]
  exact inner_self_eq_zero.1 h3

/-- For surjective `Q` with finite-dimensional target, `Q Q†` is a unit. -/
theorem isUnit_comp_adjoint [FiniteDimensional 𝕜 G] (hQ : Function.Surjective Q) :
    IsUnit (Q ∘L adjoint Q) := by
  have hinj := injective_comp_adjoint hQ
  have hsurj : Function.Surjective (Q ∘L adjoint Q) :=
    (LinearMap.injective_iff_surjective (f := (Q ∘L adjoint Q : G →ₗ[𝕜] G))).1 hinj
  set e := ContinuousLinearEquiv.ofBijective (Q ∘L adjoint Q)
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  refine ⟨⟨Q ∘L adjoint Q, (e.symm : G →L[𝕜] G), ?_, ?_⟩, rfl⟩
  · ext y
    change (Q ∘L adjoint Q) (e.symm y) = y
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ y
  · ext y
    change e.symm ((Q ∘L adjoint Q) y) = y
    exact ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ y

/-- **`h` is a right inverse**: `Q h = 1` for surjective `Q`. -/
theorem comp_minimalRightInverse [FiniteDimensional 𝕜 G] (hQ : Function.Surjective Q) :
    Q ∘L minimalRightInverse Q = 1 := by
  rw [minimalRightInverse, ← comp_assoc]
  exact Ring.mul_inverse_cancel _ (isUnit_comp_adjoint hQ)

/-- **The range of `h` is orthogonal to `ker Q`.** -/
theorem inner_minimalRightInverse_apply_eq_zero (y : G) {x : E} (hx : Q x = 0) :
    ⟪minimalRightInverse Q y, x⟫ = 0 := by
  rw [minimalRightInverse, comp_apply, adjoint_inner_left, hx, inner_zero_right]

/-- **A right inverse with range orthogonal to `ker Q` is `h`.** -/
theorem eq_minimalRightInverse [FiniteDimensional 𝕜 G] {g : G →L[𝕜] E} (hg : Q ∘L g = 1)
    (hgo : ∀ y x, Q x = 0 → ⟪g y, x⟫ = 0) : g = minimalRightInverse Q := by
  have hQ : Function.Surjective Q := fun y ↦ ⟨g y, by simpa using congrArg (· y) hg⟩
  have hh := comp_minimalRightInverse hQ
  ext y
  set d := g y - minimalRightInverse Q y
  have hd : Q d = 0 := by
    have e1 := congrArg (· y) hg
    have e2 := congrArg (· y) hh
    simp only [comp_apply] at e1 e2
    simp [d, map_sub, e1, e2]
  have h0 : ⟪d, d⟫ = 0 := by
    have : ⟪d, d⟫ = ⟪g y, d⟫ - ⟪minimalRightInverse Q y, d⟫ := by
      simp only [d]
      rw [inner_sub_left]
    rw [this, hgo y d hd, inner_minimalRightInverse_apply_eq_zero y hd, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **`h` has minimal norm**: `‖h y‖ ≤ ‖g y‖` for every right inverse `g` of `Q`. -/
theorem norm_minimalRightInverse_apply_le [FiniteDimensional 𝕜 G] {g : G →L[𝕜] E}
    (hg : Q ∘L g = 1) (y : G) : ‖minimalRightInverse Q y‖ ≤ ‖g y‖ := by
  have hQ : Function.Surjective Q := fun y ↦ ⟨g y, by simpa using congrArg (· y) hg⟩
  have hh := comp_minimalRightInverse hQ
  set d := g y - minimalRightInverse Q y
  have hd : Q d = 0 := by
    have e1 := congrArg (· y) hg
    have e2 := congrArg (· y) hh
    simp only [comp_apply] at e1 e2
    simp [d, map_sub, e1, e2]
  have hgy : g y = minimalRightInverse Q y + d := by simp [d]
  have horth : ⟪minimalRightInverse Q y, d⟫ = 0 := inner_minimalRightInverse_apply_eq_zero y hd
  have hsq : ‖g y‖ ^ 2 = ‖minimalRightInverse Q y‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [hgy, @norm_add_sq 𝕜, horth]
    simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖d‖])

variable {E' G' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] [CompleteSpace G']

/-- **Equivariance of the minimal right inverse** (RS10 (8.5a)): if `Q' R = ρ Q` for linear
isometry equivalences `R : E ≃ E'`, `ρ : G ≃ G'`, then `h' ρ = R h`. -/
theorem minimalRightInverse_comp_eq [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 G']
    (hQ : Function.Surjective Q) {Q' : E' →L[𝕜] G'} (R : E ≃ₗᵢ[𝕜] E') (ρ : G ≃ₗᵢ[𝕜] G')
    (hR : ∀ x, Q' (R x) = ρ (Q x)) (y : G) :
    minimalRightInverse Q' (ρ y) = R (minimalRightInverse Q y) := by
  set g : G' →L[𝕜] E' := R.toLinearIsometry.toContinuousLinearMap ∘L minimalRightInverse Q ∘L
    ρ.symm.toLinearIsometry.toContinuousLinearMap
  have hgapp : ∀ y', g y' = R (minimalRightInverse Q (ρ.symm y')) := fun _ ↦ rfl
  have hh := comp_minimalRightInverse hQ
  have hg : Q' ∘L g = 1 := by
    ext y'
    rw [comp_apply, hgapp, hR, one_apply_eq_self]
    have := congrArg (· (ρ.symm y')) hh
    simp only [comp_apply, one_apply_eq_self] at this
    rw [this, LinearIsometryEquiv.apply_symm_apply]
  have hgo : ∀ y' x', Q' x' = 0 → ⟪g y', x'⟫ = 0 := by
    intro y' x' hx'
    have hx : Q (R.symm x') = 0 := by
      have := hR (R.symm x')
      rw [LinearIsometryEquiv.apply_symm_apply, hx'] at this
      exact ρ.map_eq_zero_iff.1 this.symm
    rw [hgapp, ← R.apply_symm_apply x', R.inner_map_map]
    exact inner_minimalRightInverse_apply_eq_zero _ hx
  have := congrArg (· (ρ y)) (eq_minimalRightInverse hg hgo)
  simp only [hgapp, LinearIsometryEquiv.symm_apply_apply] at this
  exact this.symm

/-- **The coarse lower bound of an approximate lift** (research note RS17 (7.10) ⇒ (14.15), with
a defect): if `T` is positive and invertible, `x` lifts `y` up to `θ`, `θ ‖y‖² ≤ re ⟨y, B x⟩`
(`θ ≥ 0`), and `⟨x, T x⟩ ≤ C ‖y‖²`, then `θ² ‖y‖² ≤ C ⟨y, B T⁻¹ B† y⟩`. With `x₀ = T⁻¹ B† y`,
`t ↦ ⟨x₀ - t x, T (x₀ - t x)⟩ = q - 2 t p + t² c ≥ 0`, `p = re ⟨y, B x⟩ ≥ θ ‖y‖²`, `q` the right
inner product and `c ≤ C ‖y‖²`; take `t = θ / C`. -/
theorem sq_mul_norm_sq_le_inner_comp_inverse_adjoint {T : E →L[𝕜] E} (hT : T.IsPositive)
    (hTu : IsUnit T) (B : E →L[𝕜] G) {x : E} {y : G} {θ C : ℝ} (hθ : 0 ≤ θ)
    (hBx : θ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, B x⟫) (hx : RCLike.re ⟪x, T x⟫ ≤ C * ‖y‖ ^ 2) :
    θ ^ 2 * ‖y‖ ^ 2 ≤ C * RCLike.re ⟪y, (B ∘L (↑hTu.unit⁻¹ : E →L[𝕜] E) ∘L adjoint B) y⟫ := by
  set S : E →L[𝕜] E := ↑hTu.unit⁻¹ with hSdef
  have hTS : ∀ x, T (S x) = x := fun x ↦ by
    have h : (↑hTu.unit : E →L[𝕜] E) * ↑hTu.unit⁻¹ = 1 := hTu.unit.mul_inv
    rw [hTu.unit_spec] at h
    exact congrArg (fun f : E →L[𝕜] E ↦ f x) h
  set x₀ := S (adjoint B y) with hx₀
  have hTx : T x₀ = adjoint B y := hTS _
  have hsym : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := fun u v ↦ hT.isSymmetric u v
  set q := RCLike.re ⟪y, (B ∘L S ∘L adjoint B) y⟫ with hqdef
  set c := RCLike.re ⟪x, T x⟫ with hcdef
  set p := RCLike.re ⟪y, B x⟫ with hpdef
  have hq : q = RCLike.re ⟪x₀, T x₀⟫ := by
    rw [hTx, hqdef, comp_apply, comp_apply, ← adjoint_inner_left, inner_re_symm]
  have hp : RCLike.re ⟪x₀, T x⟫ = p := by
    rw [← hsym, hTx, adjoint_inner_left]
  have hp' : RCLike.re ⟪x, T x₀⟫ = p := by
    rw [inner_re_symm, hsym, hp]
  have hc0 : 0 ≤ c := hT.re_inner_nonneg_right x
  have hquad : ∀ t : ℝ, 0 ≤ q - 2 * t * p + t ^ 2 * c := by
    intro t
    have h := hT.re_inner_nonneg_right (x₀ - (t : 𝕜) • x)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul] at h
    rw [hp, hp', ← hq, ← hcdef] at h
    nlinarith [h]
  by_cases hy : y = 0
  · subst hy
    simp [hqdef]
  have hn : 0 < ‖y‖ ^ 2 := by positivity
  have hθp : θ * ‖y‖ ^ 2 ≤ p := hBx
  have hcC : c ≤ C * ‖y‖ ^ 2 := hx
  have hC0 : 0 ≤ C := by
    by_contra hC
    nlinarith
  rcases hC0.eq_or_lt with hC | hC
  · have hc : c = 0 := le_antisymm (by rw [← hC] at hcC; simpa using hcC) hc0
    have hp0 : p ≤ 0 := by
      by_contra hp0
      have hpne : p ≠ 0 := (lt_of_not_ge hp0).ne'
      have h := hquad ((q + 1) / (2 * p))
      rw [hc, mul_zero, add_zero] at h
      have e : 2 * ((q + 1) / (2 * p)) * p = q + 1 := by field_simp
      linarith
    have hθ0 : θ * ‖y‖ ^ 2 ≤ 0 := hθp.trans hp0
    have : θ = 0 := le_antisymm (by nlinarith) hθ
    rw [this, ← hC]
    simp
  · have h1 := hquad (θ / C)
    have h2 : (θ / C) ^ 2 * c ≤ θ ^ 2 / C * ‖y‖ ^ 2 := by
      calc (θ / C) ^ 2 * c ≤ (θ / C) ^ 2 * (C * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcC (by positivity)
        _ = θ ^ 2 / C * ‖y‖ ^ 2 := by field_simp
    have h3 : 2 * (θ / C) * (θ * ‖y‖ ^ 2) ≤ 2 * (θ / C) * p :=
      mul_le_mul_of_nonneg_left hθp (by positivity)
    have h4 : 0 ≤ q - θ ^ 2 / C * ‖y‖ ^ 2 := by
      have e : 2 * (θ / C) * (θ * ‖y‖ ^ 2) = 2 * (θ ^ 2 / C * ‖y‖ ^ 2) := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hC.le
    rw [mul_zero, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hC.ne'] at h5
    linarith

/-- **The coarse lower bound of a weighted right inverse** (research note RS17 (7.10) ⇒ (14.15),
(14.17): the Hilbert lemma of the coarse coercivity of `Q G Q*`, T. Bałaban, CMP 99 (1985), 389,
Proposition 2.7): if `T` is positive and invertible, `B J = 1` and
`⟨J y, T J y⟩ ≤ C ‖y‖²` for all `y`, then `‖y‖² ≤ C ⟨y, B T⁻¹ B† y⟩`
(`sq_mul_norm_sq_le_inner_comp_inverse_adjoint` at `θ = 1`). -/
theorem le_inner_comp_inverse_adjoint_of_rightInverse {T : E →L[𝕜] E} (hT : T.IsPositive)
    (hTu : IsUnit T) {B : E →L[𝕜] G} {J : G →L[𝕜] E} (hBJ : B ∘L J = 1) {C : ℝ}
    (hJ : ∀ y, RCLike.re ⟪J y, T (J y)⟫ ≤ C * ‖y‖ ^ 2) (y : G) :
    ‖y‖ ^ 2 ≤ C * RCLike.re ⟪y, (B ∘L (↑hTu.unit⁻¹ : E →L[𝕜] E) ∘L adjoint B) y⟫ := by
  have hBJy : B (J y) = y := by simpa using congrArg (fun f : G →L[𝕜] G ↦ f y) hBJ
  have h := sq_mul_norm_sq_le_inner_comp_inverse_adjoint hT hTu B zero_le_one
    (x := J y) (y := y) (θ := 1) (by rw [hBJy, one_mul, inner_self_eq_norm_sq (𝕜 := 𝕜)]) (hJ y)
  rwa [one_pow, one_mul] at h

end ContinuousLinearMap

namespace Matrix

open scoped ComplexOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **The coarse lower bound of an approximate lift, matrix form**
(`ContinuousLinearMap.sq_mul_norm_sq_le_inner_comp_inverse_adjoint` on `EuclideanSpace`): for `T`
positive semidefinite and invertible, if `θ ∑ ‖y‖² ≤ re ⟨y, B x⟩` (`θ ≥ 0`) and
`⟨x, T x⟩ ≤ C ∑ ‖y‖²`, then `θ² ∑ ‖y‖² ≤ C ⟨y, B T⁻¹ Bᴴ y⟩`. -/
theorem sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    {T : Matrix m m 𝕜} (hT : T.PosSemidef) (hTu : IsUnit T) (B : Matrix n m 𝕜) {x : m → 𝕜}
    {y : n → 𝕜} {θ C : ℝ} (hθ : 0 ≤ θ)
    (hBx : θ * ∑ i, ‖y i‖ ^ 2 ≤ RCLike.re (star y ⬝ᵥ (B *ᵥ x)))
    (hx : RCLike.re (star x ⬝ᵥ (T *ᵥ x)) ≤ C * ∑ i, ‖y i‖ ^ 2) :
    θ ^ 2 * ∑ i, ‖y i‖ ^ 2 ≤ C * RCLike.re (star y ⬝ᵥ ((B * T⁻¹ * Bᴴ) *ᵥ y)) := by
  classical
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hTu
  set T' : EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m := (toEuclideanLin T).toContinuousLinearMap
  set S' : EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m :=
    (toEuclideanLin T⁻¹).toContinuousLinearMap
  set B' : EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 n := (toEuclideanLin B).toContinuousLinearMap
  have hTS : T' * S' = 1 := by
    ext1 x
    simp [T', S', toLpLin_apply, mulVec_mulVec, mul_nonsing_inv T hdet]
  have hST : S' * T' = 1 := by
    ext1 x
    simp [T', S', toLpLin_apply, mulVec_mulVec, nonsing_inv_mul T hdet]
  set u : (EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m)ˣ := ⟨T', S', hTS, hST⟩
  have hT' : T'.IsPositive :=
    (LinearMap.isPositive_toContinuousLinearMap_iff _).2 (isPositive_toEuclideanLin_iff.2 hT)
  have hadj : ContinuousLinearMap.adjoint B' = (toEuclideanLin Bᴴ).toContinuousLinearMap := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have h := ContinuousLinearMap.sq_mul_norm_sq_le_inner_comp_inverse_adjoint hT' u.isUnit B'
    (x := WithLp.toLp 2 x) (y := WithLp.toLp 2 y) hθ
    (by simpa [B', toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.norm_sq_eq, dotProduct_comm] using hBx)
    (by simpa [T', toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.norm_sq_eq, dotProduct_comm] using hx)
  have hu : ((u⁻¹ : (EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m)ˣ) :
      EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m) = S' := rfl
  rw [IsUnit.unit_of_val_units, hadj, hu] at h
  simpa [S', B', toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq, dotProduct_comm, mulVec_mulVec, Matrix.mul_assoc] using h

omit [DecidableEq n] in
/-- **The coarse lower bound of a right inverse, matrix form**
(`ContinuousLinearMap.le_inner_comp_inverse_adjoint_of_rightInverse` on `EuclideanSpace`): for `T`
positive semidefinite and invertible, a linear right inverse `J` of `B` (`B J y = y`) with
`⟨J y, T J y⟩ ≤ C ‖y‖²` gives `‖y‖² ≤ C ⟨y, B T⁻¹ Bᴴ y⟩`. -/
theorem sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec {T : Matrix m m 𝕜}
    (hT : T.PosSemidef) (hTu : IsUnit T) {B : Matrix n m 𝕜} (J : (n → 𝕜) →ₗ[𝕜] m → 𝕜)
    (hBJ : ∀ y, B *ᵥ J y = y) {C : ℝ}
    (hJ : ∀ y, RCLike.re (star (J y) ⬝ᵥ (T *ᵥ J y)) ≤ C * ∑ i, ‖y i‖ ^ 2) (y : n → 𝕜) :
    ∑ i, ‖y i‖ ^ 2 ≤ C * RCLike.re (star y ⬝ᵥ ((B * T⁻¹ * Bᴴ) *ᵥ y)) := by
  have h := sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec hT hTu B
    zero_le_one (x := J y) (y := y) (le_of_eq ?_) (hJ y)
  · rwa [one_pow, one_mul] at h
  rw [hBJ, one_mul, ← RCLike.ofReal_re (K := 𝕜) (∑ i, ‖y i‖ ^ 2)]
  congr 1
  simp [dotProduct, RCLike.conj_mul]

omit [DecidableEq n] in
/-- **The coarse lower bound of an approximate lift in a weighted norm** (research note RS17
(7.10) ⇒ (14.15), with a defect): on the coarse space with the inner product weighted by `ω > 0`,
if `θ ∑ ω ‖y‖² ≤ re ⟨y, B x⟩_ω` (`θ ≥ 0`) and `⟨x, T x⟩ ≤ C ∑ ω ‖y‖²`, then
`θ² ∑ ω ‖y‖² ≤ C ⟨y, B T⁻¹ B^{*ω} y⟩_ω`, `B^{*ω} = Bᴴ ω`: `⟨ω y, B T⁻¹ Bᴴ (ω y)⟩` in
coordinates. -/
theorem sq_mul_sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    {T : Matrix m m 𝕜} (hT : T.PosSemidef) (hTu : IsUnit T) (B : Matrix n m 𝕜) {x : m → 𝕜}
    {y : n → 𝕜} {ω : n → ℝ} (hω : ∀ i, 0 < ω i) {θ C : ℝ} (hθ : 0 ≤ θ)
    (hBx : θ * ∑ i, ω i * ‖y i‖ ^ 2 ≤
      RCLike.re (star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ (B *ᵥ x)))
    (hx : RCLike.re (star x ⬝ᵥ (T *ᵥ x)) ≤ C * ∑ i, ω i * ‖y i‖ ^ 2) :
    θ ^ 2 * ∑ i, ω i * ‖y i‖ ^ 2 ≤ C * RCLike.re (star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ
      ((B * T⁻¹ * Bᴴ) *ᵥ fun i ↦ (ω i : 𝕜) * y i)) := by
  classical
  set σ : n → ℝ := fun i ↦ Real.sqrt (ω i)
  have hσ : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.2 (hω i)
  have hσσ : ∀ i, σ i * σ i = ω i := fun i ↦ Real.mul_self_sqrt (hω i).le
  set D : Matrix n n 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hDh : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hv : D *ᵥ (D *ᵥ y) = fun i ↦ (ω i : 𝕜) * y i := by
    funext i
    rw [mulVec_diagonal, mulVec_diagonal, ← mul_assoc, ← RCLike.ofReal_mul, hσσ]
  have e1 : ∑ i, ‖(D *ᵥ y) i‖ ^ 2 = ∑ i, ω i * ‖y i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mulVec_diagonal, norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_pos (hσ i), ← hσσ i, sq]
  have e0 : star (D *ᵥ y) ⬝ᵥ ((D * B) *ᵥ x) =
      star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ (B *ᵥ x) := by
    rw [← mulVec_mulVec]
    simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
      RCLike.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hσσ i, RCLike.ofReal_mul]
    ring
  have h := sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec hT hTu
    (D * B) (x := x) (y := D *ᵥ y) hθ (by rw [e1, e0]; exact hBx) (by rw [e1]; exact hx)
  have e2 : star (D *ᵥ y) ⬝ᵥ ((D * B * T⁻¹ * (D * B)ᴴ) *ᵥ (D *ᵥ y)) =
      star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ ((B * T⁻¹ * Bᴴ) *ᵥ fun i ↦ (ω i : 𝕜) * y i) := by
    rw [conjTranspose_mul, hDh, show D * B * T⁻¹ * (Bᴴ * D) = D * (B * T⁻¹ * Bᴴ) * D by
      simp only [Matrix.mul_assoc], ← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec]
    congr 1
    funext i
    simp only [D, vecMul_diagonal, Pi.star_apply, mulVec_diagonal, star_mul', ← hσσ i,
      RCLike.ofReal_mul, RCLike.star_def, RCLike.conj_ofReal]
    ring
  rwa [e1, e2] at h

omit [DecidableEq n] in
/-- **The coarse lower bound in a weighted norm** (research note RS17 (7.10) ⇒ (14.15)): on the
coarse space with the inner product weighted by `ω > 0`, if `B J = 1` and
`⟨J y, T J y⟩ ≤ C ∑ ω ‖y‖²`, then `∑ ω ‖y‖² ≤ C ⟨y, B T⁻¹ B^{*ω} y⟩_ω`, `B^{*ω} = Bᴴ ω` the
adjoint of `B` for the weighted inner product: `⟨ω y, B T⁻¹ Bᴴ (ω y)⟩` in coordinates. -/
theorem sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    {T : Matrix m m 𝕜} (hT : T.PosSemidef) (hTu : IsUnit T) {B : Matrix n m 𝕜}
    (J : (n → 𝕜) →ₗ[𝕜] m → 𝕜) (hBJ : ∀ y, B *ᵥ J y = y) {ω : n → ℝ} (hω : ∀ i, 0 < ω i) {C : ℝ}
    (hJ : ∀ y, RCLike.re (star (J y) ⬝ᵥ (T *ᵥ J y)) ≤ C * ∑ i, ω i * ‖y i‖ ^ 2) (y : n → 𝕜) :
    ∑ i, ω i * ‖y i‖ ^ 2 ≤ C * RCLike.re (star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ
      ((B * T⁻¹ * Bᴴ) *ᵥ fun i ↦ (ω i : 𝕜) * y i)) := by
  have h := sq_mul_sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec hT hTu
    B (x := J y) (y := y) hω zero_le_one (le_of_eq ?_) (hJ y)
  · rwa [one_pow, one_mul] at h
  rw [hBJ, one_mul, ← RCLike.ofReal_re (K := 𝕜) (∑ i, ω i * ‖y i‖ ^ 2)]
  congr 1
  simp only [dotProduct, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal,
    RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.mul_conj]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq n] in
/-- **A small defect gives an approximate lift** (the Cauchy–Schwarz step of the coarse lower
bound at a nonflat background): in the coarse norm weighted by `ω ≥ 0`, if
`∑ ω ‖v - y‖² ≤ ε² ∑ ω ‖y‖²`, `ε ≥ 0`, then `(1 - ε) ∑ ω ‖y‖² ≤ re ⟨y, v⟩_ω`. With `v = B x`
this is the hypothesis of
`sq_mul_sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec` at
`θ = 1 - ε`. -/
theorem one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct {ω : n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {y v : n → 𝕜} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, ω i * ‖v i - y i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ω i * ‖y i‖ ^ 2) :
    (1 - ε) * ∑ i, ω i * ‖y i‖ ^ 2 ≤ RCLike.re (star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ v) := by
  set A := ∑ i, ω i * ‖y i‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (by positivity)
  have hcs : ∑ i, ω i * (‖y i‖ * ‖v i - y i‖) ≤ ε * A := by
    have h1 := Real.sum_sqrt_mul_sqrt_le Finset.univ
      (f := fun i ↦ ω i * ‖y i‖ ^ 2) (g := fun i ↦ ω i * ‖v i - y i‖ ^ 2)
      (fun i ↦ mul_nonneg (hω i) (by positivity)) (fun i ↦ mul_nonneg (hω i) (by positivity))
    have h2 : ∀ i, √(ω i * ‖y i‖ ^ 2) * √(ω i * ‖v i - y i‖ ^ 2) =
        ω i * (‖y i‖ * ‖v i - y i‖) := fun i ↦ by
      rw [← Real.sqrt_mul (mul_nonneg (hω i) (by positivity)),
        show ω i * ‖y i‖ ^ 2 * (ω i * ‖v i - y i‖ ^ 2) = (ω i * (‖y i‖ * ‖v i - y i‖)) ^ 2 by
          ring, Real.sqrt_sq (mul_nonneg (hω i) (by positivity))]
    simp only [h2] at h1
    refine h1.trans ?_
    have h3 : √(∑ i, ω i * ‖v i - y i‖ ^ 2) ≤ ε * √A := by
      rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg ε)]
      exact Real.sqrt_le_sqrt h
    calc √A * √(∑ i, ω i * ‖v i - y i‖ ^ 2) ≤ √A * (ε * √A) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = ε * A := by rw [mul_left_comm, Real.mul_self_sqrt hA0]
  have hsplit : RCLike.re (star (fun i ↦ (ω i : 𝕜) * y i) ⬝ᵥ v) =
      A + ∑ i, ω i * RCLike.re (star (y i) * (v i - y i)) := by
    simp only [dotProduct, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal,
      map_sum, hA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, RCLike.re_ofReal_mul, ← mul_add]
    congr 1
    rw [mul_sub, map_sub, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    ring
  have hcross : -(ε * A) ≤ ∑ i, ω i * RCLike.re (star (y i) * (v i - y i)) := by
    refine le_trans (neg_le_neg hcs) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hω i)
    have := neg_le_of_abs_le (RCLike.abs_re_le_norm (star (y i) * (v i - y i)))
    rwa [norm_mul, norm_star] at this
  rw [hsplit]
  linarith

end Matrix
