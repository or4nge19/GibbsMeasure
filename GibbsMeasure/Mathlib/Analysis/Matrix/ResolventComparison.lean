/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# Pointwise bounds of an inverse by a comparison operator

Let `A` be bounded below in a weighted norm and `G` an invertible comparison operator, with
`Y = G⁻¹ - A`. Then

  `A⁻¹ = G + G Y G + G Y A⁻¹ Y G` (`Matrix.inv_eq_add_add_mul_inv_mul`),

and the last term is bounded by the Combes–Thomas estimate with a weight that need not vanish on
the source (`Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted_exp`):
`‖⟨g, A⁻¹ f⟩‖ ≤ (1 - s)⁻¹ ‖e^{-a} g‖_{Γ⁻¹} ‖e^{a} f‖_{Γ⁻¹}`. So pointwise bounds of `G` and of the
entries of `Y` give pointwise bounds of `A⁻¹`, from the `L²` theory of `A` alone
(`Matrix.inv_apply_eq_add_add_dotProduct`: the entries of the last term are the pairings of a row
of `G Y` and a column of `Y G` through `A⁻¹`).

The pointwise decay of the inverse of a coercive matrix with decaying entries is
`Matrix.abs_inv_apply_le_of_decay`, with a rate depending on the entries only through their ratio
to the lower bound.

For a nearest-neighbour Gram matrix `Mᵀ M` (a lattice Laplacian) the conjugation cost of the
Combes–Thomas estimate is read off the rows and columns of `M`
(`Matrix.sum_cosh_sub_one_mul_abs_transpose_mul_le`).
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The second resolvent identity, twice**: for invertible `A` and `G` and `Y = G⁻¹ - A`,
`A⁻¹ = G + G Y G + G Y A⁻¹ Y G`. -/
theorem inv_eq_add_add_mul_inv_mul {R : Type*} [CommRing R] {A G : Matrix ι ι R}
    (hA : IsUnit A.det) (hG : IsUnit G.det) :
    A⁻¹ = G + G * (G⁻¹ - A) * G + G * (G⁻¹ - A) * A⁻¹ * (G⁻¹ - A) * G := by
  have h1 : G * (G⁻¹ - A) * A⁻¹ = A⁻¹ - G := by
    rw [Matrix.mul_sub, mul_nonsing_inv G hG, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv A hA, Matrix.mul_one]
  have h2 : A⁻¹ * (G⁻¹ - A) * G = A⁻¹ - G := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ G⁻¹ G, nonsing_inv_mul G hG,
      Matrix.mul_one, nonsing_inv_mul A hA, Matrix.one_mul]
  have e : G * (G⁻¹ - A) * A⁻¹ * (G⁻¹ - A) * G =
      A⁻¹ * (G⁻¹ - A) * G - G * (G⁻¹ - A) * G := by
    rw [h1, Matrix.sub_mul, Matrix.sub_mul]
  rw [e, h2]
  abel

/-- A triple product read through a row and a column: `(P M Q)(x, y) = ⟨P(x, ·), M Q(·, y)⟩`. -/
theorem mul_mul_apply_eq_dotProduct_mulVec {α β γ δ R : Type*} [Fintype β] [Fintype γ]
    [CommSemiring R] (P : Matrix α β R) (M : Matrix β γ R) (Q : Matrix γ δ R) (x : α) (y : δ) :
    (P * M * Q) x y = (fun l ↦ P x l) ⬝ᵥ (M *ᵥ fun l ↦ Q l y) := by
  rw [dotProduct_mulVec, mul_apply']
  rfl

/-- **The entries of the inverse through a comparison operator**: for invertible real `A` and
`G`, `Y = G⁻¹ - A`, `A⁻¹(x, y) = G(x, y) + (G Y G)(x, y) + ⟨(G Y)(x, ·), A⁻¹ (Y G)(·, y)⟩`. -/
theorem inv_apply_eq_add_add_dotProduct {A G : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (hG : IsUnit G.det) (x y : ι) :
    A⁻¹ x y = G x y + (G * (G⁻¹ - A) * G) x y +
      (fun l ↦ (G * (G⁻¹ - A)) x l) ⬝ᵥ (A⁻¹ *ᵥ fun l ↦ ((G⁻¹ - A) * G) l y) := by
  conv_lhs => rw [inv_eq_add_add_mul_inv_mul hA hG]
  have e : G * (G⁻¹ - A) * A⁻¹ * (G⁻¹ - A) * G = G * (G⁻¹ - A) * A⁻¹ * ((G⁻¹ - A) * G) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_apply, Matrix.add_apply, e,
    mul_mul_apply_eq_dotProduct_mulVec (G * (G⁻¹ - A)) A⁻¹ ((G⁻¹ - A) * G)]

/-- **The inverse applied to a vector through a comparison operator**: for invertible real `A`
and `G`, `Y = G⁻¹ - A`, `(A⁻¹ f)(i) = (G f)(i) + (G Y G f)(i) + ⟨(G Y)(i, ·), A⁻¹ (Y G f)⟩`. -/
theorem inv_mulVec_apply_eq_add_add_dotProduct {A G : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (hG : IsUnit G.det) (f : ι → ℝ) (i : ι) :
    (A⁻¹ *ᵥ f) i = (G *ᵥ f) i + (G *ᵥ ((G⁻¹ - A) *ᵥ (G *ᵥ f))) i +
      (fun l ↦ (G * (G⁻¹ - A)) i l) ⬝ᵥ (A⁻¹ *ᵥ ((G⁻¹ - A) *ᵥ (G *ᵥ f))) := by
  have e : G * (G⁻¹ - A) * A⁻¹ * (G⁻¹ - A) * G =
      G * (G⁻¹ - A) * A⁻¹ * ((G⁻¹ - A) * G) := by
    simp only [Matrix.mul_assoc]
  have hL : (A⁻¹ *ᵥ f) i =
      ((G + G * (G⁻¹ - A) * G + G * (G⁻¹ - A) * A⁻¹ * ((G⁻¹ - A) * G)) *ᵥ f) i := by
    conv_lhs => rw [inv_eq_add_add_mul_inv_mul hA hG]
    rw [e]
  rw [hL, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply,
    ← mulVec_mulVec (M := G * (G⁻¹ - A)) (N := G), ← mulVec_mulVec (M := G) (N := G⁻¹ - A),
    ← mulVec_mulVec (M := G * (G⁻¹ - A) * A⁻¹), ← mulVec_mulVec (M := G * (G⁻¹ - A)) (N := A⁻¹),
    ← mulVec_mulVec (M := G⁻¹ - A) (N := G)]
  rfl

/-- **A derivative of the inverse through a comparison operator**: for invertible real `A`, `G`,
`Y = G⁻¹ - A` and any `D`,
`(D A⁻¹ f)(i) = (D G f)(i) + (D G Y G f)(i) + ⟨(D G Y)(i, ·), A⁻¹ (Y G f)⟩`. -/
theorem mul_inv_mulVec_apply_eq_add_add_dotProduct {κ : Type*} {A G : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (hG : IsUnit G.det) (D : Matrix κ ι ℝ) (f : ι → ℝ) (i : κ) :
    ((D * A⁻¹) *ᵥ f) i = ((D * G) *ᵥ f) i + ((D * G) *ᵥ ((G⁻¹ - A) *ᵥ (G *ᵥ f))) i +
      (fun l ↦ (D * G * (G⁻¹ - A)) i l) ⬝ᵥ (A⁻¹ *ᵥ ((G⁻¹ - A) *ᵥ (G *ᵥ f))) := by
  have e : G * (G⁻¹ - A) * A⁻¹ * (G⁻¹ - A) * G =
      G * (G⁻¹ - A) * A⁻¹ * ((G⁻¹ - A) * G) := by
    simp only [Matrix.mul_assoc]
  have hL : ((D * A⁻¹) *ᵥ f) i = ((D * G + D * G * (G⁻¹ - A) * G +
      D * G * (G⁻¹ - A) * A⁻¹ * ((G⁻¹ - A) * G)) *ᵥ f) i := by
    conv_lhs => rw [inv_eq_add_add_mul_inv_mul hA hG]
    rw [e]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
  rw [hL, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply,
    ← mulVec_mulVec (M := D * G * (G⁻¹ - A)) (N := G), ← mulVec_mulVec (M := D * G) (N := G⁻¹ - A),
    ← mulVec_mulVec (M := D * G * (G⁻¹ - A) * A⁻¹),
    ← mulVec_mulVec (M := D * G * (G⁻¹ - A)) (N := A⁻¹),
    ← mulVec_mulVec (M := G⁻¹ - A) (N := G)]
  rfl

omit [DecidableEq ι] in
/-- **Bounds through a partition**: if `G` maps every `f` supported on one fibre `π⁻¹ z'` with
`|f| ≤ m` to `|G f| ≤ E(·, z') m`, then `|(G h)(i)| ≤ ∑_z E(i, z) H(z)` whenever
`|h j| ≤ H (π j)`, `H ≥ 0`. -/
theorem abs_mulVec_le_sum_of_fibre {Z : Type*} [Fintype Z] (π : ι → Z)
    (G : Matrix ι ι ℝ) (E : ι → Z → ℝ)
    (hG : ∀ (z' : Z) (f : ι → ℝ) (m : ℝ), (∀ j, f j ≠ 0 → π j = z') → (∀ j, |f j| ≤ m) →
      ∀ i, |(G *ᵥ f) i| ≤ E i z' * m)
    (h : ι → ℝ) (H : Z → ℝ) (hH0 : ∀ z, 0 ≤ H z) (hH : ∀ j, |h j| ≤ H (π j)) (i : ι) :
    |(G *ᵥ h) i| ≤ ∑ z, E i z * H z := by
  classical
  have hdec : h = ∑ z, fun j ↦ if π j = z then h j else 0 := by
    funext j
    rw [Finset.sum_apply, sum_ite_eq]
    simp
  rw [hdec, mulVec_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  refine hG z _ (H z) (fun j hj ↦ ?_) (fun j ↦ ?_) i
  · by_contra hne
    exact hj (ite_eq_right_iff.2 fun h ↦ absurd h hne)
  · split_ifs with hj
    · rw [← hj]
      exact hH j
    · rw [abs_zero]
      exact hH0 z

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Weighted `L²` bound of the inverse with an arbitrary weight** (Combes–Thomas). If
`∑ Γ ‖v‖² ≤ Re ⟨v, A v⟩` with `Γ > 0` and the conjugate by `exp a` costs at most
`s ∑ Γ ‖v‖²` with `s < 1`, then
`‖⟨g, A⁻¹ f⟩‖ ≤ (1 - s)⁻¹ (∑ (e^{-a} ‖g‖)² / Γ)^{1/2} (∑ (e^{a} ‖f‖)² / Γ)^{1/2}`. -/
theorem norm_star_dotProduct_inv_mulVec_le_of_weighted_exp {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s : ℝ} (hs : s < 1) {a : ι → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (f g : ι → 𝕜) :
    ‖star g ⬝ᵥ (A⁻¹ *ᵥ f)‖ ≤ (1 - s)⁻¹ *
      (Real.sqrt (∑ z, (Real.exp (-a z) * ‖g z‖) ^ 2 / Γ z) *
        Real.sqrt (∑ z, (Real.exp (a z) * ‖f z‖) ^ 2 / Γ z)) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = Wa *ᵥ f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
  have hX := sqrt_sum_mul_norm_sq_le_of_weighted hΓ hA hs hconj hMu
  rw [star_dotProduct_eq_exp_neg_exp a g u]
  have hWa : ∀ z, ‖(Wa *ᵥ f) z‖ = Real.exp (a z) * ‖f z‖ := fun z ↦ by
    rw [mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _)]
  have hWa' : ∀ z, ‖(Wa' *ᵥ g) z‖ = Real.exp (-a z) * ‖g z‖ := fun z ↦ by
    rw [mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _)]
  calc ‖star (Wa' *ᵥ g) ⬝ᵥ u'‖ ≤ ∑ z, ‖(Wa' *ᵥ g) z‖ * ‖u' z‖ := norm_star_dotProduct_le_sum _ _
    _ = ∑ z, ‖u' z‖ * ‖(Wa' *ᵥ g) z‖ := sum_congr rfl fun z _ ↦ mul_comm _ _
    _ ≤ Real.sqrt (∑ z, Γ z * ‖u' z‖ ^ 2) * Real.sqrt (∑ z, ‖(Wa' *ᵥ g) z‖ ^ 2 / Γ z) :=
        sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ _ _
    _ ≤ ((1 - s)⁻¹ * Real.sqrt (∑ z, ‖(Wa *ᵥ f) z‖ ^ 2 / Γ z)) *
          Real.sqrt (∑ z, ‖(Wa' *ᵥ g) z‖ ^ 2 / Γ z) :=
        mul_le_mul_of_nonneg_right hX (Real.sqrt_nonneg _)
    _ = _ := by
        simp only [hWa, hWa']
        ring

/-- **The conjugation cost of a Gram matrix with local rows.** If the rows and columns of `M` have
absolute sums at most `R` and `C`, and `|b x - b x'| ≤ c` whenever a row of `M` meets both `x`
and `x'`, then `∑_{x'} (cosh (b x - b x') - 1) |(Mᵀ M)(x, x')| ≤ (cosh c - 1) R C`. -/
theorem sum_cosh_sub_one_mul_abs_transpose_mul_le {β σ : Type*} [Fintype β] [Fintype σ]
    (M : Matrix β σ ℝ) (b : σ → ℝ) {c R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l, ∑ x, |M l x| ≤ R) (hC : ∀ x, ∑ l, |M l x| ≤ C)
    (hb : ∀ l x x', M l x ≠ 0 → M l x' ≠ 0 → |b x - b x'| ≤ c) (x : σ) :
    ∑ x', (Real.cosh (b x - b x') - 1) * |(Mᵀ * M) x x'| ≤ (Real.cosh c - 1) * R * C := by
  have hc1 : 0 ≤ Real.cosh c - 1 := by linarith [Real.one_le_cosh c]
  have hterm : ∀ l x', (Real.cosh (b x - b x') - 1) * (|M l x| * |M l x'|) ≤
      (Real.cosh c - 1) * (|M l x| * |M l x'|) := fun l x' ↦ by
    by_cases h1 : M l x = 0
    · simp [h1]
    by_cases h2 : M l x' = 0
    · simp [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcosh : Real.cosh (b x - b x') ≤ Real.cosh c := by
      rw [Real.cosh_le_cosh]
      exact (hb l x x' h1 h2).trans (le_abs_self c)
    linarith
  calc ∑ x', (Real.cosh (b x - b x') - 1) * |(Mᵀ * M) x x'|
      ≤ ∑ x', (Real.cosh (b x - b x') - 1) * ∑ l, |M l x| * |M l x'| := by
        refine sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left ?_
          (by linarith [Real.one_le_cosh (b x - b x')])
        rw [Matrix.mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_))
        rw [transpose_apply, abs_mul]
    _ = ∑ l, ∑ x', (Real.cosh (b x - b x') - 1) * (|M l x| * |M l x'|) := by
        simp only [mul_sum]
        rw [sum_comm]
    _ ≤ ∑ l, ∑ x', (Real.cosh c - 1) * (|M l x| * |M l x'|) :=
        sum_le_sum fun l _ ↦ sum_le_sum fun x' _ ↦ hterm l x'
    _ = (Real.cosh c - 1) * ∑ l, |M l x| * ∑ x', |M l x'| := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [mul_sum, mul_sum]
    _ ≤ (Real.cosh c - 1) * ∑ l, |M l x| * R := by
        gcongr with l
        exact hR l
    _ = (Real.cosh c - 1) * R * ∑ l, |M l x| := by
        rw [← sum_mul]
        ring
    _ ≤ (Real.cosh c - 1) * R * C := by
        gcongr
        exact hC x

/-- **Pointwise decay of the inverse of a coercive matrix with decaying entries** (Combes–Thomas).
Let `K` be real symmetric with `c₀ ‖v‖² ≤ ⟨v, K v⟩`, entries `|K x y| ≤ R c₀ e^{-ε δ(x, y)}` for a
pseudometric `δ`, and `∑_y e^{-(ε/2) δ(x, y)} ≤ S₀`. Then
`|K⁻¹ x y| ≤ (2 / c₀) e^{-ε' δ(x, y)}`, `ε' = (ε / 4) min 1 (2 (R S₀ + 1))⁻¹`: the rate depends on
the entries only through the ratio `R`. -/
theorem abs_inv_apply_le_of_decay {J : Type*} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ}
    (hK : K.IsSymm) {δ : J → J → ℝ} (hδ0 : ∀ x y, 0 ≤ δ x y) (hδs : ∀ x y, δ x y = δ y x)
    (hδt : ∀ x y z, δ x z ≤ δ x y + δ y z) (hδx : ∀ x, δ x x = 0) {c₀ R ε S₀ : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 ≤ R) (hε : 0 < ε) (hS₀ : 0 ≤ S₀)
    (hlow : ∀ v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v))
    (hent : ∀ x y, |K x y| ≤ R * c₀ * Real.exp (-(ε * δ x y)))
    (hsum : ∀ x, ∑ y, Real.exp (-(ε / 2 * δ x y)) ≤ S₀) (x y : J) :
    |K⁻¹ x y| ≤ 2 / c₀ * Real.exp (-(ε / 4 * min 1 (2 * (R * S₀ + 1))⁻¹ * δ x y)) := by
  set η := ε / 4
  have hη : 0 < η := by positivity
  set t := min 1 (2 * (R * S₀ + 1))⁻¹
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  set ε' := η * t
  have hε' : 0 < ε' := mul_pos hη ht0
  have hε'η : ε' ≤ η := mul_le_of_le_one_right hη.le ht1
  have hs : (ε' / η) ^ 2 * (R * c₀) * 1 * S₀ / c₀ ≤ 1 / 2 := by
    have h1 : ε' / η = t := by simp only [ε']; field_simp
    rw [h1]
    have h2 : t ^ 2 ≤ t := by nlinarith
    have h3 : t ≤ (2 * (R * S₀ + 1))⁻¹ := min_le_right _ _
    have h4 : 0 ≤ R * S₀ := by positivity
    calc t ^ 2 * (R * c₀) * 1 * S₀ / c₀ = t ^ 2 * (R * S₀) := by field_simp
      _ ≤ t * (R * S₀) := by gcongr
      _ ≤ (2 * (R * S₀ + 1))⁻¹ * (R * S₀) := by gcongr
      _ ≤ 1 / 2 := by
          rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hH : K.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hK
  have hlow' : ∀ v : J → ℝ, ∑ x, c₀ * 1 ^ 2 * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (K *ᵥ v)) := fun v ↦ by
    simp only [one_pow, mul_one, Real.norm_eq_abs, sq_abs, star_trivial, RCLike.re_to_real]
    rw [← mul_sum]
    have hvv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp [dotProduct, sq]
    rw [← hvv]
    exact hlow v
  have hdecay := norm_star_dotProduct_inv_mulVec_le_of_decay (𝕜 := ℝ) hH (μ := fun _ ↦ 1)
    (δ := δ) (w := fun z ↦ ε' * δ z y) (C := R * c₀) (A := 1) (ε := ε) (κ := 0) (ε' := ε')
    (η := η) (S₀ := S₀) (c₀ := c₀) (fun _ ↦ one_pos) hc₀ hlow' hδ0 (by positivity) hη
    (fun a b ↦ by rw [Real.norm_eq_abs, mul_one, mul_one]; exact hent a b)
    (fun a b ↦ by simp)
    (fun a b ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos hε']
      refine mul_le_mul_of_nonneg_left ?_ hε'.le
      rw [abs_sub_le_iff]
      constructor
      · linarith [hδt a b y]
      · linarith [hδt b a y, hδs a b])
    (fun a ↦ by
      refine le_trans (sum_le_sum fun b _ ↦ Real.exp_le_exp.2 ?_) (hsum a)
      have h0 := hδ0 a b
      have : ε / 2 ≤ ε - 0 - ε' - η := by simp only [η] at hε'η ⊢; linarith
      nlinarith)
    (by linarith)
    (f := Pi.single y 1) (g := Pi.single x 1) (D₀ := ε' * δ x y)
    (fun z hz ↦ by
      have : z = y := by by_contra h; exact hz (by simp [h])
      simp [this, hδx])
    (fun z hz ↦ by
      have : z = x := by by_contra h; exact hz (by simp [h])
      simp [this])
  have hdot : star (Pi.single x (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ Pi.single y 1) = K⁻¹ x y := by
    simp [star_trivial]
  have hsums : ∀ z : J, ∑ w, ‖(Pi.single z (1 : ℝ) : J → ℝ) w‖ ^ 2 / (c₀ * 1 ^ 2) = 1 / c₀ :=
    fun z ↦ by
      rw [sum_eq_single z (fun w _ hw ↦ by simp [hw]) (by simp)]
      simp
  rw [hdot, hsums, hsums, Real.norm_eq_abs] at hdecay
  have hinv : (1 - (ε' / η) ^ 2 * (R * c₀) * 1 * S₀ / c₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hsq : Real.sqrt (1 / c₀) * Real.sqrt (1 / c₀) = 1 / c₀ :=
    Real.mul_self_sqrt (by positivity)
  refine hdecay.trans ?_
  rw [hsq]
  calc (1 - (ε' / η) ^ 2 * (R * c₀) * 1 * S₀ / c₀)⁻¹ * Real.exp (-(ε' * δ x y)) * (1 / c₀)
      ≤ 2 * Real.exp (-(ε' * δ x y)) * (1 / c₀) := by gcongr
    _ = _ := by simp only [ε', η, t]; ring

end Matrix
