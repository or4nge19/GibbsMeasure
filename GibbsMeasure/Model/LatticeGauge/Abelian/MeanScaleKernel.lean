/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScale

/-!
# Pointwise bounds of the block-mean Green function, uniformly in the lattice spacing

For odd `L ≥ 3` and a coupling `a > 0`, the Green function
`G_k = (∇ᵀ∇ + a L^{k(d-2)} Q′_kᵀ Q′_k)⁻¹` of blocks of side `L^k` on the fine torus `(ℤ/L^k N)^ι`
(`meanForm (L^k) N ι (meanWeight ι a (L^k))`, lattice units) satisfies

  `|G_k(x, x')| ≤ ∑_{j ≤ k} K (L^j)^{2-d} e^{-γ d(x, x') / L^j}`

with `K`, `γ > 0` depending only on `d`, `L` and `a` (`exists_isScaleBounded`): T. Bałaban,
CMP 99 (1985), 389, (3.42) at `U = 1` for one layer, on every torus (so also on every cube with
periodic conditions), with the singularity `|x - x'|^{2-d}` of the Laplacian resolved scale by
scale. The route is that of J. Dimock, *The renormalization group according to Balaban I. Small
fields*, Rev. Math. Phys. 25 (2013), Appendix D, Lemmas 29–33.

* **The local inverse** `Aᵢ = (w_b + α w_{Lb} Q′_Lᵀ Q′_L)⁻¹ = w_b⁻¹ - κ Q′_Lᵀ Q′_L`
  (`inv_meanStepBlock_eq`) is supported on the blocks of side `L`
  (`isExpLocal_inv_meanStepBlock`).
* **The averaged Green function** `Q₁ G_{Lb} Q₁ᵀ` is exponentially local with amplitude
  `b^{2-d}` (`exists_isExpLocal_stepMatrix_mul_inv_meanForm_mul`), from the `L²` decay of
  `G_{Lb}` (`exists_abs_dotProduct_inv_meanForm_mulVec_le`) tested against the block indicators.
* **The intermediate covariance** `C = Aᵢ + w_b² Aᵢ Q₁ G_{Lb} Q₁ᵀ Aᵢ`
  (`meanStepCovariance_eq`) is exponentially local with amplitude `b^{2-d}`
  (`exists_isExpLocal_meanStepCovariance`).
* **The smooth part** `H_b C H_bᵀ` of one step decays at the range `b` with amplitude `b^{2-d}`
  (`exists_abs_meanSmooth_apply_le`), from the kernel decay of the minimiser
  (`exists_abs_meanMinimizer_apply_le`).
* **Induction on the level** with the scale decomposition `G_{Lb} = G_b + H_b C H_bᵀ`
  (`inv_meanForm_mul_eq`); at the bottom `G_1 = (∇ᵀ∇ + a)⁻¹` decays exponentially.
* **The block form** (`exists_abs_inv_meanForm_mulVec_le_of_block`): for `f` supported on the
  block `z'` of side `L^k` with `|f| ≤ m`, `|(G_k f)(x)| ≤ B (L^k)² e^{-δ d(⌊x⌋, z')} m`, which is
  the first bound of (3.42), `|(G' λ)(x)| ≤ B (L^k η)² e^{-δ d(y, y')} |λ|`, in lattice units.

Not treated here: the derivative and Hölder bounds of (3.42)–(3.45) (they follow the same scheme
with `∂H_b` in place of `H_b`), several layers, cubes crossing layers, and `U ≠ 1`.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

section Block

variable {L N : ℕ} [NeZero L] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The entries of `Q′ᵀ Q′`: `L^{-2d}` on pairs of sites of one block. -/
theorem transpose_mul_meanMatrix_apply (y y' : ι → ZMod (L * N)) :
    ((meanMatrix L N ι)ᵀ * meanMatrix L N ι) y y' =
      if torusBlockIndex L N y' = torusBlockIndex L N y then
        ((L : ℝ) ^ Fintype.card ι)⁻¹ ^ 2 else 0 := by
  rw [mul_apply, Finset.sum_eq_single (torusBlockIndex L N y)]
  · simp only [transpose_apply, meanMatrix, toMatrix'_torusSiteAverage_apply, ↓reduceIte]
    split_ifs <;> ring
  · intro z _ hz
    simp only [transpose_apply, meanMatrix, toMatrix'_torusSiteAverage_apply, Ne.symm hz,
      ↓reduceIte, zero_mul]
  · simp

/-- `(Q′ᵀ Q′)² = L^{-d} Q′ᵀ Q′`. -/
theorem transpose_mul_meanMatrix_sq :
    (meanMatrix L N ι)ᵀ * meanMatrix L N ι * ((meanMatrix L N ι)ᵀ * meanMatrix L N ι) =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (meanMatrix L N ι), meanMatrix_mul_transpose,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- **The local inverse** `(w₁ + w₂ Q′ᵀQ′)⁻¹ = w₁⁻¹ - κ Q′ᵀQ′`,
`κ = w₂ / (w₁ (w₁ + w₂ L^{-d}))`. -/
theorem inv_meanStepBlock_eq {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) :
    (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ =
      w₁⁻¹ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) -
        (w₂ / (w₁ * (w₁ + w₂ * ((L : ℝ) ^ Fintype.card ι)⁻¹))) •
          ((meanMatrix L N ι)ᵀ * meanMatrix L N ι) := by
  set P := (meanMatrix L N ι)ᵀ * meanMatrix L N ι
  set c : ℝ := ((L : ℝ) ^ Fintype.card ι)⁻¹
  have hc : 0 < c := inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hden : w₁ + w₂ * c ≠ 0 := by positivity
  refine inv_eq_right_inv ?_
  have hPP : P * P = c • P := transpose_mul_meanMatrix_sq
  have hcoef : w₂ * w₁⁻¹ - w₁ * (w₂ / (w₁ * (w₁ + w₂ * c))) -
      w₂ * (w₂ / (w₁ * (w₁ + w₂ * c))) * c = 0 := by
    field_simp
    ring
  calc (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) + w₂ • P) *
        (w₁⁻¹ • 1 - (w₂ / (w₁ * (w₁ + w₂ * c))) • P)
      = (w₁ * w₁⁻¹) • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
          (w₂ * w₁⁻¹ - w₁ * (w₂ / (w₁ * (w₁ + w₂ * c))) -
            w₂ * (w₂ / (w₁ * (w₁ + w₂ * c))) * c) • P := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hPP, smul_smul]
        module
    _ = 1 := by rw [hcoef, zero_smul, add_zero, mul_inv_cancel₀ hw₁.ne', one_smul]

end Block

/-! ### Distances under blocking -/

section Distance

variable {ι : Type*} [Fintype ι]

/-- **Blocking expands distances by at most the side**: `d(x, y) ≤ n d(⌊x⌋, ⌊y⌋) + d (n - 1)`. -/
theorem torusDist_le_mul_torusDist_torusBlockIndex {n N : ℕ} [NeZero n] [NeZero N]
    (x y : ι → ZMod (n * N)) :
    torusDist x y ≤
      n * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) +
        Fintype.card ι * ((n : ℝ) - 1) := by
  rw [torusDist, torusDist, mul_sum, ← nsmul_eq_mul (Fintype.card ι), ← card_univ, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  have h := natAbs_valMinAbs_sub_le_mul_torusBlockIndex (L := n) (N := N) x y μ
  have hn : 1 ≤ n := NeZero.pos n
  have h' : (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      ((n * (torusBlockIndex n N x μ - torusBlockIndex n N y μ).valMinAbs.natAbs +
        (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hn] at h'
  exact h'

/-- Two sites of one block are at distance at most `d (n - 1)`. -/
theorem torusDist_le_of_torusBlockIndex_eq {n N : ℕ} [NeZero n] [NeZero N]
    {x y : ι → ZMod (n * N)} (h : torusBlockIndex n N x = torusBlockIndex n N y) :
    torusDist x y ≤ Fintype.card ι * ((n : ℝ) - 1) := by
  have := torusDist_le_mul_torusDist_torusBlockIndex x y
  rw [h, torusDist_self, mul_zero, zero_add] at this
  exact this

end Distance

/-! ### The averaged Green function -/

section Middle

variable {L b N : ℕ} [NeZero L] [NeZero b] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `Q₁ Q₁ᵀ = b^{-d}`. -/
theorem stepMatrix_mul_transpose :
    stepMatrix L b N ι * (stepMatrix L b N ι)ᵀ = ((b : ℝ) ^ Fintype.card ι)⁻¹ • 1 := by
  rw [stepMatrix, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id,
    meanMatrix_mul_transpose]

/-- The entries of `Q₁`. -/
theorem stepMatrix_apply (u : ι → ZMod (L * N)) (x : ι → ZMod (L * b * N)) :
    stepMatrix L b N ι u x = if torusBlockIndex b (L * N) (fineCast L b N x) = u then
      ((b : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
  rw [stepMatrix, submatrix_apply, id, meanMatrix, toMatrix'_torusSiteAverage_apply]

/-- A matrix sandwich as a pairing of rows. -/
theorem mul_mul_transpose_apply {I J : Type*} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J J ℝ)
    (u u' : I) : (A * B * Aᵀ) u u' = (fun x ↦ A u x) ⬝ᵥ (B *ᵥ fun x ↦ A u' x) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by ring

variable (L ι) in
/-- **The averaged Green function is exponentially local** on `(ℤ/LN)^ι` with amplitude
`b^{2-d}`: there are `K` and `ε > 0` such that for every `b` and `N`,
`|(Q₁ G_{Lb} Q₁ᵀ)(u, u')| ≤ K b² / b^d e^{-ε d(u, u')}`. -/
theorem exists_isExpLocal_stepMatrix_mul_inv_meanForm_mul [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ (b N : ℕ) [NeZero b] [NeZero N],
      IsExpLocal id id (stepMatrix L b N ι *
        (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ * (stepMatrix L b N ι)ᵀ)
        (K * ((b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι)) ε := by
  obtain ⟨C, ε₀, hε₀, hC⟩ := exists_abs_dotProduct_inv_meanForm_mulVec_le ι (a₂ := a) ha
  set d : ℝ := (Fintype.card ι : ℝ)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine ⟨max C 0 * (L : ℝ) ^ 2 * Real.exp (ε₀ * d / L), ε₀ / L, by positivity,
    div_pos hε₀ hL0, fun b N _ _ u u' ↦ ?_⟩
  set g : (ι → ZMod (L * b * N)) → ℝ := fun x ↦ stepMatrix L b N ι u x
  set f : (ι → ZMod (L * b * N)) → ℝ := fun x ↦ stepMatrix L b N ι u' x
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  have hbd : (0 : ℝ) < (b : ℝ) ^ Fintype.card ι := pow_pos hb0 _
  have hnorm : ∀ v, (fun x ↦ stepMatrix L b N ι v x) ⬝ᵥ (fun x ↦ stepMatrix L b N ι v x) =
      ((b : ℝ) ^ Fintype.card ι)⁻¹ := fun v ↦ by
    have := congrFun (congrFun (stepMatrix_mul_transpose (L := L) (b := b) (N := N) (ι := ι)) v) v
    rw [mul_apply] at this
    simpa [dotProduct, transpose_apply] using this
  set D : ℝ := b * torusDist u u' - d * ((b : ℝ) - 1)
  have hD : ∀ x y, g x ≠ 0 → f y ≠ 0 → D ≤ torusDist x y := by
    intro x y hx hy
    have hx' : torusBlockIndex b (L * N) (fineCast L b N x) = u := by
      by_contra h
      exact hx (by simp only [g, stepMatrix_apply, h, ↓reduceIte])
    have hy' : torusBlockIndex b (L * N) (fineCast L b N y) = u' := by
      by_contra h
      exact hy (by simp only [f, stepMatrix_apply, h, ↓reduceIte])
    have h := mul_torusDist_torusBlockIndex_le (n := b) (N := L * N) (fineCast L b N x)
      (fineCast L b N y)
    rw [hx', hy', torusDist_siteCast] at h
    simp only [D, d]
    linarith
  have hab := hC a ⟨le_rfl, le_rfl⟩ (L * b) N f g D hD
  have hg : g ⬝ᵥ g = ((b : ℝ) ^ Fintype.card ι)⁻¹ := hnorm u
  have hf : f ⬝ᵥ f = ((b : ℝ) ^ Fintype.card ι)⁻¹ := hnorm u'
  rw [hg, hf] at hab
  have hpair : (stepMatrix L b N ι * (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ *
      (stepMatrix L b N ι)ᵀ) u u' =
      g ⬝ᵥ ((meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ *ᵥ f) :=
    mul_mul_transpose_apply _ _ u u'
  rw [id, id, hpair]
  refine hab.trans ?_
  have hsq : Real.sqrt ((b : ℝ) ^ Fintype.card ι)⁻¹ * Real.sqrt ((b : ℝ) ^ Fintype.card ι)⁻¹ =
      ((b : ℝ) ^ Fintype.card ι)⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hbd.le)
  rw [hsq]
  have hexp : Real.exp (-(ε₀ * (D / ((L * b : ℕ) : ℝ)))) ≤
      Real.exp (ε₀ * d / L) * Real.exp (-(ε₀ / L * torusDist u u')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    simp only [D]
    push_cast
    have : ε₀ * ((b * torusDist u u' - d * (b - 1)) / (L * b)) =
        ε₀ / L * torusDist u u' - ε₀ * d / L * ((b - 1) / b) := by
      field_simp
    rw [this]
    have h1 : (b - 1) / (b : ℝ) ≤ 1 := by rw [div_le_one hb0]; linarith
    have h2 : 0 ≤ ε₀ * d / L := by positivity
    nlinarith
  have hCC : C ≤ max C 0 := le_max_left _ _
  calc C * ((L * b : ℕ) : ℝ) ^ 2 * Real.exp (-(ε₀ * (D / ((L * b : ℕ) : ℝ)))) *
        ((b : ℝ) ^ Fintype.card ι)⁻¹
      ≤ max C 0 * ((L * b : ℕ) : ℝ) ^ 2 *
          (Real.exp (ε₀ * d / L) * Real.exp (-(ε₀ / L * torusDist u u'))) *
          ((b : ℝ) ^ Fintype.card ι)⁻¹ := by
        gcongr
    _ = max C 0 * (L : ℝ) ^ 2 * Real.exp (ε₀ * d / L) *
          ((b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι) * Real.exp (-(ε₀ / L * torusDist u u')) := by
        push_cast
        field_simp

end Middle

/-! ### Exponentially local kernels: scaling and weakening -/

namespace IsExpLocal

variable {ι : Type*} [Fintype ι] {M : ℕ} {I J : Type*}
  {p : I → ι → ZMod M} {q : J → ι → ZMod M} {F : Matrix I J ℝ} {a α : ℝ}

theorem smul (hF : IsExpLocal p q F a α) (c : ℝ) : IsExpLocal p q (c • F) (|c| * a) α :=
  fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF i j) (abs_nonneg c)

theorem mono (hF : IsExpLocal p q F a α) {a' α' : ℝ} (ha : a ≤ a') (hα : α' ≤ α) :
    IsExpLocal p q F a' α' := fun i j ↦ by
  have hd := torusDist_nonneg' (p i) (q j)
  have he := Real.exp_pos (-(α * torusDist (p i) (q j)))
  have h0 : 0 ≤ a := by
    have := (abs_nonneg (F i j)).trans (hF i j)
    by_contra h
    push Not at h
    nlinarith
  calc |F i j| ≤ a * Real.exp (-(α * torusDist (p i) (q j))) := hF i j
    _ ≤ a' * Real.exp (-(α' * torusDist (p i) (q j))) :=
        mul_le_mul ha (Real.exp_le_exp.2 (by nlinarith)) he.le (h0.trans ha)

theorem submatrix {I' J' : Type*} (hF : IsExpLocal p q F a α) (f : I' → I) (g : J' → J) :
    IsExpLocal (p ∘ f) (q ∘ g) (F.submatrix f g) a α := fun i j ↦ hF (f i) (g j)

end IsExpLocal

/-! ### The intermediate covariance -/

section Covariance

variable {L N : ℕ} [NeZero L] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The local inverse is supported on the blocks**: `|Aᵢ(y, y')| ≤ 2 w₁⁻¹` on pairs of one
block of side `L` and `0` otherwise, so it is exponentially local at every rate `β ≥ 0`. -/
theorem isExpLocal_inv_meanStepBlock {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) {β : ℝ}
    (hβ : 0 ≤ β) :
    IsExpLocal id id (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹
      (2 * w₁⁻¹ * Real.exp (β * (Fintype.card ι * ((L : ℝ) - 1)))) β := by
  intro y y'
  set c : ℝ := ((L : ℝ) ^ Fintype.card ι)⁻¹
  have hc0 : 0 < c := inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.pos L))
  set κ : ℝ := w₂ / (w₁ * (w₁ + w₂ * c))
  have hκ0 : 0 ≤ κ := by positivity
  have hκ : κ * c ^ 2 ≤ w₁⁻¹ := by
    have h1 : w₂ * c ≤ w₁ + w₂ * c := by linarith
    have h2 : κ * c ^ 2 = (w₂ * c / (w₁ + w₂ * c)) * (c / w₁) := by
      simp only [κ]; field_simp
    rw [h2, ← one_div]
    have h3 : w₂ * c / (w₁ + w₂ * c) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    have h4 : c / w₁ ≤ 1 / w₁ := div_le_div_of_nonneg_right hc1 hw₁.le
    calc w₂ * c / (w₁ + w₂ * c) * (c / w₁) ≤ 1 * (1 / w₁) :=
          mul_le_mul h3 h4 (by positivity) zero_le_one
      _ = 1 / w₁ := one_mul _
  rw [inv_meanStepBlock_eq hw₁ hw₂, id, id, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    transpose_mul_meanMatrix_apply, one_apply, smul_eq_mul, smul_eq_mul]
  by_cases hb : torusBlockIndex L N y' = torusBlockIndex L N y
  · have hd := torusDist_le_of_torusBlockIndex_eq hb.symm
    have hE : 1 ≤ Real.exp (β * (Fintype.card ι * ((L : ℝ) - 1))) *
        Real.exp (-(β * torusDist y y')) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hval : |w₁⁻¹ * (if y = y' then 1 else 0) - κ * c ^ 2| ≤ 2 * w₁⁻¹ := by
      have hw : 0 ≤ w₁⁻¹ := inv_nonneg.2 hw₁.le
      split_ifs
      · rw [abs_le]; constructor <;> nlinarith
      · rw [abs_le]; constructor <;> nlinarith
    simp only [hb, ↓reduceIte]
    calc _ ≤ 2 * w₁⁻¹ := hval
      _ ≤ 2 * w₁⁻¹ * (Real.exp (β * (Fintype.card ι * ((L : ℝ) - 1))) *
          Real.exp (-(β * torusDist y y'))) :=
        le_mul_of_one_le_right (by positivity) hE
      _ = _ := by ring
  · have hyy : y ≠ y' := fun h ↦ hb (h ▸ rfl)
    simp only [hb, hyy, ↓reduceIte, mul_zero, sub_self, abs_zero]
    positivity

omit [LinearOrder ι] in
/-- `(a b^d / b²)⁻¹ = b² / (a b^d)`. -/
theorem inv_meanWeight {a : ℝ} (b : ℕ) :
    (meanWeight ι a b)⁻¹ = a⁻¹ * ((b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι) := by
  simp only [meanWeight]
  rw [inv_div, mul_comm a, div_mul_eq_div_div, ← div_eq_inv_mul, div_div]

variable (L ι) in
/-- **The intermediate covariance is exponentially local with amplitude `b^{2-d}`**, uniformly
in the block side `b` and the torus. -/
theorem exists_isExpLocal_meanStepCovariance [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ (b N : ℕ) [NeZero b] [NeZero N],
      IsExpLocal id id (meanStepCovariance L b N ι a)
        (K * ((b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι)) γ := by
  obtain ⟨Km, ε, hKm, hε, hmid⟩ := exists_isExpLocal_stepMatrix_mul_inv_meanForm_mul L ι ha
  set E : ℝ := Real.exp (ε * (Fintype.card ι * ((L : ℝ) - 1))) with hEdef
  set T₁ : ℝ := (2 / (1 - Real.exp (-(min ε ε / 2)))) ^ Fintype.card ι
  set T₂ : ℝ := (2 / (1 - Real.exp (-(min (min ε ε / 2) ε / 2)))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := torusExpSum_nonneg _ (by positivity)
  have hT₂ : 0 ≤ T₂ := torusExpSum_nonneg _ (by positivity)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨2 * a⁻¹ * E + 4 * E ^ 2 * Km * T₁ * T₂, min ε (min (min ε ε / 2) ε / 2),
    by positivity, by positivity, fun b N _ _ ↦ ?_⟩
  set w₁ := meanWeight ι a b with hw₁
  set w₂ := stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι / ((L * b : ℕ) : ℝ) ^ 2 with hw₂
  set r : ℝ := (b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι with hr
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  have hr0 : 0 ≤ r := by positivity
  have hw₁0 : 0 < w₁ := by simp only [hw₁, meanWeight]; positivity
  have hw₂0 : 0 ≤ w₂ := by
    simp only [hw₂]
    have := stepCoupling_pos hL ha
    positivity
  have hA := isExpLocal_inv_meanStepBlock (L := L) (N := N) (ι := ι) hw₁0 hw₂0 hε.le
  have hM := hmid b N
  have hAc : 0 ≤ 2 * w₁⁻¹ * E := by positivity
  have hMc : 0 ≤ Km * r := by positivity
  have hκ₁ : ∀ i : ι → ZMod (L * N), ∑ j : ι → ZMod (L * N),
      Real.exp (-(min ε ε / 2 * torusDist (id i) (id j))) ≤ T₁ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le i (by positivity)
  have hκ₂ : ∀ i : ι → ZMod (L * N), ∑ j : ι → ZMod (L * N),
      Real.exp (-(min (min ε ε / 2) ε / 2 * torusDist (id i) (id j))) ≤ T₂ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le i (by positivity)
  have hP1 := hA.mul hM hAc hMc hε.le hε.le hκ₁
  have hP2 := hP1.mul hA (by positivity) hAc (by positivity) hε.le hκ₂
  have hsum := hA.add (hP2.smul (w₁ ^ 2)) hAc (by positivity)
  rw [meanStepCovariance_eq hL ha]
  have hassoc : (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ * stepMatrix L b N ι *
        (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ * (stepMatrix L b N ι)ᵀ *
          (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
            w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ =
      (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
        w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ * (stepMatrix L b N ι *
          (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ * (stepMatrix L b N ι)ᵀ) *
          (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
            w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  refine hsum.mono (le_of_eq ?_) le_rfl
  rw [abs_of_nonneg (by positivity), inv_meanWeight, ← hr, ← hEdef]
  have ha0 : a ≠ 0 := ha.ne'
  have hw : w₁ = a * (r)⁻¹ := by
    simp only [hw₁, meanWeight, hr]
    rw [inv_div]
    ring
  rw [hw]
  have hrpos : r ≠ 0 := by positivity
  clear_value r E T₁ T₂
  field_simp
  ring

end Covariance

/-! ### The smooth part of one step -/

section Smooth

variable {L N : ℕ} [NeZero L] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (L ι) in
/-- **The smooth part `H_b C H_bᵀ` of one blocking step decays at the scale `b` with amplitude
`b^{2-d}`**, uniformly in the odd block side `b` and the torus: there are `K` and `γ > 0` with
`|(H_b C H_bᵀ)(x, x')| ≤ K b² / b^d e^{-γ d(x, x') / b}` on `(ℤ/LbN)^ι`. -/
theorem exists_abs_meanSmooth_apply_le [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
      ∀ x x' : ι → ZMod (L * b * N),
        |((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id *
            meanStepCovariance L b N ι a *
              ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id)ᵀ) x x'| ≤
          K * ((b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι) *
            Real.exp (-(γ / b * torusDist x x')) := by
  obtain ⟨CH, γH, hγH, hH⟩ := exists_abs_meanMinimizer_apply_le ι ha le_rfl
  obtain ⟨KC, γC, hKC, hγC, hC⟩ := exists_isExpLocal_meanStepCovariance L ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set γ₁ : ℝ := γH / (d + 1) with hγ₁
  have hγ₁0 : 0 < γ₁ := by positivity
  set m₁ : ℝ := min γ₁ γC / 2
  set m₂ : ℝ := min m₁ γ₁ / 2
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  set T₁ : ℝ := (2 / (1 - Real.exp (-m₁))) ^ Fintype.card ι
  set T₂ : ℝ := (2 / (1 - Real.exp (-m₂))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := torusExpSum_nonneg _ hm₁
  have hT₂ : 0 ≤ T₂ := torusExpSum_nonneg _ hm₂
  have hHloc : ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
      IsExpLocal (torusBlockIndex b (L * N)) id (meanMinimizer b (L * N) ι a) (max CH 0) γ₁ := by
    intro b N _ _ hb x y
    have h1 := hH a ⟨le_rfl, le_rfl⟩ b (L * N) hb x y
    have h2 := exp_neg_mul_norm_le_exp_neg_mul_torusDist (γ := γ₁) (γ' := γH) hγ₁0.le
      (by rw [hγ₁, div_mul_cancel₀]; positivity) (torusBlockIndex b (L * N) x) y
    calc |meanMinimizer b (L * N) ι a x y|
        ≤ CH * Real.exp (-(γH * ‖fun σ ↦ (torusBlockIndex b (L * N) x σ - y σ).valMinAbs‖)) := h1
      _ ≤ max CH 0 * Real.exp (-(γ₁ * torusDist (torusBlockIndex b (L * N) x) (id y))) :=
          mul_le_mul (le_max_left _ _) h2 (Real.exp_pos _).le (le_max_right _ _)
  refine ⟨max CH 0 * KC * T₁ * max CH 0 * T₂ * Real.exp (m₂ * d), m₂, by positivity, hm₂,
    fun b N _ _ hb x x' ↦ ?_⟩
  set r : ℝ := (b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι with hr
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  have hr0 : 0 ≤ r := by positivity
  set p : (ι → ZMod (L * b * N)) → ι → ZMod (L * N) :=
    fun x ↦ torusBlockIndex b (L * N) (fineCast L b N x) with hp
  have hHe : IsExpLocal p id ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id)
      (max CH 0) γ₁ := fun i j ↦ hHloc b N hb (fineCast L b N i) j
  have hκ₁ : ∀ i, ∑ j : ι → ZMod (L * N),
      Real.exp (-(min γ₁ γC / 2 * torusDist (p i) (id j))) ≤ T₁ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le _ hm₁
  have hκ₂ : ∀ i, ∑ j : ι → ZMod (L * N),
      Real.exp (-(min m₁ γ₁ / 2 * torusDist (p i) (id j))) ≤ T₂ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le _ hm₂
  have hP := hHe.mul (hC b N) (le_max_right _ _) (by positivity) hγ₁0.le hγC.le hκ₁
  have hT := hP.mul hHe.transpose (by positivity) (le_max_right _ _) hm₁.le hγ₁0.le hκ₂
  refine (hT x x').trans ?_
  have hD := torusDist_le_mul_torusDist_torusBlockIndex (n := b) (N := L * N)
    (fineCast L b N x) (fineCast L b N x')
  rw [torusDist_siteCast] at hD
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hexp : Real.exp (-(m₂ * torusDist (p x) (p x'))) ≤
      Real.exp (m₂ * d) * Real.exp (-(m₂ / b * torusDist x x')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : torusDist x x' / b ≤ torusDist (p x) (p x') + d := by
      rw [div_le_iff₀ hb0]
      have : d * ((b : ℝ) - 1) ≤ d * b := by nlinarith
      simp only [hp]
      nlinarith
    have h2 : m₂ / b * torusDist x x' = m₂ * (torusDist x x' / b) := by ring
    rw [h2]
    nlinarith
  calc max CH 0 * (KC * r) * T₁ * max CH 0 * T₂ * Real.exp (-(m₂ * torusDist (p x) (p x')))
      ≤ max CH 0 * (KC * r) * T₁ * max CH 0 * T₂ *
          (Real.exp (m₂ * d) * Real.exp (-(m₂ / b * torusDist x x'))) := by
        gcongr
    _ = _ := by ring

end Smooth

/-! ### The pointwise bound of the Green function, uniformly in the lattice spacing -/

section Pointwise

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The multiscale bound** `∑_{j ≤ k} K (L^j)^{p-d} e^{-γ t / L^j}`: the kernel of the Green
function of blocks of side `L^k` (`p = 2`) and its fine difference (`p = 1`) are bounded by the sum
of the smooth parts of the scales `L^j`, `j ≤ k`, each of amplitude `(L^j)^{p-d}` and range
`L^j`. -/
noncomputable def scaleSumBound (L p : ℕ) (K γ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
    Real.exp (-(γ / (L : ℝ) ^ j * t))

variable (ι) in
/-- The kernel of the block-mean Green function of side `n` is bounded by the multiscale bound of
level `k`, on every torus. -/
def IsScaleBounded (a K γ : ℝ) (L n k : ℕ) : Prop :=
  ∀ [NeZero n] (N : ℕ) [NeZero N] (x x' : ι → ZMod (n * N)),
    |(meanForm n N ι (meanWeight ι a n))⁻¹ x x'| ≤ scaleSumBound ι L 2 K γ k (torusDist x x')

theorem single_dotProduct_mulVec_single {X : Type*} [Fintype X] [DecidableEq X]
    (G : Matrix X X ℝ) (x x' : X) :
    (Pi.single x (1 : ℝ) : X → ℝ) ⬝ᵥ (G *ᵥ Pi.single x' 1) = G x x' := by
  rw [mulVec_single_one, single_dotProduct, one_mul, col_apply]

variable (ι) in
/-- **The block-mean Green function is bounded pointwise by the multiscale bound, uniformly in the
level and the torus** (T. Bałaban, CMP 89 (1983), (1.9), and CMP 99 (1985), 389, (3.42) at
`U = 1`; J. Dimock, *The renormalization group according to Balaban I*, Appendix D, Lemma 33):
for odd `L ≥ 3` and `a > 0` there are `K` and `γ > 0` such that for every `k`, `N` and sites
`x, x'` of `(ℤ/L^k N)^ι`, with `G_k = (∇ᵀ∇ + a L^{k(d-2)} Q′_kᵀ Q′_k)⁻¹`,

  `|G_k(x, x')| ≤ ∑_{j ≤ k} K (L^j)^{2-d} e^{-γ d(x, x') / L^j}`.

The proof is the scale decomposition `G_{L^{j+1}} = G_{L^j} + H_{L^j} C H_{L^j}ᵀ`
(`inv_meanForm_mul_eq`), the bound of each smooth part (`exists_abs_meanSmooth_apply_le`), and
at the bottom the exponential decay of `G_1 = (∇ᵀ∇ + a)⁻¹`
(`exists_abs_dotProduct_inv_meanForm_mulVec_le`). -/
theorem exists_isScaleBounded [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ}
    (ha : 0 < a) : ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ k, IsScaleBounded ι a K γ L (L ^ k) k := by
  obtain ⟨C, ε₀, hε₀, hC⟩ := exists_abs_dotProduct_inv_meanForm_mulVec_le ι (a₂ := a) ha
  obtain ⟨KT, γT, hKT, hγT, hT⟩ := exists_abs_meanSmooth_apply_le L ι hL ha
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  set K : ℝ := max (max C 0) (KT * ((L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)) with hK
  set γ : ℝ := min ε₀ γT with hγ
  have hγ0 : 0 < γ := lt_min hε₀ hγT
  refine ⟨K, γ, le_max_of_le_left (le_max_right _ _), hγ0, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [pow_zero]
    intro _ N _ x x'
    have h := hC a ⟨le_rfl, le_rfl⟩ 1 N (Pi.single x' 1) (Pi.single x 1) (torusDist x x')
      (fun y y' hy hy' ↦ by
        have h1 : y = x := by by_contra h; exact hy (Pi.single_eq_of_ne h _)
        have h2 : y' = x' := by by_contra h; exact hy' (Pi.single_eq_of_ne h _)
        rw [h1, h2])
    rw [single_dotProduct_mulVec_single, single_dotProduct, single_dotProduct] at h
    simp only [Pi.single_eq_same, Real.sqrt_one, mul_one, Nat.cast_one, one_pow,
      div_one] at h
    simp only [scaleSumBound, zero_add, range_one, sum_singleton, pow_zero, one_pow, div_one,
      mul_one]
    have hw1 : meanWeight ι a 1 = a := by simp [meanWeight]
    rw [hw1]
    refine h.trans ?_
    have hd := torusDist_nonneg' x x'
    exact mul_le_mul (le_max_of_le_left (le_max_left _ _))
      (Real.exp_le_exp.2 (by nlinarith [min_le_left ε₀ γT])) (Real.exp_pos _).le
      (le_max_of_le_left (le_max_right _ _))
  | succ k ih =>
    rw [pow_succ']
    intro _ N _ x x'
    have hb : Odd (L ^ k) := hLo.pow
    rw [inv_meanForm_mul_eq hL ha, Matrix.add_apply, submatrix_apply]
    refine (abs_add_le _ _).trans ?_
    have h1 := ih (L * N) (fineCast L (L ^ k) N x) (fineCast L (L ^ k) N x')
    rw [torusDist_siteCast] at h1
    have h2 := hT (L ^ k) N hb x x'
    rw [scaleSumBound, sum_range_succ, ← scaleSumBound]
    refine add_le_add h1 (h2.trans ?_)
    have hd := torusDist_nonneg' x x'
    have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
    push_cast
    have hamp : KT * (((L : ℝ) ^ k) ^ 2 / ((L : ℝ) ^ k) ^ Fintype.card ι) ≤
        K * (((L : ℝ) ^ (k + 1)) ^ 2 / ((L : ℝ) ^ (k + 1)) ^ Fintype.card ι) := by
      have e : ((L : ℝ) ^ k) ^ 2 / ((L : ℝ) ^ k) ^ Fintype.card ι =
          ((L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2) *
            (((L : ℝ) ^ (k + 1)) ^ 2 / ((L : ℝ) ^ (k + 1)) ^ Fintype.card ι) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hrate : γ / (L : ℝ) ^ (k + 1) * torusDist x x' ≤ γT / (L : ℝ) ^ k * torusDist x x' := by
      refine mul_le_mul_of_nonneg_right ?_ hd
      rw [pow_succ]
      calc γ / ((L : ℝ) ^ k * L) ≤ γ / (L : ℝ) ^ k :=
            div_le_div_of_nonneg_left hγ0.le hLk (le_mul_of_one_le_right hLk.le hL1)
        _ ≤ γT / (L : ℝ) ^ k := div_le_div_of_nonneg_right (min_le_right _ _) hLk.le
    exact mul_le_mul hamp (Real.exp_le_exp.2 (neg_le_neg hrate)) (Real.exp_pos _).le
      (by positivity)

end Pointwise

/-! ### The block form of (3.42) -/

section Block42

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- `2 / (1 - e^{-s}) ≤ 2 (1 + s) / s` for `s > 0`. -/
theorem two_div_one_sub_exp_neg_le {s : ℝ} (hs : 0 < s) :
    2 / (1 - Real.exp (-s)) ≤ 2 * (1 + s) / s := by
  have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hpos : 0 < 1 - Real.exp (-s) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)
    linarith
  have h2 : s / (1 + s) ≤ 1 - Real.exp (-s) := by
    rw [Real.exp_neg, div_le_iff₀ (by positivity)]
    have he := Real.exp_pos s
    have : (1 - (Real.exp s)⁻¹) * (1 + s) = (1 + s) - (1 + s) / Real.exp s := by
      field_simp
    rw [this]
    have h3 : (1 + s) / Real.exp s ≤ 1 := by rw [div_le_one he]; exact h1
    linarith
  calc 2 / (1 - Real.exp (-s)) ≤ 2 / (s / (1 + s)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    _ = 2 * (1 + s) / s := by field_simp

/-- **Exponential sums at the range `R ≥ 1`**: `∑_y e^{-(c / R) d(x, y)} ≤ (2 (1 + c) / c)^d R^d`
for `0 < c`. -/
theorem sum_exp_neg_div_mul_torusDist_le {M : ℕ} [NeZero M] (x : ι → ZMod M) {c R : ℝ}
    (hc : 0 < c) (hR : 1 ≤ R) :
    ∑ y, Real.exp (-(c / R * torusDist x y)) ≤
      (2 * (1 + c) / c) ^ Fintype.card ι * R ^ Fintype.card ι := by
  have hR0 : 0 < R := by linarith
  have hs : 0 < c / R := div_pos hc hR0
  refine (sum_exp_neg_mul_torusDist_le x hs).trans ?_
  rw [← mul_pow]
  have hpos : 0 < 1 - Real.exp (-(c / R)) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)
    linarith
  refine pow_le_pow_left₀ (div_pos two_pos hpos).le ?_ _
  refine (two_div_one_sub_exp_neg_le hs).trans ?_
  rw [div_le_iff₀ hs]
  have h1 : c / R ≤ c := div_le_self hc.le hR
  have : 2 * (1 + c) / c * R * (c / R) = 2 * (1 + c) := by field_simp
  rw [this]
  nlinarith

/-- `∑_{j ≤ k} (L^j)^p ≤ 2 (L^k)^p` for `L^p ≥ 2`. -/
theorem sum_range_pow_pow_le {L : ℝ} (hL0 : 0 ≤ L) {p : ℕ} (hLp : 2 ≤ L ^ p) (k : ℕ) :
    ∑ j ∈ range (k + 1), (L ^ j) ^ p ≤ 2 * (L ^ k) ^ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : (L ^ (k + 1)) ^ p = L ^ p * (L ^ k) ^ p := by ring
    rw [this]
    have hk : 0 ≤ (L ^ k) ^ p := by positivity
    nlinarith

/-- **The block form of a multiscale bound**: if every entry of the row `x` of `F` is bounded by
`scaleSumBound ι L p K γ k`, `p ≥ 1`, then for every `f` supported on the block `z'` of side
`L^k` with `|f| ≤ m`, `|(F f)(x)| ≤ B (L^k)^p e^{-(γ/2) d(⌊x⌋, z')} m`,
`B = 2 K (2 (1 + γ/2) / (γ/2))^d e^{γ d / 2}`. -/
theorem abs_mulVec_le_of_scaleSumBound {L : ℕ} [NeZero L] (hL : 2 ≤ L) {p : ℕ} (hp : 1 ≤ p)
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) {k N : ℕ} [NeZero N]
    (F : Matrix (ι → ZMod (L ^ k * N)) (ι → ZMod (L ^ k * N)) ℝ) (x : ι → ZMod (L ^ k * N))
    (hF : ∀ x', |F x x'| ≤ scaleSumBound ι L p K γ k (torusDist x x'))
    (z' : ι → ZMod N) (f : (ι → ZMod (L ^ k * N)) → ℝ) {m : ℝ}
    (hf : ∀ x', f x' ≠ 0 → torusBlockIndex (L ^ k) N x' = z') (hm : ∀ x', |f x'| ≤ m) :
    |(F *ᵥ f) x| ≤ K * (2 * (1 + γ / 2) / (γ / 2)) ^ Fintype.card ι *
        Real.exp (γ / 2 * Fintype.card ι) * 2 * ((L : ℝ) ^ k) ^ p *
          Real.exp (-(γ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) * m := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := γ / 2
  have hc : 0 < c := half_pos hγ
  set E : ℝ := (2 * (1 + c) / c) ^ Fintype.card ι
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hLp : (2 : ℝ) ≤ (L : ℝ) ^ p := by
    have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
    calc (2 : ℝ) ≤ L := h
      _ = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ p := pow_le_pow_right₀ hL1 hp
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm x)
  set D : ℝ := torusDist (torusBlockIndex (L ^ k) N x) z'
  have hrow : ∀ x', f x' ≠ 0 → ∀ j ∈ range (k + 1),
      Real.exp (-(γ / (L : ℝ) ^ j * torusDist x x')) ≤
        Real.exp (-(c * (D - d))) * Real.exp (-(c / (L : ℝ) ^ j * torusDist x x')) := by
    intro x' hx' j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
    have hLjk : (L : ℝ) ^ j ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hL1 hjk
    have hb := mul_torusDist_torusBlockIndex_le (n := L ^ k) (N := N) x x'
    rw [hf x' hx'] at hb
    have ht := torusDist_nonneg' x x'
    have hD0 : 0 ≤ D := torusDist_nonneg' _ _
    have key : D - d ≤ torusDist x x' / (L : ℝ) ^ j := by
      rcases le_or_gt D d with h | h
      · exact (sub_nonpos.2 h).trans (by positivity)
      · rw [le_div_iff₀ hLj]
        push_cast at hb
        have h1 : (D - d) * (L : ℝ) ^ j ≤ (D - d) * (L : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hLjk (by linarith)
        have h2 : (L : ℝ) ^ k * D ≤ torusDist x x' + d * ((L : ℝ) ^ k - 1) := hb
        nlinarith
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : γ / (L : ℝ) ^ j * torusDist x x' = 2 * c * (torusDist x x' / (L : ℝ) ^ j) := by
      simp only [c]; ring
    rw [this]
    have : c / (L : ℝ) ^ j * torusDist x x' = c * (torusDist x x' / (L : ℝ) ^ j) := by ring
    rw [this]
    nlinarith
  calc |(F *ᵥ f) x|
      ≤ ∑ x', |F x x'| * |f x'| := by
        rw [mulVec, dotProduct]
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun x' _ ↦ abs_mul _ _
    _ ≤ ∑ x', (∑ j ∈ range (k + 1), K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
          (Real.exp (-(c * (D - d))) * Real.exp (-(c / (L : ℝ) ^ j * torusDist x x')))) * m := by
        refine sum_le_sum fun x' _ ↦ ?_
        by_cases hx' : f x' = 0
        · rw [hx', abs_zero, mul_zero]
          refine mul_nonneg (sum_nonneg fun j _ ↦ by positivity) hm0
        refine mul_le_mul ?_ (hm x') (abs_nonneg _) (sum_nonneg fun j _ ↦ by positivity)
        refine (hF x').trans ?_
        rw [scaleSumBound]
        exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hrow x' hx' j hj) (by positivity)
    _ = (∑ j ∈ range (k + 1), K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
          Real.exp (-(c * (D - d))) *
            ∑ x', Real.exp (-(c / (L : ℝ) ^ j * torusDist x x'))) * m := by
        rw [← sum_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun x' _ ↦ by ring
    _ ≤ (∑ j ∈ range (k + 1), K * E * Real.exp (c * d) * Real.exp (-(c * D)) *
          ((L : ℝ) ^ j) ^ p) * m := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum fun j _ ↦ ?_) hm0
        have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
        have hsum := sum_exp_neg_div_mul_torusDist_le x hc hLj
        have hLjd : (0 : ℝ) < ((L : ℝ) ^ j) ^ Fintype.card ι := by positivity
        have he : Real.exp (-(c * (D - d))) = Real.exp (c * d) * Real.exp (-(c * D)) := by
          rw [← Real.exp_add]; ring_nf
        have hr : ((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι *
            ((L : ℝ) ^ j) ^ Fintype.card ι = ((L : ℝ) ^ j) ^ p := by field_simp
        calc K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
              Real.exp (-(c * (D - d))) * ∑ x', Real.exp (-(c / (L : ℝ) ^ j * torusDist x x'))
            ≤ K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
              Real.exp (-(c * (D - d))) * (E * ((L : ℝ) ^ j) ^ Fintype.card ι) := by gcongr
          _ = K * E * (Real.exp (c * d) * Real.exp (-(c * D))) *
              (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι *
                ((L : ℝ) ^ j) ^ Fintype.card ι) := by rw [he]; ring
          _ = _ := by rw [hr]; ring
    _ ≤ (K * E * Real.exp (c * d) * Real.exp (-(c * D)) * (2 * ((L : ℝ) ^ k) ^ p)) * m := by
        refine mul_le_mul_of_nonneg_right ?_ hm0
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_pow_pow_le hL0.le hLp k) (by positivity)
    _ = _ := by ring

variable (ι) in
/-- **(3.42) at `U = 1` for one layer**: for odd `L ≥ 3` and `a > 0` there are `B` and `δ > 0`
such that for every level `k`, every torus `(ℤ/L^k N)^ι`, every fine site `x` and every `f`
supported on the block `z'` of side `L^k` with `|f| ≤ m`,
`|(G_k f)(x)| ≤ B (L^k)² e^{-δ d(⌊x⌋, z')} m`. In the physical units of the lattice of spacing
`η` (`G' = η² G_k` acting by `η^d ∑`) this is `|(G' λ)(x)| ≤ B (L^k η)² e^{-δ d(y, y')} |λ|`. -/
theorem exists_abs_inv_meanForm_mulVec_le_of_block [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N))
      (z' : ι → ZMod N) (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ x', f x' ≠ 0 → torusBlockIndex (L ^ k) N x' = z') → (∀ x', |f x'| ≤ m) →
      |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) x| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z')) *
          m := by
  obtain ⟨K, γ, hK, hγ, hbound⟩ := exists_isScaleBounded ι hL hLo ha
  refine ⟨K * (2 * (1 + γ / 2) / (γ / 2)) ^ Fintype.card ι *
    Real.exp (γ / 2 * Fintype.card ι) * 2, γ / 2, by positivity, half_pos hγ,
    fun k N _ x z' f m hf hm ↦ ?_⟩
  exact abs_mulVec_le_of_scaleSumBound hL one_le_two hK hγ _ x (hbound k N x) z' f hf hm

end Block42

end LatticeGauge.Abelian
