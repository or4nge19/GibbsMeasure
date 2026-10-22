/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Bordered

/-!
# Weighted bounds for the inverse of the bordered problem

The inverse of the bordered problem of the background field at the flat field
(`BackgroundField/Bordered.lean`) is bounded in exponentially weighted sup norms, uniformly in
the volume: conjugating its kernels by `e^{δ d(·, y)}` around a site `y` keeps them bounded for
`δ` below their decay rates. Reading off one coordinate gives the decay of the solution away from
the support of the data.

**Weights.** `weighted w v = fun i ↦ w i • v i` (`weighted_eq_smul`: the pointwise action
`w • v`), additive in `v` (`weighted_add`, `weighted_sub`, `weighted_neg`, `weighted_zero`), with
`weighted_single` on `Pi.single`. In sup norms, `w i ‖v i‖ ≤ ‖weighted w v‖` for `w i ≥ 0`
(`mul_norm_le_norm_weighted`, `norm_le_of_norm_weighted_le`), hence for exponential weights
`‖v i‖ ≤ e^{-δ f(i)} b` whenever `‖weighted (e^{δ f}) v‖ ≤ b`
(`norm_le_exp_neg_mul_of_norm_weighted_le`).

**Conjugated kernels** (`norm_weighted_matrixAct_le`). For positions `p`, `q` in a torus
`(ℤ/M)^ι` at the distance `torusDist`, a site `y` and `0 ≤ δ`: if
`|X(i, j)| ≤ C e^{-ε d(p i, q j)}` and `∑ⱼ e^{-(ε - δ) d(p i, q j)} ≤ κ`, then
`‖e^{δ d(p ·, y)} (X v)‖ ≤ C κ ‖e^{δ d(q ·, y)} v‖`, from `d(p i, y) ≤ d(p i, q j) + d(q j, y)`.

**The bordered inverse** (`exists_norm_weighted_axialBordered_le`). With the weights
`axialWeight L N o δ y` on the axial links (at their sites) and `coarseWeight L N δ y` on the
coarse links (at the centres of their blocks), there are `C ≥ 0` and `δ > 0` depending on
`d = #ι` and `L` only such that for every `N`, every site `y` and data `B`, `ρ` with values in a
real normed space, the solution `(H B + G ρ, Λ B + G' ρ)` (`axialBordered_iff`) satisfies
`‖w (H B + G ρ)‖, ‖w' (Λ B + G' ρ)‖ ≤ C (‖w' B‖ + ‖w ρ‖)`, `w = axialWeight`, `w' = coarseWeight`.
The rate `δ` is half the least decay rate of the four kernels
(`Abelian.exists_abs_axialMinimizer_apply_le`, `exists_abs_axialGreen_apply_le`,
`exists_abs_abelianMultiplier_apply_le`, `exists_abs_axialGreenMultiplier_apply_le`). The weights
are `1` at their own centre (`axialWeight_apply_self`, `coarseWeight_apply_self`).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

/-! ### Weighted vectors -/

section Weighted

variable {m n A : Type*}

section Module

variable [AddCommGroup A] [Module ℝ A]

/-- The vector `v` multiplied coordinatewise by the real weights `w`. -/
def weighted (w : n → ℝ) (v : n → A) : n → A :=
  fun i ↦ w i • v i

theorem weighted_apply (w : n → ℝ) (v : n → A) (i : n) : weighted w v i = w i • v i :=
  rfl

theorem weighted_eq_smul (w : n → ℝ) (v : n → A) : weighted w v = w • v :=
  rfl

theorem weighted_zero (w : n → ℝ) : weighted w (0 : n → A) = 0 := by
  funext i
  simp [weighted]

theorem weighted_add (w : n → ℝ) (v v' : n → A) :
    weighted w (v + v') = weighted w v + weighted w v' := by
  funext i
  simp [weighted, smul_add]

theorem weighted_neg (w : n → ℝ) (v : n → A) : weighted w (-v) = -weighted w v := by
  funext i
  simp [weighted, smul_neg]

theorem weighted_sub (w : n → ℝ) (v v' : n → A) :
    weighted w (v - v') = weighted w v - weighted w v' := by
  rw [sub_eq_add_neg, weighted_add, weighted_neg, sub_eq_add_neg]

theorem weighted_single [DecidableEq n] (w : n → ℝ) (j : n) (a : A) :
    weighted w (Pi.single j a) = Pi.single j (w j • a) := by
  funext i
  rw [weighted_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

end Module

section Norm

variable [SeminormedAddCommGroup A] [NormedSpace ℝ A] [Fintype n]

/-- A coordinate of a vector, weighted, is at most the weighted sup norm. -/
theorem mul_norm_le_norm_weighted {w : n → ℝ} (v : n → A) {i : n} (hw : 0 ≤ w i) :
    w i * ‖v i‖ ≤ ‖weighted w v‖ := by
  have h := norm_le_pi_norm (weighted w v) i
  rwa [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw] at h

/-- **Pointwise read-off**: `‖weighted w v‖ ≤ b` gives `w i ‖v i‖ ≤ b` for `w i ≥ 0`. -/
theorem norm_le_of_norm_weighted_le {w : n → ℝ} {v : n → A} {b : ℝ} {i : n} (hw : 0 ≤ w i)
    (h : ‖weighted w v‖ ≤ b) : w i * ‖v i‖ ≤ b :=
  (mul_norm_le_norm_weighted v hw).trans h

/-- **Pointwise decay**: `‖weighted (e^{δ f}) v‖ ≤ b` gives `‖v i‖ ≤ e^{-δ f(i)} b`. -/
theorem norm_le_exp_neg_mul_of_norm_weighted_le {f : n → ℝ} {δ b : ℝ} {v : n → A}
    (h : ‖weighted (fun i ↦ Real.exp (δ * f i)) v‖ ≤ b) (i : n) :
    ‖v i‖ ≤ Real.exp (-(δ * f i)) * b := by
  have hi := norm_le_of_norm_weighted_le (i := i) (Real.exp_pos (δ * f i)).le h
  calc ‖v i‖ = Real.exp (-(δ * f i)) * (Real.exp (δ * f i) * ‖v i‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(δ * f i)) * b := mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

variable [Fintype m] {ι : Type*} [Fintype ι] {M : ℕ}

/-- **Exponentially conjugated kernels are bounded in sup norms**: for positions `p`, `q` in the
torus `(ℤ/M)^ι`, a site `y` and `0 ≤ δ`, `|X(i, j)| ≤ C e^{-ε d(p i, q j)}` and
`∑ⱼ e^{-(ε - δ) d(p i, q j)} ≤ κ` give `‖e^{δ d(p ·, y)} (X v)‖ ≤ C κ ‖e^{δ d(q ·, y)} v‖`. -/
theorem norm_weighted_matrixAct_le {X : Matrix m n ℝ} (p : m → ι → ZMod M) (q : n → ι → ZMod M)
    (y : ι → ZMod M) {C ε δ κ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hκ₀ : 0 ≤ κ)
    (hX : ∀ i j, |X i j| ≤ C * Real.exp (-(ε * torusDist (p i) (q j))))
    (hκ : ∀ i, ∑ j, Real.exp (-((ε - δ) * torusDist (p i) (q j))) ≤ κ) (v : n → A) :
    ‖weighted (fun i ↦ Real.exp (δ * torusDist (p i) y)) (matrixAct X v)‖ ≤
      C * κ * ‖weighted (fun j ↦ Real.exp (δ * torusDist (q j) y)) v‖ := by
  set W := ‖weighted (fun j ↦ Real.exp (δ * torusDist (q j) y)) v‖
  have hW : 0 ≤ W := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hterm (j : n) : Real.exp (δ * torusDist (p i) y) * ‖X i j • v j‖ ≤
      C * Real.exp (-((ε - δ) * torusDist (p i) (q j))) * W := by
    have hv : Real.exp (δ * torusDist (q j) y) * ‖v j‖ ≤ W :=
      mul_norm_le_norm_weighted (w := fun j ↦ Real.exp (δ * torusDist (q j) y)) v
        (Real.exp_pos _).le
    have hexp : Real.exp (δ * torusDist (p i) y) * Real.exp (-(ε * torusDist (p i) (q j))) ≤
        Real.exp (-((ε - δ) * torusDist (p i) (q j))) * Real.exp (δ * torusDist (q j) y) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (torusDist_triangle (p i) (q j) y) hδ
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc Real.exp (δ * torusDist (p i) y) * (|X i j| * ‖v j‖)
        ≤ Real.exp (δ * torusDist (p i) y) *
            (C * Real.exp (-(ε * torusDist (p i) (q j))) * ‖v j‖) := by
          gcongr
          exact hX i j
      _ = C * (Real.exp (δ * torusDist (p i) y) * Real.exp (-(ε * torusDist (p i) (q j)))) *
            ‖v j‖ := by ring
      _ ≤ C * (Real.exp (-((ε - δ) * torusDist (p i) (q j))) *
            Real.exp (δ * torusDist (q j) y)) * ‖v j‖ := by gcongr
      _ = C * Real.exp (-((ε - δ) * torusDist (p i) (q j))) *
            (Real.exp (δ * torusDist (q j) y) * ‖v j‖) := by ring
      _ ≤ C * Real.exp (-((ε - δ) * torusDist (p i) (q j))) * W := by gcongr
  rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), matrixAct_apply]
  calc Real.exp (δ * torusDist (p i) y) * ‖∑ j, X i j • v j‖
      ≤ Real.exp (δ * torusDist (p i) y) * ∑ j, ‖X i j • v j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ j, Real.exp (δ * torusDist (p i) y) * ‖X i j • v j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j, C * Real.exp (-((ε - δ) * torusDist (p i) (q j))) * W :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = C * W * ∑ j, Real.exp (-((ε - δ) * torusDist (p i) (q j))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ C * W * κ := mul_le_mul_of_nonneg_left (hκ i) (by positivity)
    _ = C * κ * W := by ring

end Norm

end Weighted

/-! ### The bordered inverse in weighted norms, uniformly in the volume -/

section Bordered

variable {ι : Type*} [Fintype ι] (L N : ℕ)

/-- The weight `e^{δ d(c, y)}` of the coarse links `c`, at the centres of their blocks, around a
site `y`. -/
noncomputable def coarseWeight (δ : ℝ) (y : ι → ZMod (L * N)) :
    LatticeLink (ι → ZMod N) ι → ℝ :=
  fun c ↦ Real.exp (δ * torusDist (torusBlockCenter L N c.site) y)

theorem coarseWeight_apply_self (δ : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    coarseWeight L N δ (torusBlockCenter L N c.site) c = 1 := by
  simp [coarseWeight, torusDist_self]

variable [LinearOrder ι] [NeZero L] [NeZero N] (o : List ι)

/-- The weight `e^{δ d(l, y)}` of the axial links `l`, at their sites, around a site `y`. -/
noncomputable def axialWeight (δ : ℝ) (y : ι → ZMod (L * N)) : Abelian.AxialLink L N o → ℝ :=
  fun a ↦ Real.exp (δ * torusDist a.1.site y)

variable {o} in
theorem axialWeight_apply_self (δ : ℝ) (a : Abelian.AxialLink L N o) :
    axialWeight L N o δ a.1.site a = 1 := by
  simp [axialWeight, torusDist_self]

end Bordered

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {o : List ι}

/-- **The inverse of the bordered matrix at the flat field is bounded in exponentially weighted
sup norms, uniformly in the volume**: there are `C ≥ 0` and `δ > 0` depending on `d` and `L`
only such that for every torus, every site `y` and data `B`, `ρ` with values in a real normed
space, `(Y, μ) = (H B + G ρ, Λ B + G' ρ)` satisfies `‖w Y‖, ‖w' μ‖ ≤ C (‖w' B‖ + ‖w ρ‖)`, with
the weights `w = e^{δ d(·, y)}` of the axial links (`axialWeight`) and `w'` of the coarse links
(`coarseWeight`). -/
theorem exists_norm_weighted_axialBordered_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N] {A : Type*}
      [SeminormedAddCommGroup A] [NormedSpace ℝ A] (y : ι → ZMod (L * N))
      (B : LatticeLink (ι → ZMod N) ι → A) (ρ : Abelian.AxialLink L N o → A),
      ‖weighted (axialWeight L N o δ y)
          (matrixAct (abelianMinimizer L N o) B + matrixAct (axialGreen L N o) ρ)‖ ≤
          C * (‖weighted (coarseWeight L N δ y) B‖ + ‖weighted (axialWeight L N o δ y) ρ‖) ∧
        ‖weighted (coarseWeight L N δ y)
            (matrixAct (abelianMultiplier L N o) B + matrixAct (axialGreenMultiplier L N o) ρ)‖ ≤
          C * (‖weighted (coarseWeight L N δ y) B‖ + ‖weighted (axialWeight L N o δ y) ρ‖) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, h₁⟩ := Abelian.exists_abs_axialMinimizer_apply_le o ho ho' L
  obtain ⟨C₂, ε₂, hC₂, hε₂, h₂⟩ := exists_abs_axialGreen_apply_le L ho ho'
  obtain ⟨C₃, ε₃, hC₃, hε₃, h₃⟩ := exists_abs_abelianMultiplier_apply_le L ho ho'
  obtain ⟨C₄, ε₄, hC₄, hε₄, h₄⟩ := exists_abs_axialGreenMultiplier_apply_le L ho ho'
  set ε : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have hεδ : 0 < ε - ε / 2 := by linarith
  set κ : ℝ := Fintype.card ι * (2 / (1 - Real.exp (-(ε - ε / 2)))) ^ Fintype.card ι
  have hκ : 0 ≤ κ := card_mul_two_div_one_sub_exp_pow_nonneg ι hεδ
  refine ⟨(C₁ + C₂ + C₃ + C₄) * κ, ε / 2, by positivity, by positivity,
    fun N _ A _ _ y B ρ ↦ ?_⟩
  have hd {M : ℕ} (x z : ι → ZMod M) : 0 ≤ torusDist x z := torusDist_nonneg' x z
  have hweak {C' ε' d : ℝ} (hε' : ε ≤ ε') (hd' : 0 ≤ d) (x : ℝ)
      (hx : x ≤ C' * Real.exp (-(ε' * d))) (hC' : 0 ≤ C') : x ≤ C' * Real.exp (-(ε * d)) :=
    hx.trans (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hε' hd') hC')
  have k₁ := norm_weighted_matrixAct_le (X := abelianMinimizer L N o)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site) y hC₁ (by positivity) hκ
    (fun a c ↦ hweak ((min_le_left _ _).trans (min_le_left _ _)) (hd _ _) _ (h₁ N a c) hC₁)
    (fun a ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L) a.1.site hεδ) B
  have k₂ := norm_weighted_matrixAct_le (X := axialGreen L N o)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    y hC₂ (by positivity) hκ
    (fun a b ↦ hweak ((min_le_left _ _).trans (min_le_right _ _)) (hd _ _) _ (h₂ N a b) hC₂)
    (fun a ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le a.1.site hεδ) ρ
  have k₃ := norm_weighted_matrixAct_le (X := abelianMultiplier L N o)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site) y hC₃ (by positivity) hκ
    (fun c c' ↦ hweak ((min_le_right _ _).trans (min_le_left _ _)) (hd _ _) _ (h₃ N c c') hC₃)
    (fun c ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L)
      (torusBlockCenter L N c.site) hεδ) B
  have k₄ := norm_weighted_matrixAct_le (X := axialGreenMultiplier L N o)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) y hC₄ (by positivity) hκ
    (fun c a ↦ hweak ((min_le_right _ _).trans (min_le_right _ _)) (hd _ _) _ (h₄ N c a) hC₄)
    (fun c ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le (torusBlockCenter L N c.site) hεδ) ρ
  change ‖weighted (axialWeight L N o (ε / 2) y) (matrixAct (abelianMinimizer L N o) B)‖ ≤
    C₁ * κ * ‖weighted (coarseWeight L N (ε / 2) y) B‖ at k₁
  change ‖weighted (axialWeight L N o (ε / 2) y) (matrixAct (axialGreen L N o) ρ)‖ ≤
    C₂ * κ * ‖weighted (axialWeight L N o (ε / 2) y) ρ‖ at k₂
  change ‖weighted (coarseWeight L N (ε / 2) y) (matrixAct (abelianMultiplier L N o) B)‖ ≤
    C₃ * κ * ‖weighted (coarseWeight L N (ε / 2) y) B‖ at k₃
  change ‖weighted (coarseWeight L N (ε / 2) y) (matrixAct (axialGreenMultiplier L N o) ρ)‖ ≤
    C₄ * κ * ‖weighted (axialWeight L N o (ε / 2) y) ρ‖ at k₄
  set X := ‖weighted (coarseWeight L N (ε / 2) y) B‖
  set Y := ‖weighted (axialWeight L N o (ε / 2) y) ρ‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hsum (a b : ℝ) (ha : a ≤ C₁ * κ * X ∨ a ≤ C₃ * κ * X)
      (hb : b ≤ C₂ * κ * Y ∨ b ≤ C₄ * κ * Y) : a + b ≤ (C₁ + C₂ + C₃ + C₄) * κ * (X + Y) := by
    have e₁ := mul_nonneg (mul_nonneg hC₁ hκ) hX
    have e₂ := mul_nonneg (mul_nonneg hC₂ hκ) hX
    have e₃ := mul_nonneg (mul_nonneg hC₃ hκ) hX
    have e₄ := mul_nonneg (mul_nonneg hC₄ hκ) hX
    have f₁ := mul_nonneg (mul_nonneg hC₁ hκ) hY
    have f₂ := mul_nonneg (mul_nonneg hC₂ hκ) hY
    have f₃ := mul_nonneg (mul_nonneg hC₃ hκ) hY
    have f₄ := mul_nonneg (mul_nonneg hC₄ hκ) hY
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> nlinarith
  refine ⟨?_, ?_⟩
  · rw [weighted_add]
    exact (norm_add_le _ _).trans (hsum _ _ (Or.inl k₁) (Or.inl k₂))
  · rw [weighted_add]
    exact (norm_add_le _ _).trans (hsum _ _ (Or.inr k₃) (Or.inr k₄))

end Uniform

end LatticeGauge
