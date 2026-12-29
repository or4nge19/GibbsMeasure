/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxIsometryAverage
public import GibbsMeasure.Specification.ErgodicGibbsLimits
public import GibbsMeasure.Specification.RandomField.TorusMirror
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Almost invariance and derivative bounds of the box averages

For the box averages `h_ℓ Ψ` of a function `Ψ` of `k`-cochain fields on `ℤ^d` over the lattice
isometries `τ_x g₀`, `x ∈ Λ_ℓ = [-ℓ, ℓ]^d` (`AffineSignedPerm.boxIsometryAverage`), this file
proves the two remaining properties of the weights of [QCM1, Theorem 7.4, proof Step 3]
(`QED3/QED3_supplement.tex` L6038–6042):

* `abs_boxIsometryAverage_fieldPull_sub_le`: **almost invariance**: for `0 ≤ Ψ ≤ 1` and a lattice
  isometry `g` with translation part `a`, `|(g h_ℓ Ψ)(F) - (h_ℓ Ψ)(F)| ≤ |(a + Λ_ℓ) ∆ Λ_ℓ| / |Λ_ℓ|`
  at every field, where `(g h)(F) = h (g^* F)`; the boxes are Følner, so
  `sup |g h_ℓ Ψ - h_ℓ Ψ| → 0` as `ℓ → ∞` (`tendsto_boxIsometryAverage_fieldPull_sub`, L6038);
* `exists_hasDerivAt_boxIsometryAverage_le`: **derivative bounds**: for a local `Ψ`, given by a
  `C²` profile `ψ` of the coordinates in a finite set `S` of cells with
  `‖Dψ‖ ≤ C₁`, `‖D²ψ‖ ≤ C₂`, and a direction `v` whose translates have
  `∑_{x ∈ Λ_ℓ} |v(τ_x c)| ≤ V` at every cell `c`, the derivatives of `t ↦ h_ℓ Ψ (F + t v)` satisfy
  `|∂_v h_ℓ Ψ| ≤ C₁ |S| V / |Λ_ℓ|` and `|∂²_v h_ℓ Ψ| ≤ C₂ V |S| V / |Λ_ℓ|` (L6039–6042: "the
  number of `x` that contribute being bounded");
* `sum_abs_periodicExtension_cellEquiv_le`: on the cubic torus of side `2N > 2ℓ` the direction
  `v = ũ` of a periodically extended torus cochain `u` has `V = ∑_q |u q|`, uniformly in `N`.

The locality of `Ψ` ([QCM1] L6003: smooth in finitely many `F_σ`, bounded with all derivatives)
enters only through the profile: two bounded derivatives are used. A non-constant profile
satisfying the hypotheses is `ψ(y) = y_σ` (`profile_apply_bounds`).
-/

@[expose] public section

open Finset SemidirectProduct CubicalCochain Filter Topology

open scoped symmDiff Pointwise

/-- The box `‖c‖ ≤ ℓ` of `ℤ^d` is the product of the intervals `[-ℓ, ℓ]`. -/
theorem LatticeSum.box_eq_piFinset (d ℓ : ℕ) :
    LatticeSum.box d ℓ = Fintype.piFinset fun _ : Fin d ↦ Icc (-(ℓ : ℤ)) ℓ := by
  ext x
  simp only [LatticeSum.mem_box, Fintype.mem_piFinset, mem_Icc, abs_le]

/-- **The boxes `[-ℓ, ℓ]^d` are Følner**: `|(a + Λ_ℓ) ∆ Λ_ℓ| / |Λ_ℓ| → 0`. -/
theorem LatticeSum.tendsto_card_vadd_box_symmDiff_div_card {d : ℕ} (a : Fin d → ℤ) :
    Tendsto (fun ℓ : ℕ ↦ (#((a +ᵥ LatticeSum.box d ℓ) ∆ LatticeSum.box d ℓ) : ℝ) /
      #(LatticeSum.box d ℓ)) atTop (𝓝 0) := by
  simpa only [LatticeSum.box_eq_piFinset] using
    MeasureTheory.GibbsMeasure.tendsto_card_vadd_piFinset_Icc_symmDiff_div_card a

/-- For `0 ≤ f ≤ 1`, the sums of `f` over two finite sets differ by at most the size of their
symmetric difference. -/
theorem Finset.abs_sum_sub_sum_le_card_symmDiff {α : Type*} [DecidableEq α] (B C : Finset α)
    {f : α → ℝ} (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    |∑ z ∈ B, f z - ∑ z ∈ C, f z| ≤ #(B ∆ C) := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  have hB : ∑ z ∈ B \ C, f z ≤ #(B ∆ C) := by
    refine (sum_le_card_nsmul _ _ 1 fun z _ ↦ h1 z).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card fun z hz ↦ mem_symmDiff.2 (Or.inl (mem_sdiff.1 hz))
  have hC : ∑ z ∈ C \ B, f z ≤ #(B ∆ C) := by
    refine (sum_le_card_nsmul _ _ 1 fun z _ ↦ h1 z).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card fun z hz ↦ mem_symmDiff.2 (Or.inr (mem_sdiff.1 hz))
  have hB0 : 0 ≤ ∑ z ∈ B \ C, f z := sum_nonneg fun z _ ↦ h0 z
  have hC0 : 0 ≤ ∑ z ∈ C \ B, f z := sum_nonneg fun z _ ↦ h0 z
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

namespace AffineSignedPerm

variable {d : ℕ}

/-! ### Almost invariance -/

/-- A signed permutation maps the box `Λ_ℓ` into itself. -/
theorem smul_mem_box {ℓ : ℕ} (r : SignedPerm (Fin d)) {x : Fin d → ℤ}
    (hx : x ∈ LatticeSum.box d ℓ) : r • x ∈ LatticeSum.box d ℓ := by
  rw [LatticeSum.mem_box] at hx ⊢
  intro i
  rw [SignedPerm.smul_apply]
  rcases Int.units_eq_one_or (r.left i) with h | h <;> simp [h, hx]

/-- The isometry `g` composed with `τ_x g₀` is `τ_{a + r x} (r g₀)`, `a` and `r` the translation
and linear parts of `g`. -/
theorem mul_inl_mul_inr (g : AffineSignedPerm (Fin d)) (x : Fin d → ℤ)
    (g₀ : SignedPerm (Fin d)) :
    g * (inl (Multiplicative.ofAdd x) * inr g₀) =
      inl (Multiplicative.ofAdd (translationPart g + g.right • x)) * inr (g.right * g₀) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, map_one, mul_one,
      SignedPerm.toMulAutMultiplicative_apply, toAdd_ofAdd, translationPart, ofAdd_add,
      ofAdd_toAdd]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul]

/-- **The moved average is the average over the moved box**: `(g h_ℓ Ψ)(F) = h_ℓ Ψ (g^* F)` is
the average of `Ψ ((τ_z g₀)^* F)` over `g₀` and `z ∈ a + Λ_ℓ`, `a` the translation part of `g`. -/
theorem sum_sum_fieldPull_fieldPull (ℓ k : ℕ) (Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ)
    (g : AffineSignedPerm (Fin d)) (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
        Ψ (fieldPull ((inl (Multiplicative.ofAdd x) * inr g₀ : AffineSignedPerm (Fin d))) k
          (fieldPull g k F)) =
      ∑ g₀ : SignedPerm (Fin d), ∑ z ∈ translationPart g +ᵥ LatticeSum.box d ℓ,
        Ψ (fieldPull ((inl (Multiplicative.ofAdd z) * inr g₀ : AffineSignedPerm (Fin d))) k F) := by
  have hinner (φ : (Fin d → ℤ) → ℝ) :
      ∑ x ∈ LatticeSum.box d ℓ, φ (translationPart g + g.right • x) =
      ∑ z ∈ translationPart g +ᵥ LatticeSum.box d ℓ, φ z := by
    rw [← Finset.image_vadd, Finset.sum_image fun x _ y _ h ↦ by simpa using h]
    exact Finset.sum_nbij' (g.right • ·) (g.right⁻¹ • ·) (fun x hx ↦ smul_mem_box _ hx)
      (fun x hx ↦ smul_mem_box _ hx) (fun x _ ↦ inv_smul_smul _ _) (fun x _ ↦ smul_inv_smul _ _)
      fun x _ ↦ rfl
  calc _ = ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
        Ψ (fieldPull ((inl (Multiplicative.ofAdd (translationPart g + g.right • x)) *
          inr (g.right * g₀) : AffineSignedPerm (Fin d))) k F) := by
        refine sum_congr rfl fun g₀ _ ↦ sum_congr rfl fun x _ ↦ ?_
        rw [← fieldPull_mul, mul_inl_mul_inr]
    _ = ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
        Ψ (fieldPull ((inl (Multiplicative.ofAdd (translationPart g + g.right • x)) *
          inr g₀ : AffineSignedPerm (Fin d))) k F) :=
        Equiv.sum_comp (Equiv.mulLeft g.right) fun g₀ ↦ ∑ x ∈ LatticeSum.box d ℓ,
          Ψ (fieldPull ((inl (Multiplicative.ofAdd (translationPart g + g.right • x)) *
            inr g₀ : AffineSignedPerm (Fin d))) k F)
    _ = _ := sum_congr rfl fun g₀ _ ↦ hinner fun z ↦
        Ψ (fieldPull ((inl (Multiplicative.ofAdd z) * inr g₀ : AffineSignedPerm (Fin d))) k F)

/-- **Almost invariance of the weights** ([QCM1, Theorem 7.4, proof Step 3], L6038): for
`0 ≤ Ψ ≤ 1` and a lattice isometry `g` with translation part `a`,
`|h_ℓ Ψ (g^* F) - h_ℓ Ψ F| ≤ |(a + Λ_ℓ) ∆ Λ_ℓ| / |Λ_ℓ|` at every field `F`. -/
theorem abs_boxIsometryAverage_fieldPull_sub_le (ℓ k : ℕ)
    {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} (h0 : ∀ G, 0 ≤ Ψ G) (h1 : ∀ G, Ψ G ≤ 1)
    (g : AffineSignedPerm (Fin d)) (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    |boxIsometryAverage d ℓ k Ψ (fieldPull g k F) - boxIsometryAverage d ℓ k Ψ F| ≤
      (#((translationPart g +ᵥ LatticeSum.box d ℓ) ∆ LatticeSum.box d ℓ) : ℝ) /
        #(LatticeSum.box d ℓ) := by
  have hO : (0 : ℝ) < Fintype.card (SignedPerm (Fin d)) := by exact_mod_cast Fintype.card_pos
  rw [boxIsometryAverage, boxIsometryAverage, sum_sum_fieldPull_fieldPull, ← mul_sub,
    ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (abs_sum_le_sum_abs (s := (univ : Finset (SignedPerm (Fin d)))) _).trans
    (sum_le_sum fun g₀ (_ : g₀ ∈ univ) ↦ Finset.abs_sum_sub_sum_le_card_symmDiff
      (translationPart g +ᵥ LatticeSum.box d ℓ) (LatticeSum.box d ℓ)
      (f := fun z ↦ Ψ (fieldPull ((inl (Multiplicative.ofAdd z) * inr g₀ :
        AffineSignedPerm (Fin d))) k F)) (fun _ ↦ h0 _) fun _ ↦ h1 _)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ hO.ne', one_mul, div_eq_inv_mul]

/-- **`sup |g h_ℓ Ψ - h_ℓ Ψ| → 0` as `ℓ → ∞`** ([QCM1, Theorem 7.4, proof Step 3], L6038), for
every lattice isometry `g` and `0 ≤ Ψ ≤ 1`: a bound uniform in the field tends to `0`. -/
theorem tendsto_boxIsometryAverage_fieldPull_sub (k : ℕ)
    {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} (h0 : ∀ G, 0 ≤ Ψ G) (h1 : ∀ G, Ψ G ≤ 1)
    (g : AffineSignedPerm (Fin d)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ ℓ (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ),
      |boxIsometryAverage d ℓ k Ψ (fieldPull g k F) - boxIsometryAverage d ℓ k Ψ F| ≤ ε ℓ :=
  ⟨_, LatticeSum.tendsto_card_vadd_box_symmDiff_div_card (translationPart g),
    fun ℓ F ↦ abs_boxIsometryAverage_fieldPull_sub_le ℓ k h0 h1 g F⟩

/-! ### Derivative bounds -/

/-- Along a line, a `C²` function `ψ` has the derivatives `Dψ(y + t w) w` and
`D²ψ(y + t w) w w`. -/
theorem hasDerivAt_line_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (y w : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ψ (y + s • w)) (fderiv ℝ ψ (y + t • w) w) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (y + s • w) w)
        (fderiv ℝ (fderiv ℝ ψ) (y + t • w) w w) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
    have h := ((hasDerivAt_id' t).smul_const w).const_add y
    rwa [one_smul] at h
  have hd1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (y + s • w))
      (fderiv ℝ (fderiv ℝ ψ) (y + t • w) w) t :=
    (hd2 (y + t • w)).hasFDerivAt.comp_hasDerivAt t hline
  refine ⟨(hd1 (y + t • w)).hasFDerivAt.comp_hasDerivAt t hline, ?_⟩
  have h2 := h1.clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at h2
  exact h2

/-- **The profile hypotheses hold for a non-constant local function**: `ψ(y) = y_σ`, i.e.
`Ψ(F) = F_σ`, is `C²` with `‖Dψ‖ ≤ 1` and `D²ψ = 0`. -/
theorem profile_apply_bounds {S : Type*} [Fintype S] (σ : S) :
    ContDiff ℝ 2 (fun y : S → ℝ ↦ y σ) ∧
      (∀ y : S → ℝ, ‖fderiv ℝ (fun y : S → ℝ ↦ y σ) y‖ ≤ 1) ∧
      ∀ y : S → ℝ, ‖fderiv ℝ (fderiv ℝ fun y : S → ℝ ↦ y σ) y‖ ≤ 0 := by
  have hf : fderiv ℝ (fun y : S → ℝ ↦ y σ) = fun _ ↦ ContinuousLinearMap.proj σ :=
    funext fun y ↦ (hasFDerivAt_apply σ y).fderiv
  refine ⟨contDiff_apply ℝ (fun _ ↦ ℝ) σ, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hf]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using norm_le_pi_norm z σ
  · rw [hf, fderiv_fun_const, Pi.zero_apply]
    exact ContinuousLinearMap.opNorm_zero.le

/-- The pulled-back field has the moduli of the field at the moved cells. -/
theorem abs_fieldPull_apply (g : AffineSignedPerm (Fin d)) (k : ℕ)
    (v : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) (c : CubicalCell (Fin d → ℤ) (Fin d) k) :
    |fieldPull g k v c| = |v (cellEquiv g k c)| := by
  rcases orientation_eq_one_or_neg_one (dirs g) (signs g) (c.dirs : Finset (Fin d)) with h | h <;>
    simp [fieldPull_apply, h]

/-- The sup norm of `S → ℝ` is at most the `ℓ¹` norm. -/
theorem norm_le_sum_abs_apply {S : Type*} [Fintype S] (w : S → ℝ) : ‖w‖ ≤ ∑ σ, |w σ| :=
  (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun σ ↦
    (Real.norm_eq_abs _).trans_le
      (single_le_sum (f := fun σ ↦ |w σ|) (fun _ _ ↦ abs_nonneg _) (mem_univ σ))

/-- `‖w‖² ≤ V ∑_σ |w σ|` when every `|w σ| ≤ V`. -/
theorem norm_mul_norm_le_mul_sum_abs {S : Type*} [Fintype S] {w : S → ℝ} {V : ℝ}
    (hw : ∀ σ, |w σ| ≤ V) : ‖w‖ * ‖w‖ ≤ V * ∑ σ, |w σ| := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [Subsingleton.elim w 0]
  · have h1 : ‖w‖ ≤ V :=
      (pi_norm_le_iff_of_nonempty w).2 fun σ ↦ (Real.norm_eq_abs _).trans_le (hw σ)
    exact mul_le_mul h1 (norm_le_sum_abs_apply w) (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- **The number of translates that read a direction is bounded**: if every cell has
`∑_{x ∈ Λ_ℓ} |v(τ_x c)| ≤ V`, the moved cells of `S` read `v` with total weight at most
`|O| |S| V`. -/
theorem sum_sum_sum_abs_fieldPull_le (ℓ k : ℕ) (S : Finset (CubicalCell (Fin d → ℤ) (Fin d) k))
    {v : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ} {V : ℝ}
    (hv : ∀ c, ∑ x ∈ LatticeSum.box d ℓ, |v (cellEquiv (inl (Multiplicative.ofAdd x)) k c)| ≤ V) :
    ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ∑ σ : S,
        |fieldPull ((inl (Multiplicative.ofAdd x) * inr g₀ : AffineSignedPerm (Fin d))) k v σ| ≤
      Fintype.card (SignedPerm (Fin d)) * #S * V := by
  calc _ = ∑ g₀ : SignedPerm (Fin d), ∑ σ : S, ∑ x ∈ LatticeSum.box d ℓ,
        |v (cellEquiv (inl (Multiplicative.ofAdd x)) k (cellEquiv (inr g₀) k σ))| := by
        refine sum_congr rfl fun g₀ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun x _ ↦ ?_
        rw [abs_fieldPull_apply, cellEquiv_mul]
    _ ≤ ∑ _g₀ : SignedPerm (Fin d), ∑ _σ : S, V :=
        sum_le_sum fun g₀ _ ↦ sum_le_sum fun σ _ ↦ hv _
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]

/-- A direction with `∑_{x ∈ Λ_ℓ} |v(τ_x c)| ≤ V` is bounded by `V` (the term `x = 0`). -/
theorem abs_le_of_sum_abs_cellEquiv_le {ℓ k : ℕ} {v : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ}
    {V : ℝ}
    (hv : ∀ c, ∑ x ∈ LatticeSum.box d ℓ, |v (cellEquiv (inl (Multiplicative.ofAdd x)) k c)| ≤ V)
    (c : CubicalCell (Fin d → ℤ) (Fin d) k) : |v c| ≤ V := by
  have h0 : (0 : Fin d → ℤ) ∈ LatticeSum.box d ℓ := LatticeSum.mem_box.2 fun i ↦ by simp
  have h := single_le_sum (f := fun x ↦ |v (cellEquiv (inl (Multiplicative.ofAdd x)) k c)|)
    (fun _ _ ↦ abs_nonneg _) h0
  simp only [ofAdd_zero, map_one, cellEquiv_one] at h
  exact h.trans (hv c)

/-- **The derivative bounds of the weights** ([QCM1, Theorem 7.4, proof Step 3], L6039–6042):
let `Ψ = ψ ∘ (F ↦ (F_σ)_{σ ∈ S})` with `ψ` of class `C²`, `‖Dψ‖ ≤ C₁`, `‖D²ψ‖ ≤ C₂`, and let the
direction `v` satisfy `∑_{x ∈ Λ_ℓ} |v(τ_x c)| ≤ V` at every cell `c`. Then
`t ↦ h_ℓ Ψ (F + t v)` has a derivative `D₁ F` at `0`, `t ↦ D₁ (F + t v)` a derivative `D₂ F`, and
`|D₁| ≤ C₁ |S| V / |Λ_ℓ|`, `|D₂| ≤ C₂ V |S| V / |Λ_ℓ|` everywhere: the printed
`sup |∂_u h| + sup |∂_u² h| ≤ c / |Λ_ℓ|` with `c = (C₁ + C₂ V) |S| V`. -/
theorem exists_hasDerivAt_boxIsometryAverage_le (ℓ k : ℕ)
    {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ}
    {S : Finset (CubicalCell (Fin d → ℤ) (Fin d) k)} {ψ : (S → ℝ) → ℝ}
    (hΨ : ∀ G, Ψ G = ψ fun σ : S ↦ G σ) (hψ : ContDiff ℝ 2 ψ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C₁) (hC₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C₂)
    {v : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ} {V : ℝ}
    (hv : ∀ c, ∑ x ∈ LatticeSum.box d ℓ, |v (cellEquiv (inl (Multiplicative.ofAdd x)) k c)| ≤ V) :
    ∃ D₁ D₂ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ,
      (∀ F, HasDerivAt (fun t : ℝ ↦ boxIsometryAverage d ℓ k Ψ (F + t • v)) (D₁ F) 0) ∧
      (∀ F, HasDerivAt (fun t : ℝ ↦ D₁ (F + t • v)) (D₂ F) 0) ∧
      (∀ F, |D₁ F| ≤ C₁ * #S * V / #(LatticeSum.box d ℓ)) ∧
      ∀ F, |D₂ F| ≤ C₂ * V * #S * V / #(LatticeSum.box d ℓ) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = ((Fintype.card (SignedPerm (Fin d)) * #(LatticeSum.box d ℓ) : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → SignedPerm (Fin d) →
      (Fin d → ℤ) → S → ℝ, y = fun (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ)
        (g₀ : SignedPerm (Fin d)) (x : Fin d → ℤ) (σ : S) ↦
        fieldPull ((inl (Multiplicative.ofAdd x) * inr g₀ : AffineSignedPerm (Fin d))) k F σ :=
    ⟨_, rfl⟩
  have hline (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) (t : ℝ) (g₀ : SignedPerm (Fin d))
      (x : Fin d → ℤ) : y (F + t • v) g₀ x = y F g₀ x + t • y v g₀ x := by
    subst hy
    funext σ
    simp only [fieldPull_add, fieldPull_smul, Pi.add_apply, Pi.smul_apply]
  have hh (G : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) : boxIsometryAverage d ℓ k Ψ G =
      A * ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ψ (y G g₀ x) := by
    rw [boxIsometryAverage, ← hA]
    simp only [hΨ, hy]
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ,
      D₁ = fun (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) ↦
      A * ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
        fderiv ℝ ψ (y F g₀ x) (y v g₀ x) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ,
      D₂ = fun (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) ↦
      A * ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
        fderiv ℝ (fderiv ℝ ψ) (y F g₀ x) (y v g₀ x) (y v g₀ x) := ⟨_, rfl⟩
  have hO : (0 : ℝ) < Fintype.card (SignedPerm (Fin d)) := by exact_mod_cast Fintype.card_pos
  have hΛ : (0 : ℝ) < #(LatticeSum.box d ℓ) := by
    exact_mod_cast card_pos.2 ⟨0, LatticeSum.mem_box.2 fun i ↦ by simp⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg (fderiv ℝ ψ 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (hC₂ 0)
  have hM : ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ∑ σ : S, |y v g₀ x σ| ≤
      Fintype.card (SignedPerm (Fin d)) * #S * V := by
    subst hy
    exact sum_sum_sum_abs_fieldPull_le ℓ k S hv
  have hM0 : 0 ≤ ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ∑ σ : S, |y v g₀ x σ| :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hwV (g₀ : SignedPerm (Fin d)) (x : Fin d → ℤ) (σ : S) : |y v g₀ x σ| ≤ V := by
    subst hy
    exact (abs_fieldPull_apply _ k v σ).trans_le (abs_le_of_sum_abs_cellEquiv_le hv _)
  have hAr (C : ℝ) : A * (C * (Fintype.card (SignedPerm (Fin d)) * #S * V)) =
      C * #S * V / #(LatticeSum.box d ℓ) := by
    rw [hA, Nat.cast_mul]
    field_simp
  refine ⟨D₁, D₂, fun F ↦ ?_, fun F ↦ ?_, fun F ↦ ?_, fun F ↦ ?_⟩
  · simp only [hh, hline, hD₁]
    refine HasDerivAt.const_mul A
      (HasDerivAt.fun_sum fun g₀ _ ↦ HasDerivAt.fun_sum fun x _ ↦ ?_)
    have h := (hasDerivAt_line_of_contDiff_two hψ (y F g₀ x) (y v g₀ x) 0).1
    rwa [zero_smul, add_zero] at h
  · simp only [hD₁, hline, hD₂]
    refine HasDerivAt.const_mul A
      (HasDerivAt.fun_sum fun g₀ _ ↦ HasDerivAt.fun_sum fun x _ ↦ ?_)
    have h := (hasDerivAt_line_of_contDiff_two hψ (y F g₀ x) (y v g₀ x) 0).2
    rwa [zero_smul, add_zero] at h
  · rw [hD₁, abs_mul, abs_of_nonneg hA0, ← hAr]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    calc |∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, fderiv ℝ ψ (y F g₀ x) (y v g₀ x)|
        ≤ ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, C₁ * ∑ σ : S, |y v g₀ x σ| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g₀ _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun x _ ↦ ((Real.norm_eq_abs _).symm.trans_le
              ((fderiv ℝ ψ (y F g₀ x)).le_opNorm _)).trans
              (mul_le_mul (hC₁ _) (norm_le_sum_abs_apply _) (norm_nonneg _) hC₁0)))
      _ ≤ C₁ * (Fintype.card (SignedPerm (Fin d)) * #S * V) := by
          simp only [← mul_sum]
          exact mul_le_mul_of_nonneg_left hM hC₁0
  · have hVM : V * ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ∑ σ : S, |y v g₀ x σ| ≤
        V * (Fintype.card (SignedPerm (Fin d)) * #S * V) := by
      rcases le_or_gt 0 V with hV | hV
      · exact mul_le_mul_of_nonneg_left hM hV
      · have hS : (#S : ℝ) = 0 := by
          by_contra hne
          have hSpos : (0 : ℝ) < #S := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
          nlinarith [mul_pos hO hSpos]
        have hMz : ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ, ∑ σ : S,
            |y v g₀ x σ| = 0 := le_antisymm (by simpa [hS] using hM) hM0
        rw [hMz, hS]
        simp
    rw [hD₂, abs_mul, abs_of_nonneg hA0, show C₂ * V * #S * V = (C₂ * V) * #S * V by ring,
      ← hAr]
    have hterm (g₀ : SignedPerm (Fin d)) (x : Fin d → ℤ) :
        |fderiv ℝ (fderiv ℝ ψ) (y F g₀ x) (y v g₀ x) (y v g₀ x)| ≤
          C₂ * (V * ∑ σ : S, |y v g₀ x σ|) := by
      calc |fderiv ℝ (fderiv ℝ ψ) (y F g₀ x) (y v g₀ x) (y v g₀ x)|
          ≤ ‖fderiv ℝ (fderiv ℝ ψ) (y F g₀ x) (y v g₀ x)‖ * ‖y v g₀ x‖ :=
            (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) (y F g₀ x)‖ * ‖y v g₀ x‖ * ‖y v g₀ x‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ C₂ * (‖y v g₀ x‖ * ‖y v g₀ x‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (hC₂ _) (by positivity)
        _ ≤ C₂ * (V * ∑ σ : S, |y v g₀ x σ|) :=
            mul_le_mul_of_nonneg_left (norm_mul_norm_le_mul_sum_abs (hwV g₀ x)) hC₂0
    refine mul_le_mul_of_nonneg_left ?_ hA0
    calc |∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
          fderiv ℝ (fderiv ℝ ψ) (y F g₀ x) (y v g₀ x) (y v g₀ x)|
        ≤ ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
            C₂ * (V * ∑ σ : S, |y v g₀ x σ|) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g₀ _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun x _ ↦ hterm g₀ x))
      _ ≤ C₂ * V * (Fintype.card (SignedPerm (Fin d)) * #S * V) := by
          simp only [← mul_sum]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hVM hC₂0

/-! ### Directions read from the cubic torus -/

/-- **On the cubic torus the translates of a cell are distinct**: for `ℓ < N` the direction `ũ`
of a periodically extended torus cochain `u` on `(ℤ/2N)^d` has
`∑_{x ∈ Λ_ℓ} |ũ(τ_x c)| ≤ ∑_q |u q|` at every cell `c` of `ℤ^d`, uniformly in `N`: the hypothesis
of `exists_hasDerivAt_boxIsometryAverage_le` for the directions of [QCM1, Theorem 7.4], read on
`C(n)` with `n = 2N` large (L6004). -/
theorem sum_abs_periodicExtension_cellEquiv_le {N ℓ k : ℕ} [NeZero N] (hℓ : ℓ < N)
    (u : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k → ℝ)
    (c : CubicalCell (Fin d → ℤ) (Fin d) k) :
    ∑ x ∈ LatticeSum.box d ℓ, |RandomField.periodicExtension (cubicTorusProj N) k u
      (cellEquiv (inl (Multiplicative.ofAdd x)) k c)| ≤ ∑ q, |u q| := by
  classical
  have hinj : Set.InjOn (fun x : Fin d → ℤ ↦ RandomField.torusCell (cubicTorusProj N) k
      (cellEquiv (inl (Multiplicative.ofAdd x)) k c)) (LatticeSum.box d ℓ) := by
    intro x hx x' hx' h
    have hs := congrArg CubicalCell.site h
    simp only [RandomField.torusCell, cellEquiv_apply, inl_smul,
      cornerShift_of_right_eq_one (right_inl _), sub_zero] at hs
    funext i
    have hi := congrFun hs i
    simp only [cubicTorusProj, Pi.add_apply, toAdd_ofAdd, Int.cast_id] at hi
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
    have hxi := abs_le.1 ((LatticeSum.mem_box.1 hx) i)
    have hxi' := abs_le.1 ((LatticeSum.mem_box.1 hx') i)
    have hlt : |x' i + c.site i - (x i + c.site i)| < ((2 * N : ℕ) : ℤ) := by
      rw [abs_lt]
      push_cast
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hi hlt
    omega
  calc ∑ x ∈ LatticeSum.box d ℓ, |RandomField.periodicExtension (cubicTorusProj N) k u
        (cellEquiv (inl (Multiplicative.ofAdd x)) k c)|
      = ∑ q ∈ (LatticeSum.box d ℓ).image (fun x : Fin d → ℤ ↦ RandomField.torusCell
          (cubicTorusProj N) k (cellEquiv (inl (Multiplicative.ofAdd x)) k c)), |u q| :=
        (sum_image (f := fun q ↦ |u q|) hinj).symm
    _ ≤ ∑ q, |u q| := sum_le_univ_sum_of_nonneg fun q ↦ abs_nonneg _

end AffineSignedPerm
