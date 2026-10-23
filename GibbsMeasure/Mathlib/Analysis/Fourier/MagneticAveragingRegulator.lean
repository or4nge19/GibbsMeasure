/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticNaturalNorm

/-!
# The averaging regulator and the block-mass term

The jets of the averaging data of a renormalisation step (the averaging `Q` of the fields, the
gauge map `D`, the averaging `Q'` of the gauge parameters) define **the averaging regulator**
`W = Q† ⋆ Q - D ⋆ (1 - R) ⋆ D†` (`averagingRegulator`), with the Landau projection
`R = 1 - G' Q'† M' Q' G'`, `G' = (D† D + Q'† Q')⁻¹_⋆` (`landauGreen`) and `M' = (Q' G'² Q'†)⁻¹_⋆`
(`landauMass`): Bałaban's infrared term `W_B` of [CA] §10.6 (there `H + W_B = G⁻¹` for Bałaban's
regulated propagator `G`, T. Bałaban, CMP 99 (1985), 389, (3.24)–(3.27); that identity is not used
here). All inverses are truncated `⋆`-inverses; the identities of the representation lemma are in
`GibbsMeasure.Mathlib.Algebra.Star.ConditionalCovariance`, and `R` is the Landau projection of the
averaged complex by `Matrix.landauProjectionOf_eq_one_sub` (`Model/LatticeGauge/LandauFormula`).

* `traceNorm_sandwich_star_le`: **the trace norm of a coefficient of a truncated product that
  factors through a projection `P`** is at most `‖P‖₁ (2 + d²)² C D F^j` (`‖P‖₁ = rank P` for an
  orthogonal projection): the trace norm per cell sees only the coarse fibre.
* `Jet.IsRightProj`, `Jet.IsLeftProj`, `Jet.IsRightProj.star`, `Jet.IsLeftProj.star`: factoring
  through a coarse fibre passes to truncated products.
* `isNatAdmissible_averagingRegulator`: **the averaging regulator is admissible** in the natural
  norm ([CA] Proposition regulator-admissible (i)), with constants `averagingConst` depending only
  on `d`, the bounds of the averagings and of the gauge map, and the lower bounds of
  `D† D + Q'† Q'` and `Q' G'² Q'†`, and the trace-norm constant on the ranks of the coarse
  projections.
* `norm_blockMassTrace_le`: **the block-mass term** `½ Tr_□ (𝖬 ⋆ Q G O G Q†)₂` is at most
  `C_S h F²` ([CA] Proposition regulator-admissible (ii)), for every admissible `W`.

The lower bounds and the bounds of the averagings are hypotheses, each in the form of its source:
`D† D + Q'† Q' ≥ γ' J_s²` (Poincaré on the unit cubes); `Q' G'² Q'† ≥ γ₄`, `H₀ + W₀ ≥ γ₀ J²`,
`Q G Q† ≥ γ₇` (T. Bałaban, CMP 95 (1984), 17, (1.42)–(1.45), Proposition 1.1 (1.89)–(1.90),
(1.99)–(1.101), at `U = 1`); the bounds `C_Q` of `Q`, `Q'` and their derivatives ([CA] Lemma
uniform-majorant: CMP 98 (139), (143)). They are statements about the Bloch symbols at the coarse
momenta; their finite-volume forms are related to them by the Bloch decomposition.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (admissible infrared families),
  Proposition (admissible regulator and bounded block-mass term), Lemma
  (representation-covariance).
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖X Y‖₁ ≤ ‖X‖ ‖Y‖₁`. -/
theorem traceNorm_mul_le_norm_mul (X Y : Matrix n n ℂ) :
    traceNorm (X * Y) ≤ ‖X‖ * traceNorm Y := by
  unfold traceNorm
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  exact LinearMap.schattenNorm_comp_le_norm_mul one_pos _ _

/-- `‖X Y‖₁ ≤ ‖X‖₁ ‖Y‖`. -/
theorem traceNorm_mul_le_mul_norm (X Y : Matrix n n ℂ) :
    traceNorm (X * Y) ≤ traceNorm X * ‖Y‖ := by
  unfold traceNorm
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  exact LinearMap.schattenNorm_comp_le_mul_norm one_pos _ _

/-- `‖X P Y‖₁ ≤ ‖X‖ ‖P‖₁ ‖Y‖`. -/
theorem traceNorm_mul_mul_le (X P Y : Matrix n n ℂ) :
    traceNorm (X * P * Y) ≤ ‖X‖ * traceNorm P * ‖Y‖ :=
  (traceNorm_mul_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right
    (traceNorm_mul_le_norm_mul _ _) (norm_nonneg _))

theorem traceNorm_add_le (X Y : Matrix n n ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  have h := traceNorm_sub_le X (-Y)
  rwa [sub_neg_eq_add, traceNorm_neg] at h

theorem traceNorm_sum_le {β : Type*} (s : Finset β) (X : β → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, traceNorm (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold traceNorm
    rw [map_zero, LinearMap.schattenNorm_zero one_ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem norm_trace_le_traceNorm (X : Matrix n n ℂ) : ‖X.trace‖ ≤ traceNorm X := by
  have h := norm_trace_mul_le_traceNorm_mul X 1
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_right (traceNorm_nonneg _) l2_opNorm_one_le)

end Matrix

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem pderiv_mul_const_eq {Y : (ι → ℝ) → A} (hY : ContDiff ℝ ∞ Y) {P : A}
    (h : ∀ κ, Y κ * P = Y κ) (a : ι) (κ : ι → ℝ) : pderiv a Y κ * P = pderiv a Y κ := by
  have e : Y = fun κ ↦ Y κ * P := funext fun κ ↦ (h κ).symm
  conv_rhs => rw [e]
  rw [pderiv_mul (differentiableAt_of_contDiff hY κ) (differentiableAt_const P) a,
    pderiv_const, mul_zero, add_zero]

theorem pderiv_const_mul_eq {Y : (ι → ℝ) → A} (hY : ContDiff ℝ ∞ Y) {P : A}
    (h : ∀ κ, P * Y κ = Y κ) (a : ι) (κ : ι → ℝ) : P * pderiv a Y κ = pderiv a Y κ := by
  have e : Y = fun κ ↦ P * Y κ := funext fun κ ↦ (h κ).symm
  conv_rhs => rw [e]
  rw [pderiv_mul (differentiableAt_const P) (differentiableAt_of_contDiff hY κ) a,
    pderiv_const, zero_mul, zero_add]


end MagneticSymbol

namespace MagneticSymbol

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {θ : ι → ι → ℝ} {F : ℝ}

/-- The values at `κ` of a jet and of the partial derivatives entering the truncated product. -/
def Jet.derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) : Set (Matrix n n ℂ) :=
  {t.c₀ κ, t.c₁ κ, t.c₂ κ} ∪ Set.range (fun a ↦ pderiv a t.c₀ κ) ∪
    Set.range (fun a ↦ pderiv a t.c₁ κ) ∪ Set.range (fun p : ι × ι ↦ pderiv p.2 (pderiv p.1 t.c₀) κ)

theorem traceNorm_sandwich_bidiff₁_le (hθ : ∀ a b, |θ a b| ≤ F) {f g : (ι → ℝ) → Matrix n n ℂ}
    {l r : Matrix n n ℂ} {κ : ι → ℝ} {M : ℝ}
    (h : ∀ a b, Matrix.traceNorm (l * (pderiv a f κ * pderiv b g κ) * r) ≤ M) :
    Matrix.traceNorm (l * bidiff₁ θ f g κ * r) ≤ (Fintype.card ι : ℝ) ^ 2 * F * M := by
  have e : l * bidiff₁ θ f g κ * r =
      -(I • ∑ a, ∑ b, (θ a b : ℂ) • (l * (pderiv a f κ * pderiv b g κ) * r)) := by
    simp only [bidiff₁, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, Finset.sum_mul]
  rw [e, Matrix.traceNorm_neg, Matrix.traceNorm_smul, norm_I, one_mul]
  refine (Matrix.traceNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ Matrix.traceNorm_sum_le _ _).trans ?_
  calc ∑ a, ∑ b, Matrix.traceNorm ((θ a b : ℂ) • (l * (pderiv a f κ * pderiv b g κ) * r))
      ≤ ∑ _a : ι, ∑ _b : ι, F * M := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hθ a b) (h a b) (Matrix.traceNorm_nonneg _)
          ((abs_nonneg _).trans (hθ a b))
    _ = (Fintype.card ι : ℝ) ^ 2 * F * M := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem traceNorm_sandwich_bidiff₂_le (hθ : ∀ a b, |θ a b| ≤ F) {f g : (ι → ℝ) → Matrix n n ℂ}
    {l r : Matrix n n ℂ} {κ : ι → ℝ} {M : ℝ}
    (h : ∀ a b c d, Matrix.traceNorm
      (l * (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ) * r) ≤ M) :
    Matrix.traceNorm (l * bidiff₂ θ f g κ * r) ≤ (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * M := by
  have e : l * bidiff₂ θ f g κ * r =
      -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        (l * (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ) * r)) := by
    simp only [bidiff₂, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, Finset.sum_mul]
  rw [e, Matrix.traceNorm_neg, Matrix.traceNorm_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hS : Matrix.traceNorm (∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        (l * (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ) * r)) ≤
      (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * M := by
    set X : ι → ι → ι → ι → Matrix n n ℂ := fun a b c d ↦ ((θ a b * θ c d : ℝ) : ℂ) •
      (l * (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ) * r)
    have h4 : Matrix.traceNorm (∑ a, ∑ b, ∑ c, ∑ d, X a b c d) ≤
        ∑ a, ∑ b, ∑ c, ∑ d, Matrix.traceNorm (X a b c d) := by
      refine (Matrix.traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      refine (Matrix.traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      refine (Matrix.traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      exact Matrix.traceNorm_sum_le _ _
    refine h4.trans ?_
    calc ∑ a, ∑ b, ∑ c, ∑ d, Matrix.traceNorm (X a b c d)
        ≤ ∑ _a : ι, ∑ _b : ι, ∑ _c : ι, ∑ _d : ι, F ^ 2 * M :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
            Finset.sum_le_sum fun d _ ↦ by
            simp only [X]
            rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
            exact mul_le_mul (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _)
              ((abs_nonneg _).trans (hθ a b))) (h a b c d) (Matrix.traceNorm_nonneg _)
              (mul_nonneg ((abs_nonneg _).trans (hθ a b)) ((abs_nonneg _).trans (hθ a b)))
      _ = (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * M := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc ‖(1 / 2 : ℂ)‖ * Matrix.traceNorm _ ≤ 1 * ((Fintype.card ι : ℝ) ^ 4 * F ^ 2 * M) :=
        mul_le_mul h2 hS (Matrix.traceNorm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [Fintype ι] in
theorem Jet.c₀_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) : t.c₀ κ ∈ t.derivs κ := by
  simp [Jet.derivs]

omit [Fintype ι] in
theorem Jet.c₁_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) : t.c₁ κ ∈ t.derivs κ := by
  simp [Jet.derivs]

omit [Fintype ι] in
theorem Jet.c₂_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) : t.c₂ κ ∈ t.derivs κ := by
  simp [Jet.derivs]

omit [Fintype ι] in
theorem Jet.pderiv_c₀_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) (a : ι) :
    pderiv a t.c₀ κ ∈ t.derivs κ := by
  simp only [Jet.derivs, Set.mem_union, Set.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))

omit [Fintype ι] in
theorem Jet.pderiv_c₁_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) (a : ι) :
    pderiv a t.c₁ κ ∈ t.derivs κ := by
  simp only [Jet.derivs, Set.mem_union, Set.mem_range]
  exact Or.inl (Or.inr ⟨a, rfl⟩)

omit [Fintype ι] in
theorem Jet.pderiv_pderiv_c₀_mem_derivs (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) (a c : ι) :
    pderiv c (pderiv a t.c₀) κ ∈ t.derivs κ := by
  simp only [Jet.derivs, Set.mem_union, Set.mem_range]
  exact Or.inr ⟨(a, c), rfl⟩

/-- Pointwise bounds at `κ` on a jet and the partial derivatives entering the truncated product,
multiplied on the left by `l`: `‖l t_j‖, ‖l ∂ t_j‖, ‖l ∂² t₀‖ ≤ C F^j`. -/
structure LeftBounds (l : Matrix n n ℂ) (t : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) (F C : ℝ) :
    Prop where
  c₀ : ‖l * t.c₀ κ‖ ≤ C
  c₀' : ∀ a, ‖l * pderiv a t.c₀ κ‖ ≤ C
  c₀'' : ∀ a c, ‖l * pderiv c (pderiv a t.c₀) κ‖ ≤ C
  c₁ : ‖l * t.c₁ κ‖ ≤ C * F
  c₁' : ∀ a, ‖l * pderiv a t.c₁ κ‖ ≤ C * F
  c₂ : ‖l * t.c₂ κ‖ ≤ C * F ^ 2

/-- The same with `r` on the right: `‖s_j r‖, ‖∂ s_j r‖, ‖∂² s₀ r‖ ≤ D F^j`. -/
structure RightBounds (r : Matrix n n ℂ) (s : Jet ι (Matrix n n ℂ)) (κ : ι → ℝ) (F D : ℝ) :
    Prop where
  c₀ : ‖s.c₀ κ * r‖ ≤ D
  c₀' : ∀ a, ‖pderiv a s.c₀ κ * r‖ ≤ D
  c₀'' : ∀ a c, ‖pderiv c (pderiv a s.c₀) κ * r‖ ≤ D
  c₁ : ‖s.c₁ κ * r‖ ≤ D * F
  c₁' : ∀ a, ‖pderiv a s.c₁ κ * r‖ ≤ D * F
  c₂ : ‖s.c₂ κ * r‖ ≤ D * F ^ 2

/-- **The trace norm of a coefficient of a truncated product that factors through `P`**: if
every product `X Y` of a derivative `X` of `t` and a derivative `Y` of `s` at `κ` equals
`X P Y`, then `‖l (t ⋆ s)_j r‖₁ ≤ ‖P‖₁ (2 + d²)² C D F^j`. -/
theorem traceNorm_sandwich_star_le (hθ : ∀ a b, |θ a b| ≤ F) (hF : 0 ≤ F)
    {t s : Jet ι (Matrix n n ℂ)} {l r P : Matrix n n ℂ} {κ : ι → ℝ} {C D : ℝ}
    (hP : ∀ X ∈ t.derivs κ, ∀ Y ∈ s.derivs κ, X * Y = X * P * Y)
    (ht : LeftBounds l t κ F C) (hs : RightBounds r s κ F D) :
    Matrix.traceNorm (l * (star θ t s).c₀ κ * r) ≤ Matrix.traceNorm P * (C * D) ∧
    Matrix.traceNorm (l * (star θ t s).c₁ κ * r) ≤
      Matrix.traceNorm P * starConst (Fintype.card ι) * (C * D * F) ∧
    Matrix.traceNorm (l * (star θ t s).c₂ κ * r) ≤
      Matrix.traceNorm P * starConst (Fintype.card ι) * (C * D * F ^ 2) := by
  set τ := Matrix.traceNorm P
  have hτ : 0 ≤ τ := Matrix.traceNorm_nonneg P
  have hC : 0 ≤ C := (norm_nonneg _).trans ht.c₀
  have hD : 0 ≤ D := (norm_nonneg _).trans hs.c₀
  -- one product
  have pair {X Y : Matrix n n ℂ} (hX : X ∈ t.derivs κ) (hY : Y ∈ s.derivs κ) {CX DY : ℝ}
      (hCX : ‖l * X‖ ≤ CX) (hDY : ‖Y * r‖ ≤ DY) :
      Matrix.traceNorm (l * (X * Y) * r) ≤ τ * (CX * DY) := by
    have e : l * (X * Y) * r = (l * X) * P * (Y * r) := by
      rw [hP X hX Y hY]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (Matrix.traceNorm_mul_mul_le _ _ _).trans ?_
    have h1 : 0 ≤ CX := (norm_nonneg _).trans hCX
    calc ‖l * X‖ * τ * ‖Y * r‖ ≤ CX * τ * DY :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCX hτ) hDY (norm_nonneg _) (by positivity)
      _ = τ * (CX * DY) := by ring
  have m₀ := t.c₀_mem_derivs κ
  have m₁ := t.c₁_mem_derivs κ
  have m₂ := t.c₂_mem_derivs κ
  have n₀ := s.c₀_mem_derivs κ
  have n₁ := s.c₁_mem_derivs κ
  have n₂ := s.c₂_mem_derivs κ
  set d := (Fintype.card ι : ℝ)
  have hK : starConst d = (2 + d ^ 2) ^ 2 := rfl
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.traceNorm (l * (t.c₀ κ * s.c₀ κ) * r) ≤ _
    exact pair m₀ n₀ ht.c₀ hs.c₀
  · rw [star_c₁_eq]
    simp only [Matrix.mul_add, Matrix.add_mul]
    have b₁ := traceNorm_sandwich_bidiff₁_le (κ := κ) (l := l) (r := r) hθ
      (f := t.c₀) (g := s.c₀) fun a b ↦ pair (t.pderiv_c₀_mem_derivs κ a)
        (s.pderiv_c₀_mem_derivs κ b) (ht.c₀' a) (hs.c₀' b)
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    refine (add_le_add (Matrix.traceNorm_add_le _ _) b₁).trans ?_
    refine (add_le_add (add_le_add (pair m₀ n₁ ht.c₀ hs.c₁) (pair m₁ n₀ ht.c₁ hs.c₀))
      le_rfl).trans ?_
    rw [hK]
    have hX : 0 ≤ τ * (C * D * F) := by positivity
    nlinarith [mul_nonneg hd hX]
  · rw [star_c₂_eq]
    simp only [Matrix.mul_add, Matrix.add_mul]
    have b₁ := traceNorm_sandwich_bidiff₁_le (κ := κ) (l := l) (r := r) hθ
      (f := t.c₀) (g := s.c₁) fun a b ↦ pair (t.pderiv_c₀_mem_derivs κ a)
        (s.pderiv_c₁_mem_derivs κ b) (ht.c₀' a) (hs.c₁' b)
    have b₁' := traceNorm_sandwich_bidiff₁_le (κ := κ) (l := l) (r := r) hθ
      (f := t.c₁) (g := s.c₀) fun a b ↦ pair (t.pderiv_c₁_mem_derivs κ a)
        (s.pderiv_c₀_mem_derivs κ b) (ht.c₁' a) (hs.c₀' b)
    have b₂ := traceNorm_sandwich_bidiff₂_le (κ := κ) (l := l) (r := r) hθ
      (f := t.c₀) (g := s.c₀) fun a b c e ↦ pair (t.pderiv_pderiv_c₀_mem_derivs κ a c)
        (s.pderiv_pderiv_c₀_mem_derivs κ b e) (ht.c₀'' a c) (hs.c₀'' b e)
    have tri (x₁ x₂ x₃ x₄ x₅ x₆ : Matrix n n ℂ) :
        Matrix.traceNorm (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) ≤ Matrix.traceNorm x₁ +
          Matrix.traceNorm x₂ + Matrix.traceNorm x₃ + Matrix.traceNorm x₄ +
          Matrix.traceNorm x₅ + Matrix.traceNorm x₆ := by
      have h1 := Matrix.traceNorm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆
      have h2 := Matrix.traceNorm_add_le (x₁ + x₂ + x₃ + x₄) x₅
      have h3 := Matrix.traceNorm_add_le (x₁ + x₂ + x₃) x₄
      have h4 := Matrix.traceNorm_add_le (x₁ + x₂) x₃
      have h5 := Matrix.traceNorm_add_le x₁ x₂
      linarith
    refine (tri _ _ _ _ _ _).trans ?_
    have p₀ := pair m₀ n₂ ht.c₀ hs.c₂
    have p₁ := pair m₁ n₁ ht.c₁ hs.c₁
    have p₂ := pair m₂ n₀ ht.c₂ hs.c₀
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add p₀ p₁) p₂) b₁) b₁')
      b₂).trans ?_
    rw [hK]
    have hX : 0 ≤ τ * (C * D * F ^ 2) := by positivity
    have e : τ * (C * (D * F ^ 2)) + τ * (C * F * (D * F)) + τ * (C * F ^ 2 * D) +
        d ^ 2 * F * (τ * (C * (D * F))) + d ^ 2 * F * (τ * (C * F * D)) +
        d ^ 4 * F ^ 2 * (τ * (C * D)) = (3 + 2 * d ^ 2 + d ^ 4) * (τ * (C * D * F ^ 2)) := by
      ring
    rw [e]
    have : (3 + 2 * d ^ 2 + d ^ 4) * (τ * (C * D * F ^ 2)) ≤
        (2 + d ^ 2) ^ 2 * (τ * (C * D * F ^ 2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    linarith

/-- A jet **factors on the right through `P`**: `t_j P = t_j`. -/
def Jet.IsRightProj (P : Matrix n n ℂ) (t : Jet ι (Matrix n n ℂ)) : Prop :=
  (∀ κ, t.c₀ κ * P = t.c₀ κ) ∧ (∀ κ, t.c₁ κ * P = t.c₁ κ) ∧ ∀ κ, t.c₂ κ * P = t.c₂ κ

/-- A jet **factors on the left through `P`**: `P t_j = t_j`. -/
def Jet.IsLeftProj (P : Matrix n n ℂ) (t : Jet ι (Matrix n n ℂ)) : Prop :=
  (∀ κ, P * t.c₀ κ = t.c₀ κ) ∧ (∀ κ, P * t.c₁ κ = t.c₁ κ) ∧ ∀ κ, P * t.c₂ κ = t.c₂ κ

theorem Jet.IsRightProj.mem_derivs {P : Matrix n n ℂ} {t : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (h : t.IsRightProj P) (κ : ι → ℝ) : ∀ X ∈ t.derivs κ, X * P = X := by
  have d₀ (a : ι) (κ : ι → ℝ) := pderiv_mul_const_eq ht.1 h.1 a κ
  have d₁ (a : ι) (κ : ι → ℝ) := pderiv_mul_const_eq ht.2.1 h.2.1 a κ
  have d₂ (a c : ι) (κ : ι → ℝ) :=
    pderiv_mul_const_eq (contDiff_pderiv ht.1 a) (d₀ a) c κ
  intro X hX
  simp only [Jet.derivs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hX
  rcases hX with (((rfl | rfl | rfl) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨⟨a, c⟩, rfl⟩
  · exact h.1 κ
  · exact h.2.1 κ
  · exact h.2.2 κ
  · exact d₀ a κ
  · exact d₁ a κ
  · exact d₂ a c κ

theorem Jet.IsLeftProj.mem_derivs {P : Matrix n n ℂ} {t : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (h : t.IsLeftProj P) (κ : ι → ℝ) : ∀ X ∈ t.derivs κ, P * X = X := by
  have d₀ (a : ι) (κ : ι → ℝ) := pderiv_const_mul_eq ht.1 h.1 a κ
  have d₁ (a : ι) (κ : ι → ℝ) := pderiv_const_mul_eq ht.2.1 h.2.1 a κ
  have d₂ (a c : ι) (κ : ι → ℝ) :=
    pderiv_const_mul_eq (contDiff_pderiv ht.1 a) (d₀ a) c κ
  intro X hX
  simp only [Jet.derivs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hX
  rcases hX with (((rfl | rfl | rfl) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨⟨a, c⟩, rfl⟩
  · exact h.1 κ
  · exact h.2.1 κ
  · exact h.2.2 κ
  · exact d₀ a κ
  · exact d₁ a κ
  · exact d₂ a c κ

/-- **A truncated product factors on the right through `P` when its right factor does.** -/
theorem Jet.IsRightProj.star {P : Matrix n n ℂ} {t s : Jet ι (Matrix n n ℂ)} (hs : s.Smooth)
    (h : s.IsRightProj P) : (star θ t s).IsRightProj P := by
  have d₀ (a : ι) (κ : ι → ℝ) := pderiv_mul_const_eq hs.1 h.1 a κ
  have d₁ (a : ι) (κ : ι → ℝ) := pderiv_mul_const_eq hs.2.1 h.2.1 a κ
  have d₂ (a c : ι) (κ : ι → ℝ) :=
    pderiv_mul_const_eq (contDiff_pderiv hs.1 a) (d₀ a) c κ
  refine ⟨fun κ ↦ ?_, fun κ ↦ ?_, fun κ ↦ ?_⟩ <;>
    simp only [MagneticSymbol.star, Matrix.add_mul, Matrix.sub_mul, Finset.sum_mul,
      Matrix.smul_mul, Matrix.mul_assoc, h.1 κ, h.2.1 κ, h.2.2 κ, d₀, d₁, d₂]

/-- **A truncated product factors on the left through `P` when its left factor does.** -/
theorem Jet.IsLeftProj.star {P : Matrix n n ℂ} {t s : Jet ι (Matrix n n ℂ)} (ht : t.Smooth)
    (h : t.IsLeftProj P) : (star θ t s).IsLeftProj P := by
  have d₀ (a : ι) (κ : ι → ℝ) := pderiv_const_mul_eq ht.1 h.1 a κ
  have d₁ (a : ι) (κ : ι → ℝ) := pderiv_const_mul_eq ht.2.1 h.2.1 a κ
  have d₂ (a c : ι) (κ : ι → ℝ) :=
    pderiv_const_mul_eq (contDiff_pderiv ht.1 a) (d₀ a) c κ
  refine ⟨fun κ ↦ ?_, fun κ ↦ ?_, fun κ ↦ ?_⟩ <;>
    simp only [MagneticSymbol.star, Matrix.mul_add, Matrix.mul_sub, Finset.mul_sum,
      Matrix.mul_smul, ← Matrix.mul_assoc, h.1 κ, h.2.1 κ, h.2.2 κ, d₀, d₁, d₂]

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Weakening, constants and differences -/

section Weaken

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {l r a b : (ι → ℝ) → A} {N : ℕ}
  {C D F : ℝ} {Y Z : (ι → ℝ) → A}

omit [Fintype ι] in
/-- **Weakening a two-sided bound** by multipliers of norm at most one:
`‖(a l) Y (r b)‖ ≤ ‖a‖ ‖l Y r‖ ‖b‖ ≤ C`. -/
theorem SandwichBound.mul_left_right (ha : ∀ κ, ‖a κ‖ ≤ 1) (hb : ∀ κ, ‖b κ‖ ≤ 1)
    (h : SandwichBound l r N C Y) :
    SandwichBound (fun κ ↦ a κ * l κ) (fun κ ↦ r κ * b κ) N C Y := by
  have key (Z : (ι → ℝ) → A) (κ : ι → ℝ) (hZ : ‖l κ * Z κ * r κ‖ ≤ C) :
      ‖a κ * l κ * Z κ * (r κ * b κ)‖ ≤ C := by
    have hC : 0 ≤ C := (norm_nonneg _).trans hZ
    calc ‖a κ * l κ * Z κ * (r κ * b κ)‖ = ‖a κ * (l κ * Z κ * r κ) * b κ‖ := by
          simp only [mul_assoc]
      _ ≤ ‖a κ‖ * ‖l κ * Z κ * r κ‖ * ‖b κ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * C * 1 := by
          gcongr
          · exact ha κ
          · exact hb κ
      _ = C := by ring
  induction N generalizing Y with
  | zero => exact fun κ ↦ key Y κ (h κ)
  | succ N ih => exact ⟨fun κ ↦ key Y κ (h.1 κ), fun a' ↦ ih (h.2 a')⟩

omit [Fintype ι] in
theorem Jet.SandwichBounded.mul_left_right (ha : ∀ κ, ‖a κ‖ ≤ 1) (hb : ∀ κ, ‖b κ‖ ≤ 1)
    {t : Jet ι A} (h : t.SandwichBounded l r F C) :
    t.SandwichBounded (fun κ ↦ a κ * l κ) (fun κ ↦ r κ * b κ) F C :=
  ⟨h.1.mul_left_right ha hb, h.2.1.mul_left_right ha hb, h.2.2.mul_left_right ha hb⟩

omit [Fintype ι] in
theorem Jet.SandwichBounded.congr_weights {l' r' : (ι → ℝ) → A} (hl : ∀ κ, l κ = l' κ)
    (hr : ∀ κ, r κ = r' κ) {t : Jet ι A} (h : t.SandwichBounded l r F C) :
    t.SandwichBounded l' r' F C := by
  rw [show l = l' from funext hl, show r = r' from funext hr] at h
  exact h

theorem SandwichBound.sub (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (h₁ : SandwichBound l r N C Y) (h₂ : SandwichBound l r N D Z) :
    SandwichBound l r N (C + D) fun κ ↦ Y κ - Z κ := by
  have e : (fun κ ↦ Y κ - Z κ) = fun κ ↦ Y κ + -Z κ := funext fun κ ↦ sub_eq_add_neg _ _
  rw [e]
  exact SandwichBound.add hY (by fun_prop) h₁ (h₂.neg hZ)

theorem Jet.SandwichBounded.sub {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth)
    (h₁ : t.SandwichBounded l r F C) (h₂ : s.SandwichBounded l r F D) :
    (t - s).SandwichBounded l r F (C + D) := by
  refine ⟨SandwichBound.sub ht.1 hs.1 h₁.1 h₂.1, ?_, ?_⟩
  · rw [add_mul]
    exact SandwichBound.sub ht.2.1 hs.2.1 h₁.2.1 h₂.2.1
  · rw [add_mul]
    exact SandwichBound.sub ht.2.2 hs.2.2 h₁.2.2 h₂.2.2

/-- The constant jet `P`, of degree zero. -/
def Jet.const (P : A) : Jet ι A :=
  ⟨fun _ ↦ P, fun _ ↦ 0, fun _ ↦ 0⟩

omit [DecidableEq ι] in
theorem Jet.smooth_const (P : A) : (Jet.const P : Jet ι A).Smooth :=
  ⟨contDiff_const, contDiff_const, contDiff_const⟩

omit [Fintype ι] in
/-- **A constant jet is bounded** by the supremum of `‖l P r‖`. -/
theorem Jet.sandwichBounded_const [Finite ι] (hF : 0 ≤ F) {P : A} (hP : ∀ κ, ‖l κ * P * r κ‖ ≤ C) :
    (Jet.const P : Jet ι A).SandwichBounded l r F C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hP 0)
  have z (M : ℝ) (hM : 0 ≤ M) : ∀ κ, ‖l κ * (0 : A) * r κ‖ ≤ M := fun κ ↦ by simpa using hM
  have d0 : ∀ a : ι, pderiv a (fun _ : ι → ℝ ↦ P) = fun _ ↦ (0 : A) := fun a ↦
    pderiv_const_fun P a
  have d1 : ∀ a : ι, pderiv a (fun _ : ι → ℝ ↦ (0 : A)) = fun _ ↦ (0 : A) := fun a ↦
    pderiv_const_fun 0 a
  refine ⟨⟨hP, fun a ↦ ?_⟩, ⟨z _ (by positivity), fun a ↦ ?_⟩, z _ (by positivity)⟩
  · change SandwichBound l r 1 C (pderiv a fun _ ↦ P)
    rw [d0]
    exact ⟨z _ hC, fun c ↦ by rw [d1]; exact z _ hC⟩
  · change SandwichBound l r 0 (C * F) (pderiv a fun _ ↦ (0 : A))
    rw [d1]
    exact z _ (by positivity)

end Weaken

/-! ### From two-sided bounds to pointwise bounds -/

section Pointwise

variable {n : Type*} [Fintype n] [DecidableEq n] {F C : ℝ}

open scoped Matrix.Norms.L2Operator

omit [Fintype ι] in
theorem Jet.SandwichBounded.leftBounds {l : (ι → ℝ) → Matrix n n ℂ} {t : Jet ι (Matrix n n ℂ)}
    (h : t.SandwichBounded l (fun _ ↦ 1) F C) (κ : ι → ℝ) : LeftBounds (l κ) t κ F C := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨?_, fun a ↦ ?_, fun a c ↦ ?_, ?_, fun a ↦ ?_, ?_⟩
  · simpa using h₀.1 κ
  · simpa using (h₀.2 a).1 κ
  · simpa using (h₀.2 a).2 c κ
  · simpa using h₁.1 κ
  · simpa using h₁.2 a κ
  · simpa using h₂ κ

omit [Fintype ι] in
theorem Jet.SandwichBounded.rightBounds {r : (ι → ℝ) → Matrix n n ℂ} {t : Jet ι (Matrix n n ℂ)}
    (h : t.SandwichBounded (fun _ ↦ 1) r F C) (κ : ι → ℝ) : RightBounds (r κ) t κ F C := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨?_, fun a ↦ ?_, fun a c ↦ ?_, ?_, fun a ↦ ?_, ?_⟩
  · simpa using h₀.1 κ
  · simpa using (h₀.2 a).1 κ
  · simpa using (h₀.2 a).2 c κ
  · simpa using h₁.1 κ
  · simpa using h₁.2 a κ
  · simpa using h₂ κ

end Pointwise

/-! ### The averaging regulator -/

section Averaging

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (θ : ι → ι → ℝ)

/-- **The Green function of the gauge fixing** `G' = (D† ⋆ D + Q'† ⋆ Q' + (1 - p))⁻¹_⋆`
([CA] (representation-covariance-1); T. Bałaban, CMP 99 (1985), 389, (3.24) at `a = 1`): `D` the
gauge map (the lattice gradient), `Q'` the averaging of gauge parameters, `p` the identity of the
space of gauge parameters, padded by `1 - p` to be invertible on the whole fibre. -/
noncomputable def landauGreen (D Dd Q' Q'd : Jet ι A) (p : A) : Jet ι A :=
  starInv θ (star θ Dd D + star θ Q'd Q' + Jet.const (1 - p))

/-- **The mass of the Landau gauge** `M' = (Q' ⋆ G' ⋆ G' ⋆ Q'† + (1 - p'))⁻¹_⋆`, `p'` the
identity of the coarse gauge parameters ([CA] (representation-covariance-1)). -/
noncomputable def landauMass (G' Q' Q'd : Jet ι A) (p' : A) : Jet ι A :=
  starInv θ (star θ (star θ (star θ Q' G') G') Q'd + Jet.const (1 - p'))

/-- **The averaging regulator** `W = Q† ⋆ Q - D ⋆ (1 - R) ⋆ D†`, `1 - R = G' Q'† M' Q' G'` the
complement of the Landau projection ([CA] Definition (admissible infrared families) (iii),
Bałaban's infrared term `W_B`): written `U ⋆ V` with `U = D ⋆ G' ⋆ Q'†` and
`V = M' ⋆ Q' ⋆ G' ⋆ D†`. -/
noncomputable def averagingRegulator (Q Qd D Dd Q' Q'd : Jet ι A) (p p' : A) : Jet ι A :=
  star θ Qd Q - star θ (star θ (star θ D (landauGreen θ D Dd Q' Q'd p)) Q'd)
    (star θ (star θ (star θ (landauMass θ (landauGreen θ D Dd Q' Q'd p) Q' Q'd p') Q')
      (landauGreen θ D Dd Q' Q'd p)) Dd)

end Averaging

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Admissibility of the averaging regulator -/

section Admissible

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ} {F : ℝ}

/-- The constant `C_v` of the averaging regulator: from the bounds `C_Q` of the averagings, `C_D`
of the gauge map and the lower bounds `γ'` of `D† D + Q'† Q'` (with weight `1 + D† D`) and `γ₄`
of `Q' G'² Q'†`, through the bounds `C_{G'}`, `C_{M'}` of `G'` and `M'`. -/
noncomputable def averagingConst (d CQ CD γ' γ₄ : ℝ) : ℝ :=
  starConst d * (CQ * CQ) + starConst d * (starConst d * (starConst d *
    (CD * invConst d γ'⁻¹ (starConst d * (CD * CD) + starConst d * (CQ * CQ) + 1)) * CQ) *
    (starConst d * (starConst d * (starConst d * (invConst d γ₄⁻¹ (starConst d * (starConst d *
      (starConst d * (CQ * invConst d γ'⁻¹ (starConst d * (CD * CD) + starConst d * (CQ * CQ) +
        1)) * invConst d γ'⁻¹ (starConst d * (CD * CD) + starConst d * (CQ * CQ) + 1)) * CQ) + 1)
      * CQ) * invConst d γ'⁻¹ (starConst d * (CD * CD) + starConst d * (CQ * CQ) + 1)) * CD)))

theorem one_le_starConst {d : ℝ} : 1 ≤ starConst d := by
  rw [starConst]
  nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]

/-- **The averaging regulator is admissible** ([CA] Proposition regulator-admissible (i)).
Let `|θ| ≤ F`, `J⁻¹ = Ji` with `‖J⁻¹‖ ≤ 1` (the weight `J² = 1 + H⁽⁰⁾` on the fields) and
`J_s⁻¹ = Jsi` with `‖J_s⁻¹‖ ≤ 1`, `J_s` Hermitian (the weight `J_s² = 1 + D† D` on the gauge
parameters). Suppose:
* the averagings `Q`, `Q†`, `Q'`, `Q'†` are bounded by `C_Q` ([CA] Lemma uniform-majorant);
* the gauge map obeys `‖J⁻¹ ∂ D‖, ‖∂ D† J⁻¹‖, ‖∂ D J_s⁻¹‖, ‖J_s⁻¹ ∂ D†‖ ≤ C_D`;
* `D† D + Q'† Q' + (1 - p) ≥ γ' J_s²` (Poincaré on the unit cubes);
* `Q' G'² Q'† + (1 - p') ≥ γ₄` (T. Bałaban, CMP 95 (1984), 17, (1.42)–(1.45));
* `H₀ + W₀ ≥ γ₀ J²` (CMP 95, Proposition 1.1, (1.89)–(1.90));
* `Q† = Q† p_k` and `Q'† = Q'† p'` factor through the coarse fibres.
Then `W = Q† Q - D (1 - R) D†` is admissible in the natural norm with constants
`(γ₀, C_v, (‖p_k‖₁ + ‖p'‖₁) C_v)`, `C_v = averagingConst d C_Q C_D γ' γ₄`: the constants depend only
on `d`, the input constants and the ranks of the coarse projections, not on the fibre. -/
theorem isNatAdmissible_averagingRegulator (hθ : ∀ a b, |θ a b| ≤ F) (hF : 0 ≤ F)
    {J Ji Js Jsi : (ι → ℝ) → Matrix n n ℂ} (hJi : ∀ κ, ‖Ji κ‖ ≤ 1) (hJic : Continuous Ji)
    (hJs : ∀ κ, Js κ * Jsi κ = 1) (hJs' : ∀ κ, Jsi κ * Js κ = 1)
    (hJsh : ∀ κ, (Js κ).IsHermitian) (hJsi : ∀ κ, ‖Jsi κ‖ ≤ 1)
    {H Q Qd D Dd Q' Q'd : Jet ι (Matrix n n ℂ)} (hQs : Q.Smooth) (hQds : Qd.Smooth)
    (hDs : D.Smooth) (hDds : Dd.Smooth) (hQ's : Q'.Smooth) (hQ'ds : Q'd.Smooth)
    {p p' pk : Matrix n n ℂ} (hp : ‖1 - p‖ ≤ 1) (hp' : ‖1 - p'‖ ≤ 1)
    {CQ CD γ' γ₄ : ℝ} (hγ' : 0 < γ') (hγ₄ : 0 < γ₄)
    (hQ : Q.SandwichBounded 1 1 F CQ) (hQd : Qd.SandwichBounded 1 1 F CQ)
    (hQ' : Q'.SandwichBounded 1 1 F CQ) (hQ'd : Q'd.SandwichBounded 1 1 F CQ)
    (hD : D.SandwichBounded Ji 1 F CD) (hDd : Dd.SandwichBounded 1 Ji F CD)
    (hDJ : D.SandwichBounded 1 Jsi F CD) (hDdJ : Dd.SandwichBounded Jsi 1 F CD)
    (hG' : ∀ κ (v : n → ℂ), γ' * RCLike.re (Star.star (Js κ *ᵥ v) ⬝ᵥ (Js κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ
        ((star θ Dd D + star θ Q'd Q' + Jet.const (1 - p)).c₀ κ *ᵥ v)))
    (hM' : ∀ κ (v : n → ℂ), γ₄ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star θ (star θ (star θ Q' (landauGreen θ D Dd Q' Q'd p))
        (landauGreen θ D Dd Q' Q'd p)) Q'd + Jet.const (1 - p')).c₀ κ *ᵥ v)))
    {γ₀ : ℝ}
    (hcoer : ∀ κ (v : n → ℂ), γ₀ * RCLike.re (Star.star (J κ *ᵥ v) ⬝ᵥ (J κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ
        ((H.c₀ κ + (averagingRegulator θ Q Qd D Dd Q' Q'd p p').c₀ κ) *ᵥ v)))
    (hpk : Qd.IsRightProj pk) (hp'd : Q'd.IsRightProj p') :
    IsNatAdmissible J Ji F γ₀ (averagingConst (Fintype.card ι) CQ CD γ' γ₄)
      ((Matrix.traceNorm pk + Matrix.traceNorm p') *
        averagingConst (Fintype.card ι) CQ CD γ' γ₄) H
      (averagingRegulator θ Q Qd D Dd Q' Q'd p p') := by
  set d := (Fintype.card ι : ℝ)
  set K := starConst d
  have hK : 1 ≤ K := one_le_starConst
  have one1 : ∀ κ : ι → ℝ, (fun _ ↦ (1 : Matrix n n ℂ)) κ * (fun _ ↦ (1 : Matrix n n ℂ)) κ = 1 :=
    fun _ ↦ mul_one 1
  have hone : ∀ κ : ι → ℝ, ‖(fun _ ↦ (1 : Matrix n n ℂ)) κ‖ ≤ 1 := fun _ ↦
    Matrix.l2_opNorm_one_le
  -- weakened averagings
  have hQdJ : Qd.SandwichBounded Ji (fun _ ↦ 1) F CQ :=
    (hQd.mul_left_right hJi hone).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  have hQJ : Q.SandwichBounded (fun _ ↦ 1) Ji F CQ :=
    (hQ.mul_left_right hone hJi).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  have hQ'dJ : Q'd.SandwichBounded Jsi (fun _ ↦ 1) F CQ :=
    (hQ'd.mul_left_right hJsi hone).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  have hQ'J : Q'.SandwichBounded (fun _ ↦ 1) Jsi F CQ :=
    (hQ'.mul_left_right hone hJsi).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  -- the operator inverted for `G'`
  set a' := star θ Dd D + star θ Q'd Q' + Jet.const (1 - p) with ha'_def
  have ha's : a'.Smooth :=
    ((hDds.star hDs).add (hQ'ds.star hQ's)).add (Jet.smooth_const _)
  set Ca' := K * (CD * CD) + K * (CQ * CQ) + 1
  have ha'b : a'.SandwichBounded Jsi Jsi F Ca' := by
    refine (((Jet.SandwichBounded.star one1 hF hθ hDds hDs hDdJ hDJ).add (hDds.star hDs)
      (hQ'ds.star hQ's) (Jet.SandwichBounded.star one1 hF hθ hQ'ds hQ's hQ'dJ hQ'J)).add
      ((hDds.star hDs).add (hQ'ds.star hQ's)) (Jet.smooth_const _)
      (Jet.sandwichBounded_const hF fun κ ↦ ?_))
    calc ‖Jsi κ * (1 - p) * Jsi κ‖ ≤ ‖Jsi κ‖ * ‖1 - p‖ * ‖Jsi κ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr <;> simp_all
      _ = 1 := by ring
  have ha'u (κ : ι → ℝ) : IsUnit (a'.c₀ κ) :=
    Matrix.isUnit_of_mul_re_dotProduct_mulVec_le ⟨⟨Js κ, Jsi κ, hJs κ, hJs' κ⟩, rfl⟩ hγ'
      (hG' κ)
  have ha'i : SandwichBound Js Js 0 γ'⁻¹ (invC₀ a') := fun κ ↦
    Matrix.norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le (hJsh κ) hγ' (hG' κ)
  set G' := landauGreen θ D Dd Q' Q'd p with hG'_def
  have hG's : G'.Smooth := ha's.starInv ha'u
  set CG := invConst d γ'⁻¹ Ca'
  have hG'b : G'.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F CG :=
    ((Jet.SandwichBounded.starInv hJs hJs' hF hθ ha's ha'u ha'i ha'b).mul_left_right hJsi
      hJsi).congr_weights (fun κ ↦ hJs' κ) (fun κ ↦ hJs κ)
  -- the operator inverted for `M'`
  set b := star θ (star θ (star θ Q' G') G') Q'd + Jet.const (1 - p') with hb_def
  have hbs : b.Smooth := (((hQ's.star hG's).star hG's).star hQ'ds).add (Jet.smooth_const _)
  set Cb := K * (K * (K * (CQ * CG) * CG) * CQ) + 1
  have hbb : b.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F Cb := by
    refine (Jet.SandwichBounded.star one1 hF hθ ((hQ's.star hG's).star hG's) hQ'ds
      (Jet.SandwichBounded.star one1 hF hθ (hQ's.star hG's) hG's
        (Jet.SandwichBounded.star one1 hF hθ hQ's hG's hQ' hG'b) hG'b) hQ'd).add
      (((hQ's.star hG's).star hG's).star hQ'ds) (Jet.smooth_const _)
      (Jet.sandwichBounded_const hF fun κ ↦ ?_)
    simpa using hp'
  have hbu (κ : ι → ℝ) : IsUnit (b.c₀ κ) :=
    Matrix.isUnit_of_mul_re_dotProduct_le hγ₄ (hM' κ)
  have hbi : SandwichBound (fun _ ↦ (1 : Matrix n n ℂ)) (fun _ ↦ 1) 0 γ₄⁻¹ (invC₀ b) :=
    fun κ ↦ by
      simpa [invC₀] using Matrix.norm_ringInverse_le_of_mul_re_dotProduct_le hγ₄ (hM' κ)
  set M' := landauMass θ G' Q' Q'd p' with hM'_def
  have hM's : M'.Smooth := hbs.starInv hbu
  set CM := invConst d γ₄⁻¹ Cb
  have hM'b : M'.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F CM :=
    Jet.SandwichBounded.starInv one1 one1 hF hθ hbs hbu hbi hbb
  -- the two factors of `D (1 - R) D†`
  set U := star θ (star θ D G') Q'd
  set V := star θ (star θ (star θ M' Q') G') Dd
  have hUs : U.Smooth := (hDs.star hG's).star hQ'ds
  have hVs : V.Smooth := ((hM's.star hQ's).star hG's).star hDds
  set CU := K * (K * (CD * CG) * CQ)
  set CV := K * (K * (K * (CM * CQ) * CG) * CD)
  have hUb : U.SandwichBounded Ji (fun _ ↦ 1) F CU :=
    Jet.SandwichBounded.star one1 hF hθ (hDs.star hG's) hQ'ds
      (Jet.SandwichBounded.star one1 hF hθ hDs hG's hD hG'b) hQ'd
  have hVb : V.SandwichBounded (fun _ ↦ 1) Ji F CV :=
    Jet.SandwichBounded.star one1 hF hθ ((hM's.star hQ's).star hG's) hDds
      (Jet.SandwichBounded.star one1 hF hθ (hM's.star hQ's) hG's
        (Jet.SandwichBounded.star one1 hF hθ hM's hQ's hM'b hQ') hG'b) hDd
  have hW : averagingRegulator θ Q Qd D Dd Q' Q'd p p' = star θ Qd Q - star θ U V := rfl
  have hQQ := Jet.SandwichBounded.star one1 hF hθ hQds hQs hQdJ hQJ
  have hUV := Jet.SandwichBounded.star one1 hF hθ hUs hVs hUb hVb
  have hWb : (star θ Qd Q - star θ U V).SandwichBounded Ji Ji F (K * (CQ * CQ) + K * (CU * CV)) :=
    hQQ.sub (hQds.star hQs) (hUs.star hVs) hUV
  have hCv : averagingConst d CQ CD γ' γ₄ = K * (CQ * CQ) + K * (CU * CV) := rfl
  -- (a3)
  have hU' : U.IsRightProj p' := Jet.IsRightProj.star hQ'ds hp'd
  have hPQ (κ : ι → ℝ) : ∀ X ∈ Qd.derivs κ, ∀ Y ∈ Q.derivs κ, X * Y = X * pk * Y :=
    fun X hX Y _ ↦ by rw [hpk.mem_derivs hQds κ X hX]
  have hPU (κ : ι → ℝ) : ∀ X ∈ U.derivs κ, ∀ Y ∈ V.derivs κ, X * Y = X * p' * Y :=
    fun X hX Y _ ↦ by rw [hU'.mem_derivs hUs κ X hX]
  have tQ (κ : ι → ℝ) := traceNorm_sandwich_star_le hθ hF (hPQ κ) (hQdJ.leftBounds κ)
    (hQJ.rightBounds κ)
  have tU (κ : ι → ℝ) := traceNorm_sandwich_star_le hθ hF (hPU κ) (hUb.leftBounds κ)
    (hVb.rightBounds κ)
  set τk := Matrix.traceNorm pk
  set τ' := Matrix.traceNorm p'
  have hτk : 0 ≤ τk := Matrix.traceNorm_nonneg _
  have hτ' : 0 ≤ τ' := Matrix.traceNorm_nonneg _
  have hCQ : 0 ≤ CQ := hQ.1.nonneg
  have hCU : 0 ≤ CU := hUb.1.nonneg
  have hCV : 0 ≤ CV := hVb.1.nonneg
  have split (κ : ι → ℝ) (X Y : Matrix n n ℂ) :
      Matrix.traceNorm (Ji κ * (X - Y) * Ji κ) ≤
        Matrix.traceNorm (Ji κ * X * Ji κ) + Matrix.traceNorm (Ji κ * Y * Ji κ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact Matrix.traceNorm_sub_le _ _
  have fin (G : ℝ) (hG : 0 ≤ G) (κ : ι → ℝ) {x y : ℝ} (hx : x ≤ τk * K * (CQ * CQ * G))
      (hy : y ≤ τ' * K * (CU * CV * G)) :
      x + y ≤ (τk + τ') * (K * (CQ * CQ) + K * (CU * CV)) * G := by
    have h1 : 0 ≤ τk * K * (CU * CV * G) := by positivity
    have h2 : 0 ≤ τ' * K * (CQ * CQ * G) := by positivity
    nlinarith
  have cont (j : Fin 3) (Y : (ι → ℝ) → Matrix n n ℂ) (hY : ContDiff ℝ ∞ Y) :
      Continuous fun κ ↦ Matrix.traceNorm (Ji κ * Y κ * Ji κ) :=
    Matrix.continuous_traceNorm ((hJic.mul hY.continuous).mul hJic)
  rw [hW]
  refine
    { coercive := fun κ v ↦ ?_
      bounded := ?_
      traceNorm_c₀ := ?_
      traceNorm_c₁ := ?_
      traceNorm_c₂ := ?_ }
  · exact hcoer κ v
  · rw [hCv]
    exact hWb
  · rw [hCv]
    refine average_brillouinZone_le (cont 0 _ ((hQds.star hQs).sub (hUs.star hVs)).1)
      fun κ ↦ (split κ _ _).trans ?_
    have up (τ X : ℝ) (hτ : 0 ≤ τ) (hX : 0 ≤ X) : τ * X ≤ τ * K * (X * 1) := by
      rw [mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX hK) hτ
    have := fin 1 zero_le_one κ (x := Matrix.traceNorm (Ji κ * (star θ Qd Q).c₀ κ * Ji κ))
      (y := Matrix.traceNorm (Ji κ * (star θ U V).c₀ κ * Ji κ))
      ((tQ κ).1.trans (up _ _ hτk (mul_nonneg hCQ hCQ)))
      ((tU κ).1.trans (up _ _ hτ' (mul_nonneg hCU hCV)))
    simpa using this
  · rw [hCv]
    refine average_brillouinZone_le (cont 1 _ ((hQds.star hQs).sub (hUs.star hVs)).2.1)
      fun κ ↦ (split κ _ _).trans ?_
    have := fin F hF κ (x := Matrix.traceNorm (Ji κ * (star θ Qd Q).c₁ κ * Ji κ))
      (y := Matrix.traceNorm (Ji κ * (star θ U V).c₁ κ * Ji κ))
      ((tQ κ).2.1.trans_eq (by ring)) ((tU κ).2.1.trans_eq (by ring))
    linarith
  · rw [hCv]
    refine average_brillouinZone_le (cont 2 _ ((hQds.star hQs).sub (hUs.star hVs)).2.2)
      fun κ ↦ (split κ _ _).trans ?_
    have := fin (F ^ 2) (sq_nonneg F) κ (x := Matrix.traceNorm (Ji κ * (star θ Qd Q).c₂ κ * Ji κ))
      (y := Matrix.traceNorm (Ji κ * (star θ U V).c₂ κ * Ji κ))
      ((tQ κ).2.2.trans_eq (by ring)) ((tU κ).2.2.trans_eq (by ring))
    linarith

end Admissible

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The block-mass term -/

section BlockMass

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ} {F : ℝ}

/-- The constant of the block-mass term: `C_S = ½ ‖p‖₁ K⁵ C_Mb C_Q² C_G² C_H`, `K = starConst d`,
`C_G = invConst d γ₀⁻¹ (C_H + C_v)` the bound of the propagator and `C_Mb` that of
`Mb = (Q G Q† + (1 - p))⁻¹`. -/
noncomputable def blockMassConst (d CH Cv CQ γ₀ γ₇ τ : ℝ) : ℝ :=
  1 / 2 * τ * starConst d * invConst d γ₇⁻¹ (starConst d * (starConst d *
    (CQ * invConst d γ₀⁻¹ (CH + Cv)) * CQ) + 1) * (starConst d * (starConst d * (starConst d *
      (starConst d * (CQ * invConst d γ₀⁻¹ (CH + Cv)) * CH) * invConst d γ₀⁻¹ (CH + Cv)) * CQ))

/-- **The block-mass term is bounded** ([CA] Proposition regulator-admissible (ii)). Let `W` be
admissible in the natural norm for `H` (for instance the averaging regulator), `G = (H + W)⁻¹_⋆`,
`H` and `O` bounded between `J⁻¹` and `J⁻¹` by `C_H` and `C_H h`, the averaging `Q` bounded by
`C_Q` with `Q = p Q` on the coarse fibre `p`, and `Q G Q† + (1 - p) ≥ γ₇` (T. Bałaban, CMP 95
(1984), 17, (1.99)–(1.101)). Then with `Mb = (Q G Q† + (1 - p))⁻¹_⋆`,
`|½ Tr_□ (Mb ⋆ Q G O G Q†)₂| ≤ C_S h F²`, `C_S = blockMassConst d C_H C_v C_Q γ₀ γ₇ ‖p‖₁`,
independent of the fibre. -/
theorem norm_blockMassTrace_le (hθ : ∀ a b, |θ a b| ≤ F) (hF : 0 ≤ F)
    {J Ji : (ι → ℝ) → Matrix n n ℂ} (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1)
    (hJh : ∀ κ, (J κ).IsHermitian) {H O W Q Qd : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth)
    (hOs : O.Smooth) (hWs : W.Smooth) (hQs : Q.Smooth) (hQds : Qd.Smooth) {pk : Matrix n n ℂ}
    (hpk : ‖1 - pk‖ ≤ 1) {γ₀ Cv C₁ CH h CQ γ₇ : ℝ} (hγ₀ : 0 < γ₀) (hγ₇ : 0 < γ₇)
    (hW : IsNatAdmissible J Ji F γ₀ Cv C₁ H W) (hH : H.SandwichBounded Ji Ji F CH)
    (hO : O.SandwichBounded Ji Ji F (CH * h)) (hQJ : Q.SandwichBounded (fun _ ↦ 1) Ji F CQ)
    (hQdJ : Qd.SandwichBounded Ji (fun _ ↦ 1) F CQ)
    (h7 : ∀ κ (v : n → ℂ), γ₇ * RCLike.re (Star.star v ⬝ᵥ v) ≤ RCLike.re (Star.star v ⬝ᵥ
      ((star θ (star θ Q (starInv θ (H + W))) Qd + Jet.const (1 - pk)).c₀ κ *ᵥ v)))
    (hQp : Q.IsLeftProj pk) :
    ‖(1 / 2 : ℂ) * traceCell (star θ
        (starInv θ (star θ (star θ Q (starInv θ (H + W))) Qd + Jet.const (1 - pk)))
        (star θ (star θ (star θ (star θ Q (starInv θ (H + W))) O) (starInv θ (H + W))) Qd)).c₂‖ ≤
      blockMassConst (Fintype.card ι) CH Cv CQ γ₀ γ₇ (Matrix.traceNorm pk) * h * F ^ 2 := by
  set d := (Fintype.card ι : ℝ)
  set K := starConst d
  have one1 : ∀ κ : ι → ℝ, (fun _ ↦ (1 : Matrix n n ℂ)) κ * (fun _ ↦ (1 : Matrix n n ℂ)) κ = 1 :=
    fun _ ↦ mul_one 1
  obtain ⟨hu, hi⟩ := hW.isUnit_and_sandwichBound hJ hJ' hJh hγ₀
  have has : (H + W).Smooth := hHs.add hWs
  set G := starInv θ (H + W)
  have hGs : G.Smooth := has.starInv hu
  set CG := invConst d γ₀⁻¹ (CH + Cv)
  have hGb : G.SandwichBounded J J F CG :=
    Jet.SandwichBounded.starInv hJ hJ' hF hθ has hu hi (hH.add hHs hWs hW.bounded)
  -- `Q G Q†` and `Mb`
  have hQG := Jet.SandwichBounded.star hJ' hF hθ hQs hGs hQJ hGb
  have hQGs : (star θ Q G).Smooth := hQs.star hGs
  set b := star θ (star θ Q G) Qd + Jet.const (1 - pk)
  have hbs : b.Smooth := (hQGs.star hQds).add (Jet.smooth_const _)
  set Cb := K * (K * (CQ * CG) * CQ) + 1
  have hbb : b.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F Cb :=
    (Jet.SandwichBounded.star hJ hF hθ hQGs hQds hQG hQdJ).add (hQGs.star hQds)
      (Jet.smooth_const _) (Jet.sandwichBounded_const hF fun κ ↦ by simpa using hpk)
  have hbu (κ : ι → ℝ) : IsUnit (b.c₀ κ) := Matrix.isUnit_of_mul_re_dotProduct_le hγ₇ (h7 κ)
  have hbi : SandwichBound (fun _ ↦ (1 : Matrix n n ℂ)) (fun _ ↦ 1) 0 γ₇⁻¹ (invC₀ b) :=
    fun κ ↦ by
      simpa [invC₀] using Matrix.norm_ringInverse_le_of_mul_re_dotProduct_le hγ₇ (h7 κ)
  set Mb := starInv θ b
  have hMbs : Mb.Smooth := hbs.starInv hbu
  set CMb := invConst d γ₇⁻¹ Cb
  have hMbb : Mb.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F CMb :=
    Jet.SandwichBounded.starInv one1 one1 hF hθ hbs hbu hbi hbb
  -- `Z = Q G O G Q†`
  set Z := star θ (star θ (star θ (star θ Q G) O) G) Qd
  have hZs : Z.Smooth := (((hQGs.star hOs).star hGs).star hQds)
  set CZ := K * (K * (K * (K * (CQ * CG) * (CH * h)) * CG) * CQ)
  have hZb : Z.SandwichBounded (fun _ ↦ 1) (fun _ ↦ 1) F CZ :=
    Jet.SandwichBounded.star hJ hF hθ ((hQGs.star hOs).star hGs) hQds
      (Jet.SandwichBounded.star hJ' hF hθ (hQGs.star hOs) hGs
        (Jet.SandwichBounded.star hJ hF hθ hQGs hOs hQG hO) hGb) hQdJ
  have hZp : Z.IsLeftProj pk :=
    Jet.IsLeftProj.star (((hQs.star hGs).star hOs).star hGs)
      (Jet.IsLeftProj.star ((hQs.star hGs).star hOs) (Jet.IsLeftProj.star (hQs.star hGs)
        (Jet.IsLeftProj.star hQs hQp)))
  have hP (κ : ι → ℝ) : ∀ X ∈ Mb.derivs κ, ∀ Y ∈ Z.derivs κ, X * Y = X * pk * Y :=
    fun X _ Y hY ↦ by rw [Matrix.mul_assoc X pk Y, hZp.mem_derivs hZs κ Y hY]
  have t (κ : ι → ℝ) := (traceNorm_sandwich_star_le (l := 1) (r := 1) hθ hF (hP κ)
    (hMbb.leftBounds κ) (hZb.rightBounds κ)).2.2
  have htr (κ : ι → ℝ) : ‖((star θ Mb Z).c₂ κ).trace‖ ≤
      Matrix.traceNorm pk * K * (CMb * CZ * F ^ 2) := by
    refine (Matrix.norm_trace_le_traceNorm _).trans ?_
    simpa using t κ
  have hc := norm_traceCell_le htr
  rw [norm_mul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  calc 1 / 2 * ‖traceCell (star θ Mb Z).c₂‖
      ≤ 1 / 2 * (Matrix.traceNorm pk * K * (CMb * CZ * F ^ 2)) := by gcongr
    _ = blockMassConst d CH Cv CQ γ₀ γ₇ (Matrix.traceNorm pk) * h * F ^ 2 := by
        simp only [blockMassConst, CZ, CMb, Cb, CG, K]
        ring

end BlockMass

end MagneticSymbol
