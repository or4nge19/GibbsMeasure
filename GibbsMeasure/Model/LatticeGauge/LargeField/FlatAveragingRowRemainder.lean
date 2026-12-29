/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# The nonlinear part of the averaging maps on the rows

YM3/YM3_main.tex @5d883a6, proof of Proposition I-87-84, L26874–26885: "Put
`A_s = A_2 + s(A_1 - A_2)` and integrate the derivative of `𝖢` along this segment. The second bound
in (I-87-77) yields `|𝖢(A_1)(c) - 𝖢(A_2)(c)| ≤ 6 C_Q ∫_0^1 ξ_c sup_{𝖯_c}|A_s| ds ξ_c sup_{𝖯_c}|A_1 -
A_2|`. For `A_2 = 0` the integral supplies a factor `1/2`; for `sup|A_i| ≤ r` it is at most `Lr`."
The count `6` is the first clause of eq:actual-average-geometry, `#𝖯_c ≤ 6 (ξ_c/ξ)³`; here
`#𝖣_k(c) ≤ 2d L^{dk}` at `d = #ι` (`2d = 6` at `d = 3`).

On the flat tower of prop:flat-complex-averaging (`𝐔 = e^{iηA'}`, `η = L^{-k}`), for the map
`F(X) = 𝒬_k(𝐔; ηX)` and `Q_k(𝐔) = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)`:

* `card_determiningLinks_le`: `#𝖣_k(c) ≤ 2d L^{dk}`;
* `measuredKernelOfCLM_fderiv_eq_zero_of_congr`: the kernel of the derivative of a map of fields
  that reads its input at `x` only on `S` vanishes off `S`;
* `norm_fderiv_flatIterate_sub_apply_le`: `‖((K_Y - Q_k) δ)(c)‖ ≤ 2d C₂ ‖Y‖_∞ ‖δ‖_∞`, from the
  second line of eq:flat-complex-differentiated-kernel (iv) and the count;
* `norm_flatIterate_sub_linear_le`: `‖(F(X) - Q_k X)(c)‖ ≤ d C₂ ‖X‖_∞²` (the integral, factor
  `1/2`);
* `norm_flatIterate_sub_linear_sub_le`: `‖(F - Q_k)(X₁)(c) - (F - Q_k)(X₂)(c)‖ ≤
  2d C₂ r ‖X₁ - X₂‖_∞` for `‖X_i‖_∞ ≤ r < c_av`;
* `norm_rowConstraint_sub_fderiv_flat_le`, `norm_rowConstraint_sub_fderiv_flat_sub_le`: the same
  for `𝖢(A)(c) = 𝒬(A)(c) - (QA)(c)` at a gauged flat row, `X = Â` (reductions of I-87-84 (ii) to
  eq:regular-piece-potential, at the global sup norm of `Â = ξ_c Ad(u) A`).

`C₂` is `flatDerivativeConstant` (the source's `C_var`).
-/

@[expose] public section

open NormedSpace Finset Set

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-- **The kernel of a derivative is supported on the read set**: if a map `F` of fields reads its
input at `x` only on `S`, the entry `x, z` of the kernel of `F'(X)` vanishes for `z ∉ S`. -/
theorem measuredKernelOfCLM_fderiv_eq_zero_of_congr {I J V : Type*} [Finite I] [Finite J]
    [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (F : (J → V) → (I → V)) (X : J → V) {x : I}
    {S : Set J} (hF : ∀ X', (∀ z ∈ S, X' z = X z) → F X' x = F X x) {z : J} (hz : z ∉ S) :
    Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((fderiv ℂ F X).restrictScalars ℝ) x z = 0 := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  refine measuredKernelOfCLM_one_restrictScalars_eq_zero _ fun v ↦ ?_
  by_cases hd : DifferentiableAt ℂ F X
  · have hc := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I ↦ V) x).hasFDerivAt.comp X
      hd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℂ ↦ X + t • (Pi.single z v : J → V)) (Pi.single z v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single z v : J → V)).const_add X
    have h := hc.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hconst : ∀ t : ℂ, F (X + t • (Pi.single z v : J → V)) x = F X x := fun t ↦
      hF _ fun z' hz' ↦ by
        have hne : z' ≠ z := fun h ↦ hz (h ▸ hz')
        simp [hne]
    have h' := h.congr_of_eventuallyEq (f₁ := fun _ ↦ F X x)
      (Filter.Eventually.of_forall fun t ↦ (hconst t).symm)
    exact h'.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- The kernel of a difference is the difference of the kernels. -/
theorem measuredKernelOfCLM_sub {I J V : Type*} [Finite J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : J → ℝ) (S T : (J → V) →L[ℝ] (I → V)) :
    Matrix.measuredKernelOfCLM μ (S - T) =
      Matrix.measuredKernelOfCLM μ S - Matrix.measuredKernelOfCLM μ T := by
  ext x z v
  simp only [Matrix.measuredKernelOfCLM_apply, Matrix.sub_apply, _root_.sub_apply,
    Pi.sub_apply, smul_sub]

/-- `C₂ ≥ 0` (`flatDerivativeConstant`, YM3's `C_var`). -/
theorem flatDerivativeConstant_nonneg (d L : ℕ) [NeZero L] : 0 ≤ flatDerivativeConstant d L := by
  have h : 0 ≤ 48 * straighteningRemainderConstant d L * L := by
    unfold straighteningRemainderConstant
    positivity
  exact h.trans (le_max_left _ _)

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

open Classical in
/-- **The count of the determining links** (YM3 eq:actual-average-geometry, first clause,
`#𝖯_c ≤ 6 (ξ_c/ξ)³`): `𝖣_k(c)` has at most `2d L^{dk}` links, `d = #ι` (their initial sites lie
in the two blocks of `c`). -/
theorem card_determiningLinks_le (m k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ((univ.filter fun l ↦ l ∈ determiningLinks L N m k c).card : ℝ) ≤
      2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * k) := by
  set F₁ := univ.filter fun x : ι → ZMod (towerSize L N (m + k)) ↦
    towerIndex L N (m + k) m x = c.site
  set F₂ := univ.filter fun x : ι → ZMod (towerSize L N (m + k)) ↦
    towerIndex L N (m + k) m x = c.site + Pi.single c.dir 1
  have hsub : (univ.filter fun l ↦ l ∈ determiningLinks L N m k c) ⊆
      ((F₁ ∪ F₂) ×ˢ (univ : Finset ι)).image
        fun p ↦ (⟨p.1, p.2⟩ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) := by
    intro l hl
    obtain ⟨h1, -⟩ := mem_determiningLinks.1 (mem_filter.1 hl).2
    refine mem_image.2 ⟨(l.site, l.dir), mem_product.2 ⟨?_, mem_univ _⟩, rfl⟩
    rcases h1 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have hc1 := card_filter_towerIndex_eq (L := L) (N := N) (K := m + k) (Nat.le_add_right m k)
    c.site
  have hc2 := card_filter_towerIndex_eq (L := L) (N := N) (K := m + k) (Nat.le_add_right m k)
    (c.site + Pi.single c.dir 1)
  rw [Nat.add_sub_cancel_left] at hc1 hc2
  have hcard : (univ.filter fun l ↦ l ∈ determiningLinks L N m k c).card ≤
      (F₁.card + F₂.card) * Fintype.card ι := by
    refine (Finset.card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ (card_union_le _ _)
  calc ((univ.filter fun l ↦ l ∈ determiningLinks L N m k c).card : ℝ)
      ≤ (((F₁.card + F₂.card) * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * k) := by
      push_cast
      rw [hc1, hc2]
      ring

/-- **The derivatives of the flat iterates at `Y` minus `Q_k`, on a row** (YM3 I-87-77 second line
summed over `𝖯_c`, from the second line of eq:flat-complex-differentiated-kernel and the count;
`#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖A'‖_∞, ‖Y‖_∞ < c_av`,
`‖((K_Y - Q_k(𝐔)) δ)(c)‖ ≤ 2d (C₂ ‖Y‖_∞) ‖δ‖_∞`, `K_Y` the native derivative of
`X ↦ 𝒬_k(e^{iηA'}; ηX)` at `Y`. -/
theorem norm_fderiv_flatIterate_sub_apply_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L) (m k : ℕ)
    {A' Y : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hY : ‖Y‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (δ : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    ‖(fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X)) Y δ -
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) δ) c‖ ≤
      2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * ‖Y‖) * ‖δ‖ := by
  classical
  set F := fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
    straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
      (((L : ℝ) ^ k)⁻¹ • X) with hFdef
  set Q := ((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
    (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) with hQdef
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ := by positivity
  set E := ((L : ℝ) ^ k)⁻¹ ^ Fintype.card ι *
    (flatDerivativeConstant (Fintype.card ι) L * ‖Y‖) with hE
  have hD0 : 0 ≤ flatDerivativeConstant (Fintype.card ι) L :=
    (div_nonneg zero_le_four ((norm_nonneg Y).trans hY.le)).trans (le_max_right _ _)
  have hE0 : 0 ≤ E := by positivity
  have hker : ∀ b, Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ F Y - Q).restrictScalars ℝ) c b ≠ 0 → b ∈ determiningLinks L N m k c := by
    intro b hb
    by_contra hb'
    refine hb ?_
    rw [ContinuousLinearMap.restrictScalars_sub, measuredKernelOfCLM_sub, Matrix.sub_apply,
      measuredKernelOfCLM_fderiv_eq_zero_of_congr F Y
        (fun X' hX' ↦ straightenedIterate_congr m k _ fun l hl ↦ by
          simp only [Pi.smul_apply, hX' l hl]) hb',
      flatComplexAveraging_linearKernel_eq_zero L hn hL N m k hA' hb', sub_zero]
  have hentry : ∀ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ F Y - Q).restrictScalars ℝ) c b‖ ≤ E := fun b ↦ by
    rw [ContinuousLinearMap.restrictScalars_sub, measuredKernelOfCLM_sub, Matrix.sub_apply]
    exact flatComplexAveraging_differentiatedKernel_sub L hn hd hL N m k hA' hY c b
  have hsum : ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ F Y - Q).restrictScalars ℝ) c b‖ ≤
      2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * ‖Y‖) := by
    rw [← Finset.sum_filter_of_ne (p := fun b ↦ b ∈ determiningLinks L N m k c)
      fun b _ hb ↦ hker b (norm_ne_zero_iff.1 hb)]
    refine (Finset.sum_le_card_nsmul _ _ E fun b _ ↦ hentry b).trans ?_
    rw [nsmul_eq_mul]
    have hcount := card_determiningLinks_le L m k c
    calc ((univ.filter fun l ↦ l ∈ determiningLinks L N m k c).card : ℝ) * E
        ≤ 2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * k) * E :=
          mul_le_mul_of_nonneg_right hcount hE0
      _ = 2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * ‖Y‖) := by
          rw [hE, inv_pow, ← pow_mul, mul_comm k]
          field_simp
  have h := Matrix.norm_apply_le_sum_norm_measuredKernelOfCLM_mul
    ((fderiv ℂ F Y - Q).restrictScalars ℝ) δ c fun b _ ↦ norm_le_pi_norm δ b
  exact h.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg δ))

/-- On `‖A'‖_∞, ‖Y‖_∞ < c_av` the flat iterates `X ↦ 𝒬_k(e^{iηA'}; ηX)` minus `Q_k` have the
derivative `K_Y - Q_k` at `Y`. -/
theorem hasFDerivAt_flatIterate_sub_linear (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m k : ℕ)
    {A' Y : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hY : ‖Y‖ < flatAveragingRadius (Fintype.card ι) L) :
    HasFDerivAt (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X) -
        (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X)
      (fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X)) Y -
        ((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) Y := by
  have hdef := (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' hY).1
  have hF := (differentiableAt_straightenedIterate m k _ _ hdef).comp Y
    ((differentiableAt_id (𝕜 := ℂ) (x := Y)).const_smul ((L : ℝ) ^ k)⁻¹)
  exact hF.hasFDerivAt.sub (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
    (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).hasFDerivAt

/-- **The quadratic remainder of the flat iterates on a row** (YM3 I-87-84, L26874–26885 at
`A_2 = 0`: "the integral supplies a factor `1/2`"; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for
`‖A'‖_∞, ‖X‖_∞ < c_av`, `‖(𝒬_k(e^{iηA'}; ηX) - Q_k X)(c)‖ ≤ d C₂ ‖X‖_∞²`. -/
theorem norm_flatIterate_sub_linear_le (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L) (m k : ℕ) {A' X : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hX : ‖X‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ‖(straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • X) -
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X) c‖ ≤
      Fintype.card ι * flatDerivativeConstant (Fintype.card ι) L * ‖X‖ ^ 2 := by
  set C := Fintype.card ι * flatDerivativeConstant (Fintype.card ι) L * ‖X‖ ^ 2 with hCdef
  have hD0 : 0 ≤ flatDerivativeConstant (Fintype.card ι) L :=
    (div_nonneg zero_le_four ((norm_nonneg X).trans hX.le)).trans (le_max_right _ _)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • X‖ < flatAveragingRadius (Fintype.card ι) L :=
    fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg X) hs.2).trans_lt hX
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦
      (straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • (s • X)) -
        (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) (s • X)) c)
      ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X)) (s • X) X -
        (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X) c) s := by
    intro s hs
    have h1 := ((hasFDerivAt_flatIterate_sub_linear L hn hL m k hA' (hseg s hs)).restrictScalars
      ℝ).comp_hasDerivAt s ((hasDerivAt_id s).smul_const X)
    refine (hasDerivAt_pi.1 h1 c).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', _root_.sub_apply, one_smul]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (B := fun s ↦ C * (s * s)) (B' := fun s ↦ C * (2 * s))
    (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) ?_
    (fun s ↦ (((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul C).congr_deriv (by
      simp only [id]; ring)) (fun s hs ↦ ?_) (x := 1) ⟨zero_le_one, le_rfl⟩
  · simpa only [one_smul, mul_one, Pi.sub_apply] using key
  · have h0 := (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' (A := 0)
      (by rw [norm_zero]; exact (norm_nonneg X).trans_lt hX)).2
    rw [norm_zero, mul_zero, norm_le_zero_iff] at h0
    simp only [zero_smul, map_zero, sub_zero, mul_zero]
    rw [h0, Pi.zero_apply, norm_zero]
  · have hb := norm_fderiv_flatIterate_sub_apply_le L hn hd hL m k hA' (hseg s ⟨hs.1, hs.2.le⟩) c X
    rw [norm_smul, Real.norm_of_nonneg hs.1] at hb
    calc _ ≤ 2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * (s * ‖X‖)) *
          ‖X‖ := hb
      _ = C * (2 * s) := by rw [hCdef]; ring

/-- **The Lipschitz bound of the flat remainder on a row** (YM3 I-87-84, L26874–26885: "for
`sup|A_i| ≤ r` it is at most `Lr`"; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖A'‖_∞ < c_av` and
`‖X_i‖_∞ ≤ r < c_av`, the map `X ↦ (𝒬_k(e^{iηA'}; ηX) - Q_k X)(c)` changes by at most
`2d C₂ r ‖X₁ - X₂‖_∞`. -/
theorem norm_flatIterate_sub_linear_sub_le (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L) (m k : ℕ) {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L) {r : ℝ}
    (hr : r < flatAveragingRadius (Fintype.card ι) L)
    {X₁ X₂ : Form ι n (ι → ZMod (towerSize L N (m + k)))} (h₁ : ‖X₁‖ ≤ r) (h₂ : ‖X₂‖ ≤ r)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ‖(straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • X₁) -
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X₁) c -
      (straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • X₂) -
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X₂) c‖ ≤
      2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * r) * ‖X₁ - X₂‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg X₁).trans h₁
  have hD0 : 0 ≤ flatDerivativeConstant (Fintype.card ι) L :=
    (div_nonneg zero_le_four (hr0.trans hr.le)).trans (le_max_right _ _)
  have hball : ∀ Y ∈ Metric.closedBall (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) r,
      ‖Y‖ < flatAveragingRadius (Fintype.card ι) L := fun Y hY ↦
    (mem_closedBall_zero_iff.1 hY).trans_lt hr
  have hder : ∀ Y ∈ Metric.closedBall (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) r,
      HasFDerivAt (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        (straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X) -
        (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) X) c)
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
          c).comp (fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
            straightenedIterate L N m k
              (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
              (((L : ℝ) ^ k)⁻¹ • X)) Y -
          ((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
            (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)))) Y := fun Y hY ↦
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
      c).hasFDerivAt.comp Y (hasFDerivAt_flatIterate_sub_linear L hn hL m k hA' (hball Y hY))
  have h := (convex_closedBall (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) r)
    |>.norm_image_sub_le_of_norm_fderiv_le
      (C := 2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * r))
      (fun Y hY ↦ (hder Y hY).differentiableAt)
    (fun Y hY ↦ ?_) (mem_closedBall_zero_iff.2 h₂) (mem_closedBall_zero_iff.2 h₁)
  · exact h
  · rw [(hder Y hY).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ ↦ ?_
    have hb := norm_fderiv_flatIterate_sub_apply_le L hn hd hL m k hA' (hball Y hY) c δ
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hY) hD0) (by positivity))
      (norm_nonneg δ))

section Rows

variable {L} {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))

/-- **The row map is differentiable on the local ball** (YM3 I-87-84, L26821–26827, "`𝒬` is
defined and holomorphic"): under the gauge datum of `rowConstraint_apply_eq_flat`, the row map
`A ↦ 𝒬(A)(c)` is differentiable at every `A` with `‖Â‖_∞ < c_av`. -/
theorem differentiableAt_rowConstraint_apply_flat (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    {A₀ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n}
    (hA₀ : ‖rowFlatInput Ω c u A₀‖ < flatAveragingRadius (Fintype.card ι) L) :
    DifferentiableAt ℂ (fun A ↦ rowConstraint L N K Ω U A c) A₀ := by
  set R := LinearMap.toContinuousLinearMap (rowFlatInput Ω c u)
  have hdef := (flatComplexAveraging_iterates L hn hL N c.1 (K - c.1) (K - c.1) le_rfl hA'
    hA₀).1
  have hF := ((differentiableAt_straightenedIterate (c.1 : ℕ) (K - c.1) _ _ hdef).comp (R A₀)
    ((differentiableAt_id (𝕜 := ℂ) (x := R A₀)).const_smul ((L : ℝ) ^ (K - c.1))⁻¹)).comp A₀
    R.differentiableAt
  have h2 := ((differentiableAt_apply c.2.1 _).comp A₀ hF)
  have h3 := (LinearMap.toContinuousLinearMap (tracelessConj n
    ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ))).differentiableAt.comp A₀ h2
  refine h3.congr_of_eventuallyEq ?_
  have hev := (R.continuous.norm.continuousAt (x := A₀)).eventually_lt continuousAt_const hA₀
  filter_upwards [hev] with A hA
  exact rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A hA

/-- **The quadratic remainder at a gauged flat row** (reduction of YM3 I-87-84 (ii),
`|𝖢(A)|_y ≤ C₂ max|A|²`, L26874–26885, to eq:regular-piece-potential; `#n ≤ 3`, `d = #ι ≤ 3`,
`L ≥ 2`): `‖𝒬(A)(c) - (QA)(c)‖ ≤ d C₂ ‖Â‖_∞²` for `‖Â‖_∞ < c_av`. -/
theorem norm_rowConstraint_sub_fderiv_flat_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (hA : ‖rowFlatInput Ω c u A‖ < flatAveragingRadius (Fintype.card ι) L) :
    ‖rowConstraint L N K Ω U A c - fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) 0 A‖ ≤
      Fintype.card ι * flatDerivativeConstant (Fintype.card ι) L * ‖rowFlatInput Ω c u A‖ ^ 2 := by
  rw [rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A hA,
    (hasFDerivAt_rowConstraint_apply_flat Ω hn hL U c u hA' hloc).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.proj_apply]
  rw [← map_sub (tracelessConj n _), norm_tracelessConj_unitary]
  exact norm_flatIterate_sub_linear_le L hn hd hL (c.1 : ℕ) (K - c.1) hA' hA c.2.1

/-- **The Lipschitz bound of the remainder at a gauged flat row** (reduction of YM3 I-87-84 (ii),
`|𝖢(A_1) - 𝖢(A_2)|_y ≤ 4 C₂ r max|A_1 - A_2|`, L26874–26885, to eq:regular-piece-potential;
`#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖Â_i‖_∞ ≤ r < c_av`,
`‖𝖢(A₁)(c) - 𝖢(A₂)(c)‖ ≤ 2d C₂ r ‖Â₁ - Â₂‖_∞`. -/
theorem norm_rowConstraint_sub_fderiv_flat_sub_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    {r : ℝ} (hr : r < flatAveragingRadius (Fintype.card ι) L)
    (A₁ A₂ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (h₁ : ‖rowFlatInput Ω c u A₁‖ ≤ r) (h₂ : ‖rowFlatInput Ω c u A₂‖ ≤ r) :
    ‖(rowConstraint L N K Ω U A₁ c - fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) 0 A₁) -
      (rowConstraint L N K Ω U A₂ c - fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) 0 A₂)‖ ≤
      2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * r) *
        ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ := by
  rw [rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A₁ (h₁.trans_lt hr),
    rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A₂ (h₂.trans_lt hr),
    (hasFDerivAt_rowConstraint_apply_flat Ω hn hL U c u hA' hloc).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.proj_apply]
  rw [← map_sub (tracelessConj n _), ← map_sub (tracelessConj n _), ← map_sub (tracelessConj n _),
    norm_tracelessConj_unitary]
  exact norm_flatIterate_sub_linear_sub_le L hn hd hL (c.1 : ℕ) (K - c.1) hA' hr h₁ h₂ c.2.1

end Rows

end LatticeGauge.LargeField
