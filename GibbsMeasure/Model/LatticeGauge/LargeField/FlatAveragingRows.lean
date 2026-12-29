/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningIterateCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponse
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge

/-!
# The averaging maps of the localized response on the rows

YM3/YM3_main.tex @5d883a6, the averaging maps of Proposition I-87-84 (L26727–26736 and the proof
L26790–26834): `𝒬(A)(c)` is the relative iterate eq:flat-straightened-recursion on the double block
of `c`, starting with `a_0 = ξA` and evaluated at level `n(c)`; `Q = 𝒬'(0)`, `𝖢(A) = 𝒬(A) - QA`.
For a row of positive level with a unitary gauge `u` of its double block in which
`𝐔^u = e^{iξ𝐀_κ}` (eq:regular-piece-potential), "rescale by `ξ_c`, with `η = ξ/ξ_c` and
`Â = ξ_c Ad(u) A`. prop:flat-complex-averaging defines every relative iterate of
`e^{iηÂ} e^{iηξ_c𝐀_κ}`. Pulling back by `u` gives the actual recursion at every point of `𝒰_c`."

Carrier objects: `𝒬` is `rowConstraint` (the map read by the localized maps `localResponseMaps`
through `mean = χ Q` and `meanRemainder = χ 𝖢`, `χ` the indicator of the rows over `Y²`), the
straightened iterate of the bare field from the bare level `K` to the level of the row, on the
tower `towerSize L N (c.1 + (K - c.1))` (the bare torus, read through `castLink`).

* `cast_linkField_apply`, `cast_form_apply`: the transported fields read through `castLink`;
  `real_smul_traceless_eq`; the unitary `Ad` lemmas are YM3-C's (`PivotChartGauge`);
* `rowConstraint_apply`: `𝒬(A)(c)` is the straightened iterate of `ξA` (zero extension
  `innerExtend`) at the bare field;
* `rowFlatInput Ω c u`: the rescaled gauged input `Â = ξ_c Ad(u) A` (data, a linear map);
* `rowConstraint_apply_eq_flat`: at a row whose double block carries a unitary gauge `u` with
  `𝐔^u = e^{iηA'}` (`‖A'‖ < c_av`), for `‖Â‖ < c_av`:
  `𝒬(A)(c) = Ad(u(x_c))⁻¹ 𝒬_k(e^{iηA'}; ηÂ)(c)`, `x_c` the iterated block centre of `c₋`;
* `hasFDerivAt_rowConstraint_apply_flat`: there `Q A (c) = Ad(u(x_c))⁻¹ (Q_k(e^{iηA'}) Â)(c)`, the
  flat linear kernel `Q_k = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)` of prop:flat-complex-averaging (ii);
* `localResponseMaps_mean_apply`, `localResponseMaps_meanRemainder_apply`: the localized maps
  on a row are `χ(c) Q A (c)` and `χ(c) 𝖢(A)(c)`, `Q` the derivative at `0` of the row map.

The gauge datum is the conclusion eq:regular-piece-potential of lem:regular-local-inverse
(L26810–26815), not proved here (owed, lgt Divergences YM3-STEP-PROGRAMME [FLAT-AVERAGING]); the
lemmas taking it are reductions of I-87-84 to it.
-/

@[expose] public section

open NormedSpace Finset

namespace Matrix

variable {I J V : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A kernel entry bound localized to its support**: for a continuous linear map `T` of
`V`-valued fields and its kernel with unit weights, if `‖q z‖ ≤ B` wherever the entry `K(x, z)`
does not vanish, then `‖(T q)(x)‖ ≤ (∑_z ‖K(x, z)‖) B`. -/
theorem norm_apply_le_sum_norm_measuredKernelOfCLM_mul (T : (J → V) →L[ℝ] (I → V))
    (q : J → V) (x : I) {B : ℝ}
    (hq : ∀ z, measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z ≠ 0 → ‖q z‖ ≤ B) :
    ‖T q x‖ ≤ (∑ z, ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z‖) * B := by
  rw [← measuredApply_measuredKernelOfCLM (fun _ ↦ one_ne_zero) T q,
    measuredApply_apply_eq_sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [one_smul]
  by_cases hz : measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z = 0
  · rw [hz, _root_.zero_apply, norm_zero, norm_zero, zero_mul]
  · exact ((measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z).le_opNorm (q z)).trans
      (mul_le_mul_of_nonneg_left (hq z hz) (norm_nonneg _))

end Matrix

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Cast

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- The transport of a link field along `s = t` reads the field at the cast link. -/
theorem cast_linkField_apply {G : Type*} {s t : ℕ} (h : s = t)
    (U : LatticeLink (ι → ZMod s) ι → G) (l : LatticeLink (ι → ZMod t) ι) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → G) h) U l = U (castLink t s l) := by
  subst h
  rw [castLink_self]
  rfl

/-- The transport of a form along `s = t` reads the form at the cast link. -/
theorem cast_form_apply [Fintype n] {s t : ℕ} (h : s = t)
    (a : Form ι n (ι → ZMod s)) (l : LatticeLink (ι → ZMod t) ι) :
    cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) a l = a (castLink t s l) := by
  subst h
  rw [castLink_self]
  rfl

end Cast

section Scalars

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] in
/-- A real multiple of a traceless matrix is its complex multiple by the real number. -/
theorem real_smul_traceless_eq (r : ℝ) (X : tracelessSubmodule n) :
    r • X = (r : ℂ) • X := by
  apply Subtype.ext
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

end Scalars

section Rows

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The averaging map on a row** (YM3 L26727–26731): `𝒬(A)(c)` (`rowConstraint`, `ξ_c` times
the physical constraint) is the straightened iterate eq:flat-straightened-recursion from the bare
level `K` to the level of `c` of `a_0 = ξA` (`A` extended by zero), at the bare field, both read
on the bare torus `towerSize L N (c.1 + (K - c.1))` through `castLink`. -/
theorem rowConstraint_apply (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) :
    rowConstraint L N K Ω U A c =
      straightenedIterate L N c.1 (K - c.1) (fun l ↦ U (castLink _ (towerSize L N K) l))
        (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
          innerExtend n (Pi.single · 1) (Ω 0) A (castLink _ (towerSize L N K) l)) c.2.1 := by
  have hξ : ((levelSpacing L c.1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).ne'
  simp only [rowConstraint, physicalConstraint, smul_smul]
  rw [Complex.ofReal_inv, mul_inv_cancel₀ hξ, one_smul]
  congr 1
  · funext l
    exact cast_linkField_apply (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)) U l
  · funext l
    exact cast_form_apply (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)) _ l

variable (Ω : ℕ → Finset (BareSite ι L N K))

/-- **The rescaled gauged input of a row** `Â = ξ_c Ad(u) A` (YM3 L26818–26819) on the links of
the bare torus `towerSize L N (c.1 + (K - c.1))`: `A` extended by zero (`innerExtend`) and read
through `castLink`, `Ad(u)` at the initial site of each link (data, a linear map). -/
noncomputable def rowFlatInput (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ)) :
    (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →ₗ[ℂ]
      Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) :=
  LinearMap.pi fun l ↦ ((levelSpacing L c.1 : ℝ) : ℂ) •
    (tracelessConj n (u l.site : Matrix n n ℂ) ∘ₗ
      LinearMap.proj (φ := fun _ : LatticeLink (BareSite ι L N K) ι ↦ tracelessSubmodule n)
        (castLink _ (towerSize L N K) l) ∘ₗ innerExtend n (Pi.single · 1) (Ω 0))

theorem rowFlatInput_apply (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (l : LatticeLink (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ι) :
    rowFlatInput Ω c u A l = ((levelSpacing L c.1 : ℝ) : ℂ) •
      tracelessConj n (u l.site : Matrix n n ℂ)
        (innerExtend n (Pi.single · 1) (Ω 0) A (castLink _ (towerSize L N K) l)) :=
  rfl

/-- **Witness**: the rescaled input of `A = 0` vanishes. -/
theorem rowFlatInput_zero (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ)) :
    rowFlatInput Ω c u 0 = 0 :=
  map_zero _

/-- The zero extension does not increase the sup norm. -/
theorem norm_innerExtend_apply_le (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (l : LatticeLink (BareSite ι L N K) ι) :
    ‖innerExtend n (Pi.single · 1) (Ω 0) A l‖ ≤ ‖A‖ := by
  simp only [innerExtend, LinearMap.pi_apply]
  split_ifs with h
  · exact norm_le_pi_norm A _
  · simp

/-- `‖Â‖_∞ ≤ ξ_c ‖A‖_∞` (`Ad(u)` is an isometry, the zero extension does not increase the sup
norm). -/
theorem norm_rowFlatInput_le (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    ‖rowFlatInput Ω c u A‖ ≤ levelSpacing L c.1 * ‖A‖ := by
  have hξ := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (c.1 : ℕ)).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  rw [rowFlatInput_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ,
    norm_tracelessConj_unitary]
  exact mul_le_mul_of_nonneg_left (norm_innerExtend_apply_le Ω A _) hξ

omit [NeZero L] in
/-- `ξ = ξ_c η` with `η = L^{-(K - i)}`, `i ≤ K`. -/
theorem levelSpacing_eq_mul {i : ℕ} (hi : i ≤ K) :
    levelSpacing L K = levelSpacing L i * ((L : ℝ) ^ (K - i))⁻¹ := by
  unfold levelSpacing
  rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hi]

variable [Nonempty n]

/-- **The actual recursion is the pulled-back flat recursion** (reduction of YM3 I-87-84,
L26814–26827, to eq:regular-piece-potential; `#n ≤ 3`, `L ≥ 2`): at a row `c` whose double block
`𝖣(c)` carries a unitary gauge `u` with `𝐔^u = e^{iηA'}` (`η = L^{-(K - c.1)}`,
`‖A'‖_∞ < c_av`), for every `A` with `‖Â‖_∞ < c_av` (`Â = ξ_c Ad(u) A`, `rowFlatInput`):
`𝒬(A)(c) = Ad(u(x_c))⁻¹ 𝒬_k(e^{iηA'}; ηÂ)(c)`, `x_c` the iterated block centre of `c₋`. -/
theorem rowConstraint_apply_eq_flat (hn : Fintype.card n < 4) (hL : 2 ≤ L)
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
    rowConstraint L N K Ω U A c =
      tracelessConj n ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (straightenedIterate L N c.1 (K - c.1)
          (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ (K - c.1))⁻¹ • rowFlatInput Ω c u A) c.2.1) := by
  have hdef := (flatComplexAveraging_iterates L hn hL N c.1 (K - c.1) (K - c.1) le_rfl hA'
    hA).1 c.2.1
  have hcov := straightenedIterate_gaugeTransform (c.1 : ℕ) (K - c.1) (fun y ↦ star (u y)) hdef
  beta_reduce at hcov
  have hη : ((((L : ℝ) ^ (K - c.1))⁻¹ : ℝ) : ℂ) * ((levelSpacing L c.1 : ℝ) : ℂ) =
      ((levelSpacing L K : ℝ) : ℂ) := by
    rw [levelSpacing_eq_mul (Nat.le_of_lt_succ c.1.2)]
    push_cast
    ring
  rw [rowConstraint_apply, ← hcov.2]
  refine (straightenedIterate_congr_field (c.1 : ℕ) (K - c.1) (fun l hl ↦ ?_) fun l _ ↦ ?_).1
  · have e := hloc l hl
    rw [gaugeTransform_apply] at e
    rw [gaugeTransform_apply, ← e]
    simp only [Function.comp_apply, Unitary.star_eq_inv, map_inv]
    group
  · rw [Pi.smul_apply, rowFlatInput_apply, real_smul_traceless_eq, smul_smul, hη, map_smul,
      Unitary.coe_star, tracelessConj_star_tracelessConj]

/-- **`Q = 𝒬'(0)` at a gauged flat row** (reduction of YM3 I-87-84, L26835–26849, to
eq:regular-piece-potential; `#n ≤ 3`, `L ≥ 2`): under the gauge datum of
`rowConstraint_apply_eq_flat`, the row map `A ↦ 𝒬(A)(c)` has at `0` the derivative
`A ↦ Ad(u(x_c))⁻¹ (Q_k(e^{iηA'}) Â)(c)`, `Q_k = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)`
(`straightenedLinearization`, prop:flat-complex-averaging (ii)), `Â = rowFlatInput Ω c u A`. -/
theorem hasFDerivAt_rowConstraint_apply_flat (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l) :
    HasFDerivAt (fun A ↦ rowConstraint L N K Ω U A c)
      ((LinearMap.toContinuousLinearMap (tracelessConj n
          ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ))).comp
        ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N c.1)) ι ↦ tracelessSubmodule n)
            c.2.1).comp
          ((((L : ℝ) ^ (K - c.1))⁻¹ • straightenedLinearization L N c.1 (K - c.1)
            (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))).comp
            (LinearMap.toContinuousLinearMap (rowFlatInput Ω c u))))) 0 := by
  have hG := hasFDerivAt_flatStraightenedIterate_zero L hn hL N c.1 (K - c.1) (K - c.1) le_rfl hA'
  have hG' : HasFDerivAt (fun X : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ↦
      straightenedIterate L N c.1 (K - c.1)
        (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ (K - c.1))⁻¹ • X))
      (((L : ℝ) ^ (K - c.1))⁻¹ • straightenedLinearization L N c.1 (K - c.1)
        (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)))
      (LinearMap.toContinuousLinearMap (rowFlatInput Ω c u) 0) := by
    rw [map_zero]
    exact hG
  have h1 := hG'.comp 0 (LinearMap.toContinuousLinearMap (rowFlatInput Ω c u)).hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N c.1)) ι ↦ tracelessSubmodule n)
    c.2.1).hasFDerivAt.comp 0 h1
  have h3 := (LinearMap.toContinuousLinearMap (tracelessConj n
    ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ))).hasFDerivAt.comp 0 h2
  refine h3.congr_of_eventuallyEq ?_
  have hcont : Continuous fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n ↦
      ‖LinearMap.toContinuousLinearMap (rowFlatInput Ω c u) A‖ :=
    (LinearMap.toContinuousLinearMap (rowFlatInput Ω c u)).continuous.norm
  have hev := hcont.continuousAt (x := 0) |>.eventually_lt continuousAt_const
    (by rw [map_zero, norm_zero]; exact (norm_nonneg _).trans_lt hA')
  filter_upwards [hev] with A hA
  exact rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A hA

omit [Nonempty n] in
/-- **The rows of the bare level are linear** (YM3 L26833–26834, "At level zero … the recursion
is `𝒬(A)(c) = ξA(c)`"): at a row of the carrier level `K` (YM3's `n(c) = 0`) the row map is
differentiable. -/
theorem differentiableAt_rowConstraint_apply_of_eq (U : LatticeLink (BareSite ι L N K) ι →
    (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω)) (hc : (c.1 : ℕ) = K)
    (A₀ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    DifferentiableAt ℂ (fun A ↦ rowConstraint L N K Ω U A c) A₀ := by
  have key : ∀ (k : ℕ), k = 0 →
      ∀ (V : LatticeLink (ι → ZMod (towerSize L N (c.1 + k))) ι → (Matrix n n ℂ)ˣ)
        (F : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →
          Form ι n (ι → ZMod (towerSize L N (c.1 + k)))), DifferentiableAt ℂ F A₀ →
      DifferentiableAt ℂ (fun A ↦ straightenedIterate L N c.1 k V (F A) c.2.1) A₀ := by
    intro k hk V F hF
    subst hk
    exact (differentiableAt_apply c.2.1 _).comp A₀ hF
  have hF : DifferentiableAt ℂ (fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) →
      tracelessSubmodule n ↦ fun l : LatticeLink (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ι ↦
        ((levelSpacing L K : ℝ) : ℂ) •
          innerExtend n (Pi.single · 1) (Ω 0) A (castLink _ (towerSize L N K) l)) A₀ :=
    differentiableAt_pi.2 fun l ↦ by
      have h := (differentiableAt_apply (castLink _ (towerSize L N K) l) _).comp A₀
        (LinearMap.toContinuousLinearMap (innerExtend n (Pi.single · 1) (Ω 0))).differentiableAt
      exact h.const_smul ((levelSpacing L K : ℝ) : ℂ)
  simp only [rowConstraint_apply]
  exact key (K - c.1) (by omega) _ _ hF

/-- **The linear average at a gauged flat row, localized** (reduction of YM3 I-87-84, L26835–26860,
the row sum of I-87-77 at `A = 0`, to eq:regular-piece-potential; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`):
under the gauge datum of `rowConstraint_apply_eq_flat`, if `‖A(b)‖ ≤ β` at the bonds `b` read by
the row (the bare links of `𝖣(c) = 𝖯_c`), then `‖(QA)(c)‖ ≤ 2 ξ_c β` (`‖Q_k‖_row ≤ 2` of
prop:flat-complex-averaging (iii), the input rescaling `ξ_c`). -/
theorem norm_fderiv_rowConstraint_apply_flat_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      ‖innerExtend n (Pi.single · 1) (Ω 0) A (castLink _ (towerSize L N K) l)‖ ≤ β) :
    ‖fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) 0 A‖ ≤ 2 * (levelSpacing L c.1 * β) := by
  have hξ := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (c.1 : ℕ)).le
  rw [(hasFDerivAt_rowConstraint_apply_flat Ω hn hL U c u hA' hloc).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.proj_apply]
  rw [norm_tracelessConj_unitary]
  have hk := (flatComplexAveraging_linearKernels L hn hd hL N c.1 (K - c.1) hA').1 c.2.1
  have h1 := Matrix.norm_apply_le_sum_norm_measuredKernelOfCLM_mul
    ((((L : ℝ) ^ (K - c.1))⁻¹ • straightenedLinearization L N c.1 (K - c.1)
      (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ)
    (rowFlatInput Ω c u A) c.2.1 fun l hl ↦ by
      have hl' : l ∈ determiningLinks L N c.1 (K - c.1) c.2.1 := by
        by_contra hn'
        exact hl (flatComplexAveraging_linearKernel_eq_zero L hn hL N c.1 (K - c.1) hA' hn')
      rw [rowFlatInput_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ,
        norm_tracelessConj_unitary]
      exact mul_le_mul_of_nonneg_left (hβ l hl') hξ
  exact h1.trans (mul_le_mul_of_nonneg_right (hk.trans (min_le_left _ _))
    (mul_nonneg hξ hβ0))

variable (𝔐 t w : ℕ) [NeZero (cubeCount (towerSize L N K) w L K)]

omit [Nonempty n] in
open Classical in
/-- **The linear average of the localized maps on a row** (YM3 L32906–32912, `Q = 𝒬'(0)` on the
rows over `Y²`, zero on the others): `(Q A)(c) = χ(c) 𝒬_c'(0) A`, `χ` the indicator of the rows
over `Y²(𝖸)`, `𝒬_c'(0)` the derivative at `0` of the row map. -/
theorem localResponseMaps_mean_apply (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K)))
    (P : Pair ι n (BareSite ι L N K))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) :
    (localResponseMaps 𝔐 Ω t w Yp P).mean A c =
      (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then (1 : ℂ) else 0) •
        fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 A :=
  rfl

omit [Nonempty n] in
open Classical in
/-- **The nonlinear part of the averages of the localized maps on a row** (YM3 L32906–32912,
`𝖢 = 𝒬 - Q` on the rows over `Y²`, zero on the others):
`𝖢(A)(c) = χ(c) (𝒬(A)(c) - 𝒬_c'(0) A)`. -/
theorem localResponseMaps_meanRemainder_apply
    (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K))) (P : Pair ι n (BareSite ι L N K))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) :
    (localResponseMaps 𝔐 Ω t w Yp P).meanRemainder A c =
      (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then (1 : ℂ) else 0) •
        (rowConstraint L N K Ω P.1 A c - fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 A) :=
  rfl

end Rows

end LatticeGauge.LargeField
