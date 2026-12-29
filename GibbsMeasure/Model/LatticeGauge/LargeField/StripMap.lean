/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The one-bond strip map

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-strip-substitution, L44449–44477 and
II-26-83, L44530–44543: the substitution that replaces the completed strip background by the
local one. On one bond it is the map
`Ψ_H(W′) = W′ e^{-iθ(W′)H} e^{iH}` of the group and its logarithmic chart
`f_H(A′) = (1/i) log(e^{iA′} e^{-iθ(e^{iA′})H})` (II-26-68), with
`θ(e^{iA′}) = ϑ_co(|A′|/δ)` (`|A′| < π`), `θ(-1) = 1` in the cutoff case and `θ = 1` in the plain
case. The group is read in the unitary group of a C⋆-algebra `A` (`SU(2)` is the source's group,
inside the unitaries of `Matrix (Fin 2) (Fin 2) ℂ` with the operator norm), the intrinsic
logarithm is the principal argument `Unitary.argSelfAdjoint` (the inverse of
`selfAdjoint.expUnitary` on `‖W - 1‖ < 2`, i.e. off `-1` in `SU(2)`, see `IntrinsicLog`).

* `stripCutoff`: the cutoff `ϑ_co`, `0` on `[0, 4/3]`, `1` on `[5/3, ∞)`, smooth, with values in
  `[0, 1]`: the source fixes one such function (L44449–44451); this is
  `1 - Real.radialTransition (4/3) (5/3)`.
* `stripAngle ϑ δ W`: the cutoff angle `θ` (L44453–44456), `ϑ(‖log W‖/δ)` on `‖W - 1‖ < 2` and
  `1` otherwise; `stripAngle_expUnitary`: `θ(e^{iA′}) = ϑ(‖A′‖/δ)` for `‖A′‖ < π`.
* `stripMap θ H`: `Ψ_H` for a cutoff `θ` on the group (II-26-68): the cutoff case is
  `θ = stripAngle stripCutoff δ`, the plain case `θ = 1`; `stripMap_one` (L44514: "The plain map
  is the identity") and `stripMap_of_eq_one`.
* `stripChart θ H`: `f_H` (II-26-68); `stripMap_expUnitary` ("Right translation by `e^{-iH}`,
  followed by the intrinsic logarithmic chart, gives `f_H`", L44515–44516) and
  `stripChart_stripAngle_of_le` (lem II-26-71: "If `|A′| ≤ 4δ/3`, then `θ(e^{iA′}) = 0` and
  `f_H(A′) = A′`", L44518–44519).
* `stripMapInv θ H`: the inverse `Ψ_H⁻¹`, the unique preimage where it exists
  (`∃! W′, Ψ_H W′ = W`; lem II-26-71 proves bijectivity in both cases, the cutoff case by a
  contraction, L44500–44513: `bijective_stripMap_stripAngle_stripCutoff` in
  `StripMapBijective`), else `W`; `stripMapInv_one`.
* `stripChart_argSelfAdjoint_stripMapInv` (the inverse of (II-26-83) on one bond): for the shift
  `e^{iH} = B Bₗ⁻¹` between two backgrounds `B`, `Bₗ` and a field `W`, the substituted coordinate
  `A′ = log Ψ_H⁻¹(W Bₗ⁻¹)` satisfies `f_H(A′) = log(W B⁻¹)`; `stripMap_expUnitary_stripMapInv_mul`:
  the field is `W = Ψ_H(e^{iA′}) Bₗ` (L45409–45411, L46374–46376).

The bijectivity of `Ψ_H` in the cutoff case under `0 < δ ≤ 1`, `8‖ϑ′_co‖_∞|H| ≤ δ` is
`StripMapBijective` (`bijective_stripMap_stripAngle_stripCutoff`). NOT here (owed): its Haar
Jacobian (eq:strip-bond-jacobian), the smoothness of the inverse and the bound
`||f_H(A′)| - |A′|| ≤ θ|H|` of lem II-26-71 (Divergences row YM3-HIST-GAPS, item 3).
-/

@[expose] public section

open Complex selfAdjoint Unitary
open scoped Real

namespace LatticeGauge.LargeField

/-! ### The cutoff `ϑ_co` -/

/-- **The strip cutoff** `ϑ_co` (YM3_main.tex L44449–44451): a smooth function equal to `0` on
`[0, 4/3]` and to `1` on `[5/3, ∞)`, with values in `[0, 1]`; the source fixes one such function,
this is `1 - Real.radialTransition (4/3) (5/3)` (even on `ℝ`). -/
noncomputable def stripCutoff (s : ℝ) : ℝ :=
  1 - Real.radialTransition (4 / 3) (5 / 3) s

theorem stripCutoff_eq_zero {s : ℝ} (hs : |s| ≤ 4 / 3) : stripCutoff s = 0 := by
  rw [stripCutoff, Real.radialTransition_eq_one (by norm_num) hs, sub_self]

theorem stripCutoff_eq_one {s : ℝ} (hs : 5 / 3 ≤ |s|) : stripCutoff s = 1 := by
  rw [stripCutoff, Real.radialTransition_eq_zero (by norm_num) hs, sub_zero]

theorem stripCutoff_nonneg (s : ℝ) : 0 ≤ stripCutoff s :=
  sub_nonneg.2 (Real.radialTransition_le_one _ _ _)

theorem stripCutoff_le_one (s : ℝ) : stripCutoff s ≤ 1 :=
  sub_le_self _ (Real.radialTransition_nonneg _ _ _)

theorem contDiff_stripCutoff {k : ℕ∞} : ContDiff ℝ k stripCutoff :=
  contDiff_const.sub (Real.contDiff_radialTransition (by norm_num) (by norm_num))

/-! ### The cutoff angle `θ` -/

variable {A : Type*} [CStarAlgebra A]

/-- **The cutoff angle** `θ` of the cutoff case (YM3_main.tex L44453–44456):
`θ(e^{iA′}) = ϑ(|A′|/δ)` for `|A′| < π` and `θ(-1) = 1`, read on the unitaries of a C⋆-algebra:
`ϑ(‖log W‖/δ)` where the intrinsic logarithm is defined (`‖W - 1‖ < 2`, i.e. `W ≠ -1` in
`SU(2)`), and `1` otherwise. -/
noncomputable def stripAngle (ϑ : ℝ → ℝ) (δ : ℝ) (W : unitary A) : ℝ :=
  if ‖(W - 1 : A)‖ < 2 then ϑ (‖argSelfAdjoint W‖ / δ) else 1

/-- `‖e^{iA′} - 1‖ < 2` for `‖A′‖ < π`. -/
theorem norm_expUnitary_sub_one_lt_two {x : selfAdjoint A} (hx : ‖x‖ < π) :
    ‖(expUnitary x - 1 : A)‖ < 2 := by
  nontriviality A
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sq_expUnitary_sub_one hx.le]
  have : -1 < Real.cos ‖x‖ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) le_rfl hx
  linarith

/-- **The cutoff angle in logarithmic coordinates** (L44454): `θ(e^{iA′}) = ϑ(‖A′‖/δ)` for
`‖A′‖ < π`. -/
theorem stripAngle_expUnitary (ϑ : ℝ → ℝ) (δ : ℝ) {x : selfAdjoint A} (hx : ‖x‖ < π) :
    stripAngle ϑ δ (expUnitary x) = ϑ (‖x‖ / δ) := by
  rw [stripAngle, ite_eq_left (norm_expUnitary_sub_one_lt_two hx), argSelfAdjoint_expUnitary hx]

/-- **The cutoff angle off the logarithmic domain** is `1` (L44455: `θ(-1) = 1`). -/
theorem stripAngle_of_two_le (ϑ : ℝ → ℝ) (δ : ℝ) {W : unitary A} (hW : 2 ≤ ‖(W - 1 : A)‖) :
    stripAngle ϑ δ W = 1 := by
  rw [stripAngle, ite_eq_right (not_lt.2 hW)]

/-- The cutoff angle of `ϑ_co` lies in `[0, 1]`. -/
theorem stripAngle_stripCutoff_mem_Icc (δ : ℝ) (W : unitary A) :
    stripAngle stripCutoff δ W ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stripAngle
  split_ifs
  · exact ⟨stripCutoff_nonneg _, stripCutoff_le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- **Below `4δ/3` the cutoff angle vanishes** (L44518): `θ(e^{iA′}) = 0` for `‖A′‖ ≤ 4δ/3`,
`‖A′‖ < π`, `δ > 0`. -/
theorem stripAngle_stripCutoff_expUnitary_of_le {δ : ℝ} (hδ : 0 < δ) {x : selfAdjoint A}
    (hx : ‖x‖ < π) (hxδ : ‖x‖ ≤ 4 * δ / 3) : stripAngle stripCutoff δ (expUnitary x) = 0 := by
  rw [stripAngle_expUnitary _ _ hx]
  refine stripCutoff_eq_zero ?_
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hδ.le), div_le_iff₀ hδ]
  linarith

/-! ### The strip map `Ψ_H` and its chart `f_H` -/

/-- **The strip map** `Ψ_H(W′) = W′ e^{-iθ(W′)H} e^{iH}` (YM3_main.tex (II-26-68), L44461–44462)
for a cutoff `θ` on the group: the cutoff case at `θ = stripAngle stripCutoff δ`, the plain case
at `θ = 1`. -/
noncomputable def stripMap (θ : unitary A → ℝ) (H : selfAdjoint A) (W : unitary A) : unitary A :=
  W * expUnitary (-θ W • H) * expUnitary H

/-- **The logarithmic chart of the strip map** `f_H(A′) = (1/i) log(e^{iA′} e^{-iθ(e^{iA′})H})`
(YM3_main.tex (II-26-68), L44462–44463), the principal argument of the product; it is the
intrinsic logarithm wherever that is defined. -/
noncomputable def stripChart (θ : unitary A → ℝ) (H : selfAdjoint A) (x : selfAdjoint A) :
    selfAdjoint A :=
  argSelfAdjoint (expUnitary x * expUnitary (-θ (expUnitary x) • H))

/-- `e^{-iH} e^{iH} = 1`. -/
theorem expUnitary_neg_mul_expUnitary (H : selfAdjoint A) :
    expUnitary (-H) * expUnitary H = 1 := by
  rw [← (Commute.neg_left (Commute.refl (H : A))).expUnitary_add, neg_add_cancel,
    expUnitary_zero]

/-- **Where the cutoff angle is `1` the strip map is the identity** (L45403: "If `θ(W′) = 1`, the
two products agree"). -/
theorem stripMap_of_eq_one {θ : unitary A → ℝ} (H : selfAdjoint A) {W : unitary A}
    (hθ : θ W = 1) : stripMap θ H W = W := by
  rw [stripMap, hθ, neg_smul, one_smul, mul_assoc, expUnitary_neg_mul_expUnitary, mul_one]

/-- **The plain map is the identity** (YM3_main.tex L44514). -/
theorem stripMap_one (H : selfAdjoint A) : stripMap (fun _ ↦ (1 : ℝ)) H = id :=
  funext fun _ ↦ stripMap_of_eq_one H rfl

/-- **Where the cutoff angle vanishes the strip map is right translation by `e^{iH}`**. -/
theorem stripMap_of_eq_zero {θ : unitary A → ℝ} (H : selfAdjoint A) {W : unitary A}
    (hθ : θ W = 0) : stripMap θ H W = W * expUnitary H := by
  rw [stripMap, hθ, neg_zero, zero_smul, expUnitary_zero, mul_one]

/-- **Right translation by `e^{-iH}` followed by the logarithmic chart gives `f_H`**
(YM3_main.tex L44515–44516): where the intrinsic logarithm of `e^{iA′} e^{-iθH}` is defined,
`Ψ_H(e^{iA′}) = e^{i f_H(A′)} e^{iH}`. -/
theorem stripMap_expUnitary {θ : unitary A → ℝ} (H x : selfAdjoint A)
    (hx : ‖(expUnitary x * expUnitary (-θ (expUnitary x) • H) - 1 : A)‖ < 2) :
    stripMap θ H (expUnitary x) = expUnitary (stripChart θ H x) * expUnitary H := by
  rw [stripChart, expUnitary_argSelfAdjoint hx, stripMap]

/-- **Where the cutoff angle vanishes the chart is the identity**: `f_H(A′) = A′` for
`θ(e^{iA′}) = 0`, `‖A′‖ < π`. -/
theorem stripChart_of_eq_zero {θ : unitary A → ℝ} (H : selfAdjoint A) {x : selfAdjoint A}
    (hx : ‖x‖ < π) (hθ : θ (expUnitary x) = 0) : stripChart θ H x = x := by
  rw [stripChart, hθ, neg_zero, zero_smul, expUnitary_zero, mul_one,
    argSelfAdjoint_expUnitary hx]

/-- **Lemma II-26-71, small fluctuations** (YM3_main.tex L44518–44519): in the cutoff case, if
`‖A′‖ ≤ 4δ/3` (and `‖A′‖ < π`, `δ > 0`), then `θ(e^{iA′}) = 0` and `f_H(A′) = A′`. -/
theorem stripChart_stripAngle_of_le {δ : ℝ} (hδ : 0 < δ) (H : selfAdjoint A) {x : selfAdjoint A}
    (hx : ‖x‖ < π) (hxδ : ‖x‖ ≤ 4 * δ / 3) : stripChart (stripAngle stripCutoff δ) H x = x :=
  stripChart_of_eq_zero H hx (stripAngle_stripCutoff_expUnitary_of_le hδ hx hxδ)

/-! ### The inverse strip map -/

open Classical in
/-- **The inverse strip map** `Ψ_H⁻¹`: the unique preimage `W′` with `Ψ_H(W′) = W`, where it
exists (lem II-26-71 proves that `Ψ_H` is bijective, L44497–44513), and `W` otherwise. -/
noncomputable def stripMapInv (θ : unitary A → ℝ) (H : selfAdjoint A) (W : unitary A) :
    unitary A :=
  if h : ∃! W', stripMap θ H W' = W then h.exists.choose else W

theorem stripMap_stripMapInv {θ : unitary A → ℝ} {H : selfAdjoint A} {W : unitary A}
    (h : ∃! W', stripMap θ H W' = W) : stripMap θ H (stripMapInv θ H W) = W := by
  rw [stripMapInv, dite_eq_left h]
  exact h.exists.choose_spec

/-- **The inverse is the unique preimage**. -/
theorem stripMapInv_eq_of_stripMap_eq {θ : unitary A → ℝ} {H : selfAdjoint A} {W W' : unitary A}
    (h : ∃! W', stripMap θ H W' = W) (hW' : stripMap θ H W' = W) : stripMapInv θ H W = W' :=
  h.unique (stripMap_stripMapInv h) hW'

/-- **For a bijective strip map the inverse is the inverse**. -/
theorem stripMapInv_stripMap {θ : unitary A → ℝ} {H : selfAdjoint A}
    (h : Function.Bijective (stripMap θ H)) (W : unitary A) :
    stripMapInv θ H (stripMap θ H W) = W :=
  stripMapInv_eq_of_stripMap_eq (h.existsUnique _) rfl

/-- **The plain map is bijective** (witness of the domain of `Ψ_H⁻¹`). -/
theorem bijective_stripMap_one (H : selfAdjoint A) :
    Function.Bijective (stripMap (fun _ ↦ (1 : ℝ)) H) := by
  rw [stripMap_one]
  exact Function.bijective_id

/-- **The inverse plain map is the identity**. -/
theorem stripMapInv_one (H : selfAdjoint A) (W : unitary A) :
    stripMapInv (fun _ ↦ (1 : ℝ)) H W = W :=
  stripMapInv_eq_of_stripMap_eq ((bijective_stripMap_one H).existsUnique W)
    (stripMap_of_eq_one H rfl)

/-! ### The inverse substitution on one bond -/

/-- **The field is the strip map of the substituted coordinate** (YM3_main.tex L46374–46376: "the
physical value is `Ψ_b^◇(e^{i g a′(b)}) V^{bg,loc}(b)`"): for a field `W`, a background `Bₗ`, and
`A′ = log Ψ_H⁻¹(W Bₗ⁻¹)` where the preimage is unique and its logarithm defined,
`Ψ_H(e^{iA′}) Bₗ = W`. -/
theorem stripMap_expUnitary_stripMapInv_mul {θ : unitary A → ℝ} {H : selfAdjoint A}
    {W Bl : unitary A} (hW : ∃! W', stripMap θ H W' = W * star Bl)
    (h1 : ‖(stripMapInv θ H (W * star Bl) - 1 : A)‖ < 2) :
    stripMap θ H (expUnitary (argSelfAdjoint (stripMapInv θ H (W * star Bl)))) * Bl = W := by
  rw [expUnitary_argSelfAdjoint h1, stripMap_stripMapInv hW, mul_assoc, star_mul_self,
    mul_one]

/-- **The inverse of the substitution (II-26-83) on one bond**: if `e^{iH} = B Bₗ⁻¹` (the shift
between the backgrounds `B`, `Bₗ`, II-13-30) and `A′ = log Ψ_H⁻¹(W Bₗ⁻¹)` (the preimage unique
and its logarithm defined), then `f_H(A′) = log(W B⁻¹)`: the chart sends the substituted
coordinate to the fluctuation of `W` about `B` (YM3_main.tex (II-26-83), L44538–44542). -/
theorem stripChart_argSelfAdjoint_stripMapInv {θ : unitary A → ℝ} {H : selfAdjoint A}
    {W B Bl : unitary A} (hH : expUnitary H = B * star Bl)
    (hW : ∃! W', stripMap θ H W' = W * star Bl)
    (h1 : ‖(stripMapInv θ H (W * star Bl) - 1 : A)‖ < 2) :
    stripChart θ H (argSelfAdjoint (stripMapInv θ H (W * star Bl))) =
      argSelfAdjoint (W * star B) := by
  set W' := stripMapInv θ H (W * star Bl) with hW'
  have hm := stripMap_stripMapInv hW
  rw [← hW'] at hm
  have key : W' * expUnitary (-θ W' • H) = W * star B := by
    have h2 : W' * expUnitary (-θ W' • H) * expUnitary H * star (expUnitary H) =
        W * star Bl * star (expUnitary H) := by
      rw [stripMap] at hm
      rw [hm]
    rw [mul_assoc (W' * _), mul_star_self, mul_one] at h2
    rw [h2, hH, star_mul, star_star, mul_assoc, ← mul_assoc (star Bl), star_mul_self, one_mul]
  rw [stripChart, expUnitary_argSelfAdjoint h1, key]

end LatticeGauge.LargeField
