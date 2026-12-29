/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NonlinearResponse

/-!
# The decoupling parameters of the local propagators

`YM3/YM3_main.tex` @5d883a6 (YM3), prop:decoupled-local-propagators (statement L32453–32474,
L32500–32505) and its proof, "The parameters" (L32760–32805) and the component splitting
(L32881–32887), for the parameter sum `O(s) = ∑_{P(ω) ⊆ 𝖸} (∏_{Δ ∈ P(ω)} s_Δ) O_ω`
(`parameterSum`) of an arbitrary family of terms `O_ω` in a complete normed space over `ℂ` and
arbitrary finite sets `P(ω)` of partition cubes:

* `norm_parameterMonomial_le`, `summable_parameterSum`, `norm_parameterSum_le`: if `|s_Δ| ≤ R` on
  `𝖸` and `∑_ω R^{#P(ω)} |O_ω| < ∞`, the series converges absolutely and
  `|O(s)| ≤ ∑_ω R^{#P(ω)} |O_ω|` ("These series converge absolutely … on bounded parameter
  sets", L32469–32470; the parameter bound `|s^ω| ≤ R^{#P(ω)}`, L32789–32794 with
  `R = e^ϰ`);
* `parameterSum_eq_sum_powerset`: for finitely many cubes, "grouping by the finitely many sets
  `P(ω)`" (L32802–32805): `O(s) = ∑_{S ⊆ 𝖸} s^S O_S`, `O_S = ∑_{P(ω) = S} O_ω`;
* `differentiable_parameterSum`: `O(s)` is holomorphic in `s` (L32470–32471);
* `exists_parameterSum_update_eq`: "each parameter has degree at most one", `∂²_{s_Δ} O(s) = 0`
  (L32471–32472): `O(s[Δ ↦ z]) = A + z B`;
* `parameterSum_eq_sum_indicator`: the component splitting `O(s) = ∑_i O(s|_{𝖼_i})`
  (L32500–32503), under the geometric premise that every term whose cubes carry nonzero
  parameters has its cubes in one component (the source's "the hull is connected … `s^ω ≠ 0`
  places its hull in one wall component of `{s ≠ 0}`", L32881–32886) and `P(ω) ≠ ∅`.

The tree terms `O_ω` of the five decoupled propagators are `physicalLiftTerm`,
`physicalLiftOneTerm`, `rowInverseTerm`, `projectedPropagatorTerm`, `projectionTerm`
(`PieceTrees`, `PieceProjection`). NOT here (lgt Divergences YM3-STEP-PROGRAMME
[LOCAL-TREES]): their absolute summability with the weights `R^{#P(ω)}` (the tree bounds
eq:dec-local-row-columns–eq:dec-local-projection and the masses `∑_ω v_{|ω|} ≤ 2`), the bound
`#P(ω) ≤ 8 + 68 D_ω(y, y')/𝗐` and the connectedness of the hulls.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {Ω Δ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The parameter monomial bound** `|s^S| ≤ R^{#S}` for `S ⊆ 𝖸` and `|s_Δ| ≤ R` on `𝖸`
(YM3 L32789–32794). -/
theorem norm_parameterMonomial_le {Y : Set Δ} {s : Δ → ℂ} {R : ℝ} (hs : ∀ c ∈ Y, ‖s c‖ ≤ R)
    {S : Finset Δ} (hS : (↑S : Set Δ) ⊆ Y) : ‖∏ c ∈ S, s c‖ ≤ R ^ S.card := by
  rw [norm_prod, ← prod_const]
  exact prod_le_prod₀ (fun c _ ↦ norm_nonneg _) fun c hc ↦ hs c (hS hc)

variable (P : Ω → Finset Δ) (O : Ω → E)

/-- **Absolute convergence of the parameter sum** (YM3 L32469–32470) on the parameters with
`|s_Δ| ≤ R` on `𝖸`, when `∑_ω R^{#P(ω)} |O_ω| < ∞`. -/
theorem summable_parameterSum {Y : Set Δ} {s : Δ → ℂ} {R : ℝ} (hs : ∀ c ∈ Y, ‖s c‖ ≤ R)
    (hO : Summable fun ω ↦ R ^ (P ω).card * ‖O ω‖) :
    Summable fun ω : {ω // (↑(P ω) : Set Δ) ⊆ Y} ↦ (∏ c ∈ P ω.1, s c) • O ω.1 :=
  Summable.of_norm_bounded (hO.subtype _) fun ω ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_parameterMonomial_le hs ω.2) (norm_nonneg _)

omit [CompleteSpace E] in
/-- **The bound of the parameter sum** `|O(s)| ≤ ∑_ω R^{#P(ω)} |O_ω|` (YM3 L32789–32794; the
same bound holds for every subsum, L32799–32800). -/
theorem norm_parameterSum_le {Y : Set Δ} {s : Δ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ c ∈ Y, ‖s c‖ ≤ R) (hO : Summable fun ω ↦ R ^ (P ω).card * ‖O ω‖) :
    ‖parameterSum P O Y s‖ ≤ ∑' ω, R ^ (P ω).card * ‖O ω‖ := by
  have hb (ω : {ω // (↑(P ω) : Set Δ) ⊆ Y}) :
      ‖(∏ c ∈ P ω.1, s c) • O ω.1‖ ≤ R ^ (P ω.1).card * ‖O ω.1‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_parameterMonomial_le hs ω.2) (norm_nonneg _)
  have hn : Summable fun ω : {ω // (↑(P ω) : Set Δ) ⊆ Y} ↦ ‖(∏ c ∈ P ω.1, s c) • O ω.1‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (hO.subtype _)
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb (hO.subtype _)).trans ?_)
  exact (hO.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun ω _ ↦ mul_nonneg (pow_nonneg hR _) (norm_nonneg _)) (fun _ ↦ le_rfl) hO

section Finite

open Classical in
/-- **The parameter sum is a polynomial in the parameters** (YM3 L32802–32805: "grouping by the
finitely many sets `P(ω)`"): for finitely many cubes and `∑_ω |O_ω| < ∞`,
`O(s) = ∑_{S ⊆ 𝖸} (∏_{Δ ∈ S} s_Δ) O_S`, `O_S = ∑_{P(ω) = S} O_ω`. -/
theorem parameterSum_eq_sum_powerset [Fintype Δ] (hO : Summable fun ω ↦ ‖O ω‖) (Y : Set Δ)
    (s : Δ → ℂ) :
    parameterSum P O Y s = ∑ S ∈ univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y),
      (∏ c ∈ S, s c) • ∑' ω : {ω // P ω = S}, O ω.1 := by
  have hind (S : Finset Δ) : Summable ({ω | P ω = S}.indicator O) := hO.of_norm.indicator _
  have hcoef (S : Finset Δ) : (∏ c ∈ S, s c) • ∑' ω : {ω // P ω = S}, O ω.1 =
      ∑' ω, (∏ c ∈ S, s c) • {ω | P ω = S}.indicator O ω := by
    rw [(hind S).tsum_const_smul]
    exact congrArg _ (tsum_subtype {ω | P ω = S} O)
  have hlhs : parameterSum P O Y s =
      ∑' ω, {ω | (↑(P ω) : Set Δ) ⊆ Y}.indicator (fun ω ↦ (∏ c ∈ P ω, s c) • O ω) ω :=
    tsum_subtype {ω | (↑(P ω) : Set Δ) ⊆ Y} fun ω ↦ (∏ c ∈ P ω, s c) • O ω
  have hsum : ∑' ω, ∑ S ∈ univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y),
      (∏ c ∈ S, s c) • {ω | P ω = S}.indicator O ω =
      ∑ S ∈ univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y),
        ∑' ω, (∏ c ∈ S, s c) • {ω | P ω = S}.indicator O ω :=
    Summable.tsum_finsetSum fun S _ ↦ (hind S).const_smul _
  rw [hlhs, sum_congr rfl fun S _ ↦ hcoef S, ← hsum]
  refine tsum_congr fun ω ↦ ?_
  by_cases hY : (↑(P ω) : Set Δ) ⊆ Y
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (↑(P ω) : Set Δ) ⊆ Y} from hY),
      sum_eq_single_of_mem (P ω) (mem_filter.2 ⟨mem_univ _, hY⟩) fun S _ hS ↦ ?_,
      Set.indicator_of_mem (show ω ∈ {ω' | P ω' = P ω} from rfl)]
    rw [Set.indicator_of_notMem (show ω ∉ {ω | P ω = S} from fun h ↦ hS h.symm), smul_zero]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (↑(P ω) : Set Δ) ⊆ Y} from hY)]
    refine (sum_eq_zero fun S hS ↦ ?_).symm
    have hne : ω ∉ {ω | P ω = S} := fun h ↦ hY (by
      have h' : P ω = S := h
      rw [h']
      exact (mem_filter.1 hS).2)
    rw [Set.indicator_of_notMem hne, smul_zero]

open Classical in
/-- **The parameter sum is holomorphic in the parameters** (YM3 L32470–32471), for finitely many
cubes and `∑_ω |O_ω| < ∞`. -/
theorem differentiable_parameterSum [Finite Δ] (hO : Summable fun ω ↦ ‖O ω‖) (Y : Set Δ) :
    Differentiable ℂ (parameterSum P O Y) := by
  have := Fintype.ofFinite Δ
  have h : parameterSum P O Y = fun s ↦
      ∑ S ∈ univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y),
        (∏ c ∈ S, s c) • ∑' ω : {ω // P ω = S}, O ω.1 :=
    funext (parameterSum_eq_sum_powerset P O hO Y)
  have hmon (S : Finset Δ) : Differentiable ℂ fun s : Δ → ℂ ↦ ∏ c ∈ S, s c := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty]; exact differentiable_const 1
    | insert a S ha ih =>
      simp_rw [prod_insert ha]
      exact (differentiable_apply a).mul ih
  rw [h]
  exact Differentiable.fun_sum fun S _ ↦ (hmon S).smul_const _

open Classical in
/-- **Each parameter has degree at most one** (YM3 L32471–32472, `∂²_{s_Δ} O(s) = 0`): for
finitely many cubes and `∑_ω |O_ω| < ∞`, `O(s[Δ₀ ↦ z]) = A + z B` with `A, B` independent
of `z`. -/
theorem exists_parameterSum_update_eq [Finite Δ] [DecidableEq Δ] (hO : Summable fun ω ↦ ‖O ω‖)
    (Y : Set Δ) (s : Δ → ℂ) (c₀ : Δ) :
    ∃ A B : E, ∀ z : ℂ, parameterSum P O Y (Function.update s c₀ z) = A + z • B := by
  have := Fintype.ofFinite Δ
  refine ⟨∑ S ∈ (univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y)).filter (fun S ↦ c₀ ∉ S),
      (∏ c ∈ S, s c) • ∑' ω : {ω // P ω = S}, O ω.1,
    ∑ S ∈ (univ.filter (fun S : Finset Δ ↦ (↑S : Set Δ) ⊆ Y)).filter (fun S ↦ c₀ ∈ S),
      (∏ c ∈ S.erase c₀, s c) • ∑' ω : {ω // P ω = S}, O ω.1, fun z ↦ ?_⟩
  rw [parameterSum_eq_sum_powerset P O hO,
    ← sum_filter_add_sum_filter_not _ (fun S ↦ c₀ ∈ S), add_comm, smul_sum]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    rw [prod_congr rfl fun c hc ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hc (mem_filter.1 hS).2) z s]
  · refine sum_congr rfl fun S hS ↦ ?_
    rw [← mul_prod_erase S _ (mem_filter.1 hS).2, Function.update_self, smul_smul,
      prod_congr rfl fun c hc ↦ Function.update_of_ne (ne_of_mem_erase hc) z s]

end Finite

open Classical in
/-- **The component splitting** `O(s) = ∑_i O(s|_{𝖼_i})` (YM3 L32500–32503, proof L32881–32887):
for pairwise disjoint sets of cubes `𝖼_i`, `i ∈ I`, nonempty `P(ω)`, and every term inside `𝖸`
whose cubes carry nonzero parameters having its cubes in one `𝖼_i` (the source's connected
hulls, L32881–32886), the parameter sum is the sum of the parameter sums at the restrictions
`s|_{𝖼_i}` extended by zero, when `|s_Δ| ≤ R` on `𝖸` and `∑_ω R^{#P(ω)} |O_ω| < ∞`. -/
theorem parameterSum_eq_sum_indicator {ι' : Type*} (I : Finset ι') (C : ι' → Set Δ)
    (hdisj : (↑I : Set ι').PairwiseDisjoint C) (hP : ∀ ω, (P ω).Nonempty) {Y : Set Δ}
    {s : Δ → ℂ} (hconn : ∀ ω, (↑(P ω) : Set Δ) ⊆ Y → (∀ c ∈ P ω, s c ≠ 0) →
      ∃ i ∈ I, (↑(P ω) : Set Δ) ⊆ C i)
    {R : ℝ} (hs : ∀ c ∈ Y, ‖s c‖ ≤ R) (hO : Summable fun ω ↦ R ^ (P ω).card * ‖O ω‖) :
    parameterSum P O Y s = ∑ i ∈ I, parameterSum P O Y ((C i).indicator s) := by
  have hs' (i : ι') : ∀ c ∈ Y, ‖(C i).indicator s c‖ ≤ R := fun c hc ↦
    (norm_indicator_le_norm_self s c).trans (hs c hc)
  unfold parameterSum
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_parameterSum P O (hs' i) hO]
  refine tsum_congr fun ω ↦ ?_
  by_cases h0 : ∀ c ∈ P ω.1, s c ≠ 0
  · obtain ⟨i₀, hi₀, hsub⟩ := hconn ω.1 ω.2 h0
    rw [sum_eq_single_of_mem i₀ hi₀ fun i hi hne ↦ ?_]
    · rw [prod_congr rfl fun c hc ↦ (Set.indicator_of_mem (hsub hc) s).symm]
    · obtain ⟨c, hc⟩ := hP ω.1
      have hci : c ∉ C i := fun h ↦ Set.disjoint_left.1 (hdisj hi₀ hi hne.symm) (hsub hc) h
      rw [prod_eq_zero hc (Set.indicator_of_notMem hci s), zero_smul]
  · push Not at h0
    obtain ⟨c, hc, hsc⟩ := h0
    rw [prod_eq_zero hc hsc, zero_smul]
    refine (sum_eq_zero fun i _ ↦ ?_).symm
    have hci : (C i).indicator s c = 0 := by
      by_cases hm : c ∈ C i
      · rw [Set.indicator_of_mem hm, hsc]
      · exact Set.indicator_of_notMem hm s
    rw [prod_eq_zero hc hci, zero_smul]

end LatticeGauge.LargeField
