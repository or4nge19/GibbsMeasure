/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticMoment
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ImproperIntegralsAsymptotics

/-!
# The large-mass asymptotics of the quartic moment

For a Clifford family `γ` in three dimensions with a chirality and a **Clifford vertex field**
`cliffordField γ x κ = ∑_μ x(κ)_μ γ_μ` with continuous coefficients and
`WeightedIntegrable (cliffordField γ x) 31`:

* the quartic moment vanishes at infinite mass
  (`ContinuousLinearMap.IsCliffordFamily.tendsto_quarticMoment`, dominated convergence with
  `‖chain_M‖ ≤ ∏ ‖X‖ M^{-n}`, `IsCliffordFamily.norm_diracChainOpen_le_inv`);
* the loop coefficient of the conserved legs is the quartic form of `κ_i ⊗ x(κ_i)`
  (`IsCliffordFamily.loopCoeff_conservedLegsOf_cliffordField`) and is integrable
  (`IsCliffordFamily.integrable_loopCoeff_cliffordField`);
* **for `M ≥ 1`, `|G(M) - M⁻⁵ ∫ Φ / 30| ≤ C M⁻⁷ / 42`** with the explicit constant
  `C = loopExpansionConst F · weightedNorm X 31` (`IsCliffordFamily.norm_quarticMoment_sub_le`),
  by integrating the expansion of the mass derivative from `M` to infinity
  (`norm_add_le_of_hasDerivAt_of_tendsto_zero`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.4 (integration from `M` to infinity).

## Searches

Mathlib `d13f23b7` has `tendsto_integral_filter_of_dominated_convergence`; the carrier's
`DiracQuarticMoment` gives the derivative expansion.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℂ F] in
theorem IsCliffordFamily.norm_diracChainOpen_le_inv (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (L : List (V × (F →L[ℂ] F))) (v : V) :
    ‖diracChainOpen γ M L v‖ ≤ (L.map fun p ↦ ‖p.2‖).prod * M⁻¹ ^ L.length := by
  induction L generalizing v with
  | nil =>
    simp only [diracChainOpen, List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul]
    exact norm_id_le
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have hP : 0 ≤ (L.map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    calc ‖diracSymbol γ M v * X * diracChainOpen γ M L (v - κ)‖
        ≤ ‖diracSymbol γ M v‖ * ‖X‖ * ‖diracChainOpen γ M L (v - κ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ M⁻¹ * ‖X‖ * ((L.map fun p ↦ ‖p.2‖).prod * M⁻¹ ^ L.length) := by
          gcongr
          · exact hγ.norm_diracSymbol_le hM v
          · exact ih _
      _ = _ := by simp only [List.map_cons, List.prod_cons, List.length_cons]; ring

/-- **The quartic moment vanishes at infinite mass.** -/
theorem IsCliffordFamily.tendsto_quarticMoment (hγ : IsCliffordFamily γ) {X : V → F →L[ℂ] F}
    (hXc : Continuous X) (hX : WeightedIntegrable X 4) :
    Tendsto (fun M ↦ quarticMoment γ M X) atTop (𝓝 0) := by
  have hs : ∀ M : ℝ, 1 ≤ M → ∀ u : V, ‖diracSymbol γ M u‖ ≤ 2 * (1 + ‖u‖)⁻¹ := by
    intro M hM u
    have h := hγ.norm_diracSymbol_le_of_le one_pos hM u
    simpa using h
  have hlim : (0 : ℂ) = ∫ _p : V × (V × V × V), (0 : ℂ) := by simp
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (loopWeight F X 2 4) ?_ ?_
    (integrable_loopWeight X 2 (by norm_num) hX) ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (continuous_clmTrace_diracChainOpen (one_pos.trans_le hM).ne' hXc).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with M hM
    refine Eventually.of_forall fun p ↦ ?_
    have hn := norms_ofFn_conservedLegsOf X p.2
    have h := norm_clmTrace_diracChainOpen_le (γ := γ) (hs M hM) X p hn.1 hn.2.le
    rwa [length_ofFn_conservedLegsOf] at h
  · refine Eventually.of_forall fun p ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set P := ∏ l, ‖X (conservedLegs p.2 l)‖
    have hb : ∀ᶠ M in atTop, ‖clmTrace F (diracChainOpen γ M
        (List.ofFn (conservedLegsOf X p.2)) p.1)‖ ≤ Module.finrank ℂ F * (P * M⁻¹ ^ 4) := by
      filter_upwards [eventually_gt_atTop 0] with M hM
      refine (norm_trace_le_finrank_mul _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have h := hγ.norm_diracChainOpen_le_inv hM (List.ofFn (conservedLegsOf X p.2)) p.1
      rwa [(norms_ofFn_conservedLegsOf X p.2).2, length_ofFn_conservedLegsOf] at h
    have hz : Tendsto (fun M : ℝ ↦ (Module.finrank ℂ F : ℝ) * (P * M⁻¹ ^ 4)) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 4).const_mul P |>.const_mul
        (Module.finrank ℂ F : ℝ)
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun M ↦ norm_nonneg _) hb hz

/-- The vertex field `κ ↦ ∑_μ x(κ)_μ γ_μ` of continuous coefficients. -/
noncomputable def cliffordField (γ : Fin 3 → F →L[ℂ] F) (x : V → Fin 3 → ℂ) (κ : V) :
    F →L[ℂ] F :=
  ∑ μ, x κ μ • γ μ

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem cliffordField_mem_span (x : V → Fin 3 → ℂ) (κ : V) :
    cliffordField γ x κ ∈ Submodule.span ℂ (Set.range γ) :=
  Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem continuous_cliffordField {x : V → Fin 3 → ℂ} (hx : Continuous x) :
    Continuous (cliffordField γ x) := by
  unfold cliffordField
  exact continuous_finsetSum _ fun μ _ ↦ ((continuous_apply μ).comp hx).smul continuous_const

theorem IsCliffordFamily.loopCoeff_conservedLegsOf_cliffordField (hγ : IsCliffordFamily γ)
    (x : V → Fin 3 → ℂ) (z : V × V × V) :
    loopCoeff γ (conservedLegsOf (cliffordField γ x) z) = quarticForm γ fun i ↦
      Matrix.of fun ν μ ↦ (conservedLegs z i ν : ℂ) * x (conservedLegs z i) μ :=
  hγ.loopCoeff_eq_quarticForm (by norm_num) (fun i ↦ conservedLegs z i)
    (fun i μ ↦ x (conservedLegs z i) μ)

theorem IsCliffordFamily.integrable_loopCoeff_cliffordField (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    {x : V → Fin 3 → ℂ} (hx : Continuous x) (hX : WeightedIntegrable (cliffordField γ x) 31) :
    Integrable fun z ↦ loopCoeff γ (conservedLegsOf (cliffordField γ x) z) := by
  set X := cliffordField γ x
  have hXc : Continuous X := continuous_cliffordField hx
  have hX5 : WeightedIntegrable X 5 := hX.mono_pow hXc (by norm_num)
  have hL := hγ.integrable_diracLoopSym_conservedLegs hXc hX5 1
  have hmeas : AEStronglyMeasurable fun z ↦ loopCoeff γ (conservedLegsOf X z) := by
    simp_rw [X, hγ.loopCoeff_conservedLegsOf_cliffordField]
    simp_rw [quarticForm_apply]
    refine (continuous_finsetSum _ fun a _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ ?_)).aestronglyMeasurable
    have hκ : Continuous fun z : V × V × V ↦ conservedLegs z i := by
      fin_cases i <;> simp only [conservedLegs] <;> fun_prop
    simp only [Matrix.of_apply]
    exact (Complex.continuous_ofReal.comp ((continuous_apply (a i).1).comp
      (PiLp.continuous_ofLp 2 _ |>.comp hκ))).mul ((continuous_apply (a i).2).comp (hx.comp hκ))
  refine ((hX.const_mul (loopExpansionConst F)).add hL.norm).mono' hmeas
    (Eventually.of_forall fun z ↦ ?_)
  have h := hγ.norm_diracLoopSym_conservedLegs_sub_le hU2 hUγ X
    (fun κ ↦ cliffordField_mem_span x κ) z (t := 1) (by norm_num)
  simp only [Complex.ofReal_one, one_pow, one_mul, mul_one] at h
  have := norm_sub_norm_le (diracLoopSym γ (legsScale 1 (conservedLegsOf X z)))
    (loopCoeff γ (conservedLegsOf X z))
  calc ‖loopCoeff γ (conservedLegsOf X z)‖
      ≤ ‖diracLoopSym γ (legsScale 1 (conservedLegsOf X z)) -
          loopCoeff γ (conservedLegsOf X z)‖ +
        ‖diracLoopSym γ (legsScale 1 (conservedLegsOf X z))‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (loopCoeff γ (conservedLegsOf X z))
          (diracLoopSym γ (legsScale 1 (conservedLegsOf X z))) 0
        rw [sub_zero, sub_zero, norm_sub_rev] at this
        exact this
    _ ≤ _ := by
        simp only [Pi.add_apply]
        exact add_le_add h le_rfl

/-- **The large-mass asymptotics of the quartic moment** of a Clifford vertex field:
for `M ≥ 1`, `|G(M) - M⁻⁵ ∫ Φ / 30| ≤ C M⁻⁷ / 42`. -/
theorem IsCliffordFamily.norm_quarticMoment_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    {x : V → Fin 3 → ℂ} (hx : Continuous x) (hX : WeightedIntegrable (cliffordField γ x) 31)
    {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticMoment γ M (cliffordField γ x) - ((M ^ 5)⁻¹ / 30 : ℝ) •
        ∫ z : V × V × V, loopCoeff γ (conservedLegsOf (cliffordField γ x) z)‖ ≤
      1 / 6 * loopExpansionConst F * weightedNorm (cliffordField γ x) 31 * ((M ^ 7)⁻¹ / 7) := by
  set X := cliffordField γ x
  have hXc : Continuous X := continuous_cliffordField hx
  have hΦ := hγ.integrable_loopCoeff_cliffordField hU2 hUγ hx hX
  set B := ∫ z : V × V × V, loopCoeff γ (conservedLegsOf X z)
  have h := norm_add_le_of_hasDerivAt_of_tendsto_zero (G := fun M ↦ quarticMoment γ M X)
    (G' := fun s ↦ quarticMomentDeriv γ s X) (c := -((1 / 6 : ℝ) • B))
    (K := 1 / 6 * loopExpansionConst F * weightedNorm X 31) one_pos
    (fun s hs ↦ hγ.hasDerivAt_quarticMoment' (one_pos.trans_le hs) hXc
      (hX.mono_pow hXc (by norm_num)))
    (hγ.tendsto_quarticMoment hXc (hX.mono_pow hXc (by norm_num)))
    (fun s hs ↦ by
      have h := hγ.norm_quarticMomentDeriv_add_le hU2 hUγ hXc hX
        (fun κ ↦ cliffordField_mem_span x κ) hΦ hs
      refine le_of_eq_of_le ?_ (h.trans_eq ?_)
      · congr 1
        rw [smul_neg, sub_neg_eq_add, smul_smul, Complex.real_smul, inv_pow]
        push_cast
        ring
      · rw [inv_pow])
    hM
  refine le_of_eq_of_le ?_ h
  congr 1
  rw [smul_neg, smul_smul, sub_eq_add_neg, ← neg_smul]
  rw [neg_smul]
  congr 2
  ring_nf

end ContinuousLinearMap
