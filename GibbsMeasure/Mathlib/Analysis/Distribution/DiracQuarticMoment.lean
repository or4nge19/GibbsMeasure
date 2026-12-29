/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoopMass
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoopFieldStrength
public import GibbsMeasure.Mathlib.MeasureTheory.Group.LoopCoordinates
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The quartic moment of a vertex field and its large-mass expansion

For a Clifford family `γ` in three dimensions and a continuous vertex field `X : V → F →L[ℂ] F`,
the **quartic moment** at mass `M` is the loop integral in loop coordinates
`quarticMoment γ M X = ∫ tr ŝ_M(v) X(κ₁) ŝ_M(v - κ₁) X(κ₂) ŝ_M(v - κ₁ - κ₂) X(κ₃)
ŝ_M(v - κ₁ - κ₂ - κ₃) X(κ₄) dv dz`, with `(κ₁, …, κ₄) = conservedLegs z` (`κ₄ = -κ₁ - κ₂ - κ₃`).
Under polynomially weighted integrability of `∏ ‖X(κ_l)‖` (`WeightedIntegrable X k`):

* **the mass derivative**: `M ↦ quarticMoment γ M X` is differentiable with derivative
  `quarticMomentDeriv γ M X` (`ContinuousLinearMap.IsCliffordFamily.hasDerivAt_quarticMoment'`),
  dominated convergence with the weights `loopWeight`;
* **closing and symmetrizing**: the derivative is `-(1/6) M⁻² ∫ loopSym(κ / M)`
  (`IsCliffordFamily.quarticMomentDeriv_eq`): each inserted mass vertex closes a loop
  (`integral_clmTrace_diracChainOpen_insert`), the four rotated loops agree by the
  measure-preserving leg permutations (`integral_conservedLegsOf_perm`), the mass scales out
  (`diracLoopMass_eq`), and the 24 orders symmetrize
  (`IsCliffordFamily.integral_diracLoopSym_conservedLegs`);
* **the large-mass expansion**: for vertex values in the span of the `γ_μ`, a chirality and
  `M ≥ 1`, `|G'(M) + M⁻⁶ ∫ Φ / 6| ≤ C M⁻⁸` with `Φ = loopCoeff` and the explicit constant
  `loopExpansionConst F · weightedNorm X 31 / 6`
  (`IsCliffordFamily.norm_quarticMomentDeriv_add_le`).

This is [PR1] eq:probe-mass-derivative and eq:probe-local-expansion in momentum space.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.1–2.2.

## Searches

Mathlib `d13f23b7` has `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`Measure.integral_comp_smul` and `integral_prod_symm`; no Dirac loops. The carrier's `DiracLoop*`
files provide loops, their expansion and the mass derivative of open chains.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! ### The quartic moment in loop coordinates -/

/-- The four legs `(κ_l, X(κ_l))` at the conserved momenta of `z`. -/
def conservedLegsOf (X : V → F →L[ℂ] F) (z : V × V × V) : Fin 4 → V × (F →L[ℂ] F) :=
  fun i ↦ (conservedLegs z i, X (conservedLegs z i))

/-- The size `‖z₁‖ + ‖z₂‖ + ‖z₃‖` of a point of the conserved hyperplane. -/
noncomputable def hyperSize (z : V × V × V) : ℝ := ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖

theorem hyperSize_nonneg (z : V × V × V) : 0 ≤ hyperSize z := by
  unfold hyperSize; positivity

theorem sum_norm_conservedLegs_le (z : V × V × V) :
    ∑ l, ‖conservedLegs z l‖ ≤ 2 * hyperSize z := by
  rw [Fin.sum_univ_four]
  simp only [conservedLegs_zero, conservedLegs_one, conservedLegs_two, conservedLegs_three,
    norm_neg, hyperSize]
  have := norm_add₃_le (a := z.1) (b := z.2.1) (c := z.2.2)
  linarith

/-- **The quartic moment** `∫ tr ŝ(v) X(κ₁) ŝ(v - κ₁) ⋯ X(κ₄) dv dz` at mass `M`, in loop
coordinates. -/
noncomputable def quarticMoment (γ : Fin 3 → F →L[ℂ] F) (M : ℝ) (X : V → F →L[ℂ] F) : ℂ :=
  ∫ p : V × (V × V × V),
    clmTrace F (diracChainOpen γ M (List.ofFn (conservedLegsOf X p.2)) p.1)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem legSum_ofFn_conservedLegsOf (X : V → F →L[ℂ] F) (z : V × V × V) :
    legSum (List.ofFn (conservedLegsOf X z)) = 0 := by
  simp [legSum, conservedLegsOf]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem massInsertions_norms {L L' : List (V × (F →L[ℂ] F))} (h : L' ∈ massInsertions L) :
    (L'.map fun p ↦ ‖p.1‖).sum = (L.map fun p ↦ ‖p.1‖).sum ∧
      (L'.map fun p ↦ ‖p.2‖).prod ≤ (L.map fun p ↦ ‖p.2‖).prod ∧ L'.length = L.length + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have hj' : j ≤ L.length := (List.mem_range.1 hj).le
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← List.take_append_drop j L]
    simp
  · conv_rhs => rw [← List.take_append_drop j L]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have h0 : 0 ≤ ((List.take j L).map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    have h1 : 0 ≤ ((List.drop j L).map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    have hn : ‖(1 : F →L[ℂ] F)‖ ≤ 1 := norm_id_le
    calc _ ≤ ((List.take j L).map fun p ↦ ‖p.2‖).prod *
          (1 * ((List.drop j L).map fun p ↦ ‖p.2‖).prod) := by gcongr
      _ = _ := by ring
  · simp [List.length_take, List.length_drop, Nat.min_eq_left hj']
    omega

/-- The weight `dim F (2c)^k (1 + ‖z‖)^k ∏ ‖X(κ_l)‖ (1 + ‖v‖)^{-k}` dominating the integrands. -/
noncomputable def loopWeight (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (X : V → F →L[ℂ] F) (c : ℝ) (k : ℕ) (p : V × (V × V × V)) : ℝ :=
  Module.finrank ℂ F * ((2 * c) ^ k * ((1 + hyperSize p.2) ^ k *
    ∏ l, ‖X (conservedLegs p.2 l)‖)) * ((1 + ‖p.1‖) ^ k)⁻¹

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem integrable_loopWeight (X : V → F →L[ℂ] F) (c : ℝ) {k : ℕ} (hk : 3 < k)
    (hX : Integrable fun z : V × V × V ↦ (1 + hyperSize z) ^ k *
      ∏ l, ‖X (conservedLegs z l)‖) :
    Integrable (loopWeight F X c k) := by
  have hv : Integrable fun v : V ↦ ((1 + ‖v‖) ^ k)⁻¹ := by
    refine (integrable_one_add_norm (E := V) (r := k) (by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hk)).congr (Eventually.of_forall fun v ↦ ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h := (hv.mul_prod (hX.const_mul ((2 * c) ^ k))).const_mul (Module.finrank ℂ F : ℝ)
  rw [← Measure.volume_eq_prod] at h
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  simp only [loopWeight]
  ring

omit [CompleteSpace F] in
/-- **The domination of an open chain of conserved legs** with up to one mass insertion. -/
theorem norm_clmTrace_diracChainOpen_le {M c : ℝ}
    (hs : ∀ u : V, ‖diracSymbol γ M u‖ ≤ c * (1 + ‖u‖)⁻¹) (X : V → F →L[ℂ] F)
    (p : V × (V × V × V)) {L' : List (V × (F →L[ℂ] F))}
    (hsum : (L'.map fun p ↦ ‖p.1‖).sum = ∑ l, ‖conservedLegs p.2 l‖)
    (hprod : (L'.map fun p ↦ ‖p.2‖).prod ≤ ∏ l, ‖X (conservedLegs p.2 l)‖) :
    ‖clmTrace F (diracChainOpen γ M L' p.1)‖ ≤ loopWeight F X c L'.length p := by
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hs 0)
    simpa using this
  have h := norm_diracChainOpen_sub_le hs L' p.1 0
  rw [sub_zero, norm_zero, add_zero, hsum] at h
  have hR := sum_norm_conservedLegs_le p.2
  have hS := hyperSize_nonneg p.2
  refine (norm_trace_le_finrank_mul _).trans ?_
  simp only [loopWeight]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (Nat.cast_nonneg _)
  have hR0 : 0 ≤ ∑ l, ‖conservedLegs p.2 l‖ := Finset.sum_nonneg fun l _ ↦ norm_nonneg _
  have hP0 : 0 ≤ ∏ l, ‖X (conservedLegs p.2 l)‖ := Finset.prod_nonneg fun l _ ↦ norm_nonneg _
  have hb : c * (1 + ∑ l, ‖conservedLegs p.2 l‖) * (1 + ‖p.1‖)⁻¹ ≤
      (2 * c) * (1 + hyperSize p.2) * (1 + ‖p.1‖)⁻¹ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  calc (L'.map fun p ↦ ‖p.2‖).prod * (c * (1 + ∑ l, ‖conservedLegs p.2 l‖) *
        (1 + ‖p.1‖)⁻¹) ^ L'.length
      ≤ (∏ l, ‖X (conservedLegs p.2 l)‖) * ((2 * c) * (1 + hyperSize p.2) *
          (1 + ‖p.1‖)⁻¹) ^ L'.length := by
        gcongr
      _ = _ := by rw [mul_pow, mul_pow, inv_pow]; ring

/-! ### Continuity and integrability -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem conservedLegsOf_eq_map (X : V → F →L[ℂ] F) (z : V × V × V) :
    List.ofFn (conservedLegsOf X z) =
      (List.ofFn fun i (z : V × V × V) ↦ (conservedLegs z i, X (conservedLegs z i))).map (· z) := by
  simp [conservedLegsOf]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem continuous_conservedLeg {X : V → F →L[ℂ] F} (hX : Continuous X) (i : Fin 4) :
    Continuous fun z : V × V × V ↦ (conservedLegs z i, X (conservedLegs z i)) := by
  have hc : Continuous fun z : V × V × V ↦ conservedLegs z i := by
    fin_cases i <;> simp only [conservedLegs] <;> fun_prop
  exact hc.prodMk (hX.comp hc)

theorem continuous_clmTrace_diracChainOpen_insert {M : ℝ} (hM : M ≠ 0) {X : V → F →L[ℂ] F}
    (hX : Continuous X) (j : ℕ) :
    Continuous fun p : V × (V × V × V) ↦ clmTrace F (diracChainOpen γ M
      ((List.ofFn (conservedLegsOf X p.2)).take j ++ (0, 1) ::
        (List.ofFn (conservedLegsOf X p.2)).drop j) p.1) := by
  set legs : List (V × V × V → V × (F →L[ℂ] F)) :=
    List.ofFn fun i (z : V × V × V) ↦ (conservedLegs z i, X (conservedLegs z i))
  have hlegs : ∀ f ∈ legs, Continuous f := fun f hf ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact continuous_conservedLeg hX i
  have e : ∀ z : V × V × V, (List.ofFn (conservedLegsOf X z)).take j ++ (0, 1) ::
      (List.ofFn (conservedLegsOf X z)).drop j =
        (legs.take j ++ (fun _ ↦ ((0 : V), (1 : F →L[ℂ] F))) :: legs.drop j).map (· z) := by
    intro z
    rw [conservedLegsOf_eq_map, List.map_append, List.map_cons, List.map_take, List.map_drop]
  have hc := continuous_diracChainOpen_map (γ := γ) hM
    (legs.take j ++ (fun _ ↦ ((0 : V), (1 : F →L[ℂ] F))) :: legs.drop j) fun f hf ↦ by
      rcases List.mem_append.1 hf with h | h
      · exact hlegs f (List.mem_of_mem_take h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact continuous_const
        · exact hlegs f (List.mem_of_mem_drop h)
  have h2 := hc.comp (continuous_snd.prodMk continuous_fst :
    Continuous fun p : V × (V × V × V) ↦ (p.2, p.1))
  refine ((clmTrace F).toContinuousLinearMap.continuous.comp h2).congr fun p ↦ ?_
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [e]

theorem continuous_clmTrace_diracChainOpen {M : ℝ} (hM : M ≠ 0) {X : V → F →L[ℂ] F}
    (hX : Continuous X) :
    Continuous fun p : V × (V × V × V) ↦
      clmTrace F (diracChainOpen γ M (List.ofFn (conservedLegsOf X p.2)) p.1) := by
  set legs : List (V × V × V → V × (F →L[ℂ] F)) :=
    List.ofFn fun i (z : V × V × V) ↦ (conservedLegs z i, X (conservedLegs z i))
  have hc := continuous_diracChainOpen_map (γ := γ) hM legs fun f hf ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact continuous_conservedLeg hX i
  have h2 := hc.comp (continuous_snd.prodMk continuous_fst :
    Continuous fun p : V × (V × V × V) ↦ (p.2, p.1))
  refine ((clmTrace F).toContinuousLinearMap.continuous.comp h2).congr fun p ↦ ?_
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [conservedLegsOf_eq_map]

/-! ### The mass derivative of the quartic moment -/

/-- The integrability hypothesis on the vertex field: polynomially weighted products of
`‖X(κ_l)‖` on the conserved hyperplane are integrable. -/
def WeightedIntegrable (X : V → F →L[ℂ] F) (k : ℕ) : Prop :=
  Integrable fun z : V × V × V ↦ (1 + hyperSize z) ^ k * ∏ l, ‖X (conservedLegs z l)‖

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem length_ofFn_conservedLegsOf (X : V → F →L[ℂ] F) (z : V × V × V) :
    (List.ofFn (conservedLegsOf X z)).length = 4 := List.length_ofFn

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem norms_ofFn_conservedLegsOf (X : V → F →L[ℂ] F) (z : V × V × V) :
    ((List.ofFn (conservedLegsOf X z)).map fun p ↦ ‖p.1‖).sum = ∑ l, ‖conservedLegs z l‖ ∧
      ((List.ofFn (conservedLegsOf X z)).map fun p ↦ ‖p.2‖).prod =
        ∏ l, ‖X (conservedLegs z l)‖ := by
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.prod_ofFn]
  exact ⟨rfl, rfl⟩

theorem continuous_hyperSize : Continuous hyperSize := by
  unfold hyperSize; fun_prop

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem WeightedIntegrable.mono_pow {X : V → F →L[ℂ] F} (hXc : Continuous X) {k k' : ℕ}
    (hX : WeightedIntegrable X k') (hk : k ≤ k') : WeightedIntegrable X k := by
  refine hX.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
  · have hc : ∀ l, Continuous fun z : V × V × V ↦ ‖X (conservedLegs z l)‖ := fun l ↦
      (hXc.comp (by fin_cases l <;> simp only [conservedLegs] <;> fun_prop)).norm
    exact ((continuous_const.add continuous_hyperSize).pow k |>.mul
      (continuous_finsetProd _ fun l _ ↦ hc l)).aestronglyMeasurable
  · have h1 : 1 ≤ 1 + hyperSize z := by linarith [hyperSize_nonneg z]
    have hP : 0 ≤ ∏ l, ‖X (conservedLegs z l)‖ := Finset.prod_nonneg fun l _ ↦ norm_nonneg _
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hP]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hk) hP

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem massInsertions_ofFn_conservedLegsOf (X : V → F →L[ℂ] F) (z : V × V × V) :
    massInsertions (List.ofFn (conservedLegsOf X z)) = (List.range 4).map fun j ↦
      (List.ofFn (conservedLegsOf X z)).take j ++ (0, 1) ::
        (List.ofFn (conservedLegsOf X z)).drop j := by
  rw [massInsertions, length_ofFn_conservedLegsOf]

/-- **The mass derivative of the quartic moment**:
`∂_M G = -∑_{j<4} ∫ tr chain(insert (0, 1) at j)`. -/
theorem IsCliffordFamily.hasDerivAt_quarticMoment (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) :
    HasDerivAt (fun M ↦ quarticMoment γ M X)
      (-∫ p : V × (V × V × V), ((massInsertions (List.ofFn (conservedLegsOf X p.2))).map
        fun L' ↦ clmTrace F (diracChainOpen γ M L' p.1)).sum) M := by
  set c := 2 / min (M / 2) 1
  have hs : ∀ M' ∈ Metric.ball M (M / 2), ∀ u : V,
      ‖diracSymbol γ M' u‖ ≤ c * (1 + ‖u‖)⁻¹ := by
    intro M' hM' u
    rw [Metric.mem_ball, Real.dist_eq] at hM'
    exact hγ.norm_diracSymbol_le_of_le (by positivity) (by linarith [abs_lt.1 hM']) u
  have hne : ∀ M' ∈ Metric.ball M (M / 2), M' ≠ 0 := by
    intro M' hM'
    rw [Metric.mem_ball, Real.dist_eq] at hM'
    linarith [abs_lt.1 hM']
  have hX4 : WeightedIntegrable X 4 := hX.mono_pow hXc (by norm_num)
  have hball : Metric.ball M (M / 2) ∈ 𝓝 M := Metric.ball_mem_nhds M (by positivity)
  set L : V × V × V → List (V × (F →L[ℂ] F)) := fun z ↦ List.ofFn (conservedLegsOf X z)
  set F' : ℝ → V × (V × V × V) → ℂ := fun M' p ↦
    -((massInsertions (L p.2)).map fun L' ↦ clmTrace F (diracChainOpen γ M' L' p.1)).sum
  have hF'eq : ∀ M' p, F' M' p = -((List.range 4).map fun j ↦ clmTrace F (diracChainOpen γ M'
      ((L p.2).take j ++ (0, 1) :: (L p.2).drop j) p.1)).sum := by
    intro M' p
    simp only [F', L, massInsertions_ofFn_conservedLegsOf, List.map_map, Function.comp_def]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun M' p ↦ clmTrace F (diracChainOpen γ M' (L p.2) p.1)) (F' := F')
    (bound := fun p ↦ 4 * loopWeight F X c 5 p) hball
    (Filter.eventually_of_mem hball fun M' hM' ↦
      (continuous_clmTrace_diracChainOpen (hne M' hM') hXc).aestronglyMeasurable) ?_ ?_ ?_
    ((integrable_loopWeight X c (by norm_num) hX).const_mul 4) ?_
  · have h2 := key.2
    have e1 : (fun n ↦ ∫ a : V × (V × V × V), clmTrace F (diracChainOpen γ n (L a.2) a.1)) =
        fun M ↦ quarticMoment γ M X := rfl
    rw [e1, show (fun p ↦ F' M p) = fun p ↦ -((massInsertions (L p.2)).map
      fun L' ↦ clmTrace F (diracChainOpen γ M L' p.1)).sum from rfl, integral_neg] at h2
    exact h2
  · refine (integrable_loopWeight X c (by norm_num) hX4).mono'
      (continuous_clmTrace_diracChainOpen hM.ne' hXc).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hn := norms_ofFn_conservedLegsOf X p.2
    have h := norm_clmTrace_diracChainOpen_le (γ := γ) (hs M (Metric.mem_ball_self (by positivity)))
      X p hn.1 hn.2.le
    rwa [length_ofFn_conservedLegsOf] at h
  · have hc : Continuous (F' M) := by
      have : F' M = fun p ↦ -((List.range 4).map fun j ↦ clmTrace F (diracChainOpen γ M
          ((L p.2).take j ++ (0, 1) :: (L p.2).drop j) p.1)).sum := funext (hF'eq M)
      rw [this]
      exact (continuous_list_sum _ fun j _ ↦
        continuous_clmTrace_diracChainOpen_insert hM.ne' hXc j).neg
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun p M' hM' ↦ ?_
    rw [norm_neg]
    refine (List.norm_sum_map_le_length_mul _ _ (C := loopWeight F X c 5 p)
      fun L' hL' ↦ ?_).trans ?_
    · obtain ⟨hsum, hprod, hlen⟩ := massInsertions_norms hL'
      have hn := norms_ofFn_conservedLegsOf X p.2
      have h := norm_clmTrace_diracChainOpen_le (γ := γ) (hs M' hM') X p
        (hsum.trans hn.1) (hprod.trans hn.2.le)
      rwa [hlen, length_ofFn_conservedLegsOf] at h
    · simp [massInsertions, L]
  · refine Eventually.of_forall fun p M' hM' ↦ ?_
    have h := hγ.hasDerivAt_diracChainOpen_mass (hne M' hM') (L p.2) p.1
    have h2 := (((clmTrace F).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      (x := diracChainOpen γ M' (L p.2) p.1)).comp_hasDerivAt M' h
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', map_neg, map_list_sum, List.map_map] at h2
    exact h2

/-! ### Closing the loops and symmetrizing -/

theorem rotate_ofFn_four {α : Type*} (f : Fin 4 → α) {j : ℕ} (hj : j < 4) :
    (List.ofFn f).rotate j = List.ofFn (f ∘ Equiv.addRight (Fin.ofNat 4 j)) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn, Function.comp_apply, Equiv.coe_addRight]
  congr 1
  ext
  simp only [Fin.val_add, Fin.val_ofNat, List.length_ofFn] at h2 ⊢
  rw [Nat.mod_eq_of_lt hj]

/-- The loop `∫ tr chain_M(L)(v) dv` at mass `M`. -/
noncomputable def diracLoopMass (γ : Fin 3 → F →L[ℂ] F) (M : ℝ)
    (L : List (V × (F →L[ℂ] F))) : ℂ :=
  ∫ v, clmTrace F (diracChain γ M L v)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem conservedLegsOf_comp_perm (X : V → F →L[ℂ] F) (σ : Equiv.Perm (Fin 4))
    (z : V × V × V) :
    conservedLegsOf X z ∘ σ = conservedLegsOf X (MeasurableEquiv.conservedLegsPerm σ z) := by
  funext i
  simp [conservedLegsOf, MeasurableEquiv.conservedLegs_conservedLegsPerm]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The integral of a function of the conserved legs is invariant under leg permutations. -/
theorem integral_conservedLegsOf_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : V → F →L[ℂ] F) (σ : Equiv.Perm (Fin 4))
    (f : (Fin 4 → V × (F →L[ℂ] F)) → E) :
    ∫ z : V × V × V, f (conservedLegsOf X z ∘ σ) = ∫ z : V × V × V, f (conservedLegsOf X z) := by
  have h := integral_comp_conservedLegs_perm (volume : Measure V) σ
    (fun κ : Fin 4 → V ↦ f fun i ↦ (κ i, X (κ i)))
  simp only [← Measure.volume_eq_prod] at h
  exact h

omit [CompleteSpace F] in
theorem integral_clmTrace_diracChainOpen_insert {M : ℝ} (X : V → F →L[ℂ] F) (z : V × V × V)
    {j : ℕ} (hj : j < 4) :
    ∫ v, clmTrace F (diracChainOpen γ M ((List.ofFn (conservedLegsOf X z)).take j ++ (0, 1) ::
        (List.ofFn (conservedLegsOf X z)).drop j) v) =
      diracLoopMass γ M (List.ofFn (conservedLegsOf X z ∘ Equiv.addRight (Fin.ofNat 4 j))) := by
  have hlen : j ≤ (List.ofFn (conservedLegsOf X z)).length := by
    rw [length_ofFn_conservedLegsOf]; omega
  have h := fun v ↦ clmTrace_diracChainOpen_insert (γ := γ) M (List.ofFn (conservedLegsOf X z))
    (legSum_ofFn_conservedLegsOf X z) hlen v
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun v ↦ clmTrace F (diracChain γ M
    ((List.ofFn (conservedLegsOf X z)).rotate j) v)), rotate_ofFn_four _ hj]
  rfl

/-! ### Loops of conserved legs: measurability and bounds -/

omit [FiniteDimensional ℂ F] in
theorem continuous_diracChain_legs {S : Type*} [TopologicalSpace S] {M : ℝ} (hM : M ≠ 0)
    (legs : List (S → V × (F →L[ℂ] F))) (hlegs : ∀ f ∈ legs, Continuous f) :
    Continuous fun p : S × V ↦ diracChain γ M (legs.map fun f ↦ f p.1) p.2 := by
  induction legs with
  | nil => exact (continuous_diracSymbol γ hM).comp continuous_snd
  | cons f legs ih =>
    have hf := hlegs f (by simp)
    have ih' := ih fun g hg ↦ hlegs g (by simp [hg])
    have e : (fun p : S × V ↦ diracChain γ M ((f :: legs).map fun g ↦ g p.1) p.2) =
        fun p ↦ diracSymbol γ M p.2 * (f p.1).2 *
          diracChain γ M (legs.map fun g ↦ g p.1) (p.2 - (f p.1).1) := by
      funext p
      simp only [List.map_cons]
      obtain ⟨κ, X⟩ := f p.1
      rfl
    rw [e]
    refine (((continuous_diracSymbol γ hM).comp continuous_snd).mul
      (continuous_snd.comp (hf.comp continuous_fst))).mul ?_
    exact ih'.comp (continuous_fst.prodMk
      (continuous_snd.sub (continuous_fst.comp (hf.comp continuous_fst))))

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The legs `legsScale t (conservedLegsOf X z) ∘ σ` as continuous functions of `z`. -/
theorem continuous_legsScale_conservedLegsOf {X : V → F →L[ℂ] F} (hXc : Continuous X) (t : ℝ)
    (i : Fin 4) : Continuous fun z : V × V × V ↦ legsScale t (conservedLegsOf X z) i := by
  have h := continuous_conservedLeg hXc i
  simp only [legsScale, conservedLegsOf]
  exact ((continuous_const (y := t)).smul (continuous_fst.comp h)).prodMk
    (continuous_snd.comp h)

theorem aestronglyMeasurable_diracLoop_map {X : V → F →L[ℂ] F} (hXc : Continuous X) (t : ℝ)
    (π : List (Fin 4)) :
    AEStronglyMeasurable (fun z : V × V × V ↦
      diracLoop γ (π.map (legsScale t (conservedLegsOf X z)))) := by
  have hc := continuous_diracChain_legs (γ := γ) one_ne_zero
    (π.map fun i (z : V × V × V) ↦ legsScale t (conservedLegsOf X z) i) fun f hf ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
      exact continuous_legsScale_conservedLegsOf hXc t i
  have hm : AEStronglyMeasurable (fun p : (V × V × V) × V ↦ clmTrace F (diracChain γ 1
      ((π.map fun i (z : V × V × V) ↦ legsScale t (conservedLegsOf X z) i).map
        fun f ↦ f p.1) p.2)) (volume.prod volume) :=
    ((clmTrace F).toContinuousLinearMap.continuous.comp hc).aestronglyMeasurable
  have h := hm.integral_prod_right'
  refine h.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [diracLoop, List.map_map, Function.comp_def]

/-- `|∫ tr chain_1(L)| ≤ dim F ∏ ‖X‖ (2 (1 + ∑ ‖κ‖))^{n+1} ∫ (1 + ‖v‖)^{-(n+1)}`. -/
theorem IsCliffordFamily.norm_diracLoop_le (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : 3 < L.length + 1) :
    ‖diracLoop γ L‖ ≤ Module.finrank ℂ F * ((L.map fun p ↦ ‖p.2‖).prod *
      (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (L.length + 1) *
        ∫ v : V, ((1 + ‖v‖) ^ (L.length + 1))⁻¹) := by
  have hv : Integrable fun v : V ↦ ((1 + ‖v‖) ^ (L.length + 1))⁻¹ := by
    refine (integrable_one_add_norm (E := V) (r := (L.length + 1 : ℕ)) (by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hL)).congr
        (Eventually.of_forall fun v ↦ ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v ↦ norm_nonneg _)
    ((hv.const_mul _).const_mul _) (Eventually.of_forall fun v ↦ ?_)
  refine (norm_trace_le_finrank_mul _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h := hγ.norm_diracChain_sub_le L v 0
  rw [sub_zero, norm_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, inv_pow]
  ring

/-! ### Mass scaling of loops -/

omit [CompleteSpace F] in
/-- **Mass scaling of loops**: `∫ tr chain_M(L) = M^{-(n-2)} ∫ tr chain_1(L / M)` for `n` legs
in three dimensions. -/
theorem diracLoopMass_eq {M : ℝ} (hM : 0 < M) (L : List (V × (F →L[ℂ] F))) :
    diracLoopMass γ M L = (((M⁻¹) ^ (L.length + 1) * M ^ 3 : ℝ) : ℂ) *
      diracLoop γ (legScale M⁻¹ L) := by
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun v ↦ clmTrace F (diracChain γ M L v)) M
  rw [finrank_euclideanSpace_fin] at h
  simp_rw [diracChain_smul_mass hM, map_smul, Complex.coe_smul] at h
  rw [integral_smul] at h
  have hM3 : |(M ^ 3)⁻¹| = (M ^ 3)⁻¹ := abs_of_pos (by positivity)
  rw [hM3] at h
  have hM3' : (M ^ 3 : ℝ) ≠ 0 := by positivity
  rw [diracLoopMass, diracLoop]
  have e := congrArg (fun x : ℂ ↦ ((M ^ 3 : ℝ) : ℂ) * x) h
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hM3', Complex.ofReal_one, one_mul] at e
  rw [← e]
  push_cast
  ring

/-! ### The symmetrized loop of conserved legs -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem legsScale_comp (t : ℝ) (ℓ : Fin 4 → V × (F →L[ℂ] F)) (σ : Equiv.Perm (Fin 4)) :
    legsScale t ℓ ∘ σ = legsScale t (ℓ ∘ σ) := rfl

theorem IsCliffordFamily.integrable_diracLoop_conservedLegs (hγ : IsCliffordFamily γ)
    {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) (t : ℝ)
    (π : List (Fin 4)) (hπ : π.length = 4) (hπp : ∀ i, i ∈ π) (hnd : π.Nodup) :
    Integrable fun z : V × V × V ↦ diracLoop γ (π.map (legsScale t (conservedLegsOf X z))) := by
  set I₅ := ∫ v : V, ((1 + ‖v‖) ^ 5)⁻¹
  set K := Module.finrank ℂ F * ((2 * (1 + 2 * |t|)) ^ 5 * I₅)
  refine (hX.const_mul K).mono' (aestronglyMeasurable_diracLoop_map hXc t π)
    (Eventually.of_forall fun z ↦ ?_)
  have hperm : π.Perm (List.finRange 4) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 4)).2 fun i ↦ by simp [hπp i]
  have hL := hγ.norm_diracLoop_le (π.map (legsScale t (conservedLegsOf X z)))
    (by simp [hπ])
  have hsum : ((π.map (legsScale t (conservedLegsOf X z))).map fun p ↦ ‖p.1‖).sum =
      |t| * ∑ l, ‖conservedLegs z l‖ := by
    rw [List.map_map, (hperm.map _).sum_eq, ← Fin.sum_univ_def, Finset.mul_sum]
    simp [legsScale, conservedLegsOf, norm_smul, Real.norm_eq_abs]
  have hprod : ((π.map (legsScale t (conservedLegsOf X z))).map fun p ↦ ‖p.2‖).prod =
      ∏ l, ‖X (conservedLegs z l)‖ := by
    rw [List.map_map, (hperm.map _).prod_eq, ← Fin.prod_univ_def]
    simp [legsScale, conservedLegsOf]
  rw [hsum, hprod, List.length_map, hπ] at hL
  refine hL.trans ?_
  have hR := sum_norm_conservedLegs_le z
  have hS := hyperSize_nonneg z
  have hP : 0 ≤ ∏ l, ‖X (conservedLegs z l)‖ := Finset.prod_nonneg fun l _ ↦ norm_nonneg _
  have hI : 0 ≤ I₅ := integral_nonneg fun v ↦ by positivity
  have hb : 2 * (1 + |t| * ∑ l, ‖conservedLegs z l‖) ≤ 2 * (1 + 2 * |t|) * (1 + hyperSize z) := by
    have ht := abs_nonneg t
    nlinarith
  simp only [show (4 : ℕ) + 1 = 5 from rfl]
  calc Module.finrank ℂ F * ((∏ l, ‖X (conservedLegs z l)‖) *
        (2 * (1 + |t| * ∑ l, ‖conservedLegs z l‖)) ^ 5 * I₅)
      ≤ Module.finrank ℂ F * ((∏ l, ‖X (conservedLegs z l)‖) *
        (2 * (1 + 2 * |t|) * (1 + hyperSize z)) ^ 5 * I₅) := by
        gcongr
    _ = K * ((1 + hyperSize z) ^ 5 * ∏ l, ‖X (conservedLegs z l)‖) := by
        simp only [K]; rw [mul_pow]; ring

/-- **Symmetrization over the conserved hyperplane**: the integral of the symmetrized loop is `24`
times the integral of the loop. -/
theorem IsCliffordFamily.integral_diracLoopSym_conservedLegs (hγ : IsCliffordFamily γ)
    {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) (t : ℝ) :
    ∫ z : V × V × V, diracLoopSym γ (legsScale t (conservedLegsOf X z)) =
      24 * ∫ z : V × V × V, diracLoop γ (List.ofFn (legsScale t (conservedLegsOf X z))) := by
  simp only [diracLoopSym]
  rw [integral_list_sum_map _ fun π hπ ↦ by
    obtain ⟨hnd, hmem, hlen⟩ := mem_permutations'_finRange hπ
    exact hγ.integrable_diracLoop_conservedLegs hXc hX t π hlen hmem hnd]
  have hπ : ∀ π ∈ (List.finRange 4).permutations',
      ∫ z : V × V × V, diracLoop γ (π.map (legsScale t (conservedLegsOf X z))) =
        ∫ z : V × V × V, diracLoop γ (List.ofFn (legsScale t (conservedLegsOf X z))) := by
    intro π hπ
    obtain ⟨σ, rfl⟩ := exists_perm_eq_ofFn hπ
    simp only [List.map_ofFn, legsScale_comp]
    exact integral_conservedLegsOf_perm X σ fun ℓ ↦ diracLoop γ (List.ofFn (legsScale t ℓ))
  rw [List.map_congr_left hπ, List.map_const', List.sum_replicate,
    length_permutations'_finRange, nsmul_eq_mul]
  norm_num

/-! ### The mass derivative as a symmetrized loop -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem legScale_ofFn (t : ℝ) (ℓ : Fin 4 → V × (F →L[ℂ] F)) :
    legScale t (List.ofFn ℓ) = List.ofFn (legsScale t ℓ) := by
  simp [legScale, legsScale]

/-- **The mass derivative integrand integrates to four loops at unit mass.** -/
theorem IsCliffordFamily.integral_massInsertions_eq (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) :
    ∫ p : V × (V × V × V), ((massInsertions (List.ofFn (conservedLegsOf X p.2))).map
        fun L' ↦ clmTrace F (diracChainOpen γ M L' p.1)).sum =
      4 * (((M⁻¹) ^ 5 * M ^ 3 : ℝ) : ℂ) *
        ∫ z : V × V × V, diracLoop γ (List.ofFn (legsScale M⁻¹ (conservedLegsOf X z))) := by
  set c := 2 / min M 1
  have hs : ∀ u : V, ‖diracSymbol γ M u‖ ≤ c * (1 + ‖u‖)⁻¹ :=
    fun u ↦ hγ.norm_diracSymbol_le_of_le hM le_rfl u
  set f : ℕ → V × (V × V × V) → ℂ := fun j p ↦ clmTrace F (diracChainOpen γ M
    ((List.ofFn (conservedLegsOf X p.2)).take j ++ (0, 1) ::
      (List.ofFn (conservedLegsOf X p.2)).drop j) p.1)
  have hfi : ∀ j ∈ List.range 4, Integrable (f j) := by
    intro j hj
    refine (integrable_loopWeight X c (by norm_num) hX).mono'
      (continuous_clmTrace_diracChainOpen_insert hM.ne' hXc j).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hmem : (List.ofFn (conservedLegsOf X p.2)).take j ++ (0, 1) ::
        (List.ofFn (conservedLegsOf X p.2)).drop j ∈
          massInsertions (List.ofFn (conservedLegsOf X p.2)) := by
      rw [massInsertions_ofFn_conservedLegsOf]
      exact List.mem_map.2 ⟨j, hj, rfl⟩
    obtain ⟨hsum, hprod, hlen⟩ := massInsertions_norms hmem
    have hn := norms_ofFn_conservedLegsOf X p.2
    have h := norm_clmTrace_diracChainOpen_le (γ := γ) hs X p (hsum.trans hn.1)
      (hprod.trans hn.2.le)
    rwa [hlen, length_ofFn_conservedLegsOf] at h
  have hj : ∀ j ∈ List.range 4, ∫ p : V × (V × V × V), f j p =
      (((M⁻¹) ^ 5 * M ^ 3 : ℝ) : ℂ) *
        ∫ z : V × V × V, diracLoop γ (List.ofFn (legsScale M⁻¹ (conservedLegsOf X z))) := by
    intro j hj
    have hj4 : j < 4 := List.mem_range.1 hj
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact hfi j hj)]
    simp only [f]
    simp_rw [integral_clmTrace_diracChainOpen_insert X _ hj4]
    rw [integral_conservedLegsOf_perm X _ fun ℓ ↦ diracLoopMass γ M (List.ofFn ℓ)]
    simp_rw [diracLoopMass_eq hM, List.length_ofFn, legScale_ofFn]
    rw [integral_const_mul]
  have e : (fun p : V × (V × V × V) ↦ ((massInsertions (List.ofFn (conservedLegsOf X p.2))).map
      fun L' ↦ clmTrace F (diracChainOpen γ M L' p.1)).sum) =
        fun p ↦ ((List.range 4).map fun j ↦ f j p).sum := by
    funext p
    rw [massInsertions_ofFn_conservedLegsOf, List.map_map]
    rfl
  rw [e, integral_list_sum_map _ hfi, List.map_congr_left hj, List.map_const', List.sum_replicate]
  simp only [List.length_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### The large-mass expansion of the mass derivative -/

/-- The constant of the loop expansion of conserved legs. -/
noncomputable def loopExpansionConst (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    ℝ :=
  24 * (Module.finrank ℂ F * (105 * (2 * 5 ^ 9 * ((4 * (1 + 4 * Real.pi) ^ 2 * 2) ^ 9 *
    (4 * Real.pi) ^ 4))) * ∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ 9)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem chainConst_ofFn_conservedLegsOf_le (X : V → F →L[ℂ] F) (z : V × V × V) :
    chainConst (List.ofFn (conservedLegsOf X z)) ≤
      ((4 * (1 + 4 * Real.pi) ^ 2 * 2) ^ 9 * (4 * Real.pi) ^ 4) *
        ((1 + hyperSize z) ^ 31 * ∏ l, ‖X (conservedLegs z l)‖) := by
  have hR := sum_norm_conservedLegs_le z
  have hS := hyperSize_nonneg z
  have hn := norms_ofFn_conservedLegsOf X z
  have hR0 : 0 ≤ ∑ l, ‖conservedLegs z l‖ := Finset.sum_nonneg fun l _ ↦ norm_nonneg _
  have hP : 0 ≤ ∏ l, ‖X (conservedLegs z l)‖ := Finset.prod_nonneg fun l _ ↦ norm_nonneg _
  have hpi := Real.pi_pos
  unfold chainConst
  rw [hn.1, List.length_ofFn]
  have hprod : ((List.ofFn (conservedLegsOf X z)).map fun p ↦ ‖p.2‖ * (2 * Real.pi * ‖p.1‖)).prod
      = (∏ l, ‖X (conservedLegs z l)‖) * ∏ l, (2 * Real.pi * ‖conservedLegs z l‖) := by
    rw [List.map_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
    rfl
  rw [hprod]
  have h1 : 4 * (1 + 2 * Real.pi * ∑ l, ‖conservedLegs z l‖) ^ 2 *
      (1 + ∑ l, ‖conservedLegs z l‖) ≤ (4 * (1 + 4 * Real.pi) ^ 2 * 2) * (1 + hyperSize z) ^ 3 := by
    have ha : 1 + 2 * Real.pi * ∑ l, ‖conservedLegs z l‖ ≤
        (1 + 4 * Real.pi) * (1 + hyperSize z) := by
      nlinarith
    have hb : 1 + ∑ l, ‖conservedLegs z l‖ ≤ 2 * (1 + hyperSize z) := by linarith
    have ha' := pow_le_pow_left₀ (by positivity) ha 2
    calc _ ≤ 4 * ((1 + 4 * Real.pi) * (1 + hyperSize z)) ^ 2 * (2 * (1 + hyperSize z)) := by
          gcongr
      _ = _ := by ring
  have h2 : ∏ l, (2 * Real.pi * ‖conservedLegs z l‖) ≤
      (4 * Real.pi) ^ 4 * (1 + hyperSize z) ^ 4 := by
    calc ∏ l, (2 * Real.pi * ‖conservedLegs z l‖) ≤
        ∏ _l : Fin 4, (4 * Real.pi * (1 + hyperSize z)) :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) (fun l _ ↦ by
            have : ‖conservedLegs z l‖ ≤ ∑ l, ‖conservedLegs z l‖ :=
              Finset.single_le_sum (fun l _ ↦ norm_nonneg _) (Finset.mem_univ l)
            nlinarith)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have h1' := pow_le_pow_left₀ (by positivity) h1 9
  calc (4 * (1 + 2 * Real.pi * ∑ l, ‖conservedLegs z l‖) ^ 2 *
        (1 + ∑ l, ‖conservedLegs z l‖)) ^ (2 * 4 + 1) *
        ((∏ l, ‖X (conservedLegs z l)‖) * ∏ l, (2 * Real.pi * ‖conservedLegs z l‖))
      ≤ ((4 * (1 + 4 * Real.pi) ^ 2 * 2) * (1 + hyperSize z) ^ 3) ^ 9 *
        ((∏ l, ‖X (conservedLegs z l)‖) * ((4 * Real.pi) ^ 4 * (1 + hyperSize z) ^ 4)) := by
        gcongr
    _ = _ := by ring

theorem IsCliffordFamily.integrable_diracLoopSym_conservedLegs (hγ : IsCliffordFamily γ)
    {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) (t : ℝ) :
    Integrable fun z : V × V × V ↦ diracLoopSym γ (legsScale t (conservedLegsOf X z)) := by
  simp only [diracLoopSym]
  refine integrable_list_sum_map _ fun π hπ ↦ ?_
  obtain ⟨hnd, hmem, hlen⟩ := mem_permutations'_finRange hπ
  exact hγ.integrable_diracLoop_conservedLegs hXc hX t π hlen hmem hnd

/-- The pointwise loop expansion on the conserved hyperplane. -/
theorem IsCliffordFamily.norm_diracLoopSym_conservedLegs_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (X : V → F →L[ℂ] F)
    (hXspan : ∀ κ, X κ ∈ Submodule.span ℂ (Set.range γ)) (z : V × V × V) {t : ℝ}
    (ht : |t| ≤ 1) :
    ‖diracLoopSym γ (legsScale t (conservedLegsOf X z)) -
        (t : ℂ) ^ 4 * loopCoeff γ (conservedLegsOf X z)‖ ≤
      loopExpansionConst F * ((1 + hyperSize z) ^ 31 * ∏ l, ‖X (conservedLegs z l)‖) * t ^ 6 := by
  have h := hγ.norm_diracLoopSym_legsScale_sub_le hU2 hUγ (by decide) (by norm_num)
    (conservedLegsOf X z) (fun i ↦ hXspan _) ht
  refine h.trans ?_
  have hb := chainConst_ofFn_conservedLegsOf_le X z
  have hlen : ((List.finRange 4).permutations').length = 24 := by
    rw [length_permutations'_finRange]; rfl
  have h105 : (∏ j ∈ Finset.range 4, (2 * j + 1) : ℕ) = 105 := by decide
  rw [hlen, h105]
  have hI : 0 ≤ ∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * 4 + 1) := integral_nonneg fun v ↦ by positivity
  have ht6 : 0 ≤ t ^ 6 := by positivity
  simp only [loopExpansionConst]
  rw [show 2 * 4 + 1 = 9 from rfl, show 4 + 2 = 6 from rfl] at *
  have hpos : (0 : ℝ) ≤ 24 * (Module.finrank ℂ F * (105 * (2 * 5 ^ 9))) := by positivity
  calc (24 : ℕ) * (Module.finrank ℂ F * ((105 : ℕ) * (2 * 5 ^ 9 *
        chainConst (List.ofFn (conservedLegsOf X z)))) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ 9) *
          t ^ 6)
      ≤ (24 : ℕ) * (Module.finrank ℂ F * ((105 : ℕ) * (2 * 5 ^ 9 *
        (((4 * (1 + 4 * Real.pi) ^ 2 * 2) ^ 9 * (4 * Real.pi) ^ 4) *
          ((1 + hyperSize z) ^ 31 * ∏ l, ‖X (conservedLegs z l)‖)))) *
            (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ 9) * t ^ 6) := by
        gcongr
    _ = _ := by push_cast; ring

/-- The weighted integral `∫ (1 + |z|)^k ∏ ‖X(κ_l)‖`. -/
noncomputable def weightedNorm (X : V → F →L[ℂ] F) (k : ℕ) : ℝ :=
  ∫ z : V × V × V, (1 + hyperSize z) ^ k * ∏ l, ‖X (conservedLegs z l)‖

/-- **The integrated loop expansion on the conserved hyperplane.** -/
theorem IsCliffordFamily.norm_integral_diracLoopSym_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {X : V → F →L[ℂ] F}
    (hXc : Continuous X) (hX : WeightedIntegrable X 31)
    (hXspan : ∀ κ, X κ ∈ Submodule.span ℂ (Set.range γ))
    (hΦ : Integrable fun z ↦ loopCoeff γ (conservedLegsOf X z)) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(∫ z : V × V × V, diracLoopSym γ (legsScale t (conservedLegsOf X z))) -
        (t : ℂ) ^ 4 * ∫ z : V × V × V, loopCoeff γ (conservedLegsOf X z)‖ ≤
      loopExpansionConst F * weightedNorm X 31 * t ^ 6 := by
  have hX5 : WeightedIntegrable X 5 := hX.mono_pow hXc (by norm_num)
  have hL := hγ.integrable_diracLoopSym_conservedLegs hXc hX5 t
  rw [← integral_const_mul, ← integral_sub hL (hΦ.const_mul _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : Integrable fun z : V × V × V ↦ loopExpansionConst F *
      ((1 + hyperSize z) ^ 31 * ∏ l, ‖X (conservedLegs z l)‖) * t ^ 6 :=
    (hX.const_mul _).mul_const _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z ↦ norm_nonneg _) hb
    (Eventually.of_forall fun z ↦
      hγ.norm_diracLoopSym_conservedLegs_sub_le hU2 hUγ X hXspan z ht)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul, weightedNorm]

/-- The derivative value `-∫ ∑_j tr chain(insert j)` of the quartic moment. -/
noncomputable def quarticMomentDeriv (γ : Fin 3 → F →L[ℂ] F) (M : ℝ) (X : V → F →L[ℂ] F) : ℂ :=
  -∫ p : V × (V × V × V), ((massInsertions (List.ofFn (conservedLegsOf X p.2))).map
    fun L' ↦ clmTrace F (diracChainOpen γ M L' p.1)).sum

theorem IsCliffordFamily.quarticMomentDeriv_eq (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) :
    quarticMomentDeriv γ M X = -((1 / 6 : ℂ) * ((M⁻¹ ^ 2 : ℝ) : ℂ)) *
      ∫ z : V × V × V, diracLoopSym γ (legsScale M⁻¹ (conservedLegsOf X z)) := by
  rw [quarticMomentDeriv, hγ.integral_massInsertions_eq hM hXc hX,
    hγ.integral_diracLoopSym_conservedLegs hXc hX]
  have hM' : M ≠ 0 := hM.ne'
  push_cast
  field_simp
  ring

/-- **The large-mass expansion of the mass derivative**: for `M ≥ 1`,
`|G'(M) + M⁻⁶ ∫ Φ / 6| ≤ C M⁻⁸`. -/
theorem IsCliffordFamily.norm_quarticMomentDeriv_add_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {X : V → F →L[ℂ] F}
    (hXc : Continuous X) (hX : WeightedIntegrable X 31)
    (hXspan : ∀ κ, X κ ∈ Submodule.span ℂ (Set.range γ))
    (hΦ : Integrable fun z ↦ loopCoeff γ (conservedLegsOf X z)) {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticMomentDeriv γ M X + (1 / 6 : ℂ) * ((M⁻¹ ^ 6 : ℝ) : ℂ) *
        ∫ z : V × V × V, loopCoeff γ (conservedLegsOf X z)‖ ≤
      1 / 6 * loopExpansionConst F * weightedNorm X 31 * M⁻¹ ^ 8 := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have ht : |M⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hM0)]; exact inv_le_one_of_one_le₀ hM
  have h := hγ.norm_integral_diracLoopSym_sub_le hU2 hUγ hXc hX hXspan hΦ ht
  rw [hγ.quarticMomentDeriv_eq hM0 hXc (hX.mono_pow hXc (by norm_num))]
  set A := ∫ z : V × V × V, diracLoopSym γ (legsScale M⁻¹ (conservedLegsOf X z))
  set B := ∫ z : V × V × V, loopCoeff γ (conservedLegsOf X z)
  have e : -((1 / 6 : ℂ) * ((M⁻¹ ^ 2 : ℝ) : ℂ)) * A + (1 / 6 : ℂ) * ((M⁻¹ ^ 6 : ℝ) : ℂ) * B =
      -((1 / 6 : ℂ) * ((M⁻¹ ^ 2 : ℝ) : ℂ)) * (A - ((M⁻¹ : ℝ) : ℂ) ^ 4 * B) := by
    push_cast; ring
  rw [e, norm_mul, norm_neg, norm_mul]
  have hn : ‖(1 / 6 : ℂ)‖ * ‖((M⁻¹ ^ 2 : ℝ) : ℂ)‖ = 1 / 6 * M⁻¹ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
  rw [hn]
  calc 1 / 6 * M⁻¹ ^ 2 * ‖A - ((M⁻¹ : ℝ) : ℂ) ^ 4 * B‖
      ≤ 1 / 6 * M⁻¹ ^ 2 * (loopExpansionConst F * weightedNorm X 31 * M⁻¹ ^ 6) := by gcongr
    _ = _ := by ring

theorem IsCliffordFamily.hasDerivAt_quarticMoment' (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {X : V → F →L[ℂ] F} (hXc : Continuous X) (hX : WeightedIntegrable X 5) :
    HasDerivAt (fun M ↦ quarticMoment γ M X) (quarticMomentDeriv γ M X) M :=
  hγ.hasDerivAt_quarticMoment hM hXc hX

end ContinuousLinearMap
