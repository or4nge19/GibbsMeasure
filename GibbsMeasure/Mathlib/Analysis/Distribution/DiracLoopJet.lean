/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoop
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Add
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The loop coefficient as a nested derivative, and its multilinearity

The words of a nested difference chain at `t = 0` sum to the **nested derivative chain**
`diracJetChain γ L = ŝ X₀ ∂_{-κ₀}[ŝ X₁ ∂_{-κ₁}[⋯ ŝ]]` at unit mass
(`ContinuousLinearMap.IsCliffordFamily.sum_chainWords_eq_diracJetChain`), from the line derivative
of a word (`IsCliffordFamily.hasDerivAt_diracWord_zero_sub_smul`); hence it is smooth
(`IsCliffordFamily.contDiff_diracJetChain`), integrable when `d < 2n + 1`
(`IsCliffordFamily.integrable_diracJetChain`), and the chain coefficient is
`chainCoeff γ L = ∫ tr diracJetChain γ L` (`IsCliffordFamily.chainCoeff_eq_integral`).

The nested derivative chain is linear in the momentum and in the vertex of each leg
(`IsCliffordFamily.diracJetChain_map_update_add_fst`, `…_smul_fst`, `…_add_snd`,
`…_smul_snd`), hence so is the loop coefficient (`IsCliffordFamily.loopCoeff_update_comb`), with
the per-leg coordinate expansion `Φ(…, (κ, ∑ x_μ γ_μ), …) = ∑_{ν μ} κ_ν x_μ Φ(…, (e_ν, γ_μ), …)`
(`IsCliffordFamily.loopCoeff_update_eq_sum`).

## Searches

Mathlib `d13f23b7` has no Dirac chains; the carrier's `DiracChain` and `DiracLoop` define the
words, the nested differences and the loop coefficient, without the derivative form.
-/

@[expose] public section

open MeasureTheory Filter

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### Words at `t = 0`: smoothness and line derivatives -/

theorem contDiff_diracWord_zero (w : List (V × (F →L[ℂ] F))) {n : WithTop ℕ∞} :
    ContDiff ℝ n (diracWord γ 1 0 w) := by
  induction w with
  | nil => exact contDiff_const
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    have h : diracWord γ 1 0 ((q, B) :: w) = fun v ↦ diracSymbol γ 1 v * B * diracWord γ 1 0 w v :=
      by funext v; simp [diracWord]
    rw [h]
    exact ((contDiff_diracSymbol γ one_ne_zero).mul contDiff_const).mul ih

/-- **The line derivative of a word at `t = 0`**: `d/dτ w₀(v - τ κ) = ∑_{w' ∈ δ_κ w} w'₀(v)`
at `τ = 0`. -/
theorem IsCliffordFamily.hasDerivAt_diracWord_zero_sub_smul (hγ : IsCliffordFamily γ)
    (w : List (V × (F →L[ℂ] F))) (v κ : V) :
    HasDerivAt (fun τ : ℝ ↦ diracWord γ 1 0 w (v - τ • κ))
      ((wordDelta γ κ w).map fun w' ↦ diracWord γ 1 0 w' v).sum 0 := by
  induction w with
  | nil => simpa [diracWord, wordDelta] using hasDerivAt_const (0 : ℝ) (1 : F →L[ℂ] F)
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    have hs := hγ.hasDerivAt_diracSymbol_sub_smul one_ne_zero v κ 0
    simp only [zero_smul, sub_zero] at hs
    have h := (hs.mul_const B).mul ih
    simp only [diracWord, zero_smul, sub_zero, zero_smul, sub_zero] at h ⊢
    convert h using 1
    simp only [wordDelta, List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      diracWord, zero_smul, sub_zero, diracWord_wordShift, List.sum_map_mul_left]
    noncomm_ring

/-! ### The nested derivative chain -/

/-- **The nested derivative chain**
`ŝ(v) X₀ ∂_{-κ₀}[ŝ X₁ ∂_{-κ₁}[⋯ ŝ X_{n-1} ∂_{-κ_{n-1}}[ŝ]]](v)` at unit mass. -/
noncomputable def diracJetChain (γ : Fin d → F →L[ℂ] F) :
    List (V × (F →L[ℂ] F)) → V → F →L[ℂ] F
  | [] => diracSymbol γ 1
  | (κ, X) :: L => fun v ↦ diracSymbol γ 1 v * X * fderiv ℝ (diracJetChain γ L) v (-κ)

theorem contDiff_sum_diracWord_zero (W : List (List (V × (F →L[ℂ] F)))) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun v ↦ (W.map fun w ↦ diracWord γ 1 0 w v).sum) := by
  induction W with
  | nil => simpa using contDiff_const
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (contDiff_diracWord_zero w).add ih

/-- **The words of a nested difference chain at `t = 0` sum to the nested derivative chain**. -/
theorem IsCliffordFamily.sum_chainWords_eq_diracJetChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) :
    (fun v ↦ ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum) = diracJetChain γ L := by
  induction L with
  | nil =>
    funext v
    simp [chainWords, diracWord, diracJetChain]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    funext v
    have hd : DifferentiableAt ℝ
        (fun v ↦ ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum) v :=
      (contDiff_sum_diracWord_zero (n := 1) _).differentiable one_ne_zero v
    have h1 := hd.hasDerivAt_sub_smul κ
    have h2 := HasDerivAt.list_sum_map (chainWords γ L) (x := 0)
      (f := fun w τ ↦ diracWord γ 1 0 w (v - τ • κ)) fun w _ ↦
        hγ.hasDerivAt_diracWord_zero_sub_smul w v κ
    rw [ih] at h1
    have e := h1.unique h2
    simp only [diracJetChain, e, chainWords, List.map_map, Function.comp_def, diracWord,
      zero_smul, sub_zero, List.sum_map_flatMap, List.sum_map_mul_left]

theorem IsCliffordFamily.contDiff_diracJetChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) {n : WithTop ℕ∞} : ContDiff ℝ n (diracJetChain γ L) := by
  rw [← hγ.sum_chainWords_eq_diracJetChain]
  exact contDiff_sum_diracWord_zero _

/-! ### Linearity of the nested derivative chain in each leg -/

section Legs

variable {ι : Type*} [DecidableEq ι]

omit [CompleteSpace F] in
theorem update_map_eq_of_notMem (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} {i : ι} (hi : i ∉ π)
    (p : V × (F →L[ℂ] F)) : π.map (Function.update ℓ i p) = π.map ℓ :=
  List.map_congr_left fun x hx ↦ Function.update_of_ne (fun (h : x = i) ↦ hi (h ▸ hx)) _ _

/-- A leg-wise relation `D(a) = r • D(b) + s • D(c)` holds when the vertex/momentum data at
the leg satisfy it at the head. -/
theorem IsCliffordFamily.diracJetChain_map_update_comb (hγ : IsCliffordFamily γ)
    (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} (hπ : π.Nodup) {i : ι} (hi : i ∈ π)
    (a b c : V × (F →L[ℂ] F)) (r s : ℂ)
    (hhead : ∀ G : V → F →L[ℂ] F, Differentiable ℝ G → ∀ v,
      diracSymbol γ 1 v * a.2 * fderiv ℝ G v (-a.1) =
        r • (diracSymbol γ 1 v * b.2 * fderiv ℝ G v (-b.1)) +
          s • (diracSymbol γ 1 v * c.2 * fderiv ℝ G v (-c.1))) :
    diracJetChain γ (π.map (Function.update ℓ i a)) =
      r • diracJetChain γ (π.map (Function.update ℓ i b)) +
        s • diracJetChain γ (π.map (Function.update ℓ i c)) := by
  induction π with
  | nil => simp at hi
  | cons j π ih =>
    rw [List.nodup_cons] at hπ
    by_cases hj : j = i
    · subst hj
      simp only [List.map_cons, Function.update_self, update_map_eq_of_notMem ℓ hπ.1]
      funext v
      exact hhead _ ((hγ.contDiff_diracJetChain (n := 1) _).differentiable one_ne_zero) v
    · have hi' : i ∈ π := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hj
        · exact h
      simp only [List.map_cons, Function.update_of_ne hj]
      funext v
      have hd := fun q : V × (F →L[ℂ] F) ↦
        (hγ.contDiff_diracJetChain (n := 1) (π.map (Function.update ℓ i q))).differentiable
          one_ne_zero v
      simp only [diracJetChain, Pi.add_apply, Pi.smul_apply, ih hπ.2 hi']
      rw [fderiv_add ((hd b).const_smul r) ((hd c).const_smul s), fderiv_const_smul (hd b),
        fderiv_const_smul (hd c)]
      simp only [add_apply, smul_apply, mul_add,
        mul_smul_comm]

theorem IsCliffordFamily.diracJetChain_map_update_add_fst (hγ : IsCliffordFamily γ)
    (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} (hπ : π.Nodup) {i : ι} (hi : i ∈ π)
    (κ κ' : V) (X : F →L[ℂ] F) :
    diracJetChain γ (π.map (Function.update ℓ i (κ + κ', X))) =
      diracJetChain γ (π.map (Function.update ℓ i (κ, X))) +
        diracJetChain γ (π.map (Function.update ℓ i (κ', X))) := by
  have h := hγ.diracJetChain_map_update_comb ℓ hπ hi (κ + κ', X) (κ, X) (κ', X) 1 1
    fun G _ v ↦ by simp only [neg_add, map_add, mul_add, one_smul]
  simpa using h

theorem IsCliffordFamily.diracJetChain_map_update_smul_fst (hγ : IsCliffordFamily γ)
    (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} (hπ : π.Nodup) {i : ι} (hi : i ∈ π)
    (t : ℝ) (κ : V) (X : F →L[ℂ] F) :
    diracJetChain γ (π.map (Function.update ℓ i (t • κ, X))) =
      (t : ℂ) • diracJetChain γ (π.map (Function.update ℓ i (κ, X))) := by
  have h := hγ.diracJetChain_map_update_comb ℓ hπ hi (t • κ, X) (κ, X) (κ, X) (t : ℂ) 0
    fun G _ v ↦ by
      simp only [zero_smul, add_zero, ← smul_neg, map_smul, mul_smul_comm, Complex.coe_smul]
  simpa using h

theorem IsCliffordFamily.diracJetChain_map_update_add_snd (hγ : IsCliffordFamily γ)
    (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} (hπ : π.Nodup) {i : ι} (hi : i ∈ π)
    (κ : V) (X X' : F →L[ℂ] F) :
    diracJetChain γ (π.map (Function.update ℓ i (κ, X + X'))) =
      diracJetChain γ (π.map (Function.update ℓ i (κ, X))) +
        diracJetChain γ (π.map (Function.update ℓ i (κ, X'))) := by
  have h := hγ.diracJetChain_map_update_comb ℓ hπ hi (κ, X + X') (κ, X) (κ, X') 1 1
    fun G _ v ↦ by simp only [mul_add, add_mul, one_smul]
  simpa using h

theorem IsCliffordFamily.diracJetChain_map_update_smul_snd (hγ : IsCliffordFamily γ)
    (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι} (hπ : π.Nodup) {i : ι} (hi : i ∈ π)
    (κ : V) (c : ℂ) (X : F →L[ℂ] F) :
    diracJetChain γ (π.map (Function.update ℓ i (κ, c • X))) =
      c • diracJetChain γ (π.map (Function.update ℓ i (κ, X))) := by
  have h := hγ.diracJetChain_map_update_comb ℓ hπ hi (κ, c • X) (κ, X) (κ, X) c 0
    fun G _ v ↦ by simp
  simpa using h

end Legs

/-! ### The chain and loop coefficients are multilinear -/

variable [FiniteDimensional ℂ F]

theorem IsCliffordFamily.integrable_diracJetChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hd : d < 2 * L.length + 1) :
    Integrable (diracJetChain γ L) := by
  rw [← hγ.sum_chainWords_eq_diracJetChain]
  have hρ := integrable_two_mul_one_add_norm_inv_pow (d := d) hd
  refine (hρ.const_mul ((chainWords γ L).length * chainConst L)).mono'
    (contDiff_sum_diracWord_zero (n := 0) _).continuous.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  refine (List.norm_sum_map_le_length_mul _ _ (C := chainConst L *
    (2 * (1 + ‖v‖)⁻¹) ^ (2 * L.length + 1)) fun w hw ↦ ?_).trans (le_of_eq (by ring))
  obtain ⟨-, h0, -, -⟩ := hγ.exists_norm_diracWord_sub_le w v
  rw [length_of_mem_chainWords hw] at h0
  exact h0.trans (by gcongr; exact hγ.wordWeight_le_chainConst hw)

theorem IsCliffordFamily.chainCoeff_eq_integral (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) :
    chainCoeff γ L = ∫ v, clmTrace F (diracJetChain γ L v) := by
  rw [chainCoeff, ← hγ.sum_chainWords_eq_diracJetChain]

section Legs

/-- A leg-wise linear relation of the nested derivative chains passes to the loop
coefficient. -/
theorem IsCliffordFamily.loopCoeff_update_comb (hγ : IsCliffordFamily γ) {n : ℕ}
    (hd : d < 2 * n + 1) (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n)
    (a b c : V × (F →L[ℂ] F)) (r s : ℂ)
    (h : ∀ π : List (Fin n), π.Nodup → i ∈ π →
      diracJetChain γ (π.map (Function.update ℓ i a)) =
        r • diracJetChain γ (π.map (Function.update ℓ i b)) +
          s • diracJetChain γ (π.map (Function.update ℓ i c))) :
    loopCoeff γ (Function.update ℓ i a) =
      r * loopCoeff γ (Function.update ℓ i b) + s * loopCoeff γ (Function.update ℓ i c) := by
  simp only [loopCoeff, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun π hπ ↦ ?_
  obtain ⟨hnd, hmem, hlen⟩ := mem_permutations'_finRange hπ
  have hint : ∀ q, Integrable fun v ↦ clmTrace F
      (diracJetChain γ (π.map (Function.update ℓ i q)) v) := fun q ↦
    (clmTrace F).toContinuousLinearMap.integrable_comp
      (hγ.integrable_diracJetChain _ (by rw [List.length_map, hlen]; exact hd))
  rw [hγ.chainCoeff_eq_integral, hγ.chainCoeff_eq_integral, hγ.chainCoeff_eq_integral,
    h π hnd (hmem i)]
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  rw [integral_add ((hint b).const_mul r) ((hint c).const_mul s), integral_const_mul,
    integral_const_mul]

/-- **The per-leg coordinate expansion of the loop coefficient**: a leg `(κ, ∑_μ x_μ γ_μ)`
expands as `∑_{ν μ} κ_ν x_μ` times the leg `(e_ν, γ_μ)`. -/
theorem IsCliffordFamily.loopCoeff_update_eq_sum (hγ : IsCliffordFamily γ) {n : ℕ}
    (hd : d < 2 * n + 1) (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n) (κ : V)
    (x : Fin d → ℂ) :
    loopCoeff γ (Function.update ℓ i (κ, ∑ μ, x μ • γ μ)) = ∑ ν, ∑ μ, ((κ ν : ℂ) * x μ) *
      loopCoeff γ (Function.update ℓ i (EuclideanSpace.single ν 1, γ μ)) := by
  -- linearity in the vertex
  have hX : ∀ (κ : V) (s : Finset (Fin d)), loopCoeff γ (Function.update ℓ i (κ, ∑ μ ∈ s,
      x μ • γ μ)) = ∑ μ ∈ s, x μ * loopCoeff γ (Function.update ℓ i (κ, γ μ)) := by
    intro κ s
    induction s using Finset.induction_on with
    | empty =>
      have h := hγ.loopCoeff_update_comb hd ℓ i (κ, 0) (κ, 0) (κ, 0) 0 0 fun π hπ hi ↦ by
        have := hγ.diracJetChain_map_update_smul_snd ℓ hπ hi κ 0 0
        simpa using this
      simpa using h
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, Finset.sum_insert hμ, ← ih]
      have h := hγ.loopCoeff_update_comb hd ℓ i (κ, x μ • γ μ + ∑ μ ∈ s, x μ • γ μ)
        (κ, γ μ) (κ, ∑ μ ∈ s, x μ • γ μ) (x μ) 1 fun π hπ hi ↦ by
          rw [hγ.diracJetChain_map_update_add_snd ℓ hπ hi,
            hγ.diracJetChain_map_update_smul_snd ℓ hπ hi, one_smul]
      rw [h, one_mul]
  -- linearity in the momentum
  have hκ : ∀ (X : F →L[ℂ] F) (s : Finset (Fin d)), loopCoeff γ (Function.update ℓ i
      (∑ ν ∈ s, κ ν • EuclideanSpace.single ν 1, X)) =
        ∑ ν ∈ s, (κ ν : ℂ) * loopCoeff γ (Function.update ℓ i (EuclideanSpace.single ν 1, X)) := by
    intro X s
    induction s using Finset.induction_on with
    | empty =>
      have h := hγ.loopCoeff_update_comb hd ℓ i (0, X) (0, X) (0, X) 0 0 fun π hπ hi ↦ by
        have := hγ.diracJetChain_map_update_smul_fst ℓ hπ hi 0 0 X
        simpa using this
      simpa using h
    | insert ν s hν ih =>
      rw [Finset.sum_insert hν, Finset.sum_insert hν, ← ih]
      have h := hγ.loopCoeff_update_comb hd ℓ i
        (κ ν • EuclideanSpace.single ν 1 + ∑ ν ∈ s, κ ν • EuclideanSpace.single ν 1, X)
        (EuclideanSpace.single ν 1, X) (∑ ν ∈ s, κ ν • EuclideanSpace.single ν 1, X)
        (κ ν : ℂ) 1 fun π hπ hi ↦ by
          rw [hγ.diracJetChain_map_update_add_fst ℓ hπ hi,
            hγ.diracJetChain_map_update_smul_fst ℓ hπ hi, one_smul]
      rw [h, one_mul]
  have hsum : κ = ∑ ν, κ ν • EuclideanSpace.single ν (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr κ).symm
  conv_lhs => rw [hsum]
  rw [hκ, Finset.sum_congr rfl fun ν _ ↦ by rw [hX, Finset.mul_sum]]
  simp only [mul_assoc]

end Legs

end ContinuousLinearMap
