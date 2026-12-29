/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoopJet
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracConstantField
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.SmallBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Symmetries of the quartic loop coefficient

For a Clifford family `γ` with a chirality `U` (`U² = 1`, `U γ_μ = -γ_μ U`):

* **Reflections lift to spin**: for a unit vector `n` and the reflection `R` in `nᗮ`
  (`reflection_orthogonal_singleton_apply`: `R v = v - 2 ⟪n, v⟫ n`), `W = U (γ·n)` has the inverse
  `(γ·n) U` and conjugates `γ·v` to `γ·(R v)` and `ŝ(v)` to `ŝ(R v)`
  (`ContinuousLinearMap.IsCliffordFamily.reflection_lift_cliffordDot`,
  `IsCliffordFamily.reflection_lift_diracSymbol`), hence chains to reflected chains
  (`IsCliffordFamily.reflection_lift_diracChain`); loops, symmetrized loops and the loop
  coefficient are invariant under `(κ, X) ↦ (R κ, W X W⁻¹)`
  (`IsCliffordFamily.diracLoop_map_reflectLeg`, `IsCliffordFamily.loopCoeff_comp_reflectLeg`, by
  uniqueness of the expansion `norm_eq_zero_of_le_mul_sq`).
* **The quartic form**: for four legs, `quarticForm γ` is the multilinear form on `d × d` matrices
  with `Q(E_{a₀}, …, E_{a₃}) = Φ((e_{ν₀}, γ_{μ₀}), …)` (`quarticForm_single`), and the loop
  coefficient of legs `(κ_i, ∑_μ x_{iμ} γ_μ)` is `Q(κ_i ⊗ x_i)`
  (`IsCliffordFamily.loopCoeff_eq_quarticForm`).
* **Gauge invariance**: `Q` vanishes on `k ⊗ k` in any slot
  (`IsCliffordFamily.quarticForm_update_selfTensor`, from the transversality
  `IsCliffordFamily.loopCoeff_update_gauge`), hence only sees antisymmetric parts:
  `Q((m - mᵀ)/2) = Q(m)` (`IsCliffordFamily.quarticForm_antisymPart`).
* **Reflection invariance**: `Q(R m Rᵀ) = Q(m)` (`IsCliffordFamily.quarticForm_conj_reflMat`).

These are the gauge and rotation invariance of the large-mass quartic coefficient used in [PR1]
§2.2–2.3 (the reduction to the field strength and to `|B|⁴`), in momentum space.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.

## Searches

Mathlib `d13f23b7` has reflections (`Submodule.reflection`, `reflection_sub`) and
`Module.Basis.ext_multilinear`; no spin lift of a reflection to an operator Clifford family and no
Dirac loops. The carrier's `DiracLoop`, `DiracLoopJet` define the loop coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### Reflections -/

/-- The reflection `v ↦ v - 2 ⟪n, v⟫ n` in the hyperplane orthogonal to a unit vector `n`. -/
theorem reflection_orthogonal_singleton_apply {n : V} (hn : ‖n‖ = 1) (v : V) :
    (ℝ ∙ n)ᗮ.reflection v = v - (2 * ⟪n, v⟫_ℝ) • n := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hn]
  simp only [one_pow, div_one, RCLike.ofReal_one]
  rw [real_inner_comm]
  module

section Reflection

variable {U : F →L[ℂ] F}

/-- **The spin lift of a reflection**: `W = U (γ·n)` with `W⁻¹ = (γ·n) U`. -/
theorem IsCliffordFamily.cliffordDot_mul_self_unit (hγ : IsCliffordFamily γ) {n : V}
    (hn : ‖n‖ = 1) : cliffordDot γ n * cliffordDot γ n = 1 := by
  rw [hγ.cliffordDot_mul_self, hn]
  simp

theorem IsCliffordFamily.reflection_lift_mul_inv (hγ : IsCliffordFamily γ) (hU2 : U * U = 1)
    {n : V} (hn : ‖n‖ = 1) : U * cliffordDot γ n * (cliffordDot γ n * U) = 1 := by
  rw [show U * cliffordDot γ n * (cliffordDot γ n * U) =
    U * (cliffordDot γ n * cliffordDot γ n) * U by noncomm_ring,
    hγ.cliffordDot_mul_self_unit hn, mul_one, hU2]

theorem IsCliffordFamily.reflection_lift_inv_mul (hγ : IsCliffordFamily γ) (hU2 : U * U = 1)
    {n : V} (hn : ‖n‖ = 1) : cliffordDot γ n * U * (U * cliffordDot γ n) = 1 := by
  rw [show cliffordDot γ n * U * (U * cliffordDot γ n) =
    cliffordDot γ n * (U * U) * cliffordDot γ n by noncomm_ring, hU2, mul_one,
    hγ.cliffordDot_mul_self_unit hn]

omit [CompleteSpace F] in
theorem mul_cliffordDot_mul_eq_neg (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (v : V) : U * cliffordDot γ v * U = -cliffordDot γ v := by
  simp only [cliffordDot, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, hUγ, neg_mul, mul_assoc, hU2, mul_one, smul_neg]

/-- **The spin lift conjugates `γ·v` to `γ·(R v)`** for the reflection `R` in `nᗮ`. -/
theorem IsCliffordFamily.reflection_lift_cliffordDot (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1) (v : V) :
    U * cliffordDot γ n * cliffordDot γ v * (cliffordDot γ n * U) =
      cliffordDot γ ((ℝ ∙ n)ᗮ.reflection v) := by
  have hanti := hγ.cliffordDot_mul_add_mul n v
  have e : cliffordDot γ n * cliffordDot γ v * cliffordDot γ n =
      ((2 * ⟪n, v⟫_ℝ : ℝ) : ℂ) • cliffordDot γ n - cliffordDot γ v := by
    have h1 : cliffordDot γ n * cliffordDot γ v =
        ((2 * ⟪n, v⟫_ℝ : ℝ) : ℂ) • 1 - cliffordDot γ v * cliffordDot γ n := by
      rw [← hanti]; abel
    rw [h1, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hγ.cliffordDot_mul_self_unit hn,
      mul_one]
  rw [show U * cliffordDot γ n * cliffordDot γ v * (cliffordDot γ n * U) =
    U * (cliffordDot γ n * cliffordDot γ v * cliffordDot γ n) * U by noncomm_ring, e,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_cliffordDot_mul_eq_neg hU2 hUγ,
    mul_cliffordDot_mul_eq_neg hU2 hUγ, reflection_orthogonal_singleton_apply hn,
    cliffordDot_sub, cliffordDot_smul]
  simp only [smul_neg, sub_neg_eq_add]
  push_cast
  abel

theorem IsCliffordFamily.reflection_lift_diracSymbol (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1) (M : ℝ)
    (v : V) :
    U * cliffordDot γ n * diracSymbol γ M v * (cliffordDot γ n * U) =
      diracSymbol γ M ((ℝ ∙ n)ᗮ.reflection v) := by
  rw [diracSymbol, diracSymbol, LinearIsometryEquiv.norm_map, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    hγ.reflection_lift_mul_inv hU2 hn, mul_smul_comm, smul_mul_assoc,
    hγ.reflection_lift_cliffordDot hU2 hUγ hn]

/-- The reflection of a leg: `(κ, X) ↦ (R κ, W X W⁻¹)`. -/
noncomputable def reflectLeg (γ : Fin d → F →L[ℂ] F) (U : F →L[ℂ] F) (n : V)
    (p : V × (F →L[ℂ] F)) : V × (F →L[ℂ] F) :=
  ((ℝ ∙ n)ᗮ.reflection p.1, U * cliffordDot γ n * p.2 * (cliffordDot γ n * U))

/-- **The spin lift conjugates a chain to the reflected chain.** -/
theorem IsCliffordFamily.reflection_lift_diracChain (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1) (M : ℝ)
    (L : List (V × (F →L[ℂ] F))) (v : V) :
    U * cliffordDot γ n * diracChain γ M L v * (cliffordDot γ n * U) =
      diracChain γ M (L.map (reflectLeg γ U n)) ((ℝ ∙ n)ᗮ.reflection v) := by
  induction L generalizing v with
  | nil => exact hγ.reflection_lift_diracSymbol hU2 hUγ hn M v
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    rw [List.map_cons, diracChain_cons, diracChain_cons]
    simp only [reflectLeg]
    rw [← map_sub, ← ih, ← hγ.reflection_lift_diracSymbol hU2 hUγ hn]
    set W := U * cliffordDot γ n
    set W' := cliffordDot γ n * U
    have hWW : W' * W = 1 := hγ.reflection_lift_inv_mul hU2 hn
    calc W * (diracSymbol γ M v * X * diracChain γ M L (v - κ)) * W'
        = W * diracSymbol γ M v * (W' * W) * X * (W' * W) * diracChain γ M L (v - κ) * W' := by
          rw [hWW]; noncomm_ring
      _ = _ := by noncomm_ring

variable [FiniteDimensional ℂ F]

/-- **Loops are invariant under reflections.** -/
theorem IsCliffordFamily.diracLoop_map_reflectLeg (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1)
    (L : List (V × (F →L[ℂ] F))) :
    diracLoop γ (L.map (reflectLeg γ U n)) = diracLoop γ L := by
  have hR := ((ℝ ∙ n)ᗮ.reflection).measurePreserving
  rw [diracLoop, diracLoop,
    ← hR.integral_comp ((ℝ ∙ n)ᗮ.reflection).toHomeomorph.measurableEmbedding]
  congr 1
  funext v
  rw [← hγ.reflection_lift_diracChain hU2 hUγ hn, clmTrace_mul_comm, ← mul_assoc,
    hγ.reflection_lift_inv_mul hU2 hn, one_mul]

theorem IsCliffordFamily.diracLoopSym_comp_reflectLeg (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1) {m : ℕ}
    (ℓ : Fin m → V × (F →L[ℂ] F)) :
    diracLoopSym γ (reflectLeg γ U n ∘ ℓ) = diracLoopSym γ ℓ := by
  simp only [diracLoopSym]
  congr 1
  refine List.map_congr_left fun π _ ↦ ?_
  rw [← List.map_map, hγ.diracLoop_map_reflectLeg hU2 hUγ hn]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem reflectLeg_legsScale {m : ℕ} (n : V) (t : ℝ) (ℓ : Fin m → V × (F →L[ℂ] F)) :
    legsScale t (reflectLeg γ U n ∘ ℓ) = reflectLeg γ U n ∘ legsScale t ℓ := by
  funext i
  simp [legsScale, reflectLeg, map_smul]

omit [FiniteDimensional ℂ F] in
theorem IsCliffordFamily.reflectLeg_mem_span (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1)
    {p : V × (F →L[ℂ] F)} (hp : p.2 ∈ Submodule.span ℂ (Set.range γ)) :
    (reflectLeg γ U n p).2 ∈ Submodule.span ℂ (Set.range γ) := by
  obtain ⟨κ, X⟩ := p
  simp only at hp
  have hdot : ∀ w : V, cliffordDot γ w ∈ Submodule.span ℂ (Set.range γ) := fun w ↦
    Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  simp only [reflectLeg]
  induction hp using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨μ, rfl⟩ := hX
    rw [← cliffordDot_single (γ := γ) μ, hγ.reflection_lift_cliffordDot hU2 hUγ hn]
    exact hdot _
  | zero => simp
  | add X X' _ _ hX hX' =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hX hX'
  | smul c X _ hX =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hX

/-- **The loop coefficient is invariant under reflections.** -/
theorem IsCliffordFamily.loopCoeff_comp_reflectLeg (hγ : IsCliffordFamily γ)
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : V} (hn : ‖n‖ = 1) {m : ℕ}
    (hm : Even m) (hd : d < m) (ℓ : Fin m → V × (F →L[ℂ] F))
    (hX : ∀ i, (ℓ i).2 ∈ Submodule.span ℂ (Set.range γ)) :
    loopCoeff γ (reflectLeg γ U n ∘ ℓ) = loopCoeff γ ℓ := by
  have hX' : ∀ i, ((reflectLeg γ U n ∘ ℓ) i).2 ∈ Submodule.span ℂ (Set.range γ) := fun i ↦
    hγ.reflectLeg_mem_span hU2 hUγ hn (hX i)
  set C₁ := (List.finRange m).permutations'.length * (Module.finrank ℂ F *
    ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) * (2 * 5 ^ (2 * m + 1) *
      chainConst (List.ofFn (reflectLeg γ U n ∘ ℓ)))) *
        (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * m + 1)))
  set C₂ := (List.finRange m).permutations'.length * (Module.finrank ℂ F *
    ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) * (2 * 5 ^ (2 * m + 1) *
      chainConst (List.ofFn ℓ))) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * m + 1)))
  have h0 := norm_eq_zero_of_le_mul_sq (a := loopCoeff γ (reflectLeg γ U n ∘ ℓ) -
      loopCoeff γ ℓ) (C := C₁ + C₂) fun t ht0 ht1 ↦ by
    have hta : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have h1 := hγ.norm_diracLoopSym_legsScale_sub_le hU2 hUγ hm hd _ hX' hta
    have h2 := hγ.norm_diracLoopSym_legsScale_sub_le hU2 hUγ hm hd ℓ hX hta
    rw [reflectLeg_legsScale, hγ.diracLoopSym_comp_reflectLeg hU2 hUγ hn] at h1
    have htm : 0 < t ^ m := pow_pos ht0 m
    have key : t ^ m * ‖loopCoeff γ (reflectLeg γ U n ∘ ℓ) - loopCoeff γ ℓ‖ ≤
        t ^ m * ((C₁ + C₂) * t ^ 2) := by
      have e : (t : ℂ) ^ m * (loopCoeff γ (reflectLeg γ U n ∘ ℓ) - loopCoeff γ ℓ) =
          (diracLoopSym γ (legsScale t ℓ) - (t : ℂ) ^ m * loopCoeff γ ℓ) -
            (diracLoopSym γ (legsScale t ℓ) - (t : ℂ) ^ m *
              loopCoeff γ (reflectLeg γ U n ∘ ℓ)) := by ring
      have hn' : ‖(t : ℂ) ^ m * (loopCoeff γ (reflectLeg γ U n ∘ ℓ) - loopCoeff γ ℓ)‖ =
          t ^ m * ‖loopCoeff γ (reflectLeg γ U n ∘ ℓ) - loopCoeff γ ℓ‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [← hn', e]
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ C₂ * t ^ (m + 2) + C₁ * t ^ (m + 2) := by
            refine add_le_add (h2.trans (le_of_eq ?_)) (h1.trans (le_of_eq ?_))
            · simp only [C₂]; ring
            · simp only [C₁]; ring
        _ = t ^ m * ((C₁ + C₂) * t ^ 2) := by ring
    exact le_of_mul_le_mul_left key htm
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end Reflection

/-! ### The quartic form -/

variable [FiniteDimensional ℂ F]

/-- The basis leg `(e_ν, γ_μ)`. -/
noncomputable def basisLeg (γ : Fin d → F →L[ℂ] F) (a : Fin d × Fin d) : V × (F →L[ℂ] F) :=
  (EuclideanSpace.single a.1 1, γ a.2)

/-- **The quartic form** of the loop coefficient on `d × d` matrices (one matrix per leg):
`Q(m) = ∑_a Φ(e_{a₀}, …) ∏_i m_i(a_i)`. -/
irreducible_def quarticForm (γ : Fin d → F →L[ℂ] F) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 4 ↦ Matrix (Fin d) (Fin d) ℂ) ℂ :=
  ∑ a : Fin 4 → Fin d × Fin d, loopCoeff γ (basisLeg γ ∘ a) •
    (MultilinearMap.mkPiRing ℂ (Fin 4) (1 : ℂ)).compLinearMap
      (fun i ↦ Matrix.entryLinearMap ℂ ℂ (a i).1 (a i).2)

omit [CompleteSpace F] in
theorem quarticForm_apply (m : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ m = ∑ a : Fin 4 → Fin d × Fin d,
      loopCoeff γ (basisLeg γ ∘ a) * ∏ i, m i (a i).1 (a i).2 := by
  simp [quarticForm_def, mul_comm]

/-- Sums over `Fin 4 → α` as four nested sums. -/
theorem sum_fin_four_fun {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 4 → α) → M) :
    ∑ a, f a = ∑ c₀, ∑ c₁, ∑ c₂, ∑ c₃, f ![c₀, c₁, c₂, c₃] := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    { toFun := fun a ↦ (a 0, a 1, a 2, a 3)
      invFun := fun c ↦ ![c.1, c.2.1, c.2.2.1, c.2.2.2]
      left_inv := fun a ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun c ↦ rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The per-leg expansion over pairs. -/
theorem IsCliffordFamily.loopCoeff_update_eq_sum_pair (hγ : IsCliffordFamily γ)
    (hd : d < 9) (ℓ : Fin 4 → V × (F →L[ℂ] F)) (i : Fin 4) (κ : V) (x : Fin d → ℂ) :
    loopCoeff γ (Function.update ℓ i (κ, ∑ μ, x μ • γ μ)) = ∑ c : Fin d × Fin d,
      ((κ c.1 : ℂ) * x c.2) * loopCoeff γ (Function.update ℓ i (basisLeg γ c)) := by
  rw [hγ.loopCoeff_update_eq_sum (by omega), Fintype.sum_prod_type]
  rfl

/-- **The loop coefficient of legs `(κ_i, ∑_μ x_{iμ} γ_μ)` is the quartic form of the rank-one
matrices `κ_i ⊗ x_i`.** -/
theorem IsCliffordFamily.loopCoeff_eq_quarticForm (hγ : IsCliffordFamily γ) (hd : d < 9)
    (κ : Fin 4 → V) (x : Fin 4 → Fin d → ℂ) :
    loopCoeff γ (fun i ↦ (κ i, ∑ μ, x i μ • γ μ)) =
      quarticForm γ (fun i ↦ Matrix.of fun ν μ ↦ (κ i ν : ℂ) * x i μ) := by
  set ℓ : Fin 4 → V × (F →L[ℂ] F) := fun i ↦ (κ i, ∑ μ, x i μ • γ μ)
  set w : Fin 4 → Fin d × Fin d → ℂ := fun i c ↦ (κ i c.1 : ℂ) * x i c.2
  have step : ∀ (ℓ' : Fin 4 → V × (F →L[ℂ] F)) (i : Fin 4), ℓ' i = ℓ i →
      loopCoeff γ ℓ' = ∑ c, w i c * loopCoeff γ (Function.update ℓ' i (basisLeg γ c)) := by
    intro ℓ' i hi
    conv_lhs => rw [← Function.update_eq_self i ℓ', hi]
    rw [hγ.loopCoeff_update_eq_sum_pair hd]
  have e1 : loopCoeff γ ℓ = ∑ c₀, w 0 c₀ * ∑ c₁, w 1 c₁ * ∑ c₂, w 2 c₂ * ∑ c₃, w 3 c₃ *
      loopCoeff γ (Function.update (Function.update (Function.update (Function.update ℓ 0
        (basisLeg γ c₀)) 1 (basisLeg γ c₁)) 2 (basisLeg γ c₂)) 3 (basisLeg γ c₃)) := by
    rw [step ℓ 0 rfl]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    rw [step _ 1 (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [step _ 2 (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [step _ 3 (by simp)]
  rw [e1, quarticForm_apply, sum_fin_four_fun]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
    Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₃ _ ↦ ?_
  have hupd : Function.update (Function.update (Function.update (Function.update ℓ 0
      (basisLeg γ c₀)) 1 (basisLeg γ c₁)) 2 (basisLeg γ c₂)) 3 (basisLeg γ c₃) =
      basisLeg γ ∘ ![c₀, c₁, c₂, c₃] := by
    funext j; fin_cases j <;> simp
  rw [hupd, Fin.prod_univ_four]
  simp only [w, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

omit [CompleteSpace F] in
theorem quarticForm_single (a : Fin 4 → Fin d × Fin d) :
    quarticForm γ (fun j ↦ Matrix.single (a j).1 (a j).2 1) = loopCoeff γ (basisLeg γ ∘ a) := by
  rw [quarticForm_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
      by_contra h
      push Not at h
      exact hb (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [Matrix.single_apply_of_ne]
    intro h
    exact hj (Prod.ext h.1.symm h.2.symm)
  · simp

/-- The rank-one matrix `k ⊗ k` of a real vector. -/
noncomputable def selfTensor (k : V) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun x y ↦ (k x : ℂ) * k y

/-- **Transversality of the quartic form**: it vanishes when one slot is `k ⊗ k` and the others
are matrix units. -/
theorem IsCliffordFamily.quarticForm_update_selfTensor (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4)
    (a : Fin 4 → Fin d × Fin d) (i : Fin 4) (k : V) :
    quarticForm γ (Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 1) i
      (selfTensor k)) = 0 := by
  set κ : Fin 4 → V := fun j ↦ if j = i then k else EuclideanSpace.single (a j).1 1
  set x : Fin 4 → Fin d → ℂ := fun j μ ↦
    if j = i then (2 * Real.pi * Complex.I) * k μ else if μ = (a j).2 then 1 else 0
  have hlegs : (fun j ↦ (κ j, ∑ μ, x j μ • γ μ)) =
      Function.update (basisLeg γ ∘ a) i (k, gaugeVertex γ k) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [κ, x, ite_true, Function.update_self, gaugeVertex, cliffordDot,
        Finset.smul_sum, smul_smul]
    · simp only [κ, x, hj, ite_false, Function.update_of_ne hj, Function.comp_apply, basisLeg]
      simp [ite_smul]
  have hmats : (fun j ↦ Matrix.of fun ν μ ↦ (κ j ν : ℂ) * x j μ) =
      Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 1) i
        ((2 * Real.pi * Complex.I) • selfTensor k) := by
    funext j
    by_cases hj : j = i
    · subst hj
      ext ν μ
      simp only [κ, x, ite_true, Function.update_self, selfTensor, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      ring
    · ext ν μ
      simp only [κ, x, hj, ite_false, Function.update_of_ne hj, Matrix.of_apply,
        Matrix.single_apply, PiLp.single_apply]
      by_cases h1 : ν = (a j).1 <;> by_cases h2 : μ = (a j).2
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
  have h := hγ.loopCoeff_eq_quarticForm (by omega) κ x
  rw [hlegs, hmats, MultilinearMap.map_update_smul,
    hγ.loopCoeff_update_gauge hU2 hUγ (by decide) hd _ (fun j ↦ Submodule.subset_span
      ⟨(a j).2, rfl⟩) i k] at h
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact (smul_eq_zero.1 h.symm).resolve_left hc

omit [CompleteSpace F] in
theorem selfTensor_single (ν : Fin d) :
    selfTensor (EuclideanSpace.single ν (1 : ℝ)) = Matrix.single ν ν (1 : ℂ) := by
  ext x y
  simp only [selfTensor, Matrix.of_apply, PiLp.single_apply, Matrix.single_apply]
  by_cases hx : x = ν
  · subst hx
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

omit [CompleteSpace F] in
theorem selfTensor_single_add_single {ν μ : Fin d} (h : ν ≠ μ) :
    selfTensor (EuclideanSpace.single ν (1 : ℝ) + EuclideanSpace.single μ 1) =
      Matrix.single ν ν (1 : ℂ) + Matrix.single ν μ 1 + Matrix.single μ ν 1 +
        Matrix.single μ μ 1 := by
  ext x y
  simp only [selfTensor, Matrix.of_apply, PiLp.add_apply, PiLp.single_apply,
    Matrix.add_apply, Matrix.single_apply]
  by_cases hxν : x = ν <;> by_cases hxμ : x = μ <;> by_cases hyν : y = ν <;>
    by_cases hyμ : y = μ <;> simp_all [eq_comm]

/-- **The quartic form is antisymmetric in each slot**, on matrix units. -/
theorem IsCliffordFamily.quarticForm_update_single_swap (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4)
    (a : Fin 4 → Fin d × Fin d) (i : Fin 4) (ν μ : Fin d) :
    quarticForm γ (Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 1) i
        (Matrix.single μ ν 1)) =
      -quarticForm γ (Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 1) i
        (Matrix.single ν μ 1)) := by
  set m : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun j ↦ Matrix.single (a j).1 (a j).2 1
  have hdiag : ∀ ν, quarticForm γ (Function.update m i (Matrix.single ν ν 1)) = 0 := fun ν ↦ by
    rw [← selfTensor_single]
    exact hγ.quarticForm_update_selfTensor hU2 hUγ hd a i _
  by_cases h : ν = μ
  · subst h; rw [hdiag, neg_zero]
  · have h4 := hγ.quarticForm_update_selfTensor hU2 hUγ hd a i
      (EuclideanSpace.single ν 1 + EuclideanSpace.single μ 1)
    rw [selfTensor_single_add_single h, MultilinearMap.map_update_add,
      MultilinearMap.map_update_add, MultilinearMap.map_update_add, hdiag, hdiag] at h4
    linear_combination h4

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The antisymmetric part `M ↦ (M - Mᵀ)/2` of a matrix, as a linear map. -/
noncomputable def antisymPart (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (LinearMap.id - (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem antisymPart_apply (M : Matrix (Fin d) (Fin d) ℂ) :
    antisymPart d M = (1 / 2 : ℂ) • (M - M.transpose) := by
  simp [antisymPart]

/-- **The quartic form only sees the antisymmetric part of each slot.** -/
theorem IsCliffordFamily.quarticForm_comp_antisymPart (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4)
    (i : Fin 4) :
    (quarticForm γ).compLinearMap (Function.update (fun _ ↦ LinearMap.id) i (antisymPart d)) =
      quarticForm γ := by
  refine Module.Basis.ext_multilinear (fun _ ↦ Matrix.stdBasis ℂ (Fin d) (Fin d)) fun a ↦ ?_
  have hb : ∀ c : Fin d × Fin d, Matrix.stdBasis ℂ (Fin d) (Fin d) c = Matrix.single c.1 c.2 1 :=
    fun c ↦ by obtain ⟨x, y⟩ := c; exact Matrix.stdBasis_eq_single ℂ x y
  simp only [MultilinearMap.compLinearMap_apply, hb]
  have hf : (fun j ↦ Function.update (fun _ ↦ (LinearMap.id :
      Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] _)) i (antisymPart d) j (Matrix.single (a j).1 (a j).2 1)) =
      Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 1) i
        (antisymPart d (Matrix.single (a i).1 (a i).2 1)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hf, antisymPart_apply, Matrix.transpose_single, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_sub,
    hγ.quarticForm_update_single_swap hU2 hUγ hd a i (a i).1 (a i).2]
  have he : Function.update (fun j ↦ Matrix.single (a j).1 (a j).2 (1 : ℂ)) i
      (Matrix.single (a i).1 (a i).2 1) = fun j ↦ Matrix.single (a j).1 (a j).2 1 :=
    Function.update_eq_self i _
  rw [he, sub_neg_eq_add, ← two_mul, smul_eq_mul, ← mul_assoc]
  norm_num

/-- **The quartic form only sees antisymmetric parts**: `Q(m) = Q((m - mᵀ)/2)`. -/
theorem IsCliffordFamily.quarticForm_antisymPart (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4)
    (m : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ (fun j ↦ antisymPart d (m j)) = quarticForm γ m := by
  have h : ∀ (i : Fin 4) (m' : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
      quarticForm γ (Function.update m' i (antisymPart d (m' i))) = quarticForm γ m' := by
    intro i m'
    conv_rhs => rw [← hγ.quarticForm_comp_antisymPart hU2 hUγ hd i]
    rw [MultilinearMap.compLinearMap_apply]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  set m₁ := Function.update m 0 (antisymPart d (m 0))
  set m₂ := Function.update m₁ 1 (antisymPart d (m₁ 1))
  set m₃ := Function.update m₂ 2 (antisymPart d (m₂ 2))
  set m₄ := Function.update m₃ 3 (antisymPart d (m₃ 3))
  have e : (fun j ↦ antisymPart d (m j)) = m₄ := by
    funext j
    fin_cases j <;> simp [m₁, m₂, m₃, m₄]
  rw [e, h 3 m₃, h 2 m₂, h 1 m₁, h 0 m]

/-- The reflection matrix `R_{ab} = (R e_b)_a` of `(ℝ ∙ n)ᗮ.reflection`, with complex entries. -/
noncomputable def reflMat (n : V) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦ ((ℝ ∙ n)ᗮ.reflection (EuclideanSpace.single b 1) a : ℂ)

/-- Conjugation `M ↦ R M Rᵀ` by a matrix, as a linear map. -/
def conjTransposeLM (R : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun M := R * M * R.transpose
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- **The quartic form is invariant under reflections**: `Q(R m Rᵀ) = Q(m)`. -/
theorem IsCliffordFamily.quarticForm_conj_reflMat (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4)
    {n : V} (hn : ‖n‖ = 1) :
    (quarticForm γ).compLinearMap (fun _ ↦ conjTransposeLM (reflMat n)) = quarticForm γ := by
  refine Module.Basis.ext_multilinear (fun _ ↦ Matrix.stdBasis ℂ (Fin d) (Fin d)) fun a ↦ ?_
  have hb : ∀ c : Fin d × Fin d, Matrix.stdBasis ℂ (Fin d) (Fin d) c = Matrix.single c.1 c.2 1 :=
    fun c ↦ by obtain ⟨x, y⟩ := c; exact Matrix.stdBasis_eq_single ℂ x y
  simp only [MultilinearMap.compLinearMap_apply, hb, quarticForm_single]
  set R := (ℝ ∙ n)ᗮ.reflection
  set κ : Fin 4 → V := fun j ↦ R (EuclideanSpace.single (a j).1 1)
  set x : Fin 4 → Fin d → ℂ := fun j μ ↦ (R (EuclideanSpace.single (a j).2 1) μ : ℂ)
  have hmat : (fun j ↦ conjTransposeLM (reflMat n) (Matrix.single (a j).1 (a j).2 1)) =
      fun j ↦ Matrix.of fun ν μ ↦ (κ j ν : ℂ) * x j μ := by
    funext j
    ext ν μ
    simp only [conjTransposeLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Matrix.transpose_apply, reflMat, Matrix.of_apply, Matrix.single_apply, κ, x]
    simp [Finset.sum_ite_eq, ite_and, mul_comm]
    rfl
  have hlegs : (fun j ↦ (κ j, ∑ μ, x j μ • γ μ)) = reflectLeg γ U n ∘ (basisLeg γ ∘ a) := by
    funext j
    simp only [Function.comp_apply, reflectLeg, basisLeg, κ, x]
    congr 1
    rw [← cliffordDot_single (γ := γ), hγ.reflection_lift_cliffordDot hU2 hUγ hn]
    rfl
  rw [hmat, ← hγ.loopCoeff_eq_quarticForm (by omega), hlegs,
    hγ.loopCoeff_comp_reflectLeg hU2 hUγ hn (by decide) hd _ fun j ↦
      Submodule.subset_span ⟨(a j).2, rfl⟩]

end ContinuousLinearMap
