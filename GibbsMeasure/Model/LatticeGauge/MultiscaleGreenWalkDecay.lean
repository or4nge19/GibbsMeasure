/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkWitness

/-!
# The exponential decay of the per-cube bounds of the walk expansion of `G'`

T. Bałaban, CMP 99 (1985), 389, (3.42), (3.47), (3.89), (3.92): the local propagators and the
defects of the walk expansion decay exponentially in the layer distance `ρ`, with constants
independent of the volume, the level and the field.

* `exists_norm_dirichletSolution_cellKernel_weighted_exp_le`: **(3.47) with Dirichlet conditions
  and an exponential weight**: a source with `ℓ^{m+2} ‖f‖ ≤ N e^{-t w}`, `w` `1`-Lipschitz for
  the layer distance, has a Dirichlet solution with `ℓ^m ‖ũ‖ ≤ B N e^{-t w}` and
  `ℓ^{m+1} ‖D ũ‖ ≤ B N e^{-t w}` for `0 ≤ t ≤ t₀` (`norm_apply_le_of_forall_cell_of_weight` on
  the cell bounds of `exists_norm_dirichletSolution_cellKernel_le`);
* `exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le`: the level-uniform (3.42) in the
  row norm with the weight `ℓ(y)⁻² e^{t ρ(x, y)}`;
* `exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le`: the level-uniform (3.89) with
  the weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}`, submultiplicative by the triangle inequality of `ρ`;
* `exists_nonconstant_weightedRowNorm_exp_le`: both at a non-flat witness with `t > 0`.

These are the per-cube bounds of (3.94) in the scales of a local geometry. **The walk expansion
in the exponential weight** (Corollary 3.8, (3.94)):

* `layerDist_le_layerDist_of_subset`: smaller domains give a larger layer distance
  (`SimpleGraph.weightedDist_map_le` at the identity: the layers decrease, the bond costs
  increase);
* `weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq`,
  `weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq`: the per-cube bounds in the
  exponential weights of a local geometry contained in `Ω` and agreeing with it on the support of
  the cutoff are bounds in the exponential weights of `Ω`;
* `layerScale_exp_weights`: `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}` is submultiplicative and
  `ℓ(y)⁻² e^{t ρ(x, y)}` is compatible with it, by the triangle inequality of `ρ`;
* `isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp`: from the per-cube bounds in the
  local exponential weights, `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ Nₚ c / (1 - Nₜ ε)` and the
  walks of length `n` contribute at most `Nₚ c (Nₜ ε)ⁿ` in that weight
  (`Matrix.weightedRowNorm_sum_map_norm_mul_walkProd_le` with the left factor `1`);
* `exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp`: **(3.94) level-uniform**,
  with the constants of the exponentially weighted (3.42) and (3.89);
* `exists_nonconstant_hasSum_walkProd_multiscaleOperator_of_local_exp`: at the
  two-cube witness of `exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`
  with `t > 0`.

The print bounds a walk term by `e^{-(1/2) δ₀ d(ω, y, y')}` with the distance `d(ω, y, y')`
relative to the walk (3.93), which is at least `ρ(y, y')`; here the walks of each length are
summed and the decay is in `ρ(y, y')`.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section ExpWeight

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The global inequalities (3.47) with Dirichlet conditions and an exponential weight**
(T. Bałaban, CMP 99 (1985) (3.47), `Ω₀ = S`, with the decay of (3.42)): for `L ≥ 2`, `a > 0`, a
lower bound `γ > 0` of the cell averages and `m` there are `B ≥ 0`, a rate `t₀ > 0`, a separation
`ϱ₀` and `α₀ > 0` such that under the hypotheses of
`exists_norm_dirichletSolution_cellKernel_weighted_le`, for every rate `0 ≤ t ≤ t₀` and every
`w` that is `1`-Lipschitz for the layer distance, a source `f` with
`ℓ(y)^{m+2} ‖f(y)‖ ≤ N e^{-t w(y)}` has the Dirichlet solution `ũ = G'(U) f` with
`ℓ(x)^m ‖ũ(x)‖ ≤ B N e^{-t w(x)}` and `ℓ(x)^{m+1} ‖(D_U ũ)(x, μ)‖ ≤ B N e^{-t w(x)}`: the
constants are independent of the volume, the level, the field and `w`. -/
theorem exists_norm_dirichletSolution_cellKernel_weighted_exp_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ w : (ι → ZMod n) → ℝ,
      (∀ x y, w x ≤ layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y + w y) →
      ∀ (f : (ι → ZMod n) × κ → ℂ) (N : ℝ),
      (∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤ N * Real.exp (-(t * w y))) →
      ∀ x : ι → ZMod n,
      layerScale L k Ω x ^ m *
          ‖euclideanField (dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) x‖ ≤
        B * N * Real.exp (-(t * w x)) ∧
      ∀ μ : ι, layerScale L k Ω x ^ (m + 1) * ‖euclideanField (torusDiffMatrix U *ᵥ
          dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) (x, μ)‖ ≤
        B * N * Real.exp (-(t * w x)) := by
  classical
  obtain ⟨B₀, δ', ϱ₀, α₀, hB₀, hδ', hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL ha hγ
  set d := Fintype.card ι
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  set ϱ₁ := max ϱ₀ (2 + 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ')
  have hϱ' : 2 + 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ' ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ' := by positivity
  have hϱ : 1 < ϱ₁ := by linarith only [hϱ', hX]
  have hkey : (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L ≤ δ' / 4 * (ϱ₁ - 1) := by
    have he : δ' / 4 * (4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ') =
        (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L := by field_simp
    have hh := mul_le_mul_of_nonneg_left (by linarith only [hϱ'] :
      4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ' ≤ ϱ₁ - 1) (by positivity : 0 ≤ δ' / 4)
    rwa [he] at hh
  have hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 / 2 * (ϱ₁ - 1) := by
    have hh : 0 ≤ 8 * (d : ℝ) * Real.log L := by positivity
    linarith only [hkey, hh]
  have hsum : 2 * (d : ℝ) * Real.log L ≤ δ' / 2 / 2 / 2 * (ϱ₁ - 1) := by
    have hh : 0 ≤ ((m + 2 : ℕ) : ℝ) * Real.log L := by positivity
    have hh' : 0 ≤ (d : ℝ) * Real.log L := by positivity
    linarith only [hkey, hh, hh']
  let C := B₀ * Real.exp (δ' * d) * (L : ℝ) ^ (m + 2) *
    (Real.exp (δ' / 2 / 2 * d) * layerSumConst d L (δ' / 2 / 2))
  have hS : 0 < layerSumConst d L (δ' / 2 / 2) :=
    layerSumConst_pos d L (by omega) (by positivity)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, δ' / 2, ϱ₁, α₀, hC, by positivity, hα₀,
    fun n _ k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc t ht htδ w hw f N hf x ↦
      ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀' : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hloc' := h n k Ω hgeom hsep₀ S hS₀' o ho ho' U M δ hM hδ hQ α hα hαδ hloc
  set Q := cellKernelMatrix L k Ω M
  set Bm := multiscaleOperatorOn S L k Ω U Q a
  set Tsol : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      Bm⁻¹.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val
  have hrestrict : ∀ f : (ι → ZMod n) × κ → ℂ, dirichletSolution S L k Ω U Q a f =
      dirichletSolution S L k Ω U Q a (fun y ↦ if y.1 ∈ S then f y else 0) := fun f ↦ by
    simp only [dirichletSolution]
    congr 2
    funext p
    simp [p.2]
  have hcell : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
            B₀ * layerScale L k Ω z ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω
              (cellSites L k Ω c) (cellSites_nonempty hc) z)) * m₀ ∧
          ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
              dirichletSolution S L k Ω U Q a f) (z, μ)‖ ≤
            B₀ * layerScale L k Ω z * Real.exp (-(δ' * infLayerDist L k Ω
              (cellSites L k Ω c) (cellSites_nonempty hc) z)) * m₀ := by
    intro c hc f m₀ hfc hm z
    set f' : (ι → ZMod n) × κ → ℂ := fun y ↦ if y.1 ∈ S then f y else 0
    have hfc' : ∀ y, f' y ≠ 0 → layerCorner L k Ω y.1 = c := fun y hy ↦ hfc y (by
      by_contra h0
      exact hy (by simp [f', h0]))
    have hfS' : ∀ y, f' y ≠ 0 → y.1 ∈ S := fun y hy ↦ by
      by_contra h0
      exact hy (by simp [f', h0])
    have hm' : ∀ y, ‖euclideanField f' y‖ ≤ m₀ := fun y ↦ by
      by_cases hy : y ∈ S
      · have : euclideanField f' y = euclideanField f y := by
          ext i
          simp [euclideanField, f', hy]
        rw [this]
        exact hm y
      · have : euclideanField f' y = 0 := by
          ext i
          simp [euclideanField, f', hy]
        rw [this, norm_zero]
        exact (norm_nonneg _).trans (hm y)
    rw [hrestrict f]
    exact hloc' c hc f' m₀ hfc' hfS' hm' z
  have hN : 0 ≤ N := by
    have hh := hf x
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg (pow_nonneg (layerScale_pos hgeom.one_le _).le _) (norm_nonneg _)).trans hh)
      (Real.exp_pos _)
  have hconst : (B₀ * Real.exp (2 * t * d)) * (L : ℝ) ^ (m + 2) *
      (Real.exp (δ' / 2 / 2 * d) * layerSumConst d L (δ' / 2 / 2)) ≤ C := by
    dsimp only [C]
    gcongr
    nlinarith only [htδ, mul_le_mul_of_nonneg_right htδ (Nat.cast_nonneg d)]
  constructor
  · have hh := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ
      (euclideanFieldLinearMap _ κ ∘ₗ Tsol) id hB₀
      (fun c hc f m₀ hfc hm z ↦ (hcell c hc f m₀ hfc hm z).1)
      ht (half_pos hδ') (by linarith only [htδ]) w hw m hq hsum f hf x
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hN) (Real.exp_pos _).le)
  · intro μ
    have hh := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ
      (euclideanFieldLinearMap _ κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ Tsol)
      Prod.fst hB₀ (p := 1)
      (fun c hc f m₀ hfc hm z ↦ by rw [pow_one]; exact (hcell c hc f m₀ hfc hm z.1).2 z.2)
      ht (half_pos hδ') (by linarith only [htδ]) w hw (m + 1) hq
      hsum f hf (x, μ)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hN) (Real.exp_pos _).le)

/-- **(3.42) level-uniform with the exponential weight, in the weighted row norm** (T. Bałaban,
CMP 99 (1985), 389, (3.42), first bound with its decay, read on rows): for `L ≥ 2`, `a > 0` and a
lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a rate `t₀ > 0`, a separation `ϱ₀`
and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ` only, such that under the
hypotheses of `exists_weightedRowNorm_chartInverse_multiscaleOperator_le` the Dirichlet
propagator satisfies `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G(x, y)| ≤ B √m` for every row `x` and every
`0 ≤ t ≤ t₀`, `ρ` the layer distance. -/
theorem exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
              Subtype.val)) : ℝ) ≤ B * Real.sqrt (Fintype.card κ) := by
  obtain ⟨B, t₀, ϱ₀, α₀, hB, ht₀, hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_exp_le (ι := ι) (κ := κ) hL ha hγ 0
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  refine ⟨B, t₀, ϱ₀, α₀, hB, ht₀, hα₀, fun n _ k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα
    hαδ hloc t ht htt ↦ ?_⟩
  set G := chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
    Subtype.val_injective.injOn)
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
      Subtype.val) with hG
  set ρ := layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω with hρ
  have hle : weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ r.1 y.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) G ≤
      (B * Real.sqrt (Fintype.card κ)).toNNReal := by
    refine weightedRowNorm_le_iff.2 fun r ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hBm, NNReal.coe_sum]
    change ∑ y, (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ r.1 y.1) * ‖G r y‖ ≤
      B * Real.sqrt (Fintype.card κ)
    set v : (ι → ZMod n) → ℝ := fun z ↦ (layerScale L k Ω z ^ 2)⁻¹ * Real.exp (t * ρ r.1 z)
      with hvdef
    have hv : ∀ z, 0 ≤ v z := fun z ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le
    have hsrc : ∀ z, layerScale L k Ω z ^ (0 + 2) * ‖euclideanField (fun y : (ι → ZMod n) × κ ↦
        (v y.1 : ℂ) * (star (G r y) / (‖G r y‖ : ℂ))) z‖ ≤
        Real.sqrt (Fintype.card κ) * Real.exp (-(t * -ρ r.1 z)) := fun z ↦ by
      have hℓ : 0 < layerScale L k Ω z ^ 2 := pow_pos (layerScale_pos (by omega) z) 2
      calc layerScale L k Ω z ^ (0 + 2) * ‖euclideanField (fun y : (ι → ZMod n) × κ ↦
            (v y.1 : ℂ) * (star (G r y) / (‖G r y‖ : ℂ))) z‖
          ≤ layerScale L k Ω z ^ 2 * (Real.sqrt (Fintype.card κ) * v z) := by
            rw [zero_add]
            exact mul_le_mul_of_nonneg_left (norm_euclideanField_star_div_norm_le (G r) hv z)
              hℓ.le
        _ = Real.sqrt (Fintype.card κ) * Real.exp (-(t * -ρ r.1 z)) := by
            rw [hvdef, mul_neg, neg_neg]
            rw [show layerScale L k Ω z ^ 2 * (Real.sqrt (Fintype.card κ) *
              ((layerScale L k Ω z ^ 2)⁻¹ * Real.exp (t * ρ r.1 z))) =
              Real.sqrt (Fintype.card κ) * Real.exp (t * ρ r.1 z) *
                (layerScale L k Ω z ^ 2 * (layerScale L k Ω z ^ 2)⁻¹) by ring,
              mul_inv_cancel₀ hℓ.ne', mul_one]
    have hw : ∀ x y, -ρ r.1 x ≤ ρ x y + -ρ r.1 y := fun x y ↦ by
      have h3 : ρ r.1 y ≤ ρ r.1 x + ρ x y :=
        layerDist_triangle torus_connected (Nat.cast_nonneg L) r.1 x y
      linarith
    have h1 := (h n k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc t ht htt
      (fun z ↦ -ρ r.1 z) hw _ _ hsrc r.1).1
    have hρself : ρ r.1 r.1 = 0 := layerDist_self (Nat.cast_nonneg L) r.1
    simp only [hρself, neg_zero, mul_zero, Real.exp_zero, mul_one, pow_zero, one_mul] at h1
    rw [dirichletSolution_eq_chartInverse_mulVec, ← hG] at h1
    refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ r.2)
    change _ = ‖(G *ᵥ fun z : (ι → ZMod n) × κ ↦
      (v z.1 : ℂ) * (star (G r z) / (‖G r z‖ : ℂ))) r‖
    have key := mulVec_star_div_norm_apply G (fun z ↦ v z.1) r
    beta_reduce at key
    rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hv y.1) (norm_nonneg _))]
  have := NNReal.coe_le_coe.2 hle
  rwa [Real.coe_toNNReal _ hBm] at this

/-- **(3.89) level-uniform with the exponential weight** (T. Bałaban, CMP 99 (1985), 389,
(3.88)–(3.89), with the decay `e^{-δ₀ (L^j η)^{-1} |y - y'|}` read in the layer distance): for
`L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a rate
`t₀ > 0`, a separation `ϱ₀ ≥ 1` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a`
and `γ` only, such that under the hypotheses of
`exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le` and for every `0 ≤ t ≤ t₀` the
defect `⁅χ, Δ'_a⁆ G_S χ` has weighted row norm at most `(d (1 + L²) ε₁ + ε₂ + a ε₃) B √m` in the
weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}`, `ρ` the layer distance: the exponential conjugation costs
the factor `e^{2 d t₀}` of the sites within layer distance `2 d` read by `Δ'_a`. -/
theorem exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 1 ≤ ϱ₀ ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ (χ : (ι → ZMod n) → ℝ) (ε₁ ε₂ ε₃ : ℝ), (∀ x, |χ x| ≤ 1) →
      (∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ ε₁ / layerScale L k Ω x) →
      (∀ x, |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
        ε₂ / layerScale L k Ω x ^ 2) →
      (∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → |χ x - χ y| ≤ ε₃) →
      (weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
          (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
            (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1
            y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
          (⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
              multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1)) : ℝ) ≤
        (Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
          (B * Real.sqrt (Fintype.card κ)) := by
  obtain ⟨B₀, t₀, ϱ₀, α₀, hB₀, ht₀, hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_exp_le (ι := ι) (κ := κ) hL ha hγ 0
  set B := B₀ * Real.exp (t₀ * (2 * Fintype.card ι)) with hBdef
  have hB : 0 ≤ B := mul_nonneg hB₀ (Real.exp_pos _).le
  refine ⟨B, t₀, max ϱ₀ 1, α₀, hB, ht₀, le_max_right _ _, hα₀, fun n _ k Ω hgeom hsep S hS o ho
    ho' U M δ hMk hδ hQ α hα hαδ hloc t ht htt χ ε₁ ε₂ ε₃ hχ h₁ h₂ h₃ ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), (1 : ℝ) * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hℓ : ∀ y : ι → ZMod n, 0 < layerScale L k Ω y := fun y ↦ layerScale_pos hL0 y
  set ρ := layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω with hρ
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (h₁ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (hℓ 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (h₂ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (hℓ 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (h₃ 0 0 rfl)
  set C := (Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
    (B * Real.sqrt (Fintype.card κ)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂)
    (mul_nonneg ha.le hε₃)) hBm
  set G := chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
    Subtype.val_injective.injOn)
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
      Subtype.val) with hG
  set H := cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1) with hH
  have hrow : ∀ r : (ι → ZMod n) × κ, ∑ y, (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 *
      Real.exp (t * ρ r.1 y.1) *
        ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) r y‖ ≤ C := by
    rintro ⟨x, i⟩
    dsimp only
    set K := ⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H with hK
    set f : (ι → ZMod n) × κ → ℂ := fun z ↦
      (((layerScale L k Ω x / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ x z.1) : ℝ) : ℂ) *
        (star (K (x, i) z) / (‖K (x, i) z‖ : ℂ)) with hf
    have key : (K *ᵥ f) (x, i) =
        ((∑ y, (layerScale L k Ω x / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ x y.1) *
          ‖K (x, i) y‖ : ℝ) : ℂ) := by
      rw [hf]
      exact mulVec_star_div_norm_apply K
        (fun z ↦ (layerScale L k Ω x / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ x z.1)) (x, i)
    have hsum : ∑ y, (layerScale L k Ω x / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ x y.1) *
        ‖K (x, i) y‖ =
        ‖(K *ᵥ f) (x, i)‖ := by
      rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))]
    have hKf : K *ᵥ f = ⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ
        dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a (H *ᵥ f) := by
      rw [dirichletSolution_eq_chartInverse_mulVec, ← hG, hK, ← mulVec_mulVec, ← mulVec_mulVec]
    set u := dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a (H *ᵥ f) with hu
    have hℓx := hℓ x
    have hℓx0 := hℓx.ne'
    have hsrc : ∀ y, layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (H *ᵥ f) y‖ ≤
        Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 * Real.exp (-(t * -ρ x y)) :=
        fun y ↦ by
      have h1 : ‖euclideanField f y‖ ≤ Real.sqrt (Fintype.card κ) *
          ((layerScale L k Ω x / layerScale L k Ω y) ^ 2 * Real.exp (t * ρ x y)) := by
        rw [hf]
        exact norm_euclideanField_star_div_norm_le (K (x, i))
          (v := fun y ↦ (layerScale L k Ω x / layerScale L k Ω y) ^ 2 * Real.exp (t * ρ x y))
          (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) y
      have h2 : ‖euclideanField (H *ᵥ f) y‖ ≤ ‖euclideanField f y‖ := by
        rw [hH, euclideanField_cutoffDiagonal_mulVec, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ y)
      have hy := (hℓ y).ne'
      calc layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (H *ᵥ f) y‖
          ≤ layerScale L k Ω y ^ 2 * (Real.sqrt (Fintype.card κ) *
            ((layerScale L k Ω x / layerScale L k Ω y) ^ 2 * Real.exp (t * ρ x y))) := by
            rw [zero_add]
            exact mul_le_mul_of_nonneg_left (h2.trans h1) (pow_nonneg (hℓ y).le 2)
        _ = Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 * Real.exp (-(t * -ρ x y)) := by
            rw [mul_neg, neg_neg, div_pow, show layerScale L k Ω y ^ 2 *
              (Real.sqrt (Fintype.card κ) * (layerScale L k Ω x ^ 2 / layerScale L k Ω y ^ 2 *
                Real.exp (t * ρ x y))) =
              Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 * Real.exp (t * ρ x y) *
                (layerScale L k Ω y ^ 2 / layerScale L k Ω y ^ 2) by ring,
              div_self (pow_ne_zero 2 hy), mul_one]
    have hw : ∀ y z, -ρ x y ≤ ρ y z + -ρ x z := fun y z ↦ by
      have h3 : ρ x z ≤ ρ x y + ρ y z :=
        layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z
      linarith
    have hux := fun z ↦ h n k Ω hgeom hsep₀ S hS₀ o ho ho' U M δ hMk hδ hQ α hα hαδ hloc t ht
      htt (fun z ↦ -ρ x z) hw (H *ᵥ f) _ hsrc z
    set N := Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 with hN
    have hN0 : 0 ≤ N := by positivity
    have hE : ∀ z, ρ x z ≤ 2 * Fintype.card ι →
        Real.exp (-(t * -ρ x z)) ≤ Real.exp (t₀ * (2 * Fintype.card ι)) := fun z hz ↦ by
      rw [mul_neg, neg_neg]
      exact Real.exp_le_exp.2 (mul_le_mul htt hz (layerDist_nonneg (Nat.cast_nonneg L) _ _)
        ht₀.le)
    have hu0 : ∀ z, ρ x z ≤ 2 * Fintype.card ι → ‖euclideanField u z‖ ≤ B * N := fun z hz ↦ by
      have h0 := (hux z).1
      rw [pow_zero, one_mul] at h0
      calc ‖euclideanField u z‖ ≤ B₀ * N * Real.exp (-(t * -ρ x z)) := h0
        _ ≤ B₀ * N * Real.exp (t₀ * (2 * Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left (hE z hz) (mul_nonneg hB₀ hN0)
        _ = B * N := by rw [hBdef]; ring
    have hu1 : ∀ z, ρ x z ≤ 2 * Fintype.card ι → ∀ μ, layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B * N := fun z hz μ ↦ by
      have h0 := (hux z).2 μ
      rw [zero_add, pow_one] at h0
      calc layerScale L k Ω z * ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖
          ≤ B₀ * N * Real.exp (-(t * -ρ x z)) := h0
        _ ≤ B₀ * N * Real.exp (t₀ * (2 * Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left (hE z hz) (mul_nonneg hB₀ hN0)
        _ = B * N := by rw [hBdef]; ring
    have hd1 : (1 : ℝ) ≤ 2 * Fintype.card ι := by
      have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      linarith
    have hxx : ρ x x ≤ 2 * Fintype.card ι := by
      rw [hρ, layerDist_self (Nat.cast_nonneg L)]
      positivity
    have hxe : ∀ μ : ι, ρ x (x - Pi.single μ 1) ≤ 2 * Fintype.card ι := fun μ ↦ by
      have h1 := (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le
        (x - Pi.single μ 1) μ).1
      rw [sub_add_cancel, layerDist_comm (Nat.cast_nonneg L)] at h1
      exact h1.trans ((inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _)).trans hd1)
    have hcellρ : ∀ y, layerCorner L k Ω y = layerCorner L k Ω x → ρ x y ≤ 2 * Fintype.card ι :=
      fun y hy ↦ layerDist_le_of_layerCorner_eq hgeom.one_le hgeom.nested hgeom.block hy.symm
    have hfwd : ∀ μ : ι, |χ (x + Pi.single μ 1) - χ x| *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
          ε₁ * (B * Real.sqrt (Fintype.card κ)) := fun μ ↦ by
      have hp := h₁ x μ
      have hp0 : 0 ≤ ε₁ / layerScale L k Ω x := (abs_nonneg _).trans hp
      have hq : ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
          B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x := by
        refine le_of_mul_le_mul_left ?_ hℓx
        calc layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖
            ≤ B * N := hu1 x hxx μ
          _ = layerScale L k Ω x * (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) := by
            rw [hN]
            ring
      calc |χ (x + Pi.single μ 1) - χ x| * ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖
          ≤ ε₁ / layerScale L k Ω x *
            (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) :=
            mul_le_mul hp hq (norm_nonneg _) hp0
        _ = ε₁ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [show ε₁ / layerScale L k Ω x *
              (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) =
              ε₁ / layerScale L k Ω x * layerScale L k Ω x * (B * Real.sqrt (Fintype.card κ))
              by ring, div_mul_cancel₀ ε₁ hℓx0]
    have hbwd : ∀ μ : ι, |χ (x - Pi.single μ 1) - χ x| *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖ ≤
          ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2 := fun μ ↦ by
      have hp : |χ (x - Pi.single μ 1) - χ x| ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) := by
        have := h₁ (x - Pi.single μ 1) μ
        rwa [sub_add_cancel, abs_sub_comm] at this
      have hp0 : 0 ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) := (abs_nonneg _).trans hp
      have hℓx' := hℓ (x - Pi.single μ 1)
      have hlay : layer k Ω x ≤ layer k Ω (x - Pi.single μ 1) + 1 := by
        have := layer_add_single_le hgeom hsep₁ le_rfl (x - Pi.single μ 1) μ
        rwa [sub_add_cancel] at this
      have hsc : layerScale L k Ω x ≤ L * layerScale L k Ω (x - Pi.single μ 1) :=
        layerScale_le_mul hgeom.one_le hlay
      have hsc2 : layerScale L k Ω x ^ 2 ≤
          (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hℓx.le hsc 2
      have hq : ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖ ≤
          B * Real.sqrt (Fintype.card κ) * (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) := by
        refine le_of_mul_le_mul_left ?_ hℓx'
        calc layerScale L k Ω (x - Pi.single μ 1) *
              ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖
            ≤ B * N := hu1 _ (hxe μ) μ
          _ = B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 := by
            rw [hN]
            ring
          _ ≤ B * Real.sqrt (Fintype.card κ) *
              ((L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsc2 hBm
          _ = layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
              (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) := by ring
      calc |χ (x - Pi.single μ 1) - χ x| *
            ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖
          ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
            (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) :=
            mul_le_mul hp hq (norm_nonneg _) hp0
        _ = ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2 := by
            rw [show ε₁ / layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
              (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) =
              ε₁ / layerScale L k Ω (x - Pi.single μ 1) * layerScale L k Ω (x - Pi.single μ 1) *
                (B * Real.sqrt (Fintype.card κ) * (L : ℝ) ^ 2) by ring,
              div_mul_cancel₀ ε₁ hℓx'.ne']
            ring
    have hlap : |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| *
        ‖euclideanField u x‖ ≤ ε₂ * (B * Real.sqrt (Fintype.card κ)) := by
      calc |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| *
            ‖euclideanField u x‖
          ≤ ε₂ / layerScale L k Ω x ^ 2 * (B * N) :=
            mul_le_mul (h₂ x) (hu0 x hxx) (norm_nonneg _) (div_nonneg hε₂ (by positivity))
        _ = ε₂ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [hN, show ε₂ / layerScale L k Ω x ^ 2 *
              (B * (Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2)) =
              ε₂ / layerScale L k Ω x ^ 2 * layerScale L k Ω x ^ 2 *
                (B * Real.sqrt (Fintype.card κ)) by ring,
              div_mul_cancel₀ ε₂ (pow_ne_zero 2 hℓx0)]
    have hcell : |cellWeight L k Ω a (layerCorner L k Ω x)| *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          |χ x - χ y| * ‖euclideanField u y‖ ≤ a * ε₃ * (B * Real.sqrt (Fintype.card κ)) := by
      have hcard := card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block
        (layerCorner_layerCorner hL0 hgeom.nested hgeom.block x)
      rw [layerScale_layerCorner hgeom] at hcard
      have hW0 : 0 ≤ a / layerScale L k Ω x ^ (2 + Fintype.card ι) :=
        div_nonneg ha.le (pow_nonneg hℓx.le _)
      have hW : |cellWeight L k Ω a (layerCorner L k Ω x)| =
          a / layerScale L k Ω x ^ (2 + Fintype.card ι) := by
        rw [cellWeight, layerScale_layerCorner hgeom, abs_of_nonneg hW0]
      have hsumle : ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          |χ x - χ y| * ‖euclideanField u y‖ ≤
          layerScale L k Ω x ^ Fintype.card ι * (ε₃ * (B * N)) := by
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [Finset.mem_filter] at hy
        exact mul_le_mul (h₃ x y hy.2.symm) (hu0 y (hcellρ y hy.2)) (norm_nonneg _) hε₃
      rw [hW]
      calc a / layerScale L k Ω x ^ (2 + Fintype.card ι) *
            ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
              |χ x - χ y| * ‖euclideanField u y‖
          ≤ a / layerScale L k Ω x ^ (2 + Fintype.card ι) *
            (layerScale L k Ω x ^ Fintype.card ι * (ε₃ * (B * N))) :=
            mul_le_mul_of_nonneg_left hsumle hW0
        _ = a * ε₃ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [hN, pow_add, show a / (layerScale L k Ω x ^ 2 *
              layerScale L k Ω x ^ Fintype.card ι) * (layerScale L k Ω x ^ Fintype.card ι *
                (ε₃ * (B * (Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2)))) =
              a * ε₃ * (B * Real.sqrt (Fintype.card κ)) * ((layerScale L k Ω x ^ 2 *
                layerScale L k Ω x ^ Fintype.card ι) / (layerScale L k Ω x ^ 2 *
                  layerScale L k Ω x ^ Fintype.card ι)) by ring,
              div_self (mul_pos (pow_pos hℓx 2) (pow_pos hℓx _)).ne', mul_one]
    rw [hsum, hKf]
    calc ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u) (x, i)‖
        ≤ ‖euclideanField
            (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u) x‖ :=
          PiLp.norm_apply_le
            (euclideanField (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u)
              x) i
      _ ≤ _ := norm_euclideanField_lie_cutoffDiagonal_multiscaleOperator_le
          hMk.norm_le U χ a u x
      _ ≤ (∑ _μ : ι, (ε₁ * (B * Real.sqrt (Fintype.card κ)) +
            ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2)) +
          ε₂ * (B * Real.sqrt (Fintype.card κ)) + a * ε₃ * (B * Real.sqrt (Fintype.card κ)) :=
          add_le_add (add_le_add (Finset.sum_le_sum fun μ _ ↦ add_le_add (hfwd μ) (hbwd μ))
            hlap) hcell
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]
          ring
  have hle : weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
            (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω r.1
            y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
      (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) ≤ C.toNNReal := by
    refine weightedRowNorm_le_iff.2 fun r ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0, NNReal.coe_sum]
    change ∑ y, (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ r.1 y.1) *
      ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) r y‖ ≤ C
    exact hrow r
  have := NNReal.coe_le_coe.2 hle
  rwa [Real.coe_toNNReal _ hC0] at this


/-- **The exponentially weighted level-uniform (3.42) and (3.89) at a non-flat witness**
(`exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le`,
`exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le` at the data of
`exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus, the depth-`2` geometry `Ω` with
`Ω₁` proper and `Ω₂` nonempty, a field that is not constant, the proper Dirichlet domain `Ω₀`, the
non-constant cutoff of a cube, and a rate `t > 0` at which both exponentially weighted bounds
hold with the constants of the two theorems. -/
theorem exists_nonconstant_weightedRowNorm_exp_le [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (S : Finset (ι → ZMod (towerSize L N 2))) (χ : (ι → ZMod (towerSize L N 2)) → ℝ)
      (ε₁ ε₂ ε₃ B₁ B₂ t : ℝ),
      (∃ l l', U l ≠ U l') ∧ (∃ x, x ∉ S) ∧ (∃ x, x ∉ Ω 1) ∧ (Ω 2).Nonempty ∧
      (∃ x y, χ x ≠ χ y) ∧ 0 < t ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 2)) × κ ↦
          (⟨(layerScale L 2 Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))) (L : ℝ) 2 Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L 2 Ω U (cellKernelMatrix L 2 Ω
              (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a).submatrix Subtype.val
              Subtype.val)) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card κ) ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 2)) × κ ↦
          (⟨(layerScale L 2 Ω r.1 / layerScale L 2 Ω y.1) ^ 2 * Real.exp (t * layerDist
            (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))))
            (L : ℝ) 2 Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
          (⁅cutoffDiagonal (fun z : (ι → ZMod (towerSize L N 2)) × κ ↦ χ z.1),
              multiscaleOperator L 2 Ω U (cellKernelMatrix L 2 Ω
                (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L 2 Ω U (cellKernelMatrix L 2 Ω
                (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun z : (ι → ZMod (towerSize L N 2)) × κ ↦ χ z.1)) : ℝ) ≤
        (Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
          (B₂ * Real.sqrt (Fintype.card κ)) := by
  classical
  obtain ⟨γ, hγ, H⟩ :=
    exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le (κ := κ) hL hμν ha
  obtain ⟨B₁, t₁, ϱ₁, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱ₂, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨N, hN0, Ω, U, S, δ, α, χ, ε₁, ε₂, ε₃, hUne, -, hS', hΩ1, hΩ2, hχne, hgeom, hsep, hS,
    hMk, hδ, hQ, hα, hαδ, hloc, hχ1, hχ2, hχ3, hχ4⟩ :=
    H (max ϱ₁ ϱ₂) (min α₁ α₂) (lt_min hα₁ hα₂)
  refine ⟨N, hN0, Ω, U, S, χ, ε₁, ε₂, ε₃, B₁, B₂, min t₁ t₂, hUne, hS', hΩ1, hΩ2, hχne,
    lt_min ht₁ ht₂, hB₁, hB₂, ?_, ?_⟩
  · exact h₁ _ 2 Ω hgeom (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)) S
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)) univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) U _ δ hMk hδ hQ α hα
      (hαδ.trans (min_le_left _ _)) hloc (min t₁ t₂) (le_min ht₁.le ht₂.le) (min_le_left _ _)
  · exact h₂ _ 2 Ω hgeom (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (hsep j hj hjk x hx y hy)) S
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_right _ _) (hS x hx y hy)) univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) U _ δ hMk hδ hQ α hα
      (hαδ.trans (min_le_right _ _)) hloc (min t₁ t₂) (le_min ht₁.le ht₂.le) (min_le_right _ _)
      χ ε₁ ε₂ ε₃ hχ1 hχ2 hχ3 hχ4

end ExpWeight

section LayerDistSubset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {L : ℝ} {k : ℕ} {Ω Ω' : ℕ → Finset V}

/-- **Smaller domains, larger layer distance**: if `Ω'_j ⊆ Ω_j` for every `j` and `L ≥ 1`, the
layers of `Ω'` are at most those of `Ω`, so every bond costs at least as much for `Ω'`, and the
layer distance of `Ω` is at most that of `Ω'` between reachable sites
(`SimpleGraph.weightedDist_map_le` at the identity). -/
theorem layerDist_le_layerDist_of_subset (hL : 1 ≤ L) (h : ∀ j, Ω' j ⊆ Ω j) {x y : V}
    (hxy : G.Reachable x y) : layerDist G L k Ω x y ≤ layerDist G L k Ω' x y :=
  weightedDist_map_le (layerCost_nonneg (zero_le_one.trans hL)) id (fun _ _ huv ↦ Or.inr huv)
    (fun _ _ _ ↦ pow_le_pow_of_le_one (inv_nonneg.2 (zero_le_one.trans hL))
      (inv_le_one_of_one_le₀ hL) (max_le_max
        (Nat.findGreatest_mono_left (fun j hj ↦ h j hj) k)
        (Nat.findGreatest_mono_left (fun j hj ↦ h j hj) k))) hxy

end LayerDistSubset

section ExpTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {L : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)}

/-- **The piece `h G h` in the weight `ℓ(y)⁻² e^{t ρ(x, y)}` of an agreeing geometry**: if
`|χ| ≤ 1`, the layers of `Ω` and `Ω'` agree on the support of `χ`, `ρ ≤ ρ'` and `t ≥ 0`, then
`‖h G h‖ ≤ ‖G‖` for the weights `ℓ(y)⁻² e^{t ρ(x, y)}` of `Ω` on the left and
`ℓ'(y)⁻² e^{t ρ'(x, y)}` of `Ω'` on the right. -/
theorem weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq {χ : (ι → ZMod n) → ℝ}
    (hχ : ∀ x, |χ x| ≤ 1) (hlay : ∀ x, χ x ≠ 0 → layer k Ω' x = layer k Ω x)
    {ρ ρ' : (ι → ZMod n) → (ι → ZMod n) → ℝ} (hρ : ∀ x y, ρ x y ≤ ρ' x y) {t : ℝ} (ht : 0 ≤ t)
    (G : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1) * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) ≤
      weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t * ρ' r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) G := by
  refine weightedRowNorm_mono_of_ne_zero (fun x y hxy ↦ ?_) (fun x y ↦ ?_)
  · rw [cutoffDiagonal, mul_diagonal] at hxy
    have hy : χ y.1 ≠ 0 := fun h0 ↦ hxy (by simp [h0])
    have hl : layerScale L k Ω' y.1 = layerScale L k Ω y.1 := by
      simp only [layerScale, hlay y.1 hy]
    refine NNReal.coe_le_coe.1 ?_
    change (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 y.1) ≤
      (layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t * ρ' x.1 y.1)
    rw [hl]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hρ _ _) ht))
      (inv_nonneg.2 (sq_nonneg _))
  · rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, cutoffDiagonal, mul_diagonal,
      diagonal_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hχ y.1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hχ x.1))

/-- **The defect in the weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}` of an agreeing geometry**: under
the hypotheses of `layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero`, if `ρ ≤ ρ'` and
`t ≥ 0`, the weighted row norms of `⁅h, Δ'⁆ G h` for the weights `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}`
of `Ω` and `(ℓ'(x) / ℓ'(y))² e^{t ρ'(x, y)}` of `Ω'` satisfy `‖·‖_Ω ≤ ‖·‖_{Ω'}`. -/
theorem weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M' : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : ℝ)
    {χ : (ι → ZMod n) → ℝ}
    (hlay : ∀ x, χ x ≠ 0 → layer k Ω' x = layer k Ω x ∧ ∀ μ,
      layer k Ω' (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ω' (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    {ρ ρ' : (ι → ZMod n) → (ι → ZMod n) → ℝ} (hρ : ∀ x y, ρ x y ≤ ρ' x y) {t : ℝ} (ht : 0 ≤ t)
    (G : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ r.1 y.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1),
            multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) ≤
      weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω' r.1 / layerScale L k Ω' y.1) ^ 2 * Real.exp (t * ρ' r.1 y.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1),
            multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) := by
  refine weightedRowNorm_mono_of_ne_zero (fun r y hry ↦ ?_) (fun _ _ ↦ le_rfl)
  obtain ⟨h1, h2⟩ :=
    layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero hgeom hgeom' U M' a hlay G hry
  have e1 : layerScale L k Ω' r.1 = layerScale L k Ω r.1 := by simp only [layerScale, h1]
  have e2 : layerScale L k Ω' y.1 = layerScale L k Ω y.1 := by simp only [layerScale, h2]
  refine NNReal.coe_le_coe.1 ?_
  change (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ r.1 y.1) ≤
    (layerScale L k Ω' r.1 / layerScale L k Ω' y.1) ^ 2 * Real.exp (t * ρ' r.1 y.1)
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hρ _ _) ht))
    (sq_nonneg _)

omit [DecidableEq ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The exponential weights of the walk expansion**: for `L ≥ 1`, a function `ρ` with the
triangle inequality and `t ≥ 0`, the walk weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}` is positive and
submultiplicative, the first-factor weight `ℓ(y)⁻² e^{t ρ(x, y)}` is positive, and
`ℓ(z)⁻² e^{t ρ(x, z)} ≤ ℓ(y)⁻² e^{t ρ(x, y)} (ℓ(y) / ℓ(z))² e^{t ρ(y, z)}`. -/
theorem layerScale_exp_weights (hL : 0 < L) {ρ : (ι → ZMod n) → (ι → ZMod n) → ℝ}
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x y : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ x.1 y.1),
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0) ≠ 0) ∧
    (∀ x y z : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ x.1 z.1),
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0) ≤
        ⟨(layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ x.1 y.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ *
        ⟨(layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ y.1 z.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩) ∧
    (∀ x y : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 y.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) ≠ 0) ∧
    (∀ x y z : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω z.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 z.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) ≤
        ⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ *
        ⟨(layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ y.1 z.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩) := by
  have hℓ : ∀ y : ι → ZMod n, 0 < layerScale L k Ω y := fun y ↦ layerScale_pos hL y
  have he : ∀ x y z : (ι → ZMod n) × κ, Real.exp (t * ρ x.1 z.1) ≤
      Real.exp (t * ρ x.1 y.1) * Real.exp (t * ρ y.1 z.1) := fun x y z ↦ by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hρ _ _ _) ht)
  refine ⟨fun x y h ↦ (mul_pos (pow_pos (div_pos (hℓ x.1) (hℓ y.1)) 2)
      (Real.exp_pos _)).ne' (congrArg Subtype.val h), fun x y z ↦ ?_,
    fun x y h ↦ (mul_pos (inv_pos.2 (pow_pos (hℓ y.1) 2)) (Real.exp_pos _)).ne'
      (congrArg Subtype.val h), fun x y z ↦ ?_⟩
  · refine NNReal.coe_le_coe.1 ?_
    change (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ x.1 z.1) ≤
      (layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρ x.1 y.1) *
        ((layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ y.1 z.1))
    have hm : (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 =
        (layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 *
          (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 := by
      rw [← mul_pow, div_mul_div_cancel₀ (hℓ y.1).ne']
    calc (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ x.1 z.1)
        ≤ (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 *
            (Real.exp (t * ρ x.1 y.1) * Real.exp (t * ρ y.1 z.1)) :=
          mul_le_mul_of_nonneg_left (he x y z) (sq_nonneg _)
      _ = _ := by rw [hm]; ring
  · refine NNReal.coe_le_coe.1 ?_
    change (layerScale L k Ω z.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 z.1) ≤
      (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 y.1) *
        ((layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 * Real.exp (t * ρ y.1 z.1))
    have hm : (layerScale L k Ω z.1 ^ 2)⁻¹ =
        (layerScale L k Ω y.1 ^ 2)⁻¹ * (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hℓ y.1).ne'), one_div]
    calc (layerScale L k Ω z.1 ^ 2)⁻¹ * Real.exp (t * ρ x.1 z.1)
        ≤ (layerScale L k Ω z.1 ^ 2)⁻¹ *
            (Real.exp (t * ρ x.1 y.1) * Real.exp (t * ρ y.1 z.1)) :=
          mul_le_mul_of_nonneg_left (he x y z) (inv_nonneg.2 (sq_nonneg _))
      _ = _ := by rw [hm]; ring

end ExpTransfer

section ExpAssemblyFromBounds

open Parametrix PEquiv SimpleGraph

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The walk expansion of `G'` with the exponential weight, from the bounds of the local
propagators** (T. Bałaban, CMP 99 (1985), 389, (3.89)–(3.94)). Under the hypotheses of
`isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`, with local geometries contained in `Ω`
(`Ω'ᵢ j ⊆ Ω j`, as for the localized sequences `Ω_n ∩ B_n`), a rate `t ≥ 0` and the per-cube
bounds read in the local exponential weights, `∑_y ℓ'(y)⁻² e^{t ρ'(x, y)} |G'_□(x, y)| ≤ c` and
the defects at most `ε` in `(ℓ'(x) / ℓ'(y))² e^{t ρ'(x, y)}` (`ℓ'`, `ρ'` the scales and the layer
distance of `Ω'ᵢ`), with `Nₜ ε < 1`: `Δ'_a` is invertible, `G'` is the absolutely convergent sum
of the walk terms, `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ Nₚ c / (1 - Nₜ ε)`, and the walks of
length `n` contribute `∑_y ℓ(y)⁻² e^{t ρ(x, y)} ∑_{|ω| = n} |G'_ω(x, y)| ≤ Nₚ c (Nₜ ε)ⁿ`, in the
scales `ℓ` and the layer distance `ρ` of `Ω`. -/
theorem isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp
    (hgeom : IsMultiscaleGeometry L k Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {I : Type*} [Fintype I] {Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom' : ∀ i, IsMultiscaleGeometry L k (Ω' i)) (hsub : ∀ i j, Ω' i j ⊆ Ω j)
    (S : I → Finset (ι → ZMod (towerSize L N K)))
    (hinv : ∀ i, IsUnit (multiscaleOperatorOn (S i) L k (Ω' i) U
      (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a))
    (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1)
    (hfS : ∀ i x, f i x ≠ 0 → x ∈ S i) (hf : ∀ i x, |f i x| ≤ 1)
    (hlay : ∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
      layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    {Nₚ Nₜ : ℕ} (hNₚ : ∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0)
    (hNₜ : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
      f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y = 0)
    {t c ε : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hc : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
            Subtype.val)) : ℝ) ≤ c)
    (hε : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) r.1 / layerScale L k (Ω' i) y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k (Ω' i) r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) : ℝ) ≤ ε)
    (hq : Nₜ * ε < 1) :
    IsUnit (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) : ℝ) ≤
        Nₚ * c / (1 - Nₜ * ε) ∧
      ∀ m : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (∑ ω : Fin (m + 1) → I, (walkProd (fun i ↦
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
            (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
                multiscaleOperator L k Ω U
                  (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω).map
            (‖·‖)) : ℝ) ≤ Nₚ * c * (Nₜ * ε) ^ m := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hρ : ∀ i (x y : ι → ZMod (towerSize L N K)),
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x y ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) x y :=
    fun i x y ↦ layerDist_le_layerDist_of_subset hL1 (hsub i) (torus_connected.preconnected x y)
  obtain ⟨hw0, hw, hw0', hw'⟩ := layerScale_exp_weights (κ := κ) (k := k) (Ω := Ω) hL0
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z) ht
  have hq' : (Nₜ : ℝ≥0) * ε.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hε0]
    push_cast
    exact hq
  have hrow : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y :=
    fun i x y hx ↦ multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq hgeom (hgeom' i) F
      U a (hlay i x.1 hx).1.symm y
  have hcol : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i y.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y := by
    intro i x y hy
    have hH : (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    have hH' : (multiscaleOperator L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    exact (hH.apply x y).symm.trans ((congrArg star (hrow i y x hy)).trans (hH'.apply x y))
  have hinv' : ∀ i, IsUnit ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
      (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _)
        Subtype.val) := hinv
  have hNP : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₚ ∧
      ∀ i ∉ s, ∀ y, (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₚ x.1
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    rw [cutoffDiagonal, mul_diagonal, diagonal_mul, h0 i hi, Complex.ofReal_zero, zero_mul,
      zero_mul]
  have hNT : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧
      ∀ i ∉ s, ∀ y, (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₜ x
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    obtain ⟨hx, hA0⟩ := h0 i hi
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_eq_zero fun z _ ↦ ?_
    rw [cutoffDiagonal, lie_diagonal_apply, hx, Complex.ofReal_zero, zero_mul, zero_sub]
    by_cases hz : f i z.1 = 0
    · rw [hz, Complex.ofReal_zero, mul_zero, neg_zero, zero_mul]
    · have h0z : multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x z = 0 :=
        (hcol i x z hz).symm.trans (hA0 z hz)
      rw [h0z, zero_mul, neg_zero, zero_mul]
  have hC : ∀ i, weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤ c.toNNReal :=
    fun i ↦ (weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq (hf i)
      (fun x hx ↦ (hlay i x hx).1) (hρ i) ht _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]
        exact hc i)
  have hE : ∀ i, weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
      (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤
      ε.toNNReal :=
    fun i ↦ (weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq hgeom (hgeom' i) U _ a
      (hlay i) (hρ i) ht _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε0]
        exact hε i)
  obtain ⟨h1, h2, h3⟩ :=
    Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul
    (p := fun i (x : (ι → ZMod (towerSize L N K)) × κ) ↦ x.1 ∈ S i) hw0 hw hw0' hw' _ _ hinv'
    (fun i x ↦ f i x.1) (fun x ↦ hpart x.1) (fun i x hx ↦ hfS i x.1 hx) hrow hcol hNP hNT hC hE
    hq'
  refine ⟨h1, h2, ?_, fun m ↦ ?_⟩
  · have h4 := NNReal.coe_le_coe.2 h3
    rw [NNReal.coe_div, NNReal.coe_sub hq'.le, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
    push_cast at h4
    exact h4
  · have hlie : ∀ i, ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ =
        ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ :=
      fun i ↦ lie_cutoffDiagonal_eq_of_apply_eq (hrow i) (hcol i)
    have hT : weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (∑ i, (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k Ω U
              (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)).map (‖·‖)) ≤
        Nₜ * ε.toNNReal :=
      weightedRowNorm_sum_map_norm_le_of_card_le (fun x ↦ by simpa only [hlie] using hNT x)
        (fun i ↦ by rw [hlie]; exact hE i)
    have hP := weightedRowNorm_sum_map_norm_le_of_card_le hNP hC
    have hW := weightedRowNorm_sum_map_norm_mul_walkProd_le hw' 1
      (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
      (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) m
    simp only [Matrix.one_mul] at hW
    have h4 := NNReal.coe_le_coe.2 (hW.trans (mul_le_mul' hP (pow_le_pow_left₀ zero_le hT m)))
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
    push_cast at h4
    exact h4

end ExpAssemblyFromBounds

section ExpAssembly

open Parametrix PEquiv SimpleGraph

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.94) level-uniform, from local operators** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7
and Corollary 3.8, (3.89)–(3.94), with the local propagators `G'_□` of the localized sequences of
p. 408). For `L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a
rate `t₀ > 0`, a separation `ϱ₀` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a`
and `γ` only, such that: under the hypotheses of
`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local` with this `ϱ₀` and `α₀`, and
local geometries contained in `Ω` (`Ω'ᵢ j ⊆ Ω j`, as for the localized sequences `Ω_n ∩ B_n`),
`Δ'_a` is invertible, `G' = Δ'_a⁻¹` is the absolutely convergent sum of the walk terms, and for
every rate `0 ≤ t ≤ t₀` and every row `x`, with `ρ` the layer distance of `Ω` and
`ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`:
`∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ Nₚ B √m / (1 - Nₜ ε)`, and the walks of length `n`
contribute `∑_y ℓ(y)⁻² e^{t ρ(x, y)} ∑_{|ω| = n} |G'_ω(x, y)| ≤ Nₚ B √m (Nₜ ε)ⁿ`: the constants
are independent of the volume, the level `k`, the field and the family of cubes. -/
theorem exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (I : Type*) [Fintype I] (Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K)))
        (S : I → Finset (ι → ZMod (towerSize L N K))) (δ α : I → ℝ)
        (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (ε₁ ε₂ ε₃ : ℝ) (Nₚ Nₜ : ℕ),
      (∀ i, IsMultiscaleGeometry L k (Ω' i)) → (∀ i j, Ω' i j ⊆ Ω j) →
      (∀ i j, 1 ≤ j → j < k → ∀ x ∉ Ω' i j, ∀ y ∈ Ω' i (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, ∀ x ∉ S i, ∀ y ∈ Ω' i 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, IsAveragingKernel o L k (Ω' i) U (gaugeAverageKernel L N K F k (Ω' i) U) (δ i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsCellAverage L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a γ) →
      (∀ i, 0 ≤ α i) → (∀ i, α i + δ i ≤ α₀) →
      (∀ i, ∀ x ∈ Ω' i 1, ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α i / (L : ℝ) ^ layer k (Ω' i) x) ∧
        ∀ z, torusDist x z ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α i / ((L : ℝ) ^ layer k (Ω' i) x) ^ 2) →
      (∀ x, ∑ i, f i x ^ 2 = 1) → (∀ i x, f i x ≠ 0 → x ∈ S i) → (∀ i x, |f i x| ≤ 1) →
      (∀ i x μ, |f i (x + Pi.single μ 1) - f i x| ≤ ε₁ / layerScale L k (Ω' i) x) →
      (∀ i x, |∑ μ, (f i (x + Pi.single μ 1) + f i (x - Pi.single μ 1) - 2 * f i x)| ≤
        ε₂ / layerScale L k (Ω' i) x ^ 2) →
      (∀ i x y, layerCorner L k (Ω' i) x = layerCorner L k (Ω' i) y → |f i x - f i y| ≤ ε₃) →
      (∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
        layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
        layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1)) →
      (∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0) →
      (∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
        f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y = 0) →
      Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 →
      IsUnit (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) : ℝ) ≤
        Nₚ * (B * Real.sqrt (Fintype.card κ)) /
          (1 - Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ∧
      ∀ m : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (∑ ω : Fin (m + 1) → I, (walkProd (fun i ↦
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
            (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
                multiscaleOperator L k Ω U
                  (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω).map
            (‖·‖)) : ℝ) ≤
        Nₚ * (B * Real.sqrt (Fintype.card κ)) *
          (Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ^ m := by
  obtain ⟨B₁, t₁, ϱ₁, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱ₂, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  refine ⟨max B₁ B₂, min t₁ t₂, max ϱ₁ ϱ₂, min α₁ α₂, le_max_of_le_left hB₁, lt_min ht₁ ht₂,
    lt_min hα₁ hα₂, fun N K _ k Ω hgeom F o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ hgeom' hsub
      hsep hS hM hδ hQ hα hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ hq ↦ ?_⟩
  have hL0 : 0 < L := by omega
  -- the family is not empty, and the cutoff constants are nonnegative
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have h0 := hpart 0
    simp at h0
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (hf₁ i₀ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (layerScale_pos hL0 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (hf₂ i₀ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (layerScale_pos hL0 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (hf₃ i₀ 0 0 rfl)
  have hcoef : 0 ≤ Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂) (mul_nonneg ha.le hε₃)
  have hBm : 0 ≤ max B₁ B₂ * Real.sqrt (Fintype.card κ) :=
    mul_nonneg (le_max_of_le_left hB₁) (Real.sqrt_nonneg _)
  have key := fun (t : ℝ) (ht : 0 ≤ t) (htt : t ≤ min t₁ t₂) ↦
    isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp hgeom F U a hgeom' hsub S
    (fun i ↦ isUnit_multiscaleOperatorOn (hgeom' i) ha.le hγ (hQ i) (S i)) f hpart hfS hf hlay
    hNₚ hNₜ ht hBm (mul_nonneg hcoef hBm)
    (fun i ↦ (h₁ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_left _ _)) (hloc i) t ht
      (htt.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun i ↦ (h₂ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_right _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_right _ _)) (hloc i) t ht
      (htt.trans (min_le_right _ _)) (f i) ε₁ ε₂ ε₃ (hf i) (hf₁ i) (hf₂ i) (hf₃ i)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hcoef)) hq
  obtain ⟨h1, h2, -, -⟩ := key 0 le_rfl (le_min ht₁.le ht₂.le)
  exact ⟨h1, h2, fun t ht htt ↦ (key t ht htt).2.2⟩


/-- **The level-uniform (3.94) at a non-flat witness**
(`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp` at the data of
`exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L² N)^ι`, the depth-`2`
geometry `Ω` with `Ω₀` and `Ω₁` proper, a field `U` that is not constant, two cubes with local
geometries `Ω` and the flat geometry (both contained in `Ω`, the flat one with layers different
from those of `Ω`), Dirichlet domains `Ω₀` and the whole torus, cutoffs that are not constant,
`B ≥ 0`, `ε₁, ε₂, ε₃` with `2 ε < 1`, `ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`, and a rate `t > 0`
such that `Δ'_a` is invertible, `G'` is the absolutely convergent sum of the walk terms over the
two local propagators, `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ 2 B √m / (1 - 2 ε)`, and the walks
of length `n` contribute at most `2 B √m (2 ε)ⁿ` in the same weight. -/
theorem exists_nonconstant_hasSum_walkProd_multiscaleOperator_of_local_exp
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Ω' : Fin 2 → ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (S : Fin 2 → Finset (ι → ZMod (towerSize L N 2)))
      (f : Fin 2 → (ι → ZMod (towerSize L N 2)) → ℝ) (B ε₁ ε₂ ε₃ t : ℝ),
      (∃ l l', U l ≠ U l') ∧ (∃ x, x ∉ S 0) ∧ (∃ x, x ∉ Ω 1) ∧ (∀ i j, Ω' i j ⊆ Ω j) ∧
      (∃ x, layer 2 (Ω' 1) x ≠ layer 2 Ω x) ∧ (∀ i, ∃ x y, f i x ≠ f i y) ∧ 0 ≤ B ∧ 0 < t ∧
      (2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 ∧
      IsUnit (multiscaleOperator L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → Fin 2) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1),
              multiscaleOperator L 2 Ω U
                (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a)) ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 2)) × κ ↦
          (⟨(layerScale L 2 Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))) (L : ℝ) 2 Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L 2 Ω U
            (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a)) : ℝ) ≤
        (2 : ℕ) * (B * Real.sqrt (Fintype.card κ)) /
          (1 - (2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ∧
      ∀ m : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 2)) × κ ↦
          (⟨(layerScale L 2 Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))) (L : ℝ) 2 Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (∑ ω : Fin (m + 1) → Fin 2, (walkProd (fun i ↦
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1) *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                  (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix
                  Subtype.val Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1))
            (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1),
                multiscaleOperator L 2 Ω U
                  (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a⁆ *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                  (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix
                  Subtype.val Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1)) ω).map
            (‖·‖)) : ℝ) ≤
        (2 : ℕ) * (B * Real.sqrt (Fintype.card κ)) *
          ((2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ^ m := by
  classical
  obtain ⟨γ, hγ, H⟩ :=
    exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local (κ := κ) hL hμν ha
  obtain ⟨B, t₀, ϱ₀, α₀, hB, ht₀, hα₀, hT⟩ :=
    exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨N, hN0, Ω, U, Ω', S, δ, α, f, ε₁, ε₂, ε₃, hUne, -, hS0, hΩ1, -, -, hsub, hlayne,
    hfne, hgeom, hgeom', hsep, hS, hM, hδ, hQ, hα, hαδ, hloc, hpart, hfS, hf, hf₁, hf₂, hf₃,
    hlay, hNₚ, hNₜ, hq⟩ := H B ϱ₀ α₀ hB hα₀
  obtain ⟨h1, h2, h3⟩ := hT N 2 2 Ω hgeom contourFamily univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) U (Fin 2) Ω' S δ α f ε₁ ε₂ ε₃ 2 2 hgeom' hsub hsep hS
    hM hδ hQ hα hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ hq
  obtain ⟨h4, h5⟩ := h3 t₀ ht₀.le le_rfl
  exact ⟨N, hN0, Ω, U, Ω', S, f, B, ε₁, ε₂, ε₃, t₀, hUne, hS0, hΩ1, hsub, hlayne, hfne, hB, ht₀,
    hq, h1, h2, h4, h5⟩

end ExpAssembly

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_dirichletSolution_cellKernel_weighted_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_dirichletSolution_cellKernel_weighted_exp_le

/-- info:
'LatticeGauge.Multiscale.exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le

/-- info:
'LatticeGauge.Multiscale.exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_exp_le

/-- info:
'LatticeGauge.Multiscale.layerDist_le_layerDist_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerDist_le_layerDist_of_subset

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.layerScale_exp_weights'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_exp_weights

/-- info:
'LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_multiscaleOperator_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_multiscaleOperator_of_local_exp
