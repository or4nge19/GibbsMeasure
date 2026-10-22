/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFactorization
public import GibbsMeasure.Mathlib.Probability.Independence.DependsOn
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The Gaussian Berezin integral averaged over a product of field measures

Let the bosonic field `Φ` range over a compact product `∏ₗ Ω l` with probability measures `μ l`,
and let `𝔹 = C(∏ₗ Ω l, 𝔸₁)` be the continuous functions of the field with values in the even
Grassmann Banach algebra `𝔸₁` of the integration modes and the external generators. The
**field Gaussian integral** `fieldGaussianIntegral b₂ w w_W ν μ` integrates the Grassmann modes by
`ℐ_F = WeightedEven.gaussianIntegral b₂ w w_W ν` and then the field by the Bochner integral
against `Measure.pi μ`: `ℐ G = ∫ ℐ_F (G Φ) d(⊗ μ)(Φ)`. This is the integral `∫ dμ_I dμ̂` of the
fluctuations in NLM1 §6.1, the photon measure being a product of probability measures over the
field coordinates.

## Main results

* `norm_fieldGaussianIntegral_le`: `‖ℐ G‖ ≤ ‖G‖` for the supremum norm, when `‖νₜ⁻¹‖ ≤ w_W²`.
* `fieldLocal`, `fieldLocal_mono`, `isClosed_fieldLocal`: the elements local to a block set `Y`
  (Grassmann values in `localEven … Y` and dependence only on the field coordinates over `Y`)
  form a monotone family of closed subalgebras.
* `fieldGaussianIntegral_prod` (the photon factorization): `ℐ` is multiplicative on products of
  local elements over pairwise disjoint block sets, by the Grassmann factorization
  `WeightedEven.gaussianIntegral_prod` and the factorization of the field integral over disjoint
  coordinate blocks, `MeasureTheory.integral_finset_prod_pi_of_dependsOn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace ExteriorAlgebra.WeightedEven

variable {κ N J B L : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [DecidableEq B] [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)]

/-- **The elements local to a block set `Y`**: Grassmann values local to the modes over `Y`
(`localEven`) and dependence only on the field coordinates over `Y` (`lblk l ∈ Y`). -/
def fieldLocal (blk : κ → B) (lblk : L → B) (Y : Finset B) :
    Subalgebra ℂ C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) where
  carrier := {G | (∀ Φ, G Φ ∈ localEven b₂ w wW blk Y) ∧ DependsOn G (lblk ⁻¹' (Y : Set B))}
  mul_mem' {G G'} hG hG' := ⟨fun Φ ↦ mul_mem (hG.1 Φ) (hG'.1 Φ),
    fun Φ Φ' h ↦ by simp only [ContinuousMap.mul_apply]; rw [hG.2 h, hG'.2 h]⟩
  add_mem' {G G'} hG hG' := ⟨fun Φ ↦ add_mem (hG.1 Φ) (hG'.1 Φ),
    fun Φ Φ' h ↦ by simp only [ContinuousMap.add_apply]; rw [hG.2 h, hG'.2 h]⟩
  algebraMap_mem' c := ⟨fun Φ ↦ Subalgebra.algebraMap_mem _ c, fun Φ Φ' _ ↦ rfl⟩

theorem mem_fieldLocal {blk : κ → B} {lblk : L → B} {Y : Finset B}
    {G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))} :
    G ∈ fieldLocal b₂ w wW (Ω := Ω) blk lblk Y ↔
      (∀ Φ, G Φ ∈ localEven b₂ w wW blk Y) ∧ DependsOn G (lblk ⁻¹' (Y : Set B)) :=
  Iff.rfl

theorem fieldLocal_mono (blk : κ → B) (lblk : L → B) :
    Monotone (fieldLocal b₂ w wW (Ω := Ω) blk lblk) := fun _ _ hYY' _ hG ↦
  ⟨fun Φ ↦ localEven_mono b₂ w wW blk hYY' (hG.1 Φ),
    hG.2.mono (Set.preimage_mono (Finset.coe_subset.2 hYY'))⟩

theorem isClosed_fieldLocal (blk : κ → B) (lblk : L → B) (Y : Finset B) :
    IsClosed (fieldLocal b₂ w wW (Ω := Ω) blk lblk Y : Set C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) := by
  have h1 : IsClosed {G : C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) | ∀ Φ, G Φ ∈ localEven b₂ w wW blk Y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun Φ ↦
      (isClosed_localEven b₂ w wW blk Y).preimage (continuous_eval_const Φ)
  have h2 : IsClosed {G : C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) | DependsOn G (lblk ⁻¹' (Y : Set B))} := by
    simp only [DependsOn, Set.ofPred_forall]
    exact isClosed_iInter fun Φ ↦ isClosed_iInter fun Φ' ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_eval_const Φ) (continuous_eval_const Φ')
  exact h1.inter h2


variable (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L] [∀ l, CompactSpace (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)] [∀ l, SecondCountableTopology (Ω l)]
  (μ : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (μ l)]

theorem integrable_gaussianIntegral_comp (G : C((∀ l, Ω l), WeightedEven
    (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) :
    Integrable (fun Φ ↦ gaussianIntegral b₂ w wW ν (G Φ)) (Measure.pi μ) := by
  have hc : Continuous fun Φ ↦ gaussianIntegral b₂ w wW ν (G Φ) :=
    (LinearMap.continuous_of_finiteDimensional _).comp G.continuous
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (ae_of_all _ fun Φ ↦ hC _ (Set.mem_range_self Φ))

/-- **The field Gaussian integral** `ℐ G = ∫ ℐ_F (G Φ) d(⊗ μ)(Φ)`: Grassmann integration of the
modes followed by the Bochner integral over the product of field measures. -/
def fieldGaussianIntegral : C((∀ l, Ω l), WeightedEven
    (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →ₗ[ℂ] WeightedEven b₂ w where
  toFun G := ∫ Φ, gaussianIntegral b₂ w wW ν (G Φ) ∂(Measure.pi μ)
  map_add' G G' := by
    simp only [ContinuousMap.add_apply, map_add]
    exact integral_add (integrable_gaussianIntegral_comp b₂ w wW ν μ G)
      (integrable_gaussianIntegral_comp b₂ w wW ν μ G')
  map_smul' c G := by
    simp only [ContinuousMap.smul_apply, map_smul, RingHom.id_apply]
    exact integral_smul c _

theorem fieldGaussianIntegral_apply (G : C((∀ l, Ω l), WeightedEven
    (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) :
    fieldGaussianIntegral b₂ w wW ν μ G = ∫ Φ, gaussianIntegral b₂ w wW ν (G Φ) ∂(Measure.pi μ) :=
  rfl

/-- **`‖ℐ G‖ ≤ ‖G‖`** for the supremum norm, when `‖νₜ⁻¹‖ ≤ w_W²`. -/
theorem norm_fieldGaussianIntegral_le (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2)
    (G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) :
    ‖fieldGaussianIntegral b₂ w wW ν μ G‖ ≤ ‖G‖ := by
  rw [fieldGaussianIntegral_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖G‖) (ae_of_all _ fun Φ ↦ ?_)).trans
    (le_of_eq ?_)
  · exact (norm_gaussianIntegral_le b₂ w wW ν hwW hν _).trans (G.norm_coe_le_norm Φ)
  · simp

/-- **The photon factorization**: `ℐ` is multiplicative on products of elements local to
pairwise disjoint block sets. -/
theorem fieldGaussianIntegral_prod (blk : κ → B) (lblk : L → B)
    (Γ : Finset (Finset B)) (hΓ : ∀ Y ∈ Γ, ∀ Z ∈ Γ, Y ≠ Z → Disjoint Y Z)
    (G : Finset B → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hG : ∀ Y ∈ Γ, G Y ∈ fieldLocal b₂ w wW blk lblk Y) :
    fieldGaussianIntegral b₂ w wW ν μ (∏ Y ∈ Γ, G Y) =
      ∏ Y ∈ Γ, fieldGaussianIntegral b₂ w wW ν μ (G Y) := by
  classical
  have hpt (Φ : ∀ l, Ω l) : gaussianIntegral b₂ w wW ν ((∏ Y ∈ Γ, G Y) Φ) =
      ∏ Y ∈ Γ, gaussianIntegral b₂ w wW ν (G Y Φ) := by
    rw [ContinuousMap.coe_prod, Finset.prod_apply]
    exact gaussianIntegral_prod b₂ w wW ν blk Γ hΓ (fun Y ↦ G Y Φ) fun Y hY ↦ (hG Y hY).1 Φ
  simp only [fieldGaussianIntegral_apply, hpt]
  refine integral_finset_prod_pi_of_dependsOn Γ (fun Y ↦ univ.filter fun l ↦ lblk l ∈ Y)
    (fun Y Φ ↦ gaussianIntegral b₂ w wW ν (G Y Φ)) (fun Y hY Z hZ hYZ ↦ ?_) (fun Y hY ↦ ?_)
    (fun Y _ ↦ ?_) fun Y _ ↦ integrable_gaussianIntegral_comp b₂ w wW ν μ (G Y)
  · rw [Finset.disjoint_left]
    intro l hlY hlZ
    exact Finset.disjoint_left.1 (hΓ Y hY Z hZ hYZ) (mem_filter.1 hlY).2 (mem_filter.1 hlZ).2
  · intro Φ Φ' h
    simp only
    rw [(hG Y hY).2 fun l hl ↦ h l (by simpa using hl)]
  · exact ((LinearMap.continuous_of_finiteDimensional _).comp (G Y).continuous).stronglyMeasurable

end ExteriorAlgebra.WeightedEven
