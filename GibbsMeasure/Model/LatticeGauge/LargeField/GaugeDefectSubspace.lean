/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.InvariantColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExists
public import GibbsMeasure.Model.LatticeGauge.LargeField.ColourInclusion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementTraceless
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceCurrent

/-!
# The gauge defect of the Hessian on a colour subspace

Let `𝔤` be a real subspace of the self-adjoint elements which is invariant under the conjugations,
`H` the Hessian of the plaquette action on `𝔤`-valued fields and `D` the covariant differences at
the colour of `𝔤`. In an adapted orthonormal basis `H D` is a block of the matrix of the whole
space, and the plaquette divergence does not increase under an isometric intertwiner
(`norm_plaquetteDivergence_le_of_intertwines`). The current of the background therefore controls the
entries of `H D` and the divergence at the colour of `𝔤`.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge

/-- **The plaquette divergence decreases under an isometric intertwiner**: if `σ(u) J = J ρ(u)`
for an isometry `J`, then `‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ ‖D⋆ ∂(σ ∘ U)(l)‖`. -/
theorem norm_plaquetteDivergence_le_of_intertwines {X ι G E₁ E₂ : Type*} [AddCommGroup X]
    [Fintype ι] [LinearOrder ι] [Group G]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ : G →* unitary (E₁ →L[ℂ] E₁)} {σ : G →* unitary (E₂ →L[ℂ] E₂)} (J : E₁ →ₗᵢ[ℂ] E₂)
    (hJ : ∀ u v, (σ u : E₂ →L[ℂ] E₂) (J v) = J ((ρ u : E₁ →L[ℂ] E₁) v)) (e : ι → X) (η : ℝ)
    (U : LatticeLink X ι → G) (l : LatticeLink X ι) :
    ‖plaquetteDivergence e η (fun l ↦ ρ (U l)) l‖ ≤
      ‖plaquetteDivergence e η (fun l ↦ σ (U l)) l‖ := by
  have hρ (x : X) (μ ν : ι) :
      squareHolonomy e (fun l ↦ ρ (U l)) x μ ν = ρ (squareHolonomy e U x μ ν) := by
    simp only [squareHolonomy, map_mul, map_inv]
  have hσ (x : X) (μ ν : ι) :
      squareHolonomy e (fun l ↦ σ (U l)) x μ ν = σ (squareHolonomy e U x μ ν) := by
    simp only [squareHolonomy, map_mul, map_inv]
  have h (v : E₁) : plaquetteDivergence e η (fun l ↦ σ (U l)) l (J v) =
      J (plaquetteDivergence e η (fun l ↦ ρ (U l)) l v) := by
    have hs (c : ℝ) (x : E₁) : J (c • x) = c • J x := J.toLinearMap.map_smul_of_tower c x
    simp only [plaquetteDivergence_apply, hρ, hσ, ← map_inv, ← map_mul,
      _root_.smul_apply, _root_.sum_apply, hs, map_sum]
    congr 1
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs <;> simp only [_root_.sub_apply, _root_.neg_apply, _root_.zero_apply, hJ, map_sub,
      map_neg, map_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [← J.norm_map, ← h, ← J.norm_map v]
  exact ContinuousLinearMap.le_opNorm _ _

namespace Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A}
  [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b hτ hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The entries of `H D` on a colour subspace from the current of the background**: `H` is the
Hessian of the plaquette action on `𝔤`-valued fields and `D` the covariant differences at the
colour of `𝔤`. If the current is at most `ε ℓ⁻³` (for a map `proj` with
`τ ([x, y] proj z) = τ ([x, y] z)`), then
`ℓ(x) ℓ(y)² ‖(H D)((x, μ), y)‖ ≤ C L² ε (1_{y = x} + 1_{y = x + e_μ})`, `C` bound before the
volume, the geometry and the background. -/
theorem exists_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le_subrepresentation
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τ ((x : A) * x)) (hτs : ∀ x, τ (star x) = τ x)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)},
      IsMultiscaleGeometry L k Ω → ∀ {ϱ : ℝ}, 1 ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ W : LatticeLink (ι → ZMod n) ι → unitary A,
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
    ∀ (j : ((ι → ZMod n) × ι) × κ) (y : (ι → ZMod n) × κ),
      layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
          ‖(torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τ univ W *
            torusDiffMatrix (fun l ↦ ρ𝔤 (W l))) j y‖ ≤
        C * (L : ℝ) ^ 2 * ε * ((if j.1.1 = y.1 then 1 else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)) := by
  obtain ⟨η, _, _, B, hB⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos hτ hτ0
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  refine ⟨2 * ‖τ‖ * (∑ c, ‖(B₁ c : A)‖) ^ 2, by positivity,
    fun {n} _ {L k Ω} hgeom {ϱ} hϱ hsep {ε} hε W hJ j y ↦ ?_⟩
  have hH : torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τ univ W =
      (torusHessianMatrix B₁ τ W).submatrix (fun p ↦ (p.1, e p.2)) (fun p ↦ (p.1, e p.2)) :=
    (congrArg (torusHessianMatrixOfFamily · τ univ W)
      (funext fun i ↦ (Subtype.ext (he i)).symm)).trans
        (torusHessianMatrixOfFamily_comp B₁ e τ univ W)
  have hU (l) := adjointColour_apply_single_of_inclusion b B₁ e he hτ hb hB' (W l)
    (Submodule.IsUnitaryConjInvariant.le_comap (W l))
  have hD (r : ((ι → ZMod n) × ι) × κ) :
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour B₁ τ hτ hB' (W l)) (r.1, e r.2)
        (y.1, e y.2) = torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) r y := by
    have h (l) := (hU l).1 r.2 y.2
    simp only [torusDiffMatrix, covariantDiffMatrix, of_apply, h, EmbeddingLike.apply_eq_iff_eq,
      Prod.ext_iff]
    rfl
  have hD₀ (q : ((ι → ZMod n) × ι) × η) (hq : q.2 ∉ Set.range e) :
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour B₁ τ hτ hB' (W l)) q (y.1, e y.2) = 0 := by
    have h (l) := (hU l).2.1 q.2 hq y.2
    have hn : e y.2 ≠ q.2 := fun hh ↦ hq ⟨_, hh⟩
    simp [torusDiffMatrix, covariantDiffMatrix, h, hn]
  have hi : Injective (fun p : ((ι → ZMod n) × ι) × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  have hmul : (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τ univ W *
      torusDiffMatrix (fun l ↦ ρ𝔤 (W l))) j y = (torusHessianMatrix B₁ τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour B₁ τ hτ hB' (W l))) (j.1, e j.2)
          (y.1, e y.2) := by
    rw [hH, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hi _ _ (fun q hq ↦ ?_) fun p ↦ ?_
    · rw [hD₀ q fun ⟨i, hi⟩ ↦ hq ⟨(q.1, i), Prod.ext rfl hi⟩, mul_zero]
    · rw [submatrix_apply, hD]
  rw [hmul]
  exact layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le B₁ hτ hτs hB' proj hproj
    hgeom hϱ hsep hε W hJ (j.1, e j.2) (y.1, e y.2)

/-- **The plaquette divergence at the colour of a subspace from the plaquettes and the current**:
on a geometry separated by `ϱ ≥ 2 L`, if `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and the current is at most
`ε_J ℓ⁻³`, then `‖D⋆ ∂(ρ ∘ W)(l)‖ ≤ C (2 ε_J + (2 ‖proj‖ + 4) d L⁴ ε²) ℓ(l)⁻³`, `ρ` the colour of
`𝔤` and `C` bound before the volume, the geometry and the background. -/
theorem exists_norm_plaquetteDivergence_le_of_current_subrepresentation [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τ ((x : A) * x))
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}, 1 ≤ L →
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ∀ {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
      2 * (L : ℝ) ≤ ϱ → ∀ (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε εJ : ℝ}, 0 ≤ ε →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ l : LatticeLink (ι → ZMod n) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ𝔤 (W l)) l‖ ≤
          C * (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) /
            layerScale L k Ω l.site ^ 3 := by
  obtain ⟨η, _, _, B, hB⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos hτ hτ0
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  refine ⟨∑ i, ∑ j, ‖τ‖ * ‖(B₁ i : A)‖ * ‖(B₁ j : A)‖, by positivity,
    fun {n} _ {L k Ω} hL hΩ {ϱ} hsep hϱ W {ε εJ} hε hW hJ l ↦ ?_⟩
  have h := norm_plaquetteDivergence_le_of_intertwines (ρ := ρ𝔤)
    (σ := selfAdjoint.adjointColour B₁ τ hτ hB') (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e)
    (fun u v ↦ adjointColour_piLpExtendByZero b B₁ e he hτ hb hB' u
      (Submodule.IsUnitaryConjInvariant.le_comap u) v) (Pi.single · 1) 1 W l
  exact h.trans (norm_plaquetteDivergence_adjointColour_le_of_current B₁ hτ hB' proj hproj hL hΩ
    hsep hϱ W hε hW hJ l)

end Multiscale

end LatticeGauge
