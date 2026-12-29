/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRetainedRowSum

/-!
# The lift of the constrained minimiser to the retained rows on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (46), p. 285. Let `𝔤` be a real subspace of the self-adjoint
elements which is invariant under the conjugations, and `H_π` the constrained minimiser of the
pulled form on `𝔤`-valued fields, on a domain sequence. A field `X` on the retained rows is read in
the trace coordinates of `𝔤`, and `H_π X` is the `𝔤`-valued field with these data. The values and
the covariant gradient of `H_π X` are bounded by the supremum norm of `X`, and the values decay
exponentially from the row of a datum on one row.

* `exists_norm_lift_pullbackGauge_constrainedMinimizer_le_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

open scoped Matrix.Norms.L2Operator in
/-- **The lift of the constrained minimiser of the pulled form to the retained rows on a colour
subspace, every `L ≥ 2`**: `𝔤` is a real subspace of the self-adjoint elements invariant under the
conjugations, `b` a basis of `𝔤` orthonormal for `re τ (x y)`, a form which is definite on the
self-adjoint elements. There are `δ > 0`, `η₀, η₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`, `ν_*`, all
bound before the volume, the depth, the domain sequence and the background, with the following
property on every domain sequence at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and
current at most `ε_J ℓ⁻³`, `ε_J ≤ ε_J*`. Let `M₀` be the matrix of `H_π = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹`
on the retained rows `(j, c)`, times `L^{d (K - j)}`, `X` an `A`-valued field on these rows and
`Y(l) = ∑_i (M₀ c(X))(l, i) b_i`, `c(X)(p, i) = τ(b_i X(p))`. Then `‖Y‖ ≤ (η₀ + η₁ ε_J) sup ‖X‖`,
where `‖Y‖` is the supremum of `L^{j(l)} ‖Y(l)‖` and `L^{2 j(l)} ‖(∇ Y)(l)‖`, `j(l)` the layer of
the link and `∇` the covariant differences at the background. The datum `w` on one row `p` gives
`‖Y(l)‖ ≤ (η₀ + η₁ ε_J) e^{-δ D(r(l), a_p)} m_p⁻¹ ‖w‖`, `r(l)` the corner of the cell of the link,
`m_p` the scale and `a_p` the anchor of the row. The field `X` need not be `𝔤`-valued.

AGAINST THE PRINT: (46), p. 285, rests on T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, for the
operator (3.126), p. 420; its Hölder bound of the gradient is not here. The torus, the plaquettes
and the current `current … proj`, the averages and the invariance of `𝔤` are read as in
`exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`. -/
theorem exists_norm_lift_pullbackGauge_constrainedMinimizer_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let S := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S +
      D * multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    (∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      ‖ScaledSup.ofFun (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _))
        (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            τ ((b q.2 : A) * X q.1.1 q.1.2)) ((l.site, l.dir), i) • (b i : A))‖ ≤
        (η₀ + η₁ * εJ) * ‖X‖) ∧
    ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) q.1))
            ((l.site, l.dir), i) • (b i : A)‖ ≤
        (η₀ + η₁ * εJ) * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 1, 1, 1, 0, one_pos, le_rfl, le_rfl, one_pos, one_pos,
      fun N K Mc _ _ ϱ Ω hΩ hϱ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D S Tπ M₀
    refine ⟨fun X ↦ ?_, fun p w l ↦ le_of_eq_of_le (b := 0) ?_ (by simp)⟩
    · refine (norm_ofFun_covariantGradScaling_sum_smul_le_of_conjRep b τᵣ
        (fun x y ↦ congrArg Complex.re (htr x y)) hb hΩ.isMultiscaleGeometry
        hΩ.separated_of_one_le hϱ W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))
        (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * X q.1.1 q.1.2)) (B := 0) (B' := 0) le_rfl le_rfl
        (fun x ν ↦ (norm_of_subsingleton _).trans_le (by simp))
        (fun x ν μ' ↦ (norm_of_subsingleton _).trans_le (by simp))).trans (by simp)
    · rw [Finset.sum_of_isEmpty, norm_zero]
  obtain ⟨δ, C₀, C₁, εs, εJs, ϱ₁, νs, hδ, hC₀, hC₁, hεs, hεJs, H₁⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation
      (ι := ι) b τ htr hb h𝔤 hτ0 proj hproj hL ha
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ / 2 / 2 / 4)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = Real.exp (δ * Fintype.card ι) * (L * (L * (2 *
      Fintype.card ι * ((L : ℝ) * (1 + 2 / (δ / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  obtain ⟨t, ht⟩ : ∃ t : A →L[ℂ] ℂ, ∀ z, t z = τ z :=
    ⟨PositiveContinuousLinearMap.ofClass τ, fun _ ↦ rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ i, ‖t‖ * ‖(b i : A)‖ := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = (∑ i, ‖(b i : A)‖) * (L + (L : ℝ) ^ 2) * Cs * Cb := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : ℝ, S₂ = (∑ i, ‖(b i : A)‖) * Real.exp (δ * Fintype.card ι) * Cb :=
    ⟨_, rfl⟩
  have hS₁0 : 0 ≤ S₁ := by rw [hS₁]; positivity
  have hS₂0 : 0 ≤ S₂ := by rw [hS₂]; positivity
  refine ⟨δ, (S₁ + S₂) * C₀, (S₁ + S₂) * C₁, εs, εJs,
    max ϱ₁ (max 1 (2 + 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ)), νs, hδ, by positivity,
    by positivity, hεs, hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  have hgeom := hΩ.isMultiscaleGeometry
  have h := (H₁ N K K Ω hgeom le_rfl hN ϱ hϱ.1 hΩ.separated_of_one_le W ε hε0 hε hW εJ hεJ hεJs hJ
    Q hQ).2.2
  intro Q' H D S Tπ M₀
  have hB : 0 ≤ C₀ + C₁ * εJ := by positivity
  have hS₁₂ : S₁ * (C₀ + C₁ * εJ) ≤ (S₁ + S₂) * C₀ + (S₁ + S₂) * C₁ * εJ := by
    nlinarith [mul_nonneg hS₂0 hB]
  have hS₂₁ : S₂ * (C₀ + C₁ * εJ) ≤ (S₁ + S₂) * C₀ + (S₁ + S₂) * C₁ * εJ := by
    nlinarith [mul_nonneg hS₁0 hB]
  -- the trace coordinates of one value
  have hc : ∀ z : A, ‖(WithLp.toLp 2 (fun i ↦ τ ((b i : A) * z)) : EuclideanSpace ℂ κ)‖ ≤
      Cb * ‖z‖ := fun z ↦ by
    refine (norm_euclideanField_le_sum (fun r : Unit × κ ↦ τ ((b r.2 : A) * z)) ()).trans ?_
    rw [hCb, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← ht, mul_assoc]
    exact (t.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg t))
  have hcF : ∀ (F : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (q : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖euclideanField (fun r : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        τ ((b r.2 : A) * F r.1)) q‖ ≤ Cb * ‖F q‖ := fun F q ↦ hc (F q)
  refine ⟨fun X ↦ ?_, fun p w l ↦ ?_⟩
  swap
  · -- the data on one row
    obtain ⟨F, hF⟩ : ∃ F : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A, F = Pi.single p w :=
      ⟨_, rfl⟩
    have hFp : F p = w := by rw [hF, Pi.single_eq_same]
    have hF0 : ∀ q, q ≠ p → F q = 0 := fun q hq ↦ by rw [hF, Pi.single_eq_of_ne hq]
    rw [← hF]
    clear hF
    have h1 := norm_apply_retained_mulVec_le_sum hΩ (constrainedMinimizer Tπ⁻¹ Q)
      (LinearMap.proj (l.site, l.dir) ∘ₗ
        euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ) l.site
      (fun u g hg ↦ (h u g hg l.site l.dir).1)
      (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦ τ ((b q.2 : A) * F q.1))
    have h0 : ∀ q, q ≠ p → ‖euclideanField
        (fun r : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b r.2 : A) * F r.1)) q‖ = 0 := fun q hq ↦
      le_antisymm ((hcF F q).trans_eq (by rw [hF0 q hq, norm_zero, mul_zero])) (norm_nonneg _)
    have h2 := hcF F p
    rw [hFp] at h2
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by rw [h0 q hq, mul_zero])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)] at h1
    have h3 := exp_neg_mul_layerDist_le_mul_layerCorner hgeom hδ.le l.site
      (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
    have hSb : 0 ≤ ∑ i, ‖(b i : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine (norm_sum_smul_le_mul_norm_euclideanField (fun i ↦ (b i : A)) _ (l.site, l.dir)).trans
      ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right h3 (by positivity)) h2 (norm_nonneg _) (by positivity)) hB))
          hSb).trans ?_)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS₂₁ (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg
        (Nat.cast_nonneg L) (K - (p.1 : ℕ))))) (norm_nonneg w))
    rw [hS₂]
    change _ * (_ * (_ * _ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * _)) = _
    ring
  -- the data in the trace coordinates
  have hX : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖euclideanField (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        τ ((b q.2 : A) * X q.1.1 q.1.2)) p‖ ≤ Cb * ‖X‖ := fun p ↦
    (hc (X p.1 p.2)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (X p.1) p.2).trans (norm_le_pi_norm X p.1)) hCb0)
  have hX0 : 0 ≤ Cb * ‖X‖ := by positivity
  refine (norm_ofFun_covariantGradScaling_sum_smul_le_of_conjRep b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb hgeom hΩ.separated_of_one_le hϱ.2.1 W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))
    (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      τ ((b q.2 : A) * X q.1.1 q.1.2))
    (B := (C₀ + C₁ * εJ) * Cs * (Cb * ‖X‖)) (B' := (C₀ + C₁ * εJ) * Cs * (Cb * ‖X‖))
    (by positivity) (by positivity) (fun x ν ↦ ?_) (fun x ν μ' ↦ ?_)).trans ?_
  · have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    have h1 := layerScale_mul_norm_apply_retained_mulVec_le hΩ hδ hϱ.2.2
      (constrainedMinimizer Tπ⁻¹ Q) (LinearMap.proj (x, ν) ∘ₗ
        euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ) x hB
      (fun u g hg ↦ (h u g hg x ν).1) _ hX0 hX
    rw [← hCs] at h1
    rw [← div_eq_mul_inv, le_div_iff₀' hx]
    exact h1
  · have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    have h1 := layerScale_mul_norm_apply_retained_mulVec_le hΩ hδ hϱ.2.2
      (constrainedMinimizer Tπ⁻¹ Q) (LinearMap.proj (x, μ') ∘ₗ
        euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
          (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).mulVecLin ∘ₗ
            LinearMap.funLeft ℂ ℂ fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν), s.2))
      x (B := (C₀ + C₁ * εJ) * (layerScale L K Ω x)⁻¹) (by positivity)
      (fun u g hg ↦ ((h u g hg x ν).2 μ').trans_eq (by ring)) _ hX0 hX
    rw [← hCs] at h1
    rw [← div_eq_mul_inv, le_div_iff₀' (pow_pos hx 2), sq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 hx.le).trans_eq ?_
    field_simp
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hS₁₂ (norm_nonneg X))
    rw [hS₁]
    ring

end LatticeGauge.Multiscale
