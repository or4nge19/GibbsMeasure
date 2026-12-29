/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementDirichlet

/-!
# The print's operator `G⁻¹` on a domain with Dirichlet conditions, bounded below

THE PRINT'S SETTING: the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985),
389, (3.122), p. 420, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (pp. 394, 417; (3.26)–(3.27),
p. 395), its `Δ_π` built on the gauge function of `Ω₀` ((3.119), p. 419), with a matrix `H` in the
place of the Hessian `Δ`. Its part beyond `T_S` is the compression of
`E = (1 - D 𝖵)ᴴ H (1 - D 𝖵) - ½ Cᴴ C` of the torus
(`multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit`), the print's
`Δ' - Δ'_π` at `H` the Hessian of the action. WEAKER THAN THE PRINT, FIRST: the bound of `E` is
the premise (the print bounds it through (3.131), p. 422); the hypothesis on the background is the
plaquettes only, on every plaquette of the torus, in the place of (3.35) on `Ω₀`; the line sums
are the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15); the adjoint representation
acts on `selfAdjoint A`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is
qualitative.

* `exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on`
  (REDUCTION, the premise named first: `𝒩_ν(ℓ E ℓ) ≤ (2 K₃)⁻¹`, `ℓ` the scale);
* `exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_norm_le`
  (REDUCTION, the premise named first: `|⟨w, E↾S w⟩| ≤ (2 K₃)⁻¹ ∑ ℓ⁻² ‖w‖²` on the `1`-forms of
  `S`).
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter
open scoped Real Topology NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- REDUCTION, THE PREMISE NAMED FIRST: the scaled block Schur norm at a rate `ν ≥ 0` of the part
`E = (1 - D 𝖵)ᴴ H (1 - D 𝖵) - ½ Cᴴ C` of the torus (`𝖵` the Landau gauge function of the torus,
`H` a matrix on the links) is at most `(2 K₃)⁻¹`; at `H` the Hessian of the action `E` is the
print's `Δ' - Δ'_π` of (3.10), (3.120) of T. Bałaban, CMP 99 (1985), 389, bounded by the print
through (3.131), p. 422; that bound is not proved here. THE PRINT'S SETTING, the operator
`G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
(p. 417), `Δ_π` built on the gauge function of `S = Ω₀` ((3.119), p. 419), for every domain
`S ⊇ Ω₁` separated from `Sᶜ` by more than one step. WEAKER THAN THE PRINT, FIRST: the plaquettes
only, on every plaquette of the torus, in the place of (3.35); the line sums a READING of `Q_j(U)`
of (3.15); the adjoint representation on `selfAdjoint A`; the volume hypotheses and `L ≥ 3` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` on a domain with Dirichlet conditions is bounded below, uniformly,
under the premise on `E`**: there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound after `L`, `b`, `τ`, `a`
and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, `H`, `ν` and `v` (the threshold
`(2 K₃)⁻¹` is bound with `K₃`), such that under the hypotheses of the statement at `E = 0`, for
every matrix `H` on the links, every `ν ≥ 0` with `𝒩_ν(ℓ E ℓ) ≤ (2 K₃)⁻¹` and every `v` on the
`1`-forms of `S`, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, G⁻¹↾S v⟩`, from
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum_on`
and `multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ ν : ℝ, 0 ≤ ν →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ)) *
            ((1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))) *
            diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ))) : ℝ) ≤ (2 * K₃)⁻¹ →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) +
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  Subtype.val *
                multiscaleLandauProjection S L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a *
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H1⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum_on
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨K₃, max ϱ₀ ϱa, min ε₁ εa, hK₃, lt_min hε₁ hεa,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ
      H ν hν hE v ↦ ?_⟩
  obtain ⟨hϱ0, hϱa⟩ := max_le_iff.1 hϱ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U _ (lt_min hε₁ hεa).le
    (min_le_right _ _) hU
  have hBS := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hKS := (hKa S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx).1
  have hKT := (hKa univ fun x _ ↦ mem_univ x).1
  -- the print's operator on `S` is `T_S` plus the compression of the part `E` of the torus
  rw [multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) hgeom hS hsepS
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦ cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) hBS hBT hKS hKT Q H]
  exact H1 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U hU₀ S hS hsepS Q hQ ν hν _ hE v

/-- REDUCTION, THE PREMISE NAMED FIRST: the form of the compression `E↾S` to the `1`-forms of `S`
of the part `E = (1 - D 𝖵)ᴴ H (1 - D 𝖵) - ½ Cᴴ C` of the torus (`𝖵` the Landau gauge function of
the torus, `H` a matrix on the links) is bounded, `|⟨w, E↾S w⟩| ≤ (2 K₃)⁻¹ ∑ ℓ⁻² ‖w‖²` for every
`w` on the `1`-forms of `S` (`ℓ` the scale); at `H` the Hessian of the action `E` is the print's
`Δ' - Δ'_π` of (3.10), (3.120) of T. Bałaban, CMP 99 (1985), 389, bounded by the print through
(3.131), p. 422; that bound is not proved here. THE PRINT'S SETTING, the operator
`G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
(p. 417), `Δ_π` built on the gauge function of `S = Ω₀` ((3.119), p. 419), for every domain
`S ⊇ Ω₁` separated from `Sᶜ` by more than one step. WEAKER THAN THE PRINT, FIRST: the plaquettes
only, on every plaquette of the torus, in the place of (3.35); the line sums a READING of `Q_j(U)`
of (3.15); the adjoint representation on `selfAdjoint A`; the volume hypotheses and `L ≥ 3` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` on a domain with Dirichlet conditions is bounded below, uniformly,
under a form bound of `E`**: there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound after `L`, `b`, `τ`,
`a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, `H` and `v` (the threshold
`(2 K₃)⁻¹` is bound with `K₃`), the constants of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on` with
the thresholds of the invertibility of `G'` and `Q' G'² Q'*`, such that under the hypotheses of
that statement, for every matrix `H` on the links whose part `E` has the form bound and every `v`
on the `1`-forms of `S`, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, G⁻¹↾S v⟩`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_norm_le
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ w : BondOn S κ → ℂ,
        ‖star w ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))).submatrix
              Subtype.val Subtype.val *ᵥ w)‖ ≤
          (2 * K₃)⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) +
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  Subtype.val *
                multiscaleLandauProjection S L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a *
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H0⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨K₃, max ϱ₀ ϱa, min ε₁ εa, hK₃, lt_min hε₁ hεa,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ
      H hE v ↦ ?_⟩
  obtain ⟨hϱ0, hϱa⟩ := max_le_iff.1 hϱ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U _ (lt_min hε₁ hεa).le
    (min_le_right _ _) hU
  have hBS := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hKS := (hKa S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx).1
  have hKT := (hKa univ fun x _ ↦ mem_univ x).1
  -- the print's operator on `S` is `T_S` plus the compression of the part `E` of the torus
  rw [multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) hgeom hS hsepS
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦ cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) hBS hBT hKS hKT Q H,
    add_mulVec, dotProduct_add, map_add]
  have h0 := H0 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U hU₀ S hS hsepS Q hQ v
  -- the lower bound of `T_S` absorbs the form of `E↾S`
  have key : ∀ (s t : ℝ) (z : ℂ), s ≤ K₃ * t → ‖z‖ ≤ (2 * K₃)⁻¹ * s →
      s ≤ 2 * K₃ * (t + RCLike.re z) := by
    intro s t z hs hz
    have h3 : -((2 * K₃)⁻¹ * s) ≤ RCLike.re z :=
      (neg_le_neg hz).trans (abs_le.1 (RCLike.abs_re_le_norm z)).1
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * K₃)
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hK₃).ne', one_mul] at h4
    rw [mul_add]
    linarith
  exact key _ _ _ h0 (hE v)

end LatticeGauge.Multiscale
