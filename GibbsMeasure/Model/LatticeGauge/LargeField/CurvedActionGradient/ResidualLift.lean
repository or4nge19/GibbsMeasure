/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CommutatorResidual

/-!
# The separate estimates (90) and (91)–(96) at the lift of `H_π`

T. Bałaban, CMP 102 (1985), 277, (24)–(25), (39)–(40), (90)–(96), pp. 282–284, 291–292: the
functional derivative of the remainder `V₀′` of the split (39) at `χ = A′ - H D(A′)`, tested on
`δ_l u - H D′(A′) δ_l u`, is `O(1) ε₃² (ε₁ + ε₃) (L^j η)⁻³`, and that of the commutator term is
`O(1) ε₃² (L^j η)⁻³`, each with its own constant chosen before the volume.

* `exists_norm_remainder_add_flatCubic_apply_fderiv_linearizingMap_le_covariantGrad`: (90) at the
  carrier's cut (generators read from the base sites);
* `exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad`: (90) at the
  print's cut (24)–(25), the commutator term read from the opposite corner;
* `exists_norm_oppositeFlatCubic_apply_fderiv_linearizingMap_le_sq_covariantGrad`: the commutator
  terms (91)–(96) at the print's cut.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The separate estimate (90) at the chart of the lift of `H_π`, in the norm (43)** (T. Bałaban,
CMP 102 (1985), 277, (39)–(40), (90), pp. 284, 291, at the carrier's cut): with the constants chosen
before the volume, for the lift `H` of `H_π` on the covariant jet space `S` of (43), its linearising
map `D`, the action `𝒜` at unit weights of a functional `τ′`, its flat-form cubic `F₃` and
`χ = A′ - H D(A′)`, `‖(𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ + F₃′(χ))(δ_l u - H D′(A′) δ_l u)‖ ≤
K ‖τ′‖ (ε + ‖A′‖) ‖A′‖² ℓ(l)⁻³ ‖u‖`, `ε` the background bound `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` (the
print's `C₁ B₃ ε₁`) and `‖A′‖` the print's `ε₃`. -/
theorem exists_norm_remainder_add_flatCubic_apply_fderiv_linearizingMap_le_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₉₀ r₉₀ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉₀ ∧ 0 < r₉₀ ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ τ' : A →L[ℂ] ℂ, ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₉₀,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) -
              fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
              fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) +
              fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
                (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
                    (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                      ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).map
                        (Complex.I • ·))) +
                  τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
                    (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                      ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).reverse.map
                        ((-Complex.I) • ·)))))
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))))
            (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₉₀ * ‖τ'‖ * (ε + ‖A'‖) * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  refine (exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad
    (ι := ι) (κ := κ) b τ htr hb hL ha
    proj hproj).elim fun K₉₀ h ↦ h.elim fun r₉₀ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
      h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨K₉₀, r₉₀, εs, εJs, ϱs, νs, H.1, H.2.1, H.2.2.1, H.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl τ' A' hA' l u
  exact H.2.2.2.2 N K Mc hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS ‖τ'‖ (norm_nonneg _)
    (fun Z ↦ fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) Z -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0 Z +
      fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
        (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
            (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
              ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).map
                (Complex.I • ·))) +
          τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
              ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).reverse.map
                ((-Complex.I) • ·))))) Z)
    (fun Z l₀ a₀ δ₀ ha0 hδ0 hZa hδ z ↦ by
      simpa only [_root_.add_apply, _root_.sub_apply] using
        norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil_univ
          (Pi.single · 1) W τ' Z l₀ ha0 hδ0 hZa hδ z) A' hA' l u

/-- **The remainder of (39) at the print's cut on the torus, as a functional**: the case
`e = (δ_μ)` on `(ℤ/n)^ι` of
`norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil_univ`, the
opposite corner written `x + δ_μ + δ_ν`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_apply_single_le_torus
    {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {n : ℕ} [NeZero n]
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (τ' : A →L[ℂ] ℂ)
    (hτ' : ∀ u v, τ' (u * v) = τ' (v * u)) (Z : LatticeLink (ι → ZMod n) ι → A)
    (l₀ : LatticeLink (ι → ZMod n) ι) {a₀ δ₀ : ℝ} (ha0 : 0 ≤ a₀) (hδ0 : 0 ≤ δ₀)
    (hZa : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), ‖Z l‖ ≤ a₀)
    (hδ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ₀) (z : A) :
    ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) Z -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0 Z +
        fderiv ℂ (fun V : LatticeLink (ι → ZMod n) ι → A ↦
          ∑ p : LatticePlaquette (ι → ZMod n) ι, (2 : ℂ)⁻¹ *
          (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
              (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (oppositeSquareWord p)).map
                (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                  (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                    (oppositeSquareWord p)).map (Complex.I • ·))) +
            τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
              (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) -
              List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                  (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·))))) Z)
        (Pi.single l₀ z)‖ ≤
      ‖τ'‖ * ‖z‖ * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ₀ * a₀ ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a₀ ^ 3 * Real.exp (4 * a₀)) := by
  simpa only [_root_.add_apply, _root_.sub_apply] using
    norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil_univ
      (Pi.single · 1) W τ' hτ' Z l₀ ha0 hδ0 hZa hδ z

/-- **The separate estimate (90) at the chart of the lift of `H_π`, at the print's cut, in the norm
(43)** (T. Bałaban, CMP 102 (1985), 277, (24)–(25), (39)–(40), (90), pp. 282–284, 291): as
`exists_norm_remainder_add_flatCubic_apply_fderiv_linearizingMap_le_covariantGrad`, for a cyclic
`τ′`, with `F₃ᶻ` the commutator term of (39) read from the corners opposite to the base sites
(the print's order (24)–(25)): `‖(𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ + F₃ᶻ′(χ))(δ_l u - H D′(A′) δ_l u)‖ ≤
K ‖τ′‖ (ε + ‖A′‖) ‖A′‖² ℓ(l)⁻³ ‖u‖`, the print's `O(1) ε₃² (ε₁ + ε₃) (L^j η)⁻³`. -/
theorem exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₉₀ r₉₀ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉₀ ∧ 0 < r₉₀ ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ τ' : A →L[ℂ] ℂ, (∀ u v, τ' (u * v) = τ' (v * u)) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₉₀,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) -
              fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
              fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) +
              fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, (2 : ℂ)⁻¹ *
                (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
                    (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (oppositeSquareWord p)).map
                      (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                        (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                          (oppositeSquareWord p)).map (Complex.I • ·))) +
                  τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
                    (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                      (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) -
                    List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                      (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                        (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)))))
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))))
            (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₉₀ * ‖τ'‖ * (ε + ‖A'‖) * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  refine (exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad
    (ι := ι) (κ := κ) b τ htr hb hL ha
    proj hproj).elim fun K₉₀ h ↦ h.elim fun r₉₀ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
      h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨K₉₀, r₉₀, εs, εJs, ϱs, νs, H.1, H.2.1, H.2.2.1, H.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl τ' hτ' A' hA' l u
  exact H.2.2.2.2 N K Mc hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS ‖τ'‖ (norm_nonneg _)
    (fun Z ↦ fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) Z -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0 Z +
      fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, (2 : ℂ)⁻¹ *
        (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
            (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (oppositeSquareWord p)).map
              (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                  (oppositeSquareWord p)).map (Complex.I • ·))) +
          τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
            (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
              (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) -
            List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
              (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·))))) Z)
    (fun Z l₀ _ _ ha0 hδ0 hZa hδ z ↦
      norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_apply_single_le_torus W τ' hτ'
        Z l₀ ha0 hδ0 hZa hδ z) A' hA' l u

/-- **The commutator terms (91)–(96) at the chart of the lift of `H_π`, at the print's cut, with
their own constant** (T. Bałaban, CMP 102 (1985), 277, (39), (91)–(96), pp. 284, 292): with the
constants chosen before the volume, for a cyclic `⋆`-compatible `τ′` and the commutator term `F₃ᶻ`
of (39) read from the opposite corners,
`‖F₃ᶻ′(χ)(δ_l u - H D′(A′) δ_l u)‖ ≤ K ‖τ′‖ ‖A′‖² ℓ(l)⁻³ ‖u‖`. Proof: the whole term
(`exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad`) minus the separate (90)
(`exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad`). -/
theorem exists_norm_oppositeFlatCubic_apply_fderiv_linearizingMap_le_sq_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₉₁ r₉₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉₁ ∧ 0 < r₉₁ ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ τ' : A →L[ℂ] ℂ, (∀ u v, τ' (u * v) = τ' (v * u)) → (∀ u, τ' (star u) = star (τ' u)) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₉₁,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, (2 : ℂ)⁻¹ *
                (τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
                    (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (oppositeSquareWord p)).map
                      (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                        (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                          (oppositeSquareWord p)).map (Complex.I • ·))) +
                  τ' (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V
                    (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                      (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) -
                    List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V
                      (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
                        (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)))))
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))
            (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₉₁ * ‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  refine (exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad
    (ι := ι) (κ := κ) b τ htr hb hL ha
    proj hproj).elim fun K₉ h ↦ h.elim fun r₉ h ↦ h.elim fun εs₉ h ↦ h.elim fun εJs₉ h ↦
      h.elim fun ϱs₉ h ↦ h.elim fun νs₉ H₉ ↦ ?_
  refine (exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad
    (ι := ι) (κ := κ) b τ htr hb hL
    ha proj hproj).elim fun K₉₀ h ↦ h.elim fun r₉₀ h ↦ h.elim fun εs₉₀ h ↦ h.elim fun εJs₉₀ h ↦
      h.elim fun ϱs₉₀ h ↦ h.elim fun νs₉₀ H₉₀ ↦ ?_
  have hK₉ := H₉.1
  have hK₉₀ := H₉₀.1
  have hpos : 0 ≤ min εs₉ εs₉₀ + min r₉ r₉₀ :=
    add_nonneg (lt_min H₉.2.2.1 H₉₀.2.2.1).le (lt_min H₉.2.1 H₉₀.2.1).le
  refine ⟨K₉ + K₉₀ * (min εs₉ εs₉₀ + min r₉ r₉₀), min r₉ r₉₀, min εs₉ εs₉₀, min εJs₉ εJs₉₀,
    max ϱs₉ ϱs₉₀, max νs₉ νs₉₀, add_nonneg hK₉ (mul_nonneg hK₉₀ hpos), lt_min H₉.2.1 H₉₀.2.1,
    lt_min H₉.2.2.1 H₉₀.2.2.1, lt_min H₉.2.2.2.1 H₉₀.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl τ' hτ' hτs' A' hA' l u
  have hA : ‖A'‖ < min r₉ r₉₀ := mem_ball_zero_iff.1 hA'
  have h9 := H₉.2.2.2.2 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ (le_of_max_le_left hϱ) W ε hε0
    (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS τ' hτ' hτs' A'
    (mem_ball_zero_iff.2 (hA.trans_le (min_le_left _ _))) l u
  have h90 := H₉₀.2.2.2.2 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ (le_of_max_le_right hϱ) W ε hε0
    (hεs.trans (min_le_right _ _)) hW εJ hεJ0 (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS τ' hτ' A'
    (mem_ball_zero_iff.2 (hA.trans_le (min_le_right _ _))) l u
  have key : ∀ (x d : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
      (t : LatticeLink (ι → ZMod (towerSize L N K)) ι → A), ‖d t‖ ≤ ‖(x + d) t‖ + ‖x t‖ :=
    fun x d t ↦ by
      have h := norm_sub_le (x t + d t) (x t)
      rwa [add_sub_cancel_left, ← _root_.add_apply] at h
  have hinv : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)
  have hP : 0 ≤ ‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hinv) (norm_nonneg _)
  have hεA : ε + ‖A'‖ ≤ min εs₉ εs₉₀ + min r₉ r₉₀ := add_le_add hεs hA.le
  refine (key _ _ _).trans ((add_le_add h90 h9).trans ?_)
  calc K₉₀ * ‖τ'‖ * (ε + ‖A'‖) * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ +
        K₉ * ‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ =
        K₉₀ * (ε + ‖A'‖) * (‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) +
          K₉ * (‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
    _ ≤ K₉₀ * (min εs₉ εs₉₀ + min r₉ r₉₀) *
          (‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) +
          K₉ * (‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
        gcongr
    _ = _ := by ring

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_apply_single_le_torus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_apply_single_le_torus

/-- info:
'LatticeGauge.exists_norm_remainder_add_flatCubic_apply_fderiv_linearizingMap_le_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_remainder_add_flatCubic_apply_fderiv_linearizingMap_le_covariantGrad

/-- info: 'LatticeGauge.exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_le_covariantGrad

/-- info:
'LatticeGauge.exists_norm_oppositeFlatCubic_apply_fderiv_linearizingMap_le_sq_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_oppositeFlatCubic_apply_fderiv_linearizingMap_le_sq_covariantGrad

end LatticeGauge
