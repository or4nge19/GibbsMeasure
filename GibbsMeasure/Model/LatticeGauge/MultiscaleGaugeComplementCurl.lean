/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurrent
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionFlat
public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixTower

/-!
# The lower bound of `G⁻¹` on a domain at the Hessian, with the bound of `Δ'` applied

T. Bałaban, CMP 99 (1985), 389: the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), with `Δ = D*D + Δ'` ((3.10), p. 392) and
`⟨A, Δ_π A⟩ = ⟨A, Δ A⟩ - ⟨A, Δ'_π A⟩` ((3.120), p. 419). The form bound of `Δ' = H - ½ Cᴴ C` on
all links of the torus under small plaquettes
(`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`) is APPLIED at `κ₁ = ε₁`, for `τ`
positive and tracial and `b` orthonormal for its real part, at `H = torusHessianMatrix b τᵣ U`
(the tower's Hessian at depth `0` and zero multipliers,
`torusHessianMatrix_eq_map_submatrix_towerHessianMatrix`). One premise is left: the form bound of
`Δ'_π = H - Δ_π` (`hessianGaugeDefect`) at the print's averages.

* `exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_hessianGaugeDefect`
  (REDUCTION, the premise named first: the torus form bound of `Δ'_π`);
* `exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_current` (REDUCTION, the
  same premise, now stated under the bound `‖J(l)‖ ≤ ε₁ ℓ(l)⁻³` of the current, the reading of
  (3.36), p. 396, that the print uses on p. 419).

WEAKER THAN THE PRINT, FIRST: the bound of `Δ'_π` is a premise in the scale form `∑ ℓ⁻² ‖v‖²`
(the print's bound (3.131), p. 422, is of another form); (3.35) and (3.36) are read as the
plaquette bound and the current bound on every plaquette and every link of the torus (the print
asks them on the cubes of `Ω₀`, p. 396); the line sums are a READING of `Q_j(U)` of (3.15); the
adjoint representation acts on `selfAdjoint A`; the volume hypotheses and `L ≥ 3` are asked. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- REDUCTION, THE PREMISE NAMED FIRST: the form of `Δ'_π = H - Δ_π` ((3.119)–(3.120) of
T. Bałaban, CMP 99 (1985), 389, p. 419; `hessianGaugeDefect` at the Landau gauge function of the
torus and the print's averages) on all links of the torus is bounded by
`(4 K₃)⁻¹ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`; not proved here, and not the form of the print's bound
(3.131), p. 422. The form bound of `Δ' = H - ½ Cᴴ C` ((3.10), p. 392) is APPLIED, not asked:
`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq` at `κ₁ = ε₁` and `ϱ ≥ 4 L`. THE
PRINT'S SETTING, the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ` (p. 417), `Δ_π` built on the gauge function of `S = Ω₀` ((3.119),
p. 419), at the Hessian `Δ` of the action (`torusHessianMatrix` at the real part of a positive
tracial `τ`, `b` orthonormal for it), for every domain `S ⊇ Ω₁` separated from `Sᶜ` by more than
one step. WEAKER THAN THE PRINT, FIRST: the plaquettes only, on every plaquette of the torus, in
the place of (3.35)–(3.36) (`…_of_current` adds the current); the line sums a READING of `Q_j(U)`
of (3.15); the adjoint representation on `selfAdjoint A`; the volume hypotheses and `L ≥ 3`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` at the Hessian of the action on a domain with Dirichlet conditions
is bounded below, uniformly, under the form bound of `Δ'_π`**: there are `K₃ > 0`, `ϱ₀` and
`ε₁ > 0`, bound after `b`, `τ`, `L`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`,
`Q` and `v` (the threshold `(4 K₃)⁻¹` bound with them), such that for every `v` on the `1`-forms
of `S`, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, G⁻¹↾S v⟩`: the constants `K₃`, `ε₁` of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on`, `ϱ₀` raised to `4 L`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_hessianGaugeDefect
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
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
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ (hessianGaugeDefect L k Ω b τ htr hb U
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
              v)‖ ≤
          (4 * K₃)⁻¹ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a)ᴴ *
              torusHessianMatrix b τᵣ U *
              (1 - (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a) +
              (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val *
                multiscaleLandauProjection S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a *
                ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on (ι := ι) (κ := κ) hL b
      (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb ha
  refine ⟨K₃, max ϱ₀ (4 * (L : ℝ)), ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ
    hϱ hsep F hF U hU S hS hsepS Q hQ hπ v ↦ ?_⟩
  have e := torusHessianMatrix_eq_map_submatrix_towerHessianMatrix b τᵣ U 0
  rw [e]
  refine H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep F hF U hU S
    hS hsepS Q hQ (fun w ↦ ?_) (fun w ↦ ?_) v
  · have h := hπ w
    unfold hessianGaugeDefect gaugeComplementHessian at h
    rw [e] at h
    exact h
  · have h := norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq L k Ω b τ htr hb U
      hε₁.le (by omega) hgeom.nested hsep ((le_max_right _ _).trans hϱ) hU w
    unfold hessianCurlDefect at h
    rw [e] at h
    exact h

/-- REDUCTION, THE PREMISE NAMED FIRST: the torus form bound of `Δ'_π` of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_hessianGaugeDefect`, here
stated UNDER the bound of the current `‖J(l)‖ ≤ ε₁ ℓ(l)⁻³`, `J = current e proj 1 U` (the print's
`J = D* η⁻² Im ∂U` at `η = 1`, `proj` in the place of the projection onto `𝔤^c`), the reading of
(3.36) of T. Bałaban, CMP 99 (1985), 389, p. 396, that the print uses on p. 419 ("the function
`J` ... is small, if `U` satisfies the condition (3.36)"). The hypothesis on the current is NOT
USED in this proof: it is the hypothesis under which the premise is owed. The form bound of `Δ'`
is applied, not asked. THE PRINT'S SETTING, the operator `G⁻¹` of (3.122), p. 420, on `Ω₀` with
Dirichlet conditions (p. 417), at the Hessian `Δ` of the action. WEAKER THAN THE PRINT, FIRST:
(3.35) and (3.36) read as the plaquette bound and the current bound, on every plaquette and every
link of the torus (the print asks them on the cubes of `Ω₀`); the line sums a READING of `Q_j(U)`
of (3.15); the adjoint representation on `selfAdjoint A`; the volume hypotheses and `L ≥ 3`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` at the Hessian of the action on a domain with Dirichlet conditions
is bounded below, uniformly, under the form bound of `Δ'_π`, at a background with small
plaquettes and small current**: the constants `K₃`, `ϱ₀`, `ε₁` of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_hessianGaugeDefect`, bound
after `b`, `τ`, `L`, `a`, `proj` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q` and
`v`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_current
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) :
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
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 U l‖ ≤
          ε₁ / layerScale L k Ω l.site ^ 3) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ (hessianGaugeDefect L k Ω b τ htr hb U
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
              v)‖ ≤
          (4 * K₃)⁻¹ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a)ᴴ *
              torusHessianMatrix b τᵣ U *
              (1 - (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a) +
              (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val *
                multiscaleLandauProjection S L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a *
                ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_gaugeComplement_torusHessianMatrix_on_of_hessianGaugeDefect
      (ι := ι) (κ := κ) b τ htr hb hL ha
  exact ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU _ S
    hS hsepS Q hQ hπ v ↦ H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS
      Q hQ hπ v⟩

end LatticeGauge.Multiscale
