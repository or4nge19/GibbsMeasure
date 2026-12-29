/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHessian
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The lower bound of `G⁻¹` at the Hessian on a domain, under the current at the scale `ℓ⁻³`

T. Bałaban, CMP 99 (1985), 389: the form `Δ'_π` of (3.120), p. 419, is the pairing with the
current `J = D* η⁻² Im ∂U` of three commutator terms (from (3.117)), and the print says it is small
"because the function `J` ... is small, if `U` satisfies the condition (3.36)" (p. 419); (3.36),
p. 396, asks `|∂*∂ A| < O(1) M α₀ (L^j η)⁻³` on the cubes of `Ω₀`. The plaquettes alone bound the
current at the scale `ℓ⁻²` only (`norm_current_le_of_meets`), so a form bound of `Δ'_π` in the
scale norm is owed under a bound of the current at the scale `ℓ⁻³`.

* `exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on_of_current`
  (REDUCTION, the premise named first: the torus form bound of `Δ'_π` at the Hessian of the
  action, now stated under the hypotheses `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` and
  `‖J(l)‖ ≤ ε₁ ℓ(l)⁻³`; then the form bound of `Δ'`).

WEAKER THAN THE PRINT, FIRST: the bound of `Δ'_π` is a premise (the print's bound (3.131), p. 422,
is of another form); the hypothesis on the current is not used in the proof below, it is the
hypothesis under which that premise is owed; (3.35) and (3.36) are read as the plaquette bound
and the bound of the current, on every plaquette and every link of the torus; the line sums a
READING of `Q_j(U)` of (3.15). NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) is qualitative.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- REDUCTION, THE PREMISE NAMED FIRST: at `H` the Hessian of the action (`towerHessianMatrix` at
depth `0` and zero multipliers, reindexed and cast), the form of `Δ'_π = H - 𝖲ᴴ H 𝖲`
((3.119)–(3.120) of T. Bałaban, CMP 99 (1985), 389, p. 419) on all links of the torus is bounded
by `(4 K₃)⁻¹ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`; not proved here. It is stated UNDER the bound of the
current `‖J(l)‖ ≤ ε₁ ℓ(l)⁻³`, `J = current e proj 1 U` (the print's `J = D* η⁻² Im ∂U` at `η = 1`,
`proj` in the place of the projection onto `𝔤^c`), the reading of (3.36), p. 396, that the print
uses on p. 419; that hypothesis is NOT USED in this proof: it is the hypothesis under which the
premise is owed, since the plaquettes alone bound `J` at the scale `ℓ⁻²` only
(`norm_current_le_of_meets`). SECOND PREMISE: the form bound of `Δ' = H - ½ Cᴴ C` with the
constant `8 (d - 1) L² ε₁`, as in
`exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on`. THE PRINT'S SETTING, the
operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ` (p. 417), at the Hessian `Δ` of the action, for every domain `S ⊇ Ω₁` separated from `Sᶜ`
by more than one step. WEAKER THAN THE PRINT, FIRST: (3.35) and (3.36) read as the plaquette bound
and the current bound, on every plaquette and every link of the torus (the print asks them on the
cubes of `Ω₀`); the line sums a READING of `Q_j(U)` of (3.15); the adjoint representation on
`selfAdjoint A`; the volume hypotheses and `L ≥ 3`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416)
of the print is qualitative.

**The print's operator `G⁻¹` at the Hessian of the action on a domain with Dirichlet conditions
is bounded below, uniformly, under the two form bounds, at a background with small plaquettes and
small current**: the constants `K₃`, `ϱ₀`, `ε₁` of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on`, bound after `L`, `b`, `τ`,
`a`, `proj` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q` and `v`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on_of_current
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a)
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
        ‖star v ⬝ᵥ ((((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) - (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ *
              ((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)) *ᵥ v)‖ ≤
          (4 * K₃)⁻¹ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ ((((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))) *ᵥ v)‖ ≤
          8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε₁ *
            ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ *
              ((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) *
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
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on (ι := ι) (κ := κ) hL b hτ
      hb ha
  exact ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU _ S
    hS hsepS Q hQ hπ h' v ↦ H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS
      Q hQ hπ h' v⟩

end LatticeGauge.Multiscale
