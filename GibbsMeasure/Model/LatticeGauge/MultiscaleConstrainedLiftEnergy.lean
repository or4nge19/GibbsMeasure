/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerEnergy

/-!
# The energy bound of the print's operator `H` at a background, uniformly in the depth

T. Bałaban, CMP 102 (1985), 277, p. 285, (45)–(46): the operator `H` gives "a minimum of the
quadratic form ½⟨A,ΔA⟩ under the restrictions L^jηQ_jA = B on Λ_j, j = 0,1,…,k, RD*A = 0", and
"the Theorem 3.12 from [5] implies" (46), `|HB| ≤ B₀ (L^j η)⁻¹ |B|`, `|∇HB| ≤ B₀ (L^j η)⁻² |B|`
on `Ω_j`, one constant `B₀`. In [5] = CMP 99 (1985), 389, `H B = G Q* (Q G Q*)⁻¹ B` (3.126),
p. 420, and Theorem 3.12, p. 423, rests on the kernel bound (3.132) of `(Q G Q*)⁻¹`, p. 422,
which the print does not prove ("We will not repeat these considerations here"). Here
`G = T⁻¹`, `T = multiscaleOneFormOperator S L k Ω (R ∘ U) Q'(U) Q a` (the print's `Δ_a↾Ω₀` of
(3.26)–(3.27), p. 395, with the print's average `Q'(U)` of the gauge functions, (3.18)–(3.19),
p. 393, and the line sums of the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15)),
and the constraint is the matrix `Q` of the line sums restricted to the `1`-forms of `S`.

WEAKER THAN THE PRINT, FIRST: the norm is the scaled `L²` norm of the lower bound of `T`,
`∑ ℓ⁻² ‖H B‖²`, not the pointwise norm of (46); there is no gradient clause; the right side is
the effective form `⟨B, (Q G Q*)⁻¹ B⟩` (the object of (3.132)) or the energy `⟨y, T y⟩` of a
`y` with `Q y = B`, not `|B|`; the part `Δ' - Δ'_π` of the print's operator ((3.10), (3.120)) is
absent; the hypothesis on the background is the plaquettes only, on every plaquette of the
torus, in the place of (3.35)–(3.36). The constant `K₃` is bound before the volume, the depth,
the domains, the contour family, the background and `B`.

* `exists_sum_mul_norm_sq_constrainedMinimizer_le_gaugeAverage_towerLevelLineSum`: on the
  torus, from the lower bound
  `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`;
* `exists_sum_mul_norm_sq_constrainedMinimizer_le_gaugeAverage_towerLevelLineSum_on`
  (REDUCTION, the premise named first: the lower bound of `T` on a domain `S` with Dirichlet
  conditions on `Sᶜ`, in its own text, the constants first): the same on `S`.

Both from `Matrix.PosSemidef.sum_mul_norm_sq_constrainedMinimizer_inv_mulVec_le` and the
positivity `posSemidef_multiscaleOneFormOperator`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.26)–(3.27), p. 395, (3.122)–(3.133), pp. 420–422.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (45)–(46), p. 285.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- Said first: the print's operator (T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is
on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the first domain is the whole torus. WEAKER
THAN THE PRINT: the scaled `L²` norm, not the pointwise norm of CMP 102 (46), p. 285; no gradient
clause; the right side is the effective form or the energy of a competitor, not `|B|`; the part
`Δ' - Δ'_π` absent; the plaquettes only; the line sums a READING of `Q_j(U)` of (3.15); the volume
hypotheses and `L ≥ 3` of the lower bound.

**The print's `H` at a background with small plaquettes is bounded in the scale norm by its
effective form and by the energy of every lift, uniformly in the depth**: with the constants
`K₃ > 0`, `ϱ₀`, `ε₁ > 0` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`, bound
after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `Q` and `B`, under its
hypotheses, for `T` the operator of the `1`-forms of the torus, `Qs` the line sums on the
`1`-forms, `H = Qs`-constrained minimiser of `T` (`T⁻¹ Qsᴴ (Qs T⁻¹ Qsᴴ)⁻¹`, CMP 99 (3.126)) and
every `B` on the bonds of the levels: `∑ ℓ⁻² ‖H B‖² ≤ K₃ Re ⟨B, (Qs T⁻¹ Qsᴴ)⁻¹ B⟩`, and
`∑ ℓ⁻² ‖H B‖² ≤ K₃ Re ⟨y, T y⟩` for every `y` with `Qs y = B`. -/
theorem exists_sum_mul_norm_sq_constrainedMinimizer_le_gaugeAverage_towerLevelLineSum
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
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
          (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      T = multiscaleOneFormOperator univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q a →
      ∀ Qs : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      Qs = Q.submatrix id Subtype.val →
      ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
            ‖(Matrix.constrainedMinimizer T⁻¹ Qs *ᵥ B) i‖ ^ 2 ≤
          K₃ * RCLike.re (star B ⬝ᵥ (Qs * T⁻¹ * Qsᴴ)⁻¹ *ᵥ B) ∧
        ∀ y : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ, Qs *ᵥ y = B →
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖(Matrix.constrainedMinimizer T⁻¹ Qs *ᵥ B) i‖ ^ 2 ≤
            K₃ * RCLike.re (star y ⬝ᵥ T *ᵥ y) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b hτ hb ha
  refine ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU
    Q hQ T hT Qs hQs B ↦ ?_⟩
  have hpsd := posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) Q ha.le
  subst hT hQs
  exact hpsd.sum_mul_norm_sq_constrainedMinimizer_inv_mulVec_le (Q.submatrix id Subtype.val)
    (w := fun i ↦ (layerScale L k Ω i.1.1.1 ^ 2)⁻¹) hK₃.le
    (H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU Q hQ) B

/-- REDUCTION, THE PREMISE NAMED FIRST: `hcoer`, the lower bound of the operator of the `1`-forms
with the print's averages on a domain `S` with Dirichlet conditions on `Sᶜ`, in its own text
(the statement on a domain with the constants `K₃`, `ϱ₀`, `ε₁` first; T. Bałaban, CMP 99 (1985),
389, (3.26)–(3.27), p. 395; NO PRINTED COUNTERPART: Theorem 3.11, p. 416, is qualitative).
THE PRINT'S SETTING: the operator `Δ_a↾Ω₀` on `Ω₀ = S ⊇ Ω₁` separated from `Sᶜ` by more than one
step, the constraint the line sums on the bonds of the levels of `S` restricted to the `1`-forms
of `S`. WEAKER THAN THE PRINT: the scaled `L²` norm, not the pointwise norm of CMP 102 (46),
p. 285; no gradient clause; the right side is the effective form or the energy of a competitor,
not `|B|`; the part `Δ' - Δ'_π` absent; the plaquettes only, on every plaquette of the torus; the
line sums a READING of `Q_j(U)` of (3.15).

**The print's `H` on a domain with Dirichlet conditions is bounded in the scale norm by its
effective form and by the energy of every lift, uniformly in the depth**: under `hcoer`, with its
constants `K₃ > 0`, `ϱ₀`, `ε₁ > 0`, bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`,
`o`, `ϱ`, `F`, `U`, `S`, `Q` and `B`, under its hypotheses, for `T` the operator of the `1`-forms
of `S`, `Qs` the line sums on the `1`-forms of `S`, `H` the `Qs`-constrained minimiser of `T`
(CMP 99 (3.126)) and every `B` on the bonds of the levels of `S`:
`∑ ℓ⁻² ‖H B‖² ≤ K₃ Re ⟨B, (Qs T⁻¹ Qsᴴ)⁻¹ B⟩`, and `∑ ℓ⁻² ‖H B‖² ≤ K₃ Re ⟨y, T y⟩` for every `y`
with `Qs y = B`. -/
theorem exists_sum_mul_norm_sq_constrainedMinimizer_le_gaugeAverage_towerLevelLineSum_on
    {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a)
    (hcoer : ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a *ᵥ v))) :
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
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ,
      T = multiscaleOneFormOperator S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q a →
      ∀ Qs : Matrix (LevelBond S L k Ω × κ) (BondOn S κ) ℂ, Qs = Q.submatrix id Subtype.val →
      ∀ B : LevelBond S L k Ω × κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
            ‖(Matrix.constrainedMinimizer T⁻¹ Qs *ᵥ B) i‖ ^ 2 ≤
          K₃ * RCLike.re (star B ⬝ᵥ (Qs * T⁻¹ * Qsᴴ)⁻¹ *ᵥ B) ∧
        ∀ y : BondOn S κ → ℂ, Qs *ᵥ y = B →
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖(Matrix.constrainedMinimizer T⁻¹ Qs *ᵥ B) i‖ ^ 2 ≤
            K₃ * RCLike.re (star y ⬝ᵥ T *ᵥ y) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ := hcoer
  refine ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU
    S hS hsepS Q hQ T hT Qs hQs B ↦ ?_⟩
  have hpsd := posSemidef_multiscaleOneFormOperator S
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) Q ha.le
  subst hT hQs
  exact hpsd.sum_mul_norm_sq_constrainedMinimizer_inv_mulVec_le (Q.submatrix id Subtype.val)
    (w := fun i ↦ (layerScale L k Ω i.1.1.1 ^ 2)⁻¹) hK₃.le
    (H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ) B

end LatticeGauge.Multiscale
