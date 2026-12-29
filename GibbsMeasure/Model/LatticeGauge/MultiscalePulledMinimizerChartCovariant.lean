/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChart
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftGradient

/-!
# Proposition 3 at the lift of the constrained minimiser of the pulled form, in the norm (43)

T. Bałaban, CMP 102 (1985), 277, (45), (46), Proposition 3 and (73), pp. 285–289, at the operator
`H = retainedLift S b (retainedBonds L N K Ω) H₀`, the lift of the constrained minimiser `H_π` of
the pulled form of T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420, on the retained rows of a domain
sequence, on the space of the configuration norm (43) of the print at the background:
`S = covariantGradScaling (Pi.single · 1) W L^{j} L^{2j}`, `j` the layer of the link (`linkLayer`),
whose derivative is the forward covariant difference at `W` (`∇ = ∇^η_{U₀}`, (19) and Sect. B,
p. 281).

* `exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette`: with one choice
  of the constants, the block-sum form of the first clause of (45), the second clause
  `R D* H_π = 0`, (46) with both halves and the value bound of the kernel of `H` used inside (69),
  jointly, on that space;
* `exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`: the same four properties
  and Proposition 3 (with `D^{(2)} = C^{(2)}` of the remark after it) for the linearising map,
  (73) included, on the ball of radius `r`, in the norm (43).

AGAINST THE PRINT, FIRST: the readings of the theorems composed (the averages a READING of
`Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35), with the bound
`ε_J ℓ⁻³` of the current; `L ≥ 3`) and of `exists_linearizingMap_structureNewCoordC_spec_of_layer`
(the scale `ℓ(l)` of the base site of the link in the place of `L^j η` in (73); the kernel bound in
the entry form).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.126), p. 420.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (19), p. 281, (43)–(46),
  p. 285, (69), p. 288, Proposition 3 and (73), p. 289.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` and
`exists_norm_retainedLift_covariantGradScaling_le_of_plaquette` (the averages a READING of `Q_j(U)`;
all links of the torus; the plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the
current; `L ≥ 3`), at the depth `K` of a domain sequence, on the covariant jet space of the print's
norm (43) at the background.

**The properties of the lift of the constrained minimiser of the pulled form that the chart reads,
in the configuration norm of the print, with one choice of the constants** (T. Bałaban, CMP 102
(1985), 277, (45) and (46), p. 285, both halves of (46) with `∇ = ∇^η_{U₀}` ((19) and Sect. B,
p. 281), and the value bound of the kernel of `H` used inside (69), p. 288, for `H = H_π` of
CMP 99 (1985), 389, (3.126), p. 420, on the retained rows): for `L ≥ 3` and `a > 0` there are
`μ > 0`, `B₀, B₁, η₀, η₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`
and the colour algebra with `b`, `τ`, `proj`, such that on every domain sequence `Ω` of depth `K`
with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the print's objects at the
depth `K` and `H₀` the matrix of `H_π` on the columns of the retained rows times
`diag(L^{d (K - j)})`, the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` on the space
`S = covariantGradScaling (Pi.single · 1) W L^{j} L^{2j}` of the norm (43), `j` the layer of the
link (`linkLayer`), has, jointly: the block-sum form of the first clause of (45),
`Q^B_j(W)(ℜ (H w))(c) + i Q^B_j(W)(ℑ (H w))(c) = w(j, c)`; the second clause `R D* H_π = 0`;
(46), both halves, `‖H‖ ≤ η₀ + η₁ ε_J`; and
`‖(H (δ_p w))(l)‖ ≤ (B₀ + B₁ ε_J) e^{-(μ/256) D(r(l), p₋)} (L^{K-j(p)})⁻¹ ‖w‖`. Proof: the
plaquette-index twin `exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` on the layered
value space for the three properties of the values (the values of the lift do not depend on the
scaled space, `retainedLift_apply`), and
`exists_norm_retainedLift_covariantGradScaling_le_of_plaquette` for (46); the smallest constants of
the plaquettes and of the current, the largest thresholds. -/
theorem exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    0 < εs ∧ 0 < εJs ∧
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
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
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
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  refine (exists_retainedLift_pullbackGauge_chart_premises_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀' h ↦ h.elim fun η₁' h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
        h.elim fun ϱs h ↦ h.elim fun νs HP ↦ ?_
  refine (exists_norm_retainedLift_covariantGradScaling_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs' h ↦
      h.elim fun εJs' h ↦ h.elim fun ϱs' h ↦ h.elim fun νs' HN ↦ ?_
  refine ⟨μ, B₀, B₁, η₀, η₁, min εs εs', min εJs εJs', max ϱs ϱs', max νs νs', HP.1, HP.2.1,
    HP.2.2.1, HN.1, HN.2.1, lt_min HP.2.2.2.2.2.1 HN.2.2.1, lt_min HP.2.2.2.2.2.2.1 HN.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ
      H₀ hH₀ S hSc ↦ ?_⟩
  have hL0 : 0 < L := by omega
  obtain ⟨S₀, hS₀w, hS₀d⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
      (∀ l, S₀.weight l = layerScale L K Ω l.site) ∧ ∀ p, S₀.derWeight p = 0 :=
    ⟨⟨fun l ↦ layerScale L K Ω l.site, fun l ↦ layerScale_pos hL0 _, fun _ ↦ 0,
      fun _ ↦ le_rfl, 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hP := HP.2.2.2.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ
    (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S₀ hS₀w hS₀d
  have hSH : ∀ X, ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ X) =
      ScaledSup.toFun (retainedLift S₀ b (retainedBonds L N K Ω) H₀ X) := fun X ↦
    funext fun l ↦ by rw [retainedLift_apply, retainedLift_apply]
  refine ⟨fun w j c ↦ ?_, hP.2.1, ?_, fun p w l ↦ ?_⟩
  · rw [hSH w]
    exact hP.1 w j c
  · subst hSc
    exact HN.2.2.2.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W
      ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb
      hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ _ _ _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  · rw [hSH]
    exact hP.2.2.2 p w l

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of
`exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette` and of
`exists_linearizingMap_structureNewCoordC_spec_of_layer` (its clause (73) in the form stated there,
with the scale `ℓ(l)` of the base site of the link in the place of `L^j η`; its conditions on the
radius and the rates are discharged here). The space is the print's: `covariantGradScaling` at
the background with the weights `L^{j}`, `L^{2j}` of the layer of the link, the space of
`exists_linearizingMap_spec_structureNewCoordC_of_layer_covariantGrad`, whose `H` is a binder.

**Proposition 3 at the chart of the lift of the constrained minimiser of the pulled form, in the
configuration norm (43) of the print, every premise discharged, with the constants chosen before
the volume, the depth, the domains, the background and the current** (T. Bałaban, CMP 102 (1985),
277, Proposition 3, p. 289, with the identity `D^{(2)} = C^{(2)}` of the remark after it, at the
operator `H = H_π` of CMP 99 (1985), 389, (3.126), p. 420, in the norm
`max {|·|_{(-1)}, |∇ ·|_{(-2)}}` of (43), p. 285, `∇ = ∇^η_{U₀}` ((19) and Sect. B, p. 281)): for
`L ≥ 3` and `a > 0` there are `μ > 0`, `B₀, B₁, η₀, η₁, C₂, C ≥ 0`, `r > 0`, `ε_* > 0`,
`ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`,
`proj`, such that on every domain sequence, background and current as in
`exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette`, on the space `S` of
the norm (43), the four properties there hold, and the linearising map
`D = linearizingMap (Φ - Φ′(0)) H` of the chart `Φ = structureNewCoordC contourFamily W
(retainedBonds L N K Ω)` is holomorphic on the ball of radius `r`; for `‖A′‖ < r`:
`Φ(A′ - H D(A′)) = Φ′(0) A′` ((48)), `‖D(A′)‖ ≤ 4 C₂ ‖A′‖²` ((55)) and `‖A′ - H D(A′)‖ < 2 r`;
for `0 < ε₂` with `4 ε₂ ≤ r`, every `A₀` with `‖A₀‖ < ε₂` is `A′ - H D(A′)` for an `A′` with
`‖A′‖ < 2 ε₂` and `Φ(A₀) = Φ′(0) A′`, the only one with `‖A′‖ ≤ 2 ε₂`; `D″(0) = Φ″(0)`; and (73)
at the rate `δ = δ₀ / 2`, `δ₀ = μ / 256` the rate of the kernel. Proof: as
`exists_linearizingMap_retainedLift_spec_of_plaquette`, with
`exists_linearizingMap_structureNewCoordC_spec_of_layer` at `κ := LatticeLink × ι`; its hypothesis
`ℓ(l₋) ≤ S.weight l` by `layerScale_le_pow_linkLayer`. The hypotheses are those of
`exists_norm_retainedLift_covariantGradScaling_le_of_plaquette`, held jointly at a curved
background by `retainedLift_covariantGradScaling_norm_le_curved_witness`. -/
theorem exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ C₂ C r εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    0 ≤ C₂ ∧ 0 ≤ C ∧ 0 < r ∧ 0 < εs ∧ 0 < εJs ∧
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
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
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
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        AnalyticOnNhd ℂ Dl (Metric.ball 0 r) ∧
        (∀ A' ∈ Metric.ball (0 : ScaledSup S) r,
          Φ (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')) = fderiv ℂ Φ 0 A' ∧
            ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧
            ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ < 2 * r) ∧
        (∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ r → ∀ A₀ ∈ Metric.ball (0 : ScaledSup S) ε₂,
          ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A') = A₀ ∧
            Φ A₀ = fderiv ℂ Φ 0 A' ∧ ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ →
              A'' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'') = A₀ → A'' = A') ∧
        fderiv ℂ (fderiv ℂ Dl) 0 = fderiv ℂ (fderiv ℂ Φ) 0 ∧
        ∀ A' : ScaledSup S, ‖A'‖ < r →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C *
            Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (layerScale L K Ω l.site /
              layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(μ / 8 / 32 / 2 * layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (layerCorner L K Ω l.site))) * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
        h.elim fun ϱs h ↦ h.elim fun νs HP ↦ ?_
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HS⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL2
  have hμ : 0 < μ / 8 / 32 := div_pos (div_pos HP.1 (by norm_num)) (by norm_num)
  have hδ : 0 ≤ μ / 8 / 32 / 2 := (div_pos hμ two_pos).le
  have hg : 0 < μ / 8 / 32 / 4 := div_pos hμ (by norm_num)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1, HP.2.2.2.1]
  obtain ⟨r, hr, hrc, hrC, hr1, hr2, hr3, hr4, hr5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (C₂ := C₂)
      (c₄ := c₄) (δ := μ / 8 / 32 / 2) hC₂ hc₄ hC hρT hρc hM hBb0 hg
  refine ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r, min εs α₀, εJs,
    max (max ϱs ϱ₀) (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)),
    max νs ν₁, HP.1, HP.2.1, HP.2.2.1, HP.2.2.2.1, HP.2.2.2.2.1, hC₂, hC, hr,
    lt_min HP.2.2.2.2.2.1 hα₀, HP.2.2.2.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ
      H₀ hH₀ S hSc ↦ ?_⟩
  have hP := HP.2.2.2.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_left _ _)) hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S
    hSc
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hμ ((le_max_right _ _).trans hϱ)
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.1
    have h2 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.2.2.1]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.2.2.1
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1]
  have hS := HS N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_right _ _)) hW (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S
    (fun l ↦ by rw [hSc]; exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
    (retainedLift S b (retainedBonds L N K Ω) H₀) Bb hP.1
    (hP.2.2.1.trans hηB) hBb0 r hr hrc hrC
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, ?_⟩
  intro Φ Dl
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2 (μ / 8 / 32) (μ / 8 / 32 / 2)
    (μ / 8 / 32 / 4) hδ hg
    (fun p w l ↦ (hP.2.2.2 p w l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg hL0.le _)))
      (norm_nonneg w)))
    hrate.1 hrate.2.1 hrate.2.2 hr1 hr2 hr3 hr4 hr5⟩

end Regime

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedLift_pullbackGauge_premises_covariantGrad_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette

end LatticeGauge.Multiscale
