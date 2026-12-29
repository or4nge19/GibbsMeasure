/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reblocking
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The step map of the nonlinear renormalization step

The objects of [NL1, Theorem A] (`thm:rgnl-current-step`) at level `k`, on the level-`k`
operators of `Renormalization/TerminalDensity` (`coarseOperatorC`: `D_k(B)`), `Reconstruction`
(`meanFieldC`: `H_k(B)`) and `DensityIdentity` (`barMeanFieldC`: `H̄_k(B)`; `evalMatrix`: the
fields at the ordinary legs and their Hölder quotients at the pair legs).

**The densities** (namespace `AffineSignedPerm`):
* `inputDensity` ([NL1, eq:rg-step-input-density]):
  `𝓕_k^x = (det D_k(0))⁻¹ exp {-⟨Ψ̄, D_k(B) Ψ⟩ + V - ε^v ℓ³ + 𝔓}`, an even density of the level-`k`
  generators, for the evaluated interaction `V`; `berezin_val_inputDensity`: its Berezin integral
  is the terminal function `terminalDensity` ([TP1, eq:term-Y-density]).
* `stepInteraction` ([NL1, eq:rg-step-interaction-action]):
  `I_k^x[m, 𝓔] = ev_B (-m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X))`, `ev_B` the substitution `ψ = H_k(B) Ψ`,
  `χ = δ_{α,B} H_k(B) Ψ`, `ψ̄ = H̄_k(B) Ψ̄`, `χ̄ = δ_{α,-B} H̄_k(B) Ψ̄` (`pairMap` of two
  `evalMatrix`); `stepInteraction_mem_even`: it is even for even activities, so
  `𝓕_k^x[ε^v, m, 𝓔] = inputDensity … ⟨stepInteraction …, stepInteraction_mem_even …⟩`.
* `stepTransform` ([NL1, eq:rg-step-block-transformation]): `T_k^x F = c_k ∫_{Box_k} dμ_I(ζ)
  ∫ DΨ e^{𝒬_bl} F(ζ)` with `𝒬_bl = -b_L ⟨e^{-ieω} Ψ̄'_L - 𝒜_k(-B) Ψ̄, e^{ieω} Ψ'_L - 𝒜_k(B) Ψ⟩_L`
  (`WeightedEven.blockTransform`; the pairing of the `L`-blocks has measure `L³`, the outgoing
  fields are scaled, `Ψ'_L = L⁻¹ Ψ'`), `μ_I` the standard Gaussian of the photon coordinates.

**The activity step** (namespace `AbelianGauge.Extraction`, [NL1, eq:rgnl-full-step]):
* `determinantShift`, `externalDeterminant`: `δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` and
  `E^det(X, 𝒞) = E^d(X, 𝒞) - E^d(X, 0)` of a local determinant family `E^d` (a free argument; the
  instance `E^d = symmetrizedTerm ∘ ChamberDirac.localDeterminantC` of FBM1 Proposition 6.1 is
  owed: AUDIT-2 M3. The carrier's `localDeterminantC` is a function of the connection alone (its
  local inverses are the folded charts `F_y(A^W)` of the operator, no reference data); its
  invariance under the real gauges `A ↦ A - dλ` is `ChamberDirac.localDeterminantC_gauge` and
  `ChamberDirac.symmetrizedTerm_localDeterminantC_gauge`. Its locality is
  `ChamberDirac.localDeterminantC_congr` and the local form (agreement near `X` only, the `hEd` of
  `isGaugeCovariant_determinantShift`) is `isGaugeCovariant_determinantShift_localDeterminantC`
  (W111, carrier batch 48). Its analyticity and activity bound on any open domain of connections
  within the distances of `ChamberDirac.exists_localDeterminant_blockedPropagatorC` of real data
  are `ChamberDirac.exists_analyticOnNhd_localDeterminantC` (FBM1 Proposition 6.1). Owed for the
  instance: the reduction of the step domain to those distance hypotheses, with the model-level
  statement of FBM1 Proposition 6.2).
  `determinantShift_add_externalDeterminant`,
  `exp_sum_determinantShift_add_sum_externalDeterminant`: the two terms telescope, so FB1's
  quotient `δZ(B)/δZ(0) = exp ∑ (E^d(X, B) - E^d(X, 0))` is NL1's
  `exp {∑ δE^det(X; 𝒜, 𝒞) + ∑ E^det(X, 𝒞)}` at `B = 𝒜 + 𝒞`.
* `stepActivity`: `𝓔⁺ = 𝓛((R𝓔)^nat + δE^det + E^#)` with the reblocking `reblockFamily`, the
  remainder `remainderFamily` at the zero connection and the adjustment `adjustFamily`;
  `stepActivity_eq`: `𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*`, `E^* = 𝓛 E^#` (NLM1's form; `E^#`, the
  small polymers, signs and chain images are free arguments: the instance `E^# =
  fluctuationLogarithm` at the localized fluctuation activity `F` of
  `weightedCoeffNorm_weakenedSecondActivity_le`, with NLM1 Theorem A stated on it, is owed:
  AUDIT-2 M3);
  `sum_stepActivity`: `∑_Y 𝓔⁺(Y; ζ) = S_L ∑_X ((R𝓔)^nat + δE^det + E^#)(X; ζ_L)`.
* `externalStep`: `𝔓_{k+1}(Y, 𝒞') = ∑_{X̄^L = LY} (𝔓_k(X, 𝒞'_L) + E^det(X, 𝒞'_L))`
  ([NL1, eq:rgnl-external-scalar-map]); `sum_externalStep`.

The scalar maps `m⁺ = L(m + m(𝓔))`, `ε^{v,+} = L³(ε^v + ε_v(𝓔) + δε⁰_k)` are closed formulas in
`Extraction.massCounterterm`, `Extraction.vacuumCounterterm` and
`LatticeGauge.Abelian.sliceBoxEnergy` (`sliceBoxEnergy_eq_neg_mul_log_integral`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §2 (Theorem A,
  eq:rgnl-full-step, eq:rgnl-external-scalar-map), §3.3 (eq:rg-step-interaction-action,
  eq:rg-step-input-density, eq:rg-step-block-transformation).
* [TP1] *Terminal measure and pressure* (`TPM1.tex`), eq:term-Y-density.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AffineSignedPerm

section Density

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]

/-- **The input density** `𝓕_k^x` ([NL1, eq:rg-step-input-density]) at the total connection with
link phases `z` and block phases `ψ`: `(det D_k(0))⁻¹ exp {-⟨Ψ̄, D_k(B) Ψ⟩ + V - ε^v ℓ³ + 𝔓}`,
for the evaluated interaction `V = I_k^x` (`stepInteraction`) and the external scalar `𝔓`. -/
def inputDensity (εv : ℂ) (ℓ : ℕ) (ext : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1 :=
  WeightedEven.gaussianDensity 1 (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1)
    (coarseOperatorC p γ w ρ β η b μ z ψ) (-(εv * (ℓ : ℂ) ^ 3) + ext) V

/-- **The integrated input density is the terminal function** `Y_*` ([TP1, eq:term-Y-density]). -/
theorem berezin_val_inputDensity (εv : ℝ) (ℓ : ℕ) (ext : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (inputDensity p γ w ρ β η b μ εv ℓ ext z ψ V)) =
      terminalDensity p γ w ρ β η b μ εv ℓ ext z ψ V := by
  rw [inputDensity, WeightedEven.berezin_val_gaussianDensity, terminalDensity]
  push_cast
  rfl

variable {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The evaluated interaction** `I_k^x[m, 𝓔] = ev_B (-m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X))`
([NL1, eq:rg-step-interaction-action]): the mass pairing `ν ∑ ψ̄_β(x) ψ_β(x)` over the chamber
sites (`ν = η³/48`) and the activities, in the ordinary legs `(x, β)` and the pair legs `(q, β)`,
evaluated at `ψ = H_k(B) Ψ`, `χ = δ H_k(B) Ψ`, `ψ̄ = H̄_k(B) Ψ̄`, `χ̄ = δ̄ H̄_k(B) Ψ̄`, with the
Hölder quotients `δ`, `δ̄` of the transports `U_B`, `U_B⁻¹`. -/
def stepInteraction (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ) :=
  ExteriorAlgebra.map (pairMap (evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ)
      (evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb))
    (-(m • AbelianGauge.Extraction.diagBilin cube (fun a ↦ toLex (Sum.inl a, 0))
        (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ) + ∑ X ∈ Pol, 𝓔 X)

omit [LinearOrder (B × s)] in
/-- **The evaluated interaction is even** when the activities are. -/
theorem stepInteraction_mem_even (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (m : ℂ) (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : ∀ X ∈ Pol, 𝓔 X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
    stepInteraction p γ w ρ β η b μ cube ν δ δb z ψ m Pol 𝓔 ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((B × s) ×ₗ Fin 2 → ℂ)) := by
  refine map_mem_even _ (Subalgebra.add_mem _ (Subalgebra.neg_mem _ (Subalgebra.smul_mem _
    (Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _
      fun _ _ ↦ Subalgebra.smul_mem _ (mem_even_of_mem_exteriorPower_two
        (ι_mul_ι_mem_exteriorPower _ _)) _) _)) (Subalgebra.sum_mem _ h𝓔))

variable {B' : Type*} [DecidableEq B'] [Fintype B'] [LinearOrder (B' × s)] {Λ : Type*}
  [Fintype Λ]

/-- **The block transformation** `T_k^x` ([NL1, eq:rg-step-block-transformation]) of a family `F`
of even level-`k` densities indexed by the photon coordinates `ζ` (NLM1's `F(A_k(ζ), 𝒞)`):
`c_k ∫_{Box} dμ_I(ζ) ∫ DΨ e^{𝒬_bl} F(ζ)`, with `μ_I` the standard Gaussian of the coordinates,
`Box = [-p₀, p₀]^Λ` and `𝒬_bl = -b_L L³ ∑_z (ω_z⁻¹ L⁻¹ Ψ̄'_z - (𝒜(χ⁻¹) Ψ̄)_z)
(ω_z L⁻¹ Ψ'_z - (𝒜(χ) Ψ)_z)`: `𝒜(χ)` the average over the `L`-blocks `π` with the phases `χ` of
the total connection, `ω = e^{i e_k ω_k}` the gauge phases at the `L`-spaced sites. -/
def stepTransform (ck : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ) (L : ℕ) (ω : B' → ℂˣ)
    (F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    WeightedEven (Pi.basisFun ℂ ((B' × s) ×ₗ Fin 2)) 1 :=
  WeightedEven.blockTransform 1 1 ck (Measure.pi fun _ : Λ ↦ ProbabilityTheory.gaussianReal 0 1)
    (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) (blockAverageUnits (s := s) π χ)
    (blockAverageUnits (s := s) π fun e ↦ (χ e)⁻¹) ((bL : ℂ) * (L : ℂ) ^ 3)
    (fun z ↦ ((L : ℂ)⁻¹ * ω z.1) • Pi.single (toLex (z, 0)) 1)
    (fun z ↦ ((L : ℂ)⁻¹ * ((ω z.1)⁻¹ : ℂˣ)) • Pi.single (toLex (z, 1)) 1) F

end Density

end AffineSignedPerm

namespace AbelianGauge.Extraction

section Step

variable {C C' A A' G J V s : Type*} [DecidableEq C] [DecidableEq C'] [Fintype G] [LinearOrder G]
  [Fintype J] [LinearOrder J] [Fintype V] [Fintype s]

/-- **The determinant shift** `δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` of a scalar local
determinant family `E^d` ([NL1, §2]; the instance `ChamberDirac.localDeterminantC` of FBM1
Proposition 6.1 is owed: AUDIT-2 M3). -/
def determinantShift [Add A] (Ed : Finset C → A → ℂ) (X : Finset C) (ζ : A × A) : ℂ :=
  Ed X (ζ.1 + ζ.2) - Ed X ζ.2

/-- **The external determinant** `E^det(X, 𝒞) = E^d(X, 𝒞) - E^d(X, 0)` ([NL1, §2]). -/
def externalDeterminant [Zero A] (Ed : Finset C → A → ℂ) (X : Finset C) (c : A) : ℂ :=
  Ed X c - Ed X 0

omit [DecidableEq C] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The two determinant terms telescope** ([NL1, proof of Theorem A], the determinant quotient
of [FB1, eq:local-determinant-quotient] at `B = 𝒜 + 𝒞`):
`δE^det(X; 𝒜, 𝒞) + E^det(X, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 0)`. -/
theorem determinantShift_add_externalDeterminant [AddZeroClass A] (Ed : Finset C → A → ℂ)
    (X : Finset C) (ζ : A × A) :
    determinantShift Ed X ζ + externalDeterminant Ed X ζ.2 = Ed X (ζ.1 + ζ.2) - Ed X 0 := by
  simp only [determinantShift, externalDeterminant]
  ring

omit [DecidableEq C] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The determinant quotient in NL1's form** ([NL1, proof of Theorem A]): if
`δZ(B) / δZ(0) = exp ∑_X (E^d(X, B) - E^d(X, 0))` ([FB1, eq:local-determinant-quotient]) at
`B = 𝒜 + 𝒞`, then `δZ(B) / δZ(0) = exp {∑_X δE^det(X; 𝒜, 𝒞) + ∑_X E^det(X, 𝒞)}`. -/
theorem exp_sum_determinantShift_add_sum_externalDeterminant [AddZeroClass A]
    (Ed : Finset C → A → ℂ) (𝒳 : Finset (Finset C)) (ζ : A × A) {q : ℂ}
    (h : q = Complex.exp (∑ X ∈ 𝒳, (Ed X (ζ.1 + ζ.2) - Ed X 0))) :
    q = Complex.exp (∑ X ∈ 𝒳, determinantShift Ed X ζ +
      ∑ X ∈ 𝒳, externalDeterminant Ed X ζ.2) := by
  rw [h, ← sum_add_distrib]
  simp only [determinantShift_add_externalDeterminant]

omit [DecidableEq C] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **Reblocking is additive** in the family. -/
theorem reblockFamily_add {D D' : Type*} (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D)
    (E E' : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    reblockFamily 𝒳 cls f scale (E + E') =
      reblockFamily 𝒳 cls f scale E + reblockFamily 𝒳 cls f scale E' := by
  funext Y ζ
  simp only [reblockFamily, Pi.add_apply, map_add, sum_add_distrib]

omit [DecidableEq C] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The reblocking of a scalar family** is the scalar sum over the class. -/
theorem reblockFamily_algebraMap {D D' : Type*} (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D)
    (e : Finset C → D → ℂ) (Y : Finset C') (ζ : D') :
    reblockFamily 𝒳 cls f scale (fun X ζ ↦ algebraMap ℂ _ (e X ζ)) Y ζ =
      algebraMap ℂ _ (∑ X ∈ 𝒳 with cls X = Y, e X (scale ζ)) := by
  simp only [reblockFamily, AlgHom.commutes, map_sum]

variable (cube : V → C) (ψ ψb : V × s → G) (P : Finset G → Prop) [DecidablePred P]
  [NormedAddCommGroup A]

/-- **The outgoing activity** `𝓔⁺ = 𝓛((R𝓔)^nat + δE^det + E^#)` ([NL1, eq:rgnl-full-step]): the
remainder `R` of the extraction at the zero connection on the small polymers `𝒮`
(`remainderFamily`), the adjustment `(·)^nat` of the pair part `P` by the chain images `img`
(`adjustFamily`), the determinant shift of `E^d` (`determinantShift`, a scalar activity) and the
connected logarithm `E^#` of the fluctuation integral, reblocked by `𝓛 = reblockFamily` (classes
`cls`, generator scaling `S_L = map f`, connection scaling `scale`). All of `𝒮`, `σ`, `img`, `E^d`
and `E^#` are arguments here; their concrete instances are owed: AUDIT-2 M3. -/
def stepActivity (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : A' → A × A) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (img : Finset C → A × A → G → G → ℂ) (Ed : Finset C → A → ℂ)
    (Esharp 𝓔 : Finset C → A × A → ExteriorAlgebra ℂ (G → ℂ)) :
    Finset C' → A' → ExteriorAlgebra ℂ (J → ℂ) :=
  reblockFamily 𝒳 cls f scale (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) +
    (fun X ζ ↦ algebraMap ℂ _ (determinantShift Ed X ζ)) + Esharp)

omit [Fintype J] [LinearOrder J] in
/-- **NLM1's form of the outgoing activity** `𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*` with
`E^* = 𝓛 E^#`; the determinant term is the scalar `∑_{X̄^L = LY} δE^det(X; ζ_L)`. -/
theorem stepActivity_eq (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : A' → A × A) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (img : Finset C → A × A → G → G → ℂ) (Ed : Finset C → A → ℂ)
    (Esharp 𝓔 : Finset C → A × A → ExteriorAlgebra ℂ (G → ℂ)) (Y : Finset C') (ζ : A') :
    stepActivity cube ψ ψb P 𝒳 cls f scale 𝒮 ν σ img Ed Esharp 𝓔 Y ζ =
      reblockFamily 𝒳 cls f scale (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔))
        Y ζ + algebraMap ℂ _ (∑ X ∈ 𝒳 with cls X = Y, determinantShift Ed X (scale ζ)) +
        reblockFamily 𝒳 cls f scale Esharp Y ζ := by
  rw [stepActivity, reblockFamily_add, reblockFamily_add, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, reblockFamily_algebraMap]

omit [Fintype J] [LinearOrder J] in
/-- **The reblocked sum of the outgoing activity** ([RN1, eq:rg-reblocked-sum]): when every fine
polymer lies in a class of `𝒴`, `∑_Y 𝓔⁺(Y; ζ) = S_L ∑_X ((R𝓔)^nat + δE^det + E^#)(X; ζ_L)`. -/
theorem sum_stepActivity (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : A' → A × A) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (img : Finset C → A × A → G → G → ℂ) (Ed : Finset C → A → ℂ)
    (Esharp 𝓔 : Finset C → A × A → ExteriorAlgebra ℂ (G → ℂ)) {𝒴 : Finset (Finset C')}
    (h𝒴 : ∀ X ∈ 𝒳, cls X ∈ 𝒴) (ζ : A') :
    ∑ Y ∈ 𝒴, stepActivity cube ψ ψb P 𝒳 cls f scale 𝒮 ν σ img Ed Esharp 𝓔 Y ζ =
      map f (∑ X ∈ 𝒳, (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) X (scale ζ) +
        algebraMap ℂ _ (determinantShift Ed X (scale ζ)) + Esharp X (scale ζ))) :=
  sum_reblockFamily 𝒳 cls f scale _ h𝒴 ζ

/-- **The external scalar map** ([NL1, eq:rgnl-external-scalar-map]):
`𝔓_{k+1}(Y, 𝒞') = ∑_{X̄^L = LY} (𝔓_k(X, 𝒞'_L) + E^det(X, 𝒞'_L))`. -/
def externalStep (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (scale : A' → A)
    (𝔓 Ed : Finset C → A → ℂ) (Y : Finset C') (c : A') : ℂ :=
  ∑ X ∈ 𝒳 with cls X = Y, (𝔓 X (scale c) + externalDeterminant Ed X (scale c))

omit [DecidableEq C] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] [Fintype V]
  [Fintype s] in
/-- **The total external scalar**: when every fine polymer lies in a class of `𝒴`,
`∑_Y 𝔓_{k+1}(Y, 𝒞') = ∑_X (𝔓_k(X, 𝒞'_L) + E^det(X, 𝒞'_L))`. -/
theorem sum_externalStep (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (scale : A' → A)
    (𝔓 Ed : Finset C → A → ℂ) {𝒴 : Finset (Finset C')} (h𝒴 : ∀ X ∈ 𝒳, cls X ∈ 𝒴) (c : A') :
    ∑ Y ∈ 𝒴, externalStep 𝒳 cls scale 𝔓 Ed Y c =
      ∑ X ∈ 𝒳, (𝔓 X (scale c) + externalDeterminant Ed X (scale c)) := by
  simp only [externalStep]
  exact sum_fiberwise_of_maps_to h𝒴 _

end Step

end AbelianGauge.Extraction
