/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables

/-!
# The change of variables of the step at level zero

Route step A2 of `thm:rgnl-current-step` at `k = 0` (QED3.tex 31a47c5 prop:rg-step-density-identity,
proof l.10780–10798, at `k = 0`; l.12730–12741), a NEW statement and not the `k ≥ 1` one with its
restriction dropped (the level-zero density lives on the chamber modes, with the weight `48⁻¹`
inside the quadratic form): the change of the integrated variables `Ψ ↦ e^{i e_0 ω_0} Ψ`,
`Ψ̄ ↦ e^{-i e_0 ω_0} Ψ̄` turns the photon field `𝒜 + 𝒵 - dω_0` of the level-zero density into
`𝒜 + 𝒵` and removes the gauge from the averages. At level zero `𝓔 = 0` and the mass sits in the
quadratic form, so no premise on an interaction remains: the statements are THEOREMS.

* `AbelianGauge.diagonal_mul_blockAverageUnits_mul_diagonal_of_eq`,
  `AbelianGauge.diagonal_mul_blockAverageUnits_inv_mul_diagonal_of_eq`: averages whose phases
  differ by a gauge `g` of the sites and `o` of the blocks are conjugate.
* `AbelianGauge.blockIntegral_chamberLevelZeroDensity_sub_gradient`: for one photon coordinate,
  the block integral of the level-zero density at the photon field `X - ∇ω` with the averages
  `Q'`, `Q̄'` and the outgoing fields `c o Ψ'`, `c o⁻¹ Ψ̄'` is the block integral of the density at
  `X` with `Q = o⁻¹ Q' u`, `Q̄ = o Q̄' u⁻¹`, `u = e^{iqω}` at the photon site of a chamber mode
  (the Berezin invariance `blockIntegral_gaussianDensity_gauge`, the gauge covariance of the
  chamber Dirac matrix `chamberDiracC_eq_diagonal_mul_mul_diagonal`).
* `AbelianGauge.chamberUnitGaugePhase_zero_siteCast`: at level zero the gauge at the centre of a
  unit block is the gauge at the site.
* `AbelianGauge.linkTransport_chamberBlockField_zero_eq_sub_gradient`: the real background
  identity at level zero, `A_0(ζ) = 𝒜 + 𝒵(ζ) - ∇ω_0(A')` on the level-zero torus (QED3.tex
  l.10601–10604 at `k = 0`, with O1).
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_blockTransform`: at the step data of
  level zero (the chamber blocks of `(EX₀)`, `b_L = 1/L`, the outgoing phases
  `e^{i e_0 ω_0(A')}`), `T_0^x` of the level-zero densities at the photon block fields `A_0(ζ)`
  is the block transformation with the gauge-free averages `𝒜_0(±(𝒯 + A_χ))` and the unphased
  outgoing fields of the level-zero densities at `𝒜 + 𝒵(ζ)`.

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770 and its proof l.10771–10870;
  eq:rg-step-block-transformation l.10666–10682; l.10601–10604; l.12730–12741.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-! ### Gauge identities of the averages and of the conjugated operator -/

section Generic

variable {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s]

/-- **Averages with gauged phases are conjugate**: if `χ'(v) = χ(v) g(v)⁻¹ o(β v)`, then
`o⁻¹ 𝒜(χ') g = 𝒜(χ)` (the transport identity of QED3.tex 31a47c5 l.10783–10787 at the level of
the averages, for any partition `β`). -/
theorem diagonal_mul_blockAverageUnits_mul_diagonal_of_eq (β : V → B) (χ χ' g : V → ℂˣ)
    (o : B → ℂˣ) (hχ : ∀ v, χ' v = χ v * (g v)⁻¹ * o (β v)) :
    (diagonal fun a : B × s ↦ (((o a.1)⁻¹ : ℂˣ) : ℂ)) * blockAverageUnits (s := s) β χ' *
        diagonal (fun a : V × s ↦ (g a.1 : ℂ)) =
      blockAverageUnits (s := s) β χ := by
  ext a b
  rw [mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs with h
  · rw [hχ b.1, ← h.1]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

/-- **The barred averages with gauged phases are conjugate**: if `χ'(v) = χ(v) g(v)⁻¹ o(β v)`,
then `o 𝒜(χ'⁻¹) g⁻¹ = 𝒜(χ⁻¹)` ("The barred identity has the inverse phase", QED3.tex 31a47c5
l.10793–10794). -/
theorem diagonal_mul_blockAverageUnits_inv_mul_diagonal_of_eq (β : V → B) (χ χ' g : V → ℂˣ)
    (o : B → ℂˣ) (hχ : ∀ v, χ' v = χ v * (g v)⁻¹ * o (β v)) :
    (diagonal fun a : B × s ↦ (o a.1 : ℂ)) * blockAverageUnits (s := s) β (fun v ↦ (χ' v)⁻¹) *
        diagonal (fun a : V × s ↦ (((g a.1)⁻¹ : ℂˣ) : ℂ)) =
      blockAverageUnits (s := s) β (fun v ↦ (χ v)⁻¹) := by
  ext a b
  rw [mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs with h
  · rw [hχ b.1, ← h.1]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

end Generic

/-- **A conjugated operator with a scalar shift**: `u⁻¹ (r (u S u⁻¹ + a)) u = r (S + a)` for a
diagonal of units `u`. -/
theorem diagonal_inv_mul_smul_conj_add_smul_one_mul_diagonal {κ : Type*} [Fintype κ]
    [DecidableEq κ] (u : κ → ℂˣ) (S : Matrix κ κ ℂ) (r a : ℂ) :
    diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) *
        (r • (diagonal (fun t ↦ (u t : ℂ)) * S * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) +
          a • 1)) * diagonal (fun t ↦ (u t : ℂ)) = r • (S + a • 1) := by
  have h1 : diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun t ↦ (u t : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext t
    exact Units.inv_mul (u t)
  calc diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) *
        (r • (diagonal (fun t ↦ (u t : ℂ)) * S * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) +
          a • 1)) * diagonal (fun t ↦ (u t : ℂ))
      = r • ((diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun t ↦ (u t : ℂ))) * S *
          (diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun t ↦ (u t : ℂ))) +
          a • (diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun t ↦ (u t : ℂ)))) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = r • (S + a • 1) := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- **The Gaussian step of the change of variables** (the Berezin invariance
`blockIntegral_gaussianDensity_gauge` at a density without interaction): if `S' = u S u⁻¹`,
`Q = o⁻¹ Q' u` and `Q̄ = o Q̄' u⁻¹`, the block integral with `Q'`, `Q̄'`, `o Φ`, `o⁻¹ Φ̄` of the
Gaussian density of `r (S' + a)` is that with `Q`, `Q̄`, `Φ`, `Φ̄` of the density of `r (S + a)`. -/
theorem blockIntegral_gaussianDensity_smul_conj_add_smul_one {κ μ' : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] [Fintype μ'] [LinearOrder μ'] [DecidableEq μ']
    (u : κ → ℂˣ) (o : μ' → ℂˣ) (D₀ S S' : Matrix κ κ ℂ) (r a c₀ : ℂ)
    (Q Q' Qb Qb' : Matrix μ' κ ℂ) (b : ℂ) (φ φ' : μ' → μ' ×ₗ Fin 2 → ℂ)
    (hS : S' = diagonal (fun t ↦ (u t : ℂ)) * S * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
    (hQ : (diagonal fun z ↦ (((o z)⁻¹ : ℂˣ) : ℂ)) * Q' * diagonal (fun t ↦ (u t : ℂ)) = Q)
    (hQb : (diagonal fun z ↦ (o z : ℂ)) * Qb' * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) = Qb) :
    WeightedEven.blockIntegral 1 1 Q' Qb' b (fun z ↦ (o z : ℂ) • φ z)
        (fun z ↦ (((o z)⁻¹ : ℂˣ) : ℂ) • φ' z)
        (WeightedEven.gaussianDensity 1 D₀ (r • (S' + a • 1)) c₀ 0) =
      WeightedEven.blockIntegral 1 1 Q Qb b φ φ'
        (WeightedEven.gaussianDensity 1 D₀ (r • (S + a • 1)) c₀ 0) :=
  WeightedEven.blockIntegral_gaussianDensity_gauge 1 1 u o D₀ _ _ c₀ 0 0 Q Q' Qb Qb' b φ φ'
    (by rw [hS]; exact diagonal_inv_mul_smul_conj_add_smul_one_mul_diagonal u S r a) hQ hQb
    (by simp only [map_zero])

/-- **The level-zero Dirac matrix of a gauged connection** (QED3.tex 31a47c5 l.10788–10792, the
transport identity "intertwines the Dirac operator", at `k = 0`): on the chamber modes of the
level-zero torus `(ℤ/T)³`, `Σᵢ Δᵢ(e^{iq(B - ∇ω)}) = u (Σᵢ Δᵢ(e^{iqB})) u⁻¹`, `u = e^{iqω}` at
the photon site of each chamber mode (`chamberDiracC_eq_diagonal_mul_mul_diagonal`). -/
theorem sum_bondDifferenceC_linkPhaseC_sub_gradient (T : ℕ) [NeZero T] (ρ q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) i =
      diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          (Circle.toUnits (Circle.exp (q * ω a.1.1)) : ℂ)) *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i) *
        diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (q * ω a.1.1)))⁻¹ : ℂˣ) : ℂ)) := by
  have hu : ∀ x : Fin 3 → ZMod T, Circle.toUnits (Circle.exp (-(q * ω x))) =
      (Circle.toUnits (Circle.exp (q * ω x)))⁻¹ := fun x ↦ by
    rw [Circle.exp_neg, map_inv]
  have hD := chamberDiracC_eq_diagonal_mul_mul_diagonal (n := 2) (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x)))) (bondPhaseC_linkPhaseC_sub_gradient q B ω)
  rw [chamberDiracC_eq_sum_bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma _ ρ
      sum_smul_bondDirection_standard,
    chamberDiracC_eq_sum_bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma _ ρ
      sum_smul_bondDirection_standard] at hD
  simp only [hu, inv_inv] at hD
  exact hD

/-! ### The change of variables for one photon coordinate -/

/-- **The change of variables of the block integral of the level-zero density** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798, at `k = 0`): at a photon field `X - ∇ω` on the
level-zero torus `(ℤ/T)³`, with the averages `Q = o⁻¹ Q' u`, `Q̄ = o Q̄' u⁻¹`, `u = e^{iqω}` at the
photon site of each chamber mode, and the outgoing fields `c o Ψ'`, `c o⁻¹ Ψ̄'`, the block integral
of `chamberLevelZeroDensity` at `X - ∇ω` is the block integral with `Q`, `Q̄`, `c Ψ'`, `c Ψ̄'` of
the density at `X`. A THEOREM: the level-zero density has no interaction (`𝓔 = 0`, the mass in the
quadratic form), and the chamber Dirac matrix is gauge covariant
(`chamberDiracC_eq_diagonal_mul_mul_diagonal`). -/
theorem blockIntegral_chamberLevelZeroDensity_sub_gradient (ρ μ : ℝ) (T : ℕ) [NeZero T]
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb)) (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] {B' : Type*} [Fintype B'] [DecidableEq B']
    [LinearOrder (B' × (Fin 2 ⊕ Fin 2))] (X : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (ω : (Fin 3 → ZMod T) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (Q Q' Qb Qb' : Matrix (B' × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (o : B' → ℂˣ) (b c : ℂ)
    (hQ : (diagonal fun z : B' × (Fin 2 ⊕ Fin 2) ↦ (((o z.1)⁻¹ : ℂˣ) : ℂ)) * Q' *
      diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
        (Circle.toUnits (Circle.exp (q * ω a.1.1)) : ℂ)) = Q)
    (hQb : (diagonal fun z : B' × (Fin 2 ⊕ Fin 2) ↦ (o z.1 : ℂ)) * Qb' *
      diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
        (((Circle.toUnits (Circle.exp (q * ω a.1.1)))⁻¹ : ℂˣ) : ℂ)) = Qb) :
    WeightedEven.blockIntegral 1 1 Q' Qb' b
        (fun z ↦ (c * (o z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 (X - gradient (Pi.single · 1) ω) C) =
      WeightedEven.blockIntegral 1 1 Q Qb b (fun z ↦ c • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ c • Pi.single (toLex (z, 1)) 1)
        (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 X C) := by
  have hφ : (fun z : B' × (Fin 2 ⊕ Fin 2) ↦ (c * (o z.1 : ℂ)) •
      (Pi.single (toLex (z, 0)) 1 : (B' × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (o z.1 : ℂ) • (c • Pi.single (toLex (z, 0)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  have hφ' : (fun z : B' × (Fin 2 ⊕ Fin 2) ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) •
      (Pi.single (toLex (z, 1)) 1 : (B' × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (((o z.1)⁻¹ : ℂˣ) : ℂ) • (c • Pi.single (toLex (z, 1)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  have hB : (fun l ↦ (((X - gradient (Pi.single · 1) ω) l : ℝ) : ℂ)) + C +
      chamberSeamField T αχ = ((fun l ↦ (X l : ℂ)) + C + chamberSeamField T αχ) -
        fun l ↦ (gradient (Pi.single · 1) ω l : ℂ) := by
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_sub]
    ring
  have hS := sum_bondDifferenceC_linkPhaseC_sub_gradient T ρ q
    ((fun l ↦ (X l : ℂ)) + C + chamberSeamField T αχ) ω
  have key := blockIntegral_gaussianDensity_smul_conj_add_smul_one
    (fun a ↦ Circle.toUnits (Circle.exp (q * ω a.1.1))) (fun z ↦ o z.1)
    ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1))
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q ((fun l ↦ (X l : ℂ)) + C + chamberSeamField T αχ)) i)
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q ((fun l ↦ (X l : ℂ)) + C + chamberSeamField T αχ -
        fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) i)
    (48 : ℂ)⁻¹ ((μ : ℂ) + m) (-(εv * (T : ℂ) ^ 3) + ∑ Y ∈ Pol, 𝔓 Y C) Q Q' Qb Qb' b
    (fun z ↦ c • Pi.single (toLex (z, 0)) 1) (fun z ↦ c • Pi.single (toLex (z, 1)) 1) hS hQ hQb
  rw [hφ, hφ']
  unfold chamberLevelZeroDensity
  rw [hB]
  exact key

/-! ### The step data at level zero -/

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **At level zero the gauge at the centre of a unit block is the gauge at the site**: the unit
blocks of level zero are the sites (`blockCenter 1 = id`), so `chamberUnitGaugePhase L 0 N q ω` at
the relabelled site `x` is `e^{iqω(x)}`. -/
theorem chamberUnitGaugePhase_zero_siteCast {T : ℕ} [NeZero T] (h : T = L * N) (q : ℝ)
    (ω : (Fin 3 → ZMod T) → ℝ) (x : Fin 3 → ZMod T) :
    chamberUnitGaugePhase L 0 N q ω (siteCast h x) = Circle.toUnits (Circle.exp (q * ω x)) := by
  subst h
  have hc : blockCenter (L ^ 0) (ZMod.torusLift x) = ZMod.torusLift x := by
    funext μ
    simp [blockCenter]
  simp only [chamberUnitGaugePhase, siteCast_rfl, hc, ZMod.torusCast_torusLift]

/-- **The real background identity at level zero** (QED3.tex 31a47c5 l.10601–10604 at `k = 0`,
`H_0^ph A_0(ζ) = 𝒜 + 𝒵(ζ) - dω_0`; with O1, `H_0^ph = 1`): on the level-zero torus
`T₀ = L^0 (L N)` the relabelled photon block field `A_0(ζ)` is
`L^{1/2} H_1^ph A' + Sq_0 ζ - ∇ω_0(A')`, a real field. -/
theorem linkTransport_chamberBlockField_zero_eq_sub_gradient {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)
    (h₁ : L * N = L ^ 0 * (L * N)) (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) :
    linkTransport h₁ (chamberBlockField L N 0 bE A' ζ) =
      (fun l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L N 1 A') l +
        linkTransport h₁ (chamberBlockFluctuation L N 0 bE ζ) l) -
        gradient (Pi.single · 1)
          (siteTransport (towerSize_eq 0) (chamberBackgroundGauge L N 0 A')) := by
  have H := chamberPhotonField_chamberBlockField_eq_sub_gradient L N 0 bE rfl
    (show L ^ 0 * (L * N) = L ^ (0 + 1) * N by ring) A' ζ
  simp only [chamberPhotonField_zero_eq_linkTransport L (L * N) rfl h₁] at H
  funext l
  apply Complex.ofReal_injective
  have Hl := congrFun H l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at Hl
  rw [Hl]
  simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    chamberPhotonField]

/-- **A2 at level zero: the change of variables of the step** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798, at `k = 0`; eq:rg-step-block-transformation
l.10666–10682; l.12730–12741): at the step data of level zero (the level-zero torus
`T₀ = L^0 (L N)`, the chamber blocks `x ↦ ⌊x / L⌋` of `(EX₀)`, the block phases
`χ₀ = chamberStepBlockPhase L 0 N …` of the photon sites, `b_L = 1/L`, the outgoing phases
`e^{i e_0 ω_0(A')}` at the `L`-spaced sites), `T_0^x` of the level-zero densities at the photon
block fields `A_0(ζ)` equals the block transformation with the gauge-free averages
`𝒜_0(±(𝒯 + A_χ))`, `𝒯 = 𝒜 + 𝒞`, `𝒜 = L^{1/2} H_1^ph A'`, the unphased outgoing fields `L⁻¹ Ψ'`,
`L⁻¹ Ψ̄'`, of the level-zero densities at the photon field `𝒜 + 𝒵(ζ)`, `𝒵(ζ) = Sq_0 ζ`. A
THEOREM (no premise: at level zero there is no interaction to gauge). It is route step A2 at
`k = 0`, a NEW statement: the `k ≥ 1` statement
`stepTransform_chamberInputDensity_eq_blockTransform` is typed on photon sites with `b_k`, not
the level-zero density. -/
theorem stepTransform_chamberLevelZeroDensity_eq_blockTransform (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h₁ : L * N = L ^ 0 * (L * N))
    (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 N q A')
        (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L N 0 bE A' ζ))
          (connectionScale L (L ^ 0) N (C', 0)).1) =
      WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
          fun x ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ x.1))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
          fun x ↦ (chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ x.1))⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (fun l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L N 1 A') l +
            linkTransport h₁ (chamberBlockFluctuation L N 0 bE ζ) l)
          (connectionScale L (L ^ 0) N (C', 0)).1) := by
  have hχ : ∀ v : ChamberSite (L ^ 0 * (L * N)),
      chamberStepBlockPhase L 0 N q αχ A' C' (siteCast h₀ v.1) =
        chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1) *
          (Circle.toUnits (Circle.exp
            (q * siteTransport (towerSize_eq 0) (chamberBackgroundGauge L N 0 A') v.1)))⁻¹ *
          chamberStepOutgoingPhase L 0 N q A' (torusBlockIndex L N (siteCast h₀ v.1)) :=
    fun v ↦ by
      simp only [chamberStepBlockPhase_eq L 0 N h q αχ A' C',
        chamberUnitGaugePhase_zero_siteCast L N h₀]
  have hQ := diagonal_mul_blockAverageUnits_mul_diagonal_of_eq (s := Fin 2 ⊕ Fin 2) _ _ _ _ _ hχ
  have hQb :=
    diagonal_mul_blockAverageUnits_inv_mul_diagonal_of_eq (s := Fin 2 ⊕ Fin 2) _ _ _ _ _ hχ
  rw [stepTransform, WeightedEven.blockTransform, WeightedEven.blockTransform]
  refine congrArg (HSMul.hSMul (1 : ℂ)) (congrArg (MeasureTheory.integral _)
    (funext fun ζ ↦ ?_))
  rw [linkTransport_chamberBlockField_zero_eq_sub_gradient L N bE A' ζ h₁ h₂]
  exact blockIntegral_chamberLevelZeroDensity_sub_gradient ρ μ _ q αχ εv m Pol 𝔓 _ _ _ _ _ _ _ _ _
    _ hQ hQb

end AbelianGauge
