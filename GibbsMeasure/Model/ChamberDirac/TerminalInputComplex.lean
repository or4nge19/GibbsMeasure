/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalTorus
public import GibbsMeasure.Model.ChamberDirac.BlockedWalkComplex

/-!
# The terminal input at complex links and phases

[TP1] (interacting-terminal-input) holds on the domain `𝒲` of QED3.tex 31a47c5 (l.17416–17422),
whose points carry a complex part: the links `e^{i e η A}` and the averaging phases
`e^{i e η τ A}` of a complex connection `A = A_r + 𝒞`. Here the decay of the terminal propagator
`S = F⁻¹` is proved at complex links `z` and complex phases `ψ₁` near a `U(1)` datum of the walk
domain, alongside the `U(1)` statement `exists_blockMajorant_terminalPropagatorMaps_le`.

* `blockedChamberDiracC_const_eq_terminalFineMaps`: with one penalty coefficient the complex
  blocked chamber operator is the terminal fine operator `D_z + b Q♯(ψ) Q(ψ)`.
* `exists_blockMajorant_terminalPropagatorMaps_chamberDiracC_le`: the block decay of `S` at
  complex data, from the Neumann bound
  `AffineSignedPerm.exists_isUnit_and_weightedRowNorm_inv_blockedChamberDiracC_le_of_near`.
* `exists_smul_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_torus_le`: on the torus blocks
  of side `ℓ₁`, the mesh-normalized weighted block Schur bound of `S` at complex data.

## References

* [TP1] *Terminal measure and pressure*, §6, (interacting-terminal-input).
* FBM1: *Chamber fermion locality and local integration*, Propositions 3.2 and 3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm
open scoped Kronecker NNReal

namespace ChamberDirac

section Blocked

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **With one penalty coefficient the complex blocked chamber operator is a terminal fine
operator**: `F(z, Π₁(ψ), Π_L; b) = D_z + b Q♯(ψ) Q(ψ)`, `Q(ψ)` the block average of the unit
blocks with the complex phases `ψ` and `Q♯(ψ)` its reverse. At `z = u`, `ψ = φ` of unit modulus
it is `blockedChamberDirac_const_eq_terminalFineMaps`. -/
theorem blockedChamberDiracC_const_eq_terminalFineMaps {X B₁ : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] [DecidableEq B₁] [Fintype B₁] (p : (Fin (n + 1) → ℤ) →+ X)
    (M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (S P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (β₁ : X → B₁) (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) (b : ℝ) :
    blockedChamberDiracC γ w ρ p M z S (blockMeanUnits (fun v ↦ β₁ v.1) ψ) P_L
        (fun _ ↦ (b : ℂ)) =
      terminalFineMaps (chamberDiracC p γ w ρ M z)
        (blockAverageUnits (s := s) (fun v ↦ β₁ v.1) ψ) (blockLiftUnits (fun v ↦ β₁ v.1) ψ) b := by
  rw [blockedChamberDiracC, sum_smul_penaltyPiece_const, terminalFineMaps,
    blockLiftUnits_mul_blockAverageUnits]

/-- **[TP1] (interacting-terminal-input), the decay of `S`, at complex links and phases near a
datum of the walk domain** (QED3.tex 31a47c5 eq:interacting-terminal-input l.17409–17413 on the
domain `𝒲` of l.17416–17422 with a complex part; eq:global-propagator-bounds l.7391–7392). WEAKER
than the print, first: the constants `ϑ`, `C`, `C_V`, `C_C`, `C_V'` are existential (the bound
`2 · 2^(n+3) C ℓ₁ e^{ϑ D'/ℓ₁}` in place of the calibrated `C^F`); depths from one on; the entry `S`
only (not `δS`, `H`, `δH`, nor analyticity); the complex data enter as a deviation `ε` of the
links, of their inverses and of the block ratios of the phases (`ℓ₁ ε`) from a `U(1)` datum of
the walk domain, under `C_V' ε 2^(n+3) C ℓ₁ ≤ 1/2`; the proof is the Neumann series from the `U(1)`
walk bound, not the print's walk expansion at the complex connection (l.7399 ff.). With one
penalty coefficient `κ/ℓ₁ ≤ b' ≤ b/ℓ₁`, the terminal fine operator `F = D_z + b' Q♯(ψ₁) Q(ψ₁)` of
the complex chamber Dirac matrix and the complex unit-block maps is invertible and, for every
distance `d_Y` of the unit blocks with `ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D'`,
`|S|(y, y') ≤ 2 · 2^(n+3) C ℓ₁ e^{ϑ D'/ℓ₁} e^{-ϑ d_Y(y, y')}`. The phases `φ_L` enter only the
`U(1)` hypotheses: with one coefficient the second mean drops out. At `z = coe ∘ u`,
`ψ₁ = Circle.toUnits ∘ φ₁'` and `ε = 0` every complex hypothesis holds and the conclusion is the
decay part of `exists_blockMajorant_terminalPropagatorMaps_le` with the constant doubled. -/
theorem exists_blockMajorant_terminalPropagatorMaps_chamberDiracC_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CV' : ℝ, 0 ≤ CV' ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ b' : ℝ, κ / ℓ₁ ≤ b' → b' ≤ b / ℓ₁ →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D' : ℝ), (∀ x x', ℓ₁ * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D') →
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (ε : ℝ), 0 ≤ ε →
      (∀ l, ‖z l - (u l : ℂ)‖ ≤ ε ∧ ‖(z l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ ε) →
      (∀ v v', β₁ v.1 = β₁ v'.1 →
        ‖(ψ₁ v : ℂ)⁻¹ * ψ₁ v' - (φ₁' v : ℂ)⁻¹ * φ₁' v'‖ ≤ ℓ₁ * ε) →
      CV' * ε * (2 ^ (n + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      IsUnit (terminalFineMaps (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z)
          (blockAverageUnits (s := s) (fun v ↦ β₁ v.1) ψ₁)
          (blockLiftUnits (fun v ↦ β₁ v.1) ψ₁) b').det ∧
      ∀ y y', blockMajorant (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          β₁ a.1.1) (fun a ↦ β₁ a.1.1)
          (terminalPropagatorMaps (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z)
            (blockAverageUnits (s := s) (fun v ↦ β₁ v.1) ψ₁)
            (blockLiftUnits (fun v ↦ β₁ v.1) ψ₁) b') y y' ≤
        2 * (2 ^ (n + 3) * (C * ℓ₁)) * Real.exp (ϑ / ℓ₁ * D') * Real.exp (-(ϑ * dY y y')) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', hCV', hnear⟩ :=
    exists_isUnit_and_weightedRowNorm_inv_blockedChamberDiracC_le_of_near γ w ρ hn hγ hγγ hw hρ
      hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', hCV', fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁
    hβ₁t φ₁ hL₁ Γ hΓ hΓΓ b' hb'κ hb'b m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu
      hφ₁ hφL hsmall dY D' hd z ψ₁ ε hε hz hψ₁ hsmall' ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hb'0 : 0 ≤ b' := (div_nonneg hκ.le hℓ₁0.le).trans hb'κ
  have hc : ∀ a : Bool × Bool, ‖(b' : ℂ)‖ ^ 2 ≤ b / ℓ₁ * ((b' : ℂ)).re := fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re, sq]
    exact mul_le_mul_of_nonneg_right hb'b hb'0
  have hψL : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((Circle.toUnits (φL v) : ℂˣ) : ℂ))⁻¹ * ((Circle.toUnits (φL v') : ℂˣ) : ℂ) -
        (φL v : ℂ)⁻¹ * φL v'‖ ≤ ℓ₁ * ε := fun v v' _ ↦ by
    simp only [AffineSignedPerm.coe_toUnits, sub_self, norm_zero]
    positivity
  obtain ⟨hunit, hnorm, -⟩ := hnear N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (fun _ ↦ (b' : ℂ)) hc (fun _ ↦ by simpa using hb'0) (fun _ ↦ by simpa using hb'κ) m hm0 hm1
    sc K hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall z ψ₁
    (fun v ↦ Circle.toUnits (φL v)) ε hε hz hψ₁ hψL hsmall'
  rw [blockedChamberDiracC_const_eq_terminalFineMaps] at hunit hnorm
  have hαℓ : ϑ / ℓ₁ * ℓ₁ = ϑ := by field_simp
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 hunit, fun y y' ↦ ?_⟩
  have h := blockMajorant_le_of_weightedRowNorm_expWeight_le
    (p := fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
    (q := fun a ↦ β₁ a.1.1) (div_nonneg hϑ.le hℓ₁0.le) (ℓ := (ℓ₁ : ℝ)) (D := D')
    (dY := dY) (fun a b ↦ hd a.1.1 b.1.1) hnorm y y'
  rw [hαℓ] at h
  rw [terminalPropagatorMaps]
  exact h

/-- **Weighted terminal inverses on torus blocks at complex links and phases** (the torus form of
`exists_blockMajorant_terminalPropagatorMaps_chamberDiracC_le`; QED3.tex 31a47c5
eq:interacting-terminal-input l.17409–17413 on the domain `𝒲` of l.17416–17422). WEAKER than the
print, first: the constants `ϑ`, `C`, `C_V`, `C_C`, `C_V'` are existential (not the calibrated
`C^F`); depths from one on; the entry `S` only; the complex data a deviation `ε` of the links, of
their inverses and of the block ratios of the phases (`ℓ₁ ε`) from a `U(1)` datum of the walk
domain, with `C_V' ε 2^(n+3) C ℓ₁ ≤ 1/2`; the Neumann route, not the print's walk expansion at
complex `A`. On the blocks of side `ℓ₁` of `(ℤ/ℓ₁ J)^(n+1)` the terminal fine operator
`D_z + b' Q♯(ψ₁) Q(ψ₁)` is invertible and `ℓ₁⁻¹ ‖S‖_{e^{(ϑ/2) d₁}}` is at most twice the bound of
`exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le`, uniformly in `J`. At
`z = coe ∘ u`, `ψ₁ = Circle.toUnits ∘ φ₁'` and `ε = 0` every complex hypothesis holds and the
conclusion is that statement's with the constant doubled. -/
theorem exists_smul_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_torus_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CV' : ℝ, 0 ≤ CV' ∧
      ∀ {J : ℕ} [NeZero J] {B : Type*} [DecidableEq B] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ₁ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (ℓ₁ * J)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ b' : ℝ, κ / ℓ₁ ≤ b' → b' ≤ b / ℓ₁ →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = ℓ₁ * J → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ ℓ₁ * J → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod J) → Circle,
        ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ J v.1) : Circle)‖ ≤
            ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → ℂ)
        (ψ₁ : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → ℂˣ) (ε : ℝ), 0 ≤ ε →
      (∀ l, ‖z l - (u l : ℂ)‖ ≤ ε ∧ ‖(z l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ ε) →
      (∀ v v', torusBlockIndex ℓ₁ J v.1 = torusBlockIndex ℓ₁ J v'.1 →
        ‖(ψ₁ v : ℂ)⁻¹ * ψ₁ v' - (φ₁' v : ℂ)⁻¹ * φ₁' v'‖ ≤ ℓ₁ * ε) →
      CV' * ε * (2 ^ (n + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      IsUnit (terminalFineMaps (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z)
        (blockAverageUnits (s := s) (fun v ↦ torusBlockIndex ℓ₁ J v.1) ψ₁)
        (blockLiftUnits (fun v ↦ torusBlockIndex ℓ₁ J v.1) ψ₁) b').det ∧
      (ℓ₁ : ℝ)⁻¹ * blockMajorantNorm (expWeight (ϑ / 2) torusDist)
        (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
        (terminalPropagatorMaps (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z)
          (blockAverageUnits (s := s) (fun v ↦ torusBlockIndex ℓ₁ J v.1) ψ₁)
          (blockLiftUnits (fun v ↦ torusBlockIndex ℓ₁ J v.1) ψ₁) b') ≤
        2 * (2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
          (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', hCV', href⟩ :=
    exists_blockMajorant_terminalPropagatorMaps_chamberDiracC_le γ w ρ hn hγ hγγ hw hρ hw0 L hb
      hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', hCV', fun {J} _ {B} _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ
    hΓΓ b' hb'κ hb'b m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
      z ψ₁ ε hε hz hψ₁ hsmall' ↦ ?_⟩
  have hℓ : (0 : ℝ) < ℓ₁ := by exact_mod_cast NeZero.pos ℓ₁
  obtain ⟨hF, hS⟩ := href (ℓ₁ * J) p hp ℓ₁ β hβt (torusBlockIndex ℓ₁ J)
    (isTorusBlocks_torusBlockIndex ℓ₁ J) φ₁ hL₁ Γ hΓ hΓΓ
    b' hb'κ hb'b m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
    torusDist ((n + 1) * (ℓ₁ - 1)) (fun x y ↦ by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        Abelian.mul_torusDist_torusBlockIndex_le x y) z ψ₁ ε hε hz hψ₁ hsmall'
  refine ⟨hF, ?_⟩
  have hexp : Real.exp (ϑ / ℓ₁ * ((n + 1) * (ℓ₁ - 1))) ≤
      Real.exp (ϑ * (n + 1)) := by
    apply Real.exp_le_exp.mpr
    have heq : ϑ / ℓ₁ * ((n + 1) * (ℓ₁ - 1)) =
        ϑ * (n + 1) - ϑ * (n + 1) / ℓ₁ := by field_simp
    rw [heq]
    exact sub_le_self _ (by positivity)
  have hdecay (y y') := (hS y y').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ (n + 3) * (C * ℓ₁)))) (Real.exp_nonneg _))
  have hnorm := blockMajorantNorm_expWeight_torusDist_le
    (b := ϑ / 2) (by linarith : ϑ / 2 < ϑ)
    (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ (n + 3) * (C * ℓ₁)) * Real.exp (ϑ * (n + 1))) hdecay
  have hhalf : ϑ - ϑ / 2 = ϑ / 2 := by ring
  simp only [hhalf, Fintype.card_fin] at hnorm
  calc
    _ ≤ (ℓ₁ : ℝ)⁻¹ * (2 * ((2 : ℝ) ^ (n + 3) * (C * ℓ₁)) * Real.exp (ϑ * (n + 1)) *
        (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hℓ.le)
    _ = _ := by
      rw [inv_mul_eq_div, div_eq_iff hℓ.ne']
      ring

end Blocked

end ChamberDirac
