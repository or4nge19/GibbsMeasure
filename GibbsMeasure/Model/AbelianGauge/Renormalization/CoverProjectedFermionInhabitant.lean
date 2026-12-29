/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermionBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus
public import GibbsMeasure.Model.ChamberDirac.BlockedChartUnits
public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansionGauge
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# A compiled inhabitant of the fermion half of the projected system

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12974–13054).
`exists_projectedSystem_fermion_penalizedOperatorC_of_base` states that fermion half on the
hypotheses of the smaller torus. This file shows that those hypotheses are jointly satisfiable
and applies the statement at an explicit datum.

* `AffineSignedPerm.penalizedOperatorC_one_coe_eq`,
  `AffineSignedPerm.chartPenalizedOperatorC_one_coe_eq`: at a `U(1)` link field `u`, phases
  `φ'` and trivial coarse phases, the penalized operator (and its local operators) EQUALS the
  blocked chamber operator of `u` with the fine and coarse means of `φ'` (`Q♯Q = Π₁`,
  `Q♯ Π_π(1) Q = Π_{π ∘ β}`, FBM1 (block-algebra)).
* `AffineSignedPerm.IsTorusBlocks.comp_siteCast`: aligned blocks read through `siteCast`.
* `AffineSignedPerm.pauli_standardWeights_hypotheses`: the hypotheses on `(γ, w)` hold at the Pauli
  matrices and the standard weights `(6, 6√2, 6√2, 6)`.
* `OddCover.exists_projectedSystem_fermion_pureGauge`: the inhabitant (pure gauge link field,
  `δ = 0`, `v = 0`, the window `s_c = ℓ₁ L m` with `m` odd and large, `K = 4`, `N = 4 s_c`), with
  the conclusions (i)–(iv) of the fermion half at that datum.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

namespace AffineSignedPerm

section PureU1

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N : ℕ} [NeZero N]
  {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc]

/-- **The block maps of `U(1)` phases with trivial coarse phases** (FBM1 (block-algebra)): for
aligned surjective blocks `β₁` of side `ℓ₁ > 0`, `Q♯Q = Π₁(φ')` and `Q♯ Π_π(1) Q = Π_{π ∘ β₁}(φ')`
at the phases `toUnits ∘ φ'`. -/
theorem blockLiftUnits_mul_blockAverageUnits_toUnits {ℓ₁ : ℕ} (hℓ₁ : 0 < ℓ₁)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hs₁ : Surjective β₁)
    (π : B₁ → Bc) (φ' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) :
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ Circle.toUnits (φ' v)) *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ Circle.toUnits (φ' v)) = blockMean (fun v ↦ β₁ v.1) φ' ∧
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ Circle.toUnits (φ' v)) * blockMeanUnits (s := s) π 1 *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ Circle.toUnits (φ' v)) = blockMean (fun v ↦ (π ∘ β₁) v.1) φ' :=
  ⟨blockLiftUnits_mul_blockAverageUnits _ _,
    blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _
      (fun e ↦ hβ₁.card_filter_fst_eq hℓ₁ hs₁ e) π _⟩

/-- **At `U(1)` data with trivial coarse phases the penalized operator is the blocked chamber
operator** (FBM1 eq:intro-penalized-operator at `z = u`, `ψ = φ'`, `ψ_L = 1`): for aligned
surjective blocks `β₁` of side `ℓ₁ > 0` and coarse blocks `π`, `F_{u, φ'} = D_u + M + ∑ c E Π` with
the fine mean `Π₁(φ')` and the coarse mean `Π_{π ∘ β₁}(φ')`. -/
theorem penalizedOperatorC_one_coe_eq (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    {ℓ₁ : ℕ} (hℓ₁ : 0 < ℓ₁) {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hs₁ : Surjective β₁) (M : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ p β₁ M Γ π 1 (fun b ↦ (u b : ℂ)) (fun v ↦ Circle.toUnits (φ' v)) c =
      blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ')
        (blockMean (fun v ↦ (π ∘ β₁) v.1) φ') c := by
  obtain ⟨h1, h2⟩ := blockLiftUnits_mul_blockAverageUnits_toUnits (s := s) hℓ₁ hβ₁ hs₁ π φ'
  rw [penalizedOperatorC, h1, h2]
  exact blockedChamberDiracC_coe γ w ρ p M u (1 ⊗ₖ Γ) _ _ c

/-- **The local operators at `U(1)` data with trivial coarse phases** (FBM1 §3.3): with the
hypotheses of `penalizedOperatorC_one_coe_eq`, coarse blocks `π ∘ β₁` of side `L ℓ₁` and the
window `2 L ℓ₁ (J + 1) ≤ N`, the local penalized operator at the corner `k` is the local blocked
chamber operator `chartBlockedChamberDirac` of `u` with the phases `φ'`, `φ'`. -/
theorem chartPenalizedOperatorC_one_coe_eq {K : ℕ} [NeZero K] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hs₁ : Surjective β₁)
    {π : B₁ → Bc} (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁)) {J : ℕ} (sc : ℕ)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (M : ℝ) (Γ : Matrix s s ℂ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π 1 (fun b ↦ (u b : ℂ))
        (fun v ↦ Circle.toUnits (φ' v)) c k =
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ' φ' c := by
  obtain ⟨h1, h2⟩ :=
    blockLiftUnits_mul_blockAverageUnits_toUnits (s := s) (NeZero.pos ℓ₁) hβ₁ hs₁ π φ'
  rw [chartPenalizedOperatorC, h1, h2]
  exact chartBlockedChamberDiracC_coe γ w ρ hπ hβ₁ hE M u Γ φ' φ' c

end PureU1

/-- **Aligned blocks read through `siteCast`** are aligned blocks of the same side. -/
theorem IsTorusBlocks.comp_siteCast {ι B : Type*} {M M' a : ℕ} (h : M = M')
    {β : (ι → ZMod M') → B} (hβ : IsTorusBlocks a β) :
    IsTorusBlocks a (β ∘ Abelian.siteCast h) := by
  subst h
  simpa only [Function.comp_def, Abelian.siteCast_rfl] using hβ

/-- **The hypotheses on the physics data of the fermion half hold at the source's chamber data**
(QED3.tex 31a47c5 l.6428–6431 at `n = 2`): the Pauli matrices are Hermitian and satisfy the
Clifford relations, and the standard weights `(6, 6√2, 6√2, 6)` are positive and balance the bond
directions ([Q] (2.11)). -/
theorem pauli_standardWeights_hypotheses :
    (∀ μ : Fin (2 + 1), (pauli μ).IsHermitian) ∧
      (∀ μ ν : Fin (2 + 1), pauli μ * pauli ν + pauli ν * pauli μ = if μ = ν then 2 else 0) ∧
      (∀ r : SignedPerm (Fin (2 + 1)),
        ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i • bondDirection r i = 0) ∧
      ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i :=
  ⟨isHermitian_pauli, pauli_mul_add_pauli_mul, sum_smul_bondDirection_standard,
    standardWeights_pos⟩

end AffineSignedPerm

namespace AbelianGauge.OddCover

/-- The side of the cover of the inhabitant in the form of the composite blocks. -/
theorem cover_side_eq (J ℓ L M : ℕ) : J * (ℓ * (L * M)) = ℓ * (L * (J * M)) := by
  ring

/-- **The smallness of the polymer sum at the inhabitant's window**: if
`2^{n+4} C_C C ≤ m`, then `2^{n+3} 1^1 (C_C / (ℓ L m) + 0) (C ℓ) ≤ 1/2`. -/
theorem two_pow_mul_div_add_zero_mul_le_half {n ℓ L m : ℕ} {CC C : ℝ} (hℓ : 0 < ℓ)
    (hL : 0 < L) (hm0 : 0 < m) (hm : (2 : ℝ) ^ (n + 4) * CC * C ≤ m) :
    (2 : ℝ) ^ (n + 3) * 1 ^ 1 * (CC / ((ℓ * (L * m) : ℕ) : ℝ) + 0) * (C * ℓ) ≤ 1 / 2 := by
  have hD : (0 : ℝ) < ((ℓ * (L * m) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos hℓ (Nat.mul_pos hL hm0))
  have e : (2 : ℝ) ^ (n + 3) * 1 ^ 1 * (CC / ((ℓ * (L * m) : ℕ) : ℝ) + 0) * (C * ℓ) =
      2 ^ (n + 3) * CC * C * ℓ / ((ℓ * (L * m) : ℕ) : ℝ) := by
    ring
  rw [e, div_le_iff₀ hD]
  have e2 : (2 : ℝ) ^ (n + 4) * CC * C = 2 * (2 ^ (n + 3) * CC * C) := by
    ring
  have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have h3 := mul_le_mul_of_nonneg_left (e2 ▸ hm) hℓ'
  have h4 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hℓ' hm')
  push_cast
  linarith

/-- **The penalty coefficients of the inhabitant** `c(σ, false) = 0`, `c(σ, true) = κ/ℓ`: for
`0 < κ ≤ b` they lie in the disks `|c|² ≤ (b/ℓ) Re c` with `Re c(σ, false) ≥ 0` and
`Re c(σ, true) ≥ κ/ℓ` (the three penalty hypotheses of the fermion half). -/
theorem inhabitant_penalty_hypotheses {ℓ : ℕ} {b κ : ℝ} (hκ : 0 < κ) (hκb : κ ≤ b) :
    (∀ a : Bool × Bool, ‖(if a.2 then ((κ / ℓ : ℝ) : ℂ) else 0)‖ ^ 2 ≤
        b / ℓ * (if a.2 then ((κ / ℓ : ℝ) : ℂ) else 0).re) ∧
      (∀ σ : Bool, 0 ≤ (if (σ, false).2 then ((κ / ℓ : ℝ) : ℂ) else 0).re) ∧
      ∀ σ : Bool, κ / ℓ ≤ (if (σ, true).2 then ((κ / ℓ : ℝ) : ℂ) else 0).re := by
  have hk : (0 : ℝ) ≤ κ / ℓ := div_nonneg hκ.le (Nat.cast_nonneg ℓ)
  refine ⟨fun a ↦ ?_, fun σ ↦ ?_, fun σ ↦ ?_⟩
  · rcases a with ⟨σ, _ | _⟩
    · simp
    · change ‖((κ / ℓ : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ * (((κ / ℓ : ℝ) : ℂ)).re
      rw [Complex.norm_real, Real.norm_of_nonneg hk, Complex.ofReal_re, sq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκb (Nat.cast_nonneg ℓ)) hk
  · simp
  · change κ / ℓ ≤ (((κ / ℓ : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]

section Inhabitant

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **A compiled inhabitant of the fermion half on the hypotheses of the smaller torus** (ROUTE
NOTE: theorem F is not in the print; a WITNESS of the hypotheses of
`exists_projectedSystem_fermion_penalizedOperatorC_of_base`, the fermion half of
prop:rgcov-projected-system, QED3.tex 31a47c5 l.12974–13054, narrower than the print as that
statement says). WHAT IT DOES NOT SHOW (said first): a curved gauge field (the link field is the
pure gauge `u = gaugeLinkField g`, so the penalized operator EQUALS the blocked chamber operator
and `v = 0`, `δ = 0`); a positive `v` or `δ`; complex link fields off the `U(1)` torus; coarse
phases `ψ_L ≠ 1`; polymer supports other than single cubes; the physics data `γ, w, ρ` stay
binders with the statement's hypotheses (they hold at the Pauli matrices and the standard weights,
`pauli_standardWeights_hypotheses`). The penalty hypotheses force `κ ≤ b`
(`κ/ℓ₁ ≤ Re c ≤ |c| ≤ b/ℓ₁`), so `κ ≤ b` is assumed. THE DATUM, at which every hypothesis of the
statement is discharged and the statement is APPLIED (so its conclusions (i)–(iv) hold there):
`N = ℓ₁ (L (4m))`, `K = 4`, `s_c = ℓ₁ (L m)` with `m` odd, `m ≥ 5`, `m ≥ m₀`; the blocks
`torusBlockIndex ℓ₁ (L (4m))` and `torusBlockIndex L (4m)` of the smaller torus and their copies on
the cover read through `siteCast`; `ψ_L = 1`, `Γ = 1`; `c(σ, false) = 0`, `c(σ, true) = κ/ℓ₁`;
the mass `0`, so `M = 0 + (ρ/2) ∑ w`; the polymer supports `X k = {k}` on the cubes with
`q = siteProj J 4`, `K_c = 1`, `r = 1`; `z = u`, `ψ = φ' = φ_L = g` on the sites, `φ₁ = 1`, the
closeness gauges `g_k = g`, `δ = 0`, `v = 0`. Binder order: `ϑ`, `C`, `m₀` are chosen before `J`,
`ℓ₁`, `m` and `g` (uniform in all of them). -/
theorem exists_projectedSystem_fermion_pureGauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) (hκb : κ ≤ b) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ,
      ∀ {J : ℕ} [NeZero J] (ℓ₁ : ℕ) [NeZero ℓ₁] (m : ℕ) [NeZero m], Odd m → 5 ≤ m → m₀ ≤ m →
      ∀ g : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) → Circle,
      (∀ Z₁ : Finset (Fin (n + 1) → ZMod 4),
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (n + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (n + 1) → ZMod (J * 4) ↦ ({k} : Finset (Fin (n + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
              (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm
              (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
              (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
              (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
              (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
              (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (n + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (n + 1) → ZMod (J * 4) ↦ ({k} : Finset (Fin (n + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
              (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm
              (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
              (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
              (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
              (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
              (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (n + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernelSym L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (n + 1) → ZMod (J * 4) ↦ ({k} : Finset (Fin (n + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernelSym L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
              (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm
              (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
              (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
              (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
              (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
              (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁)) ∧
      (∀ Z₁ : Finset (Fin (n + 1) → ZMod 4),
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
                (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L *
                (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁
                (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
                (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
                (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
                (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
                (fun k : Fin (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁) : ℝ) ≤
          2 ^ (n + 4) * 1 ^ 1 * (C * ℓ₁) / 1 ^ #Z₁ ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
                (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L *
                (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁
                (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
                (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
                (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
                (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
                (fun k : Fin (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁) : ℝ) ≤
          2 ^ (n + 4) * 1 ^ 1 * (C * ℓ₁) / 1 ^ #Z₁) ∧
      ∑ Z₁ : Finset (Fin (n + 1) → ZMod 4), perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) /
          (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
              (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm
              (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
              (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
              (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
              (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
              (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ))
            (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
            (n + 1)) ↦ Circle.toUnits (g v.1)) (fun a : Bool × Bool ↦ if a.2 then
            ((κ / ℓ₁ : ℝ) : ℂ) else 0)) ∧
      ∑ Z₁ : Finset (Fin (n + 1) → ZMod 4), perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) /
          (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L *
              (m * 4)))) g b : ℂ)) (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm
              (Fin (n + 1)) ↦ Circle.toUnits (g v.1))
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (fun b ↦
              (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ)) (fun v : (Fin
              (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ Circle.toUnits
              (g v.1)) (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
              (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ))
            (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
            (n + 1)) ↦ Circle.toUnits (g v.1)) (fun a : Bool × Bool ↦ if a.2 then
            ((κ / ℓ₁ : ℝ) : ℂ) else 0)) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
            (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
            (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              ((fun c ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g (linkEquiv
                  (siteProj J (ℓ₁ * (L * (m * 4))) (linkEquiv.symm c).1,
                (linkEquiv.symm c).2)) : ℂ)) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4))))) l : ℂ))
              (fun v ↦ Circle.toUnits (g (siteProj J (ℓ₁ * (L * (m * 4))) v.1, v.2).1) *
              Circle.toUnits (fermionSignCircle (J := J) (N := (ℓ₁ * (L * (m * 4)))) v.1))
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)))
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ))
            (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
            (n + 1)) ↦ Circle.toUnits (g v.1)) (fun a : Bool × Bool ↦ if a.2 then
            ((κ / ℓ₁ : ℝ) : ℂ) else 0))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, _hCV, CC, hCC, H⟩ :=
    exists_projectedSystem_fermion_penalizedOperatorC_of_base γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, ⌈(2 : ℝ) ^ (n + 4) * CC * C⌉₊, fun {J} _ ℓ₁ _ m _ hmo hm5 hm₀ g ↦ ?_⟩
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hL : 0 < L := NeZero.pos L
  have hm0 : 0 < m := NeZero.pos m
  have hdvd : L * ℓ₁ ∣ ℓ₁ * (L * m) := ⟨m, by ring⟩
  have hdiv : ℓ₁ * (L * m) / (L * ℓ₁) = m := by
    rw [show ℓ₁ * (L * m) = L * ℓ₁ * m by ring]
    exact Nat.mul_div_cancel_left m (Nat.mul_pos hL hℓ)
  have hodd : Odd (ℓ₁ * (L * m) / (L * ℓ₁)) := by
    rw [hdiv]
    exact hmo
  have hN3 : 3 * (ℓ₁ * (L * m)) + L * ℓ₁ ≤ ℓ₁ * (L * (m * 4)) := by
    have e : ℓ₁ * (L * (m * 4)) = 3 * (ℓ₁ * (L * m)) + L * ℓ₁ * m := by ring
    rw [e]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm0) _
  have hsc : 4 * (L * ℓ₁) < ℓ₁ * (L * m) := by
    have e : ℓ₁ * (L * m) = m * (L * ℓ₁) := by ring
    have h5 := Nat.mul_le_mul_right (L * ℓ₁) hm5
    have hpos := Nat.mul_pos hL hℓ
    omega
  have hE := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hβ₁ := isTorusBlocks_torusBlockIndex (ι := Fin (n + 1)) ℓ₁ (L * (m * 4))
  have hs₁ : Surjective (torusBlockIndex (ι := Fin (n + 1)) ℓ₁ (L * (m * 4))) :=
    Extraction.torusCoarse_surjective (s := ℓ₁) (K := L * (m * 4))
  have hπ₁ : IsTorusBlocks (L * ℓ₁)
      (torusBlockIndex (ι := Fin (n + 1)) L (m * 4) ∘ torusBlockIndex ℓ₁ (L * (m * 4))) :=
    isTorusBlocks_torusBlockIndex_comp ℓ₁ L (m * 4)
  have hβ₂ : IsTorusBlocks ℓ₁ (torusBlockIndex (ι := Fin (n + 1)) ℓ₁ (L * (J * (m * 4))) ∘
      Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4))) :=
    (isTorusBlocks_torusBlockIndex ℓ₁ (L * (J * (m * 4)))).comp_siteCast _
  have hs₂ : Surjective (torusBlockIndex (ι := Fin (n + 1)) ℓ₁ (L * (J * (m * 4))) ∘
      Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4))) :=
    (Extraction.torusCoarse_surjective (s := ℓ₁) (K := L * (J * (m * 4)))).comp
      (Abelian.siteCast _).surjective
  have hπ₂ : IsTorusBlocks (L * ℓ₁) (torusBlockIndex (ι := Fin (n + 1)) L (J * (m * 4)) ∘
      (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))) :=
    (isTorusBlocks_torusBlockIndex_comp ℓ₁ L (J * (m * 4))).comp_siteCast _
  have hc := inhabitant_penalty_hypotheses (ℓ := ℓ₁) hκ hκb
  have hm₀' : (2 : ℝ) ^ (n + 4) * CC * C ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hm₀)
  have hF := penalizedOperatorC_one_coe_eq γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) hℓ hβ₁ hs₁
    (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4))
    (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g)
    (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ g v.1)
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)
  have hR := fun k : Fin (n + 1) → ZMod 4 ↦ chartPenalizedOperatorC_one_coe_eq γ w ρ hβ₁ hs₁ hπ₁
    (ℓ₁ * (L * m)) hE (0 + ρ / 2 * ∑ i, w i) 1
    (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g)
    (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ g v.1)
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) k
  exact H (J := J) (N := ℓ₁ * (L * (m * 4))) (K := 4) ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
    (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
    (torusBlockIndex L (m * 4)) (torusBlockIndex L (J * (m * 4))) 1 1 hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂
    (fun _ ↦ rfl) 1 isHermitian_one (mul_one 1)
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) hc.1 hc.2.1 hc.2.2
    0 le_rfl (by positivity) (ℓ₁ * (L * m)) (by ring) hdvd hodd hN3 hsc
    (Fin (n + 1) → ZMod (J * 4)) (Fin (n + 1) → ZMod 4)
    (fun k : Fin (n + 1) → ZMod (J * 4) ↦ ({k} : Finset (Fin (n + 1) → ZMod (J * 4))))
    (fun k : Fin (n + 1) → ZMod 4 ↦ ({k} : Finset (Fin (n + 1) → ZMod 4))) (siteProj J 4)
    (fun k ↦ (image_singleton _ _).symm) 1 (fun k ↦ (card_singleton k).le)
    (fun k ↦ (card_singleton k).le) 1 le_rfl (0 + ρ / 2 * ∑ i, w i)
    (fun b ↦ (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g b : ℂ))
    (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦
      Circle.toUnits (g v.1))
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) 0 (by norm_num)
    (two_pow_mul_div_add_zero_mul_le_half hℓ hL hm0 hm₀') 1
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦
        torusBlockIndex ℓ₁ (L * (m * 4)) v.1) (torusBlockIndex L (m * 4)))
    (gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) g)
    (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ g v.1)
    (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (n + 1)) ↦ g v.1)
    (fun _ ↦ g) 0 le_rfl (fun k x μ _ ↦ by simp) (fun k ↦ ⟨1, fun v _ ↦ by simp⟩)
    (fun k ↦ ⟨1, fun v _ ↦ by simp⟩) (by norm_num)
    (le_of_eq (by rw [hF, sub_self, weightedRowNorm_zero, NNReal.coe_zero]))
    (fun k ↦ le_of_eq (by rw [hR k, sub_self, weightedRowNorm_zero, NNReal.coe_zero]))

end Inhabitant

end AbelianGauge.OddCover
