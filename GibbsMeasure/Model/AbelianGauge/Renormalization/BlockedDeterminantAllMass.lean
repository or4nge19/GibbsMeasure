/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedOperatorDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBlockedDeterminant

/-!
# Doubled-spin blocked determinants at every real mass

The two spin blocks of the penalized chamber operator are adjoints at every real mass,
Wilson parameter and penalty. Its determinant is the squared modulus of one block.
For a Hermitian family `σ`, balanced weights, a Circle-valued link field and unit-modulus site
phases, the blocked operator at the doubled family `diag(σ, -σ)` and the photon tower therefore
have nonnegative determinant at all real total masses. Invertibility and strict positivity are
separate questions.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset LatticeGauge LatticeGauge.Abelian CubicalCell
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {B : Type*} [DecidableEq B] [Fintype B] (β : X × SignedPerm (Fin (n + 1)) → B)
  (φ : X × SignedPerm (Fin (n + 1)) → Circle)

omit [Fintype s] [Fintype B] in
/-- **The doubled-spin penalized operator is block diagonal with adjoint blocks**: in the index
`(V × s) ⊕ (V × s)` it is `diag(T, Tᴴ)`, `T = 𝒟_σ + b Π` the operator of the family `σ`, with
no sign conditions on the mass, Wilson parameter, weights or penalty. -/
theorem reindex_chamberDirac_add_smul_blockMean_fromBlocks {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (b : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u +
          (b : ℂ) • blockMean (s := s ⊕ s) β φ) =
      fromBlocks (chamberDirac p σ w ρ M u + (b : ℂ) • blockMean (s := s) β φ) 0 0
        (chamberDirac p σ w ρ M u + (b : ℂ) • blockMean (s := s) β φ)ᴴ := by
  set e := Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s
  set T := chamberDirac p σ w ρ M u + (b : ℂ) • blockMean (s := s) β φ
  have hTH : Tᴴ = (chamberDirac p σ w ρ M u)ᴴ + (b : ℂ) • blockMean (s := s) β φ := by
    rw [conjTranspose_add, conjTranspose_smul, (isHermitian_blockMean β φ).eq, star_def,
      conj_ofReal]
  have hlin : ∀ (A P : Matrix ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s))
      ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) ℂ) (c : ℂ),
      reindex e e (A + c • P) = reindex e e A + c • reindex e e P := fun A P c ↦ by
    ext i j
    simp
  rw [hTH, hlin, reindex_chamberDirac_fromBlocks_neg p w ρ M u hσ, reindex_blockMean_sum,
    fromBlocks_smul, fromBlocks_add]
  simp only [smul_zero, add_zero]
  rfl

omit [Fintype B] in
/-- The doubled-spin penalized determinant is a squared modulus, with no sign conditions
on the mass, Wilson parameter, weights or penalty. -/
theorem det_chamberDirac_add_smul_blockMean_eq_normSq {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (b : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u +
      (b : ℂ) • blockMean (s := s ⊕ s) β φ) =
      (normSq (det (chamberDirac p σ w ρ M u + (b : ℂ) • blockMean β φ)) : ℂ) := by
  have hn : ∀ z : ℂ, star z * z = (normSq z : ℂ) := fun z ↦ by
    rw [normSq_eq_conj_mul_self]
    rfl
  rw [← det_reindex_self (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s),
    reindex_chamberDirac_add_smul_blockMean_fromBlocks p w ρ M β φ hσ b u, det_fromBlocks_zero₂₁,
    det_conjTranspose, mul_comm, hn]

/-- **The blocked operator at the doubled family is block diagonal with adjoint blocks, up to
the mesh**: for a Hermitian family `σ`, balanced weights, a Circle-valued link field and
unit-modulus site phases, in the index `(V × s) ⊕ (V × s)` the blocked operator at
`diag(σ, -σ)` is `η⁻¹ diag(T, Tᴴ)` for a matrix `T`, at every real mass and penalty. -/
theorem exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (β₀ : X → B) {η : ℝ} (hη : 0 < η) (b μ : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    ∃ T : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
      reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
          (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
          (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
            (fun l ↦ (u l : ℂ)) ψ) =
        fromBlocks ((η : ℂ)⁻¹ • T) 0 0 ((η : ℂ)⁻¹ • Tᴴ) := by
  obtain ⟨φ₀, rfl⟩ : ∃ φ₀ : X → Circle, ψ = fun x ↦ Circle.toUnits (φ₀ x) :=
    ⟨fun x ↦ ⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩,
      funext fun x ↦ Units.ext (coe_toUnits
        (⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩ : Circle)).symm⟩
  have hmean : blockLiftUnits (s := s ⊕ s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ Circle.toUnits (φ₀ v.1)) *
      blockAverageUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ Circle.toUnits (φ₀ v.1)) =
      blockMean (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ φ₀ v.1) :=
    blockLiftUnits_mul_blockAverageUnits _ _
  refine ⟨chamberDirac p σ w ρ (ρ / 2 * ∑ i, w i + η * μ) u + ((η * b : ℝ) : ℂ) •
    blockMean (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1) (fun v ↦ φ₀ v.1), ?_⟩
  rw [blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β₀ η b μ _ _ hwb hη.ne',
    ChamberDirac.terminalFineMaps, hmean, chamberDiracC_coe]
  have hre := reindex_chamberDirac_add_smul_blockMean_fromBlocks p w ρ
    (ρ / 2 * ∑ i, w i + η * μ) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
    (fun v ↦ φ₀ v.1) hσ (η * b) u
  calc reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        ((η : ℂ)⁻¹ • (chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
          (ρ / 2 * ∑ i, w i + η * μ) u + ((η * b : ℝ) : ℂ) • blockMean (s := s ⊕ s)
            (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1) (fun v ↦ φ₀ v.1)))
      = (η : ℂ)⁻¹ • reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (chamberDirac p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
          (ρ / 2 * ∑ i, w i + η * μ) u + ((η * b : ℝ) : ℂ) • blockMean (s := s ⊕ s)
            (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1) (fun v ↦ φ₀ v.1)) := by
        ext i j
        simp
        ring
    _ = _ := by rw [hre, fromBlocks_smul, smul_zero]

/-- For a Hermitian family `σ`, balanced weights, a Circle-valued link field and unit-modulus
site phases, the blocked determinant at the doubled family `diag(σ, -σ)` is nonnegative at
every real total mass. The geometric mesh is positive; neither the Wilson parameter nor the
penalty has a sign condition. -/
theorem det_blockedOperatorC_nonneg_of_circle {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (β₀ : X → B) {η : ℝ} (hη : 0 < η) (b μ : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    0 ≤ (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
      (fun l ↦ (u l : ℂ)) ψ).det := by
  obtain ⟨φ₀, rfl⟩ : ∃ φ₀ : X → Circle, ψ = fun x ↦ Circle.toUnits (φ₀ x) :=
    ⟨fun x ↦ ⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩,
      funext fun x ↦ Units.ext (coe_toUnits
        (⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩ : Circle)).symm⟩
  have hmean : blockLiftUnits (s := s ⊕ s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ Circle.toUnits (φ₀ v.1)) *
      blockAverageUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ Circle.toUnits (φ₀ v.1)) =
      blockMean (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ φ₀ v.1) :=
    blockLiftUnits_mul_blockAverageUnits _ _
  rw [blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β₀ η b μ _ _ hwb hη.ne',
    ChamberDirac.terminalFineMaps, hmean, chamberDiracC_coe, Matrix.det_smul,
    det_chamberDirac_add_smul_blockMean_eq_normSq p w ρ _ _ _ hσ]
  exact mul_nonneg (pow_nonneg (by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hη.le)) _) (Complex.zero_le_real.2 (normSq_nonneg _))

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

/-- For a Hermitian family `σ` and balanced weights, the blocked determinant of the tower at
`diag(σ, -σ)` is nonnegative at every real mass, terminal field and fluctuation. The instance
at `chamberGamma` and the standard weights is not stated here. -/
theorem det_towerBlockedOperator_nonneg (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s]
    [Fintype s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (w : Fin 4 → ℝ) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    0 ≤ (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
      ζ).det := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  rw [towerBlockedOperator, hu]
  exact det_blockedOperatorC_nonneg_of_circle (ZMod.torusCast (towerSize L N k)) w ρ hσ hwb
    (towerBlockMap L k N) hη _ _ u (towerSitePhase L k N q αχ A ζ)
    (norm_towerSitePhase L q αχ k N A ζ)

/-- **The blocked operator of the tower at `diag(σ, -σ)` is block diagonal with blocks of equal
determinant modulus** (QED3_supplement.tex l.4566-4568, (P1), (P2): `B` commutes with `Σ_3`
and `B^* = γ_5 B γ_5`, `γ_5` interchanging the eigenspaces of `Σ_3`): for a Hermitian family
`σ` and balanced weights, at every real mass, terminal field and fluctuation, in the index
`(V × s) ⊕ (V × s)` it is `diag(B^+, B^-)` with `|det B^-| = |det B^+|`. -/
theorem exists_reindex_towerBlockedOperator_eq_fromBlocks (L : ℕ) [NeZero L] {s : Type*}
    [DecidableEq s] [Fintype s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (w : Fin 4 → ℝ) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    ∃ T₁ T₂ : Matrix (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s) ℂ,
      reindex (Equiv.prodSumDistrib _ s s) (Equiv.prodSumDistrib _ s s)
          (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A ζ) =
        fromBlocks T₁ 0 0 T₂ ∧ ‖T₂.det‖ = ‖T₁.det‖ := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  obtain ⟨T, hT⟩ := exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle
    (ZMod.torusCast (towerSize L N k)) w ρ hσ hwb (towerBlockMap L k N) hη
    (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) u (towerSitePhase L k N q αχ A ζ)
    (norm_towerSitePhase L q αχ k N A ζ)
  refine ⟨((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • T, ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • Tᴴ, ?_, ?_⟩
  · rw [towerBlockedOperator, hu]
    exact hT
  · rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_conjTranspose, norm_mul, norm_mul,
      norm_star]

end AbelianGauge

/-- info:
'AffineSignedPerm.reindex_chamberDirac_add_smul_blockMean_fromBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.reindex_chamberDirac_add_smul_blockMean_fromBlocks

/-- info:
'AffineSignedPerm.exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle

/-- info:
'AbelianGauge.exists_reindex_towerBlockedOperator_eq_fromBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_reindex_towerBlockedOperator_eq_fromBlocks

/-- info:
'AffineSignedPerm.det_chamberDirac_add_smul_blockMean_eq_normSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.det_chamberDirac_add_smul_blockMean_eq_normSq

/-- info:
'AffineSignedPerm.det_blockedOperatorC_nonneg_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.det_blockedOperatorC_nonneg_of_circle

/-- info:
'AbelianGauge.det_towerBlockedOperator_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_nonneg
