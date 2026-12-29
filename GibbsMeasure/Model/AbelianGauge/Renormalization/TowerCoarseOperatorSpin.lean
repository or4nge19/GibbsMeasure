/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorCoercive
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNormalisation

/-!
# The coarse operator of the photon tower commutes with `Σ_3` and obeys `𝒟^* = γ_5 𝒟 γ_5`

QED3_supplement.tex, Theorem 5.16, proof, Step 6 (l.4562–4567): "each of `X = B` and `X = 𝒟`
satisfies (P1) `[X, Σ_3] = 0`, (P2) `X^* = γ_5 X γ_5`, and `γ_5` interchanges the eigenspaces of
`Σ_3`", with `Σ_3 = diag(1_2, -1_2)` and `γ_5 = σ_1 ⊗ 1_2` (QED3.tex 31a47c5 l.8530,
l.8719–8720). `BlockedDeterminantAllMass` has the statement for `B`; this file has it for the
coarse operator `𝒟 = b - b² 𝓡 B⁻¹ 𝓡^*`.

* `AffineSignedPerm.reindex_blockAverageUnits_sum`, `AffineSignedPerm.reindex_blockLiftUnits_sum`:
  the block maps of the doubled spin `s ⊕ s` are the block maps of `s` on each copy.
* `AffineSignedPerm.exists_reindex_coarseOperatorC_eq_fromBlocks_of_circle`: for a Hermitian
  family `σ`, balanced weights, a `U(1)` link field, unit-modulus site phases and blocks of equal
  size, the coarse operator at `diag(σ, -σ)` is `diag(D, Dᴴ)` in the index `(B × s) ⊕ (B × s)`,
  at every real mass and penalty.
* `AbelianGauge.exists_reindex_towerCoarseOperator_eq_fromBlocks`: the same for the tower.
* `AbelianGauge.towerCoarseOperator_chamberGamma_spin`: at the chamber spin matrices and the
  standard weights, (P1) entry by entry (the entries between the eigenspaces of `Σ_3` vanish)
  and (P2) entry by entry, `conj 𝒟_{ac} = 𝒟_{ĉ â}` with `â = (a.1, a.2.swap)` the image of `a`
  under `γ_5`. No sign is assumed on the mass and `det B` may vanish (where `𝒟 = b`).

## References

* QED3_supplement.tex: Theorem 5.16, proof, Step 6 (l.4559–4575).
* QED3.tex 31a47c5: l.8530, l.8719–8720.
-/

@[expose] public section

noncomputable section

open Matrix Complex Finset LatticeGauge LatticeGauge.Abelian CubicalCell

namespace AffineSignedPerm

section Sum

variable {V B s : Type*} [Fintype V] [DecidableEq B] [DecidableEq s]

/-- **The block average of the doubled spin** `s ⊕ s` is the block average on each copy. -/
theorem reindex_blockAverageUnits_sum (β : V → B) (φ : V → ℂˣ) :
    reindex (Equiv.prodSumDistrib B s s) (Equiv.prodSumDistrib V s s)
        (blockAverageUnits (s := s ⊕ s) β φ) =
      fromBlocks (blockAverageUnits β φ) 0 0 (blockAverageUnits β φ) := by
  ext (⟨a, α⟩ | ⟨a, α⟩) (⟨c, α'⟩ | ⟨c, α'⟩) <;> simp [blockAverageUnits_apply]

omit [Fintype V] in
/-- **The reverse block average of the doubled spin** `s ⊕ s` is the reverse block average on
each copy. -/
theorem reindex_blockLiftUnits_sum (β : V → B) (φ : V → ℂˣ) :
    reindex (Equiv.prodSumDistrib V s s) (Equiv.prodSumDistrib B s s)
        (blockLiftUnits (s := s ⊕ s) β φ) =
      fromBlocks (blockLiftUnits β φ) 0 0 (blockLiftUnits β φ) := by
  ext (⟨a, α⟩ | ⟨a, α⟩) (⟨c, α'⟩ | ⟨c, α'⟩) <;> simp [blockLiftUnits_apply]

end Sum

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {B : Type*} [DecidableEq B] [Fintype B]

/-- **The coarse operator at the doubled family is `diag(D, Dᴴ)`** (QED3_supplement.tex
l.4562–4567, (P1) and (P2) for `X = 𝒟`): for a Hermitian family `σ`, balanced weights, a
`U(1)` link field, unit-modulus site phases and blocks of `N ≠ 0` sites, in the index
`(B × s) ⊕ (B × s)` the coarse operator at `diag(σ, -σ)` is `diag(D, Dᴴ)` for a matrix `D`, at
every real mass and penalty and every positive mesh. Proof: the blocked operator is
`diag(T, Tᴴ)` up to the mesh (`exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle`), the
block maps are diagonal in the spin copies, and `Q♯ = N Qᴴ`
(`blockLiftUnits_eq_smul_conjTranspose`) gives `Q (Tᴴ)⁻¹ Q♯ = (Q T⁻¹ Q♯)ᴴ`. -/
theorem exists_reindex_coarseOperatorC_eq_fromBlocks_of_circle
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (β₀ : X → B) {η : ℝ} (hη : 0 < η) (b μ : ℝ)
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β₀ x = e} = N)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    ∃ D : Matrix (B × s) (B × s) ℂ,
      reindex (Equiv.prodSumDistrib B s s) (Equiv.prodSumDistrib B s s)
          (coarseOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
            (fun l ↦ (u l : ℂ)) ψ) =
        fromBlocks D 0 0 Dᴴ := by
  obtain ⟨T, hT⟩ := exists_reindex_blockedOperatorC_eq_fromBlocks_of_circle p w ρ hσ hwb β₀ hη
    b μ u ψ hψ
  have hC : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    Nat.mul_ne_zero hN0 Fintype.card_ne_zero
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1) hC
    (card_filter_chamber_eq β₀ hN)
  have hYH : (η : ℂ)⁻¹ • Tᴴ = ((η : ℂ)⁻¹ • T)ᴴ := by
    rw [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hinv : (fromBlocks ((η : ℂ)⁻¹ • T) 0 0 ((η : ℂ)⁻¹ • T)ᴴ)⁻¹ =
      fromBlocks ((η : ℂ)⁻¹ • T)⁻¹ 0 0 ((η : ℂ)⁻¹ • T)ᴴ⁻¹ := by
    rw [inv_fromBlocks_zero₂₁_of_isUnit_iff ((η : ℂ)⁻¹ • T) 0 ((η : ℂ)⁻¹ • T)ᴴ
      (isUnit_star (a := (η : ℂ)⁻¹ • T)).symm, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hF : reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
      (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
      (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
        (fun l ↦ (u l : ℂ)) ψ)⁻¹ =
      fromBlocks ((η : ℂ)⁻¹ • T)⁻¹ 0 0 ((η : ℂ)⁻¹ • T)ᴴ⁻¹ := by
    rw [← inv_reindex, hT, hYH, hinv]
  have hD : coarseOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
      (fun l ↦ (u l : ℂ)) ψ = (b : ℂ) • 1 - (b : ℂ) ^ 2 •
        (blockAverageUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
            (fun v ↦ ψ v.1) *
          (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β₀ η b μ
            (fun l ↦ (u l : ℂ)) ψ)⁻¹ *
          blockLiftUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
            (fun v ↦ ψ v.1)) :=
    ChamberDirac.terminalCoarseMaps_eq _ _ _ _
  have hre : ∀ (P : Matrix (B × (s ⊕ s)) ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) ℂ)
      (F : Matrix ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s))
        ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) ℂ)
      (P' : Matrix ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) (B × (s ⊕ s)) ℂ),
      reindex (Equiv.prodSumDistrib B s s) (Equiv.prodSumDistrib B s s)
          ((b : ℂ) • 1 - (b : ℂ) ^ 2 • (P * F * P')) =
        (b : ℂ) • 1 - (b : ℂ) ^ 2 •
          (reindex (Equiv.prodSumDistrib B s s)
              (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s) P *
            reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
              (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s) F *
            reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
              (Equiv.prodSumDistrib B s s) P') := fun P F P' ↦ by
    simp only [reindex_apply, submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply,
      submatrix_one_equiv, submatrix_mul_equiv]
  have hP : blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ ψ v.1) * ((η : ℂ)⁻¹ • T)ᴴ⁻¹ *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
          (fun v ↦ ψ v.1) =
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ ψ v.1) * ((η : ℂ)⁻¹ • T)⁻¹ *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
          (fun v ↦ ψ v.1))ᴴ := by
    rw [hQ]
    simp only [conjTranspose_mul, conjTranspose_smul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  refine ⟨(b : ℂ) • 1 - (b : ℂ) ^ 2 •
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ ψ v.1) * ((η : ℂ)⁻¹ • T)⁻¹ *
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₀ v.1)
        (fun v ↦ ψ v.1)), ?_⟩
  have hDH : ∀ M : Matrix (B × s) (B × s) ℂ,
      ((b : ℂ) • 1 - (b : ℂ) ^ 2 • M)ᴴ = (b : ℂ) • 1 - (b : ℂ) ^ 2 • Mᴴ := fun M ↦ by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, star_pow,
      Complex.star_def, Complex.conj_ofReal]
  rw [hD, hre, reindex_blockAverageUnits_sum, hF, reindex_blockLiftUnits_sum,
    fromBlocks_multiply, fromBlocks_multiply, hDH, ← hP]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The coarse operator of the tower at `diag(σ, -σ)` is `diag(D, Dᴴ)`** (QED3_supplement.tex
l.4562–4567, (P1) and (P2) for `X = 𝒟`): for a Hermitian family `σ` and balanced weights, at
every real mass, depth, charge, boundary character, terminal field and fluctuation, in the index
`(V × s) ⊕ (V × s)` of the coarse sites `V` it is `diag(D, Dᴴ)` for a matrix `D`. -/
theorem exists_reindex_towerCoarseOperator_eq_fromBlocks (L : ℕ) [NeZero L] {s : Type*}
    [DecidableEq s] [Fintype s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (w : Fin 4 → ℝ) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    ∃ D : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ,
      reindex (Equiv.prodSumDistrib _ s s) (Equiv.prodSumDistrib _ s s)
          (towerCoarseOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A ζ) =
        fromBlocks D 0 0 Dᴴ := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  rw [towerCoarseOperator, hu]
  exact exists_reindex_coarseOperatorC_eq_fromBlocks_of_circle (ZMod.torusCast (towerSize L N k))
    w ρ hσ hwb (towerBlockMap L k N) hη _ _ (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
    (towerSitePhase L k N q αχ A ζ) (norm_towerSitePhase L q αχ k N A ζ)

/-- **(P1) and (P2) for the coarse operator of the tower, entry by entry**
(QED3_supplement.tex l.4562–4567: `[𝒟, Σ_3] = 0` and `𝒟^* = γ_5 𝒟 γ_5`, `Σ_3 = diag(1_2, -1_2)`,
`γ_5 = σ_1 ⊗ 1_2` exchanging the two spin blocks; QED3.tex 31a47c5 l.8530): at the chamber spin
matrices and the standard weights, at every real mass `m` (of either sign), Wilson parameter,
depth, charge, boundary character, terminal field and fluctuation, (1) the entries of `𝒟`
between a site with spin in the first block and a site with spin in the second vanish, in both
orders; (2) `conj 𝒟_{ac} = 𝒟_{ĉ â}` for all indices, `â = (a.1, a.2.swap)`. Where `det B = 0`
the operator is `b • 1` (the source defines `𝒟` off that null set), for which both hold. -/
theorem towerCoarseOperator_chamberGamma_spin (L : ℕ) [NeZero L] (ρ : ℝ) (k N : ℕ) [NeZero N]
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    (∀ (x y : Fin 3 → ZMod N) (i j : Fin 2),
      towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ
          (x, Sum.inl i) (y, Sum.inr j) = 0 ∧
        towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ
          (x, Sum.inr i) (y, Sum.inl j) = 0) ∧
      ∀ a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2),
        star (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ a c) =
          towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ
            (c.1, c.2.swap) (a.1, a.2.swap) := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix ((Fin 3 → ZMod N) × Fin 2) ((Fin 3 → ZMod N) × Fin 2) ℂ,
      reindex (Equiv.prodSumDistrib _ (Fin 2) (Fin 2)) (Equiv.prodSumDistrib _ (Fin 2) (Fin 2))
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ) =
        fromBlocks D 0 0 Dᴴ :=
    exists_reindex_towerCoarseOperator_eq_fromBlocks L isHermitian_pauli
      ![6, 6 * √2, 6 * √2, 6] sum_smul_bondDirection_standard ρ k N q αχ m A ζ
  have key : ∀ a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2),
      towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ a c =
        fromBlocks D 0 0 Dᴴ (Equiv.prodSumDistrib _ _ _ a) (Equiv.prodSumDistrib _ _ _ c) :=
    fun a c ↦ by
      rw [← hD, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
  refine ⟨fun x y i j ↦ ⟨?_, ?_⟩, fun a c ↦ ?_⟩
  · rw [key]
    simp
  · rw [key]
    simp
  · obtain ⟨x, α | α⟩ := a <;> obtain ⟨y, β | β⟩ := c <;> simp [key]

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.reindex_blockAverageUnits_sum' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.reindex_blockAverageUnits_sum

/-- info:
'AffineSignedPerm.reindex_blockLiftUnits_sum' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.reindex_blockLiftUnits_sum

/-- info:
'AffineSignedPerm.exists_reindex_coarseOperatorC_eq_fromBlocks_of_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_reindex_coarseOperatorC_eq_fromBlocks_of_circle

/-- info:
'AbelianGauge.exists_reindex_towerCoarseOperator_eq_fromBlocks' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_reindex_towerCoarseOperator_eq_fromBlocks

/-- info:
'AbelianGauge.towerCoarseOperator_chamberGamma_spin' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_chamberGamma_spin
