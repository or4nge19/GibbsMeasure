/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.ChamberDirac.FreeResponse
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# The block-penalized chamber operator and its coarse determinant

[TP1] §4, Proposition 4.2 (`prop:term-block-twist`), the algebraic half: for a chamber Dirac
matrix `𝒟 = D + μ` with positive lattice mass, a partition `β` of the chamber sites into blocks
with phases `φ`, the block mean `Π = Q♯ Q` (`blockMean`, `blockAverage`, `blockLift`) and
`b > 0`,

  `T = 𝒟 + b Π`,  `D^bl = b - b² Q T⁻¹ Q♯` (`blockPenaltyDirac`),

* `T` is invertible (`isUnit_chamberDirac_add_smul_blockMean`: `Re T ≥ m`, `Π ≥ 0`);
* `(D^bl)⁻¹ = b⁻¹ + Q 𝒟⁻¹ Q♯` (`inv_blockPenaltyDirac`, [TP1] eq:term-free-block-inverse);
* `det D^bl = b^{|B × s|} det 𝒟 / det T` (`det_blockPenaltyDirac`,
  eq:term-free-block-determinant);
* for the doubled spins `γ_μ = diag(σ_μ, -σ_μ)` the three determinants are positive
  (`det_chamberDirac_add_smul_blockMean_pos`, `det_blockPenaltyDirac_pos`): `T` has the two
  adjoint spin blocks `T_σ`, `T_σᴴ` (`reindex_blockMean_sum`);
* the twist ratio `det D^bl(u) / det D^bl(u₀) = (det 𝒟(u) / det 𝒟(u₀)) (det T(u₀) / det T(u))`
  (`det_blockPenaltyDirac_div`, eq:term-twist-determinant-identity).

The mesh-uniform twist bound `|log (det T_θ / det T₀)| ≤ C_Σ ℓ⁻¹ e^{-γ_Σ ℓ}` is proved in
`BlockTwist`, using the exact block Bloch decomposition and the cell Fourier estimate.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, Proposition 4.2.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {B : Type*} [DecidableEq B] [Fintype B] (β : X × SignedPerm (Fin (n + 1)) → B)
  (φ : X × SignedPerm (Fin (n + 1)) → Circle)

omit [AddCommGroup X] [DecidableEq X] [Fintype s] [Fintype B] in
/-- **The block mean is positive semidefinite**: `Π = Πᴴ Π`. -/
theorem posSemidef_blockMean [Finite s] : (blockMean (s := s) β φ).PosSemidef := by
  have := Fintype.ofFinite s
  have h := posSemidef_conjTranspose_mul_self (blockMean (s := s) β φ)
  rwa [(isHermitian_blockMean β φ).eq, blockMean_mul_self] at h

omit [Fintype B] in
/-- **The block-penalized operator is invertible** ([TP1] Proposition 4.2): `Re T ≥ m > 0`. -/
theorem isUnit_chamberDirac_add_smul_blockMean {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 ≤ b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    IsUnit (chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ) :=
  isUnit_of_mul_re_dotProduct_le hm fun v ↦ by
    have h1 := mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec p u w ρ M hγ hρ hw v
    have h2 := (Complex.nonneg_iff.1 ((posSemidef_blockMean β φ).dotProduct_mulVec_nonneg v)).1
    simp only [RCLike.re_to_complex, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.add_re, re_ofReal_mul]
    nlinarith

/-- **The block-penalized coarse operator** `D^bl = b - b² Q (𝒟 + b Π)⁻¹ Q♯` ([TP1]
eq:term-free-block-operators). -/
def blockPenaltyDirac (γ : Fin (n + 1) → Matrix s s ℂ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (b : ℝ) : Matrix (B × s) (B × s) ℂ :=
  (b : ℂ) • 1 - (b : ℂ) ^ 2 • (blockAverage β φ *
    (chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ)⁻¹ * blockLift β φ)

/-- **[TP1] eq:term-free-block-inverse**: `(D^bl)⁻¹ = b⁻¹ + Q 𝒟⁻¹ Q♯`. -/
theorem inv_blockPenaltyDirac {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (blockPenaltyDirac p w ρ M β φ γ u b)⁻¹ =
      (b : ℂ)⁻¹ • 1 + blockAverage β φ * (chamberDirac p γ w ρ M u)⁻¹ * blockLift β φ := by
  have hQ := blockLift_mul_blockAverage (s := s) β φ
  have hF : IsUnit (chamberDirac p γ w ρ M u +
      (b : ℂ) • (blockLift β φ * blockAverage (s := s) β φ)).det := by
    rw [hQ, ← isUnit_iff_isUnit_det]
    exact isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hγ hρ hw hm hb.le u
  have h := coarse_inv_eq (G := chamberDirac p γ w ρ M u) (Q := blockAverage (s := s) β φ)
    (Q' := blockLift β φ) (b := b) (ofReal_ne_zero.2 hb.ne')
    ((isUnit_iff_isUnit_det _).1 (isUnit_chamberDirac p w ρ M hγ hρ hw hm u)) hF
  rw [hQ] at h
  rw [blockPenaltyDirac]
  exact h

/-- **[TP1] eq:term-free-block-determinant**: `det D^bl = b^{|B × s|} det 𝒟 / det T`. -/
theorem det_blockPenaltyDirac {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 ≤ b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (blockPenaltyDirac p w ρ M β φ γ u b) =
      (b : ℂ) ^ Fintype.card (B × s) * det (chamberDirac p γ w ρ M u) /
        det (chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ) := by
  have hQ := blockLift_mul_blockAverage (s := s) β φ
  have hF : IsUnit (chamberDirac p γ w ρ M u +
      (b : ℂ) • (blockLift β φ * blockAverage (s := s) β φ)).det := by
    rw [hQ, ← isUnit_iff_isUnit_det]
    exact isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hγ hρ hw hm hb u
  have h := det_coarse_eq (G := chamberDirac p γ w ρ M u) (Q := blockAverage (s := s) β φ)
    (Q' := blockLift β φ) (b := b) hF
  rw [hQ] at h
  rw [blockPenaltyDirac]
  exact h

/-- **[TP1] eq:term-twist-determinant-identity**: the ratio of two coarse determinants is the
ratio of the fine ones times the inverse ratio of the penalized ones. -/
theorem det_blockPenaltyDirac_div {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u u₀ : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (blockPenaltyDirac p w ρ M β φ γ u b) / det (blockPenaltyDirac p w ρ M β φ γ u₀ b) =
      det (chamberDirac p γ w ρ M u) / det (chamberDirac p γ w ρ M u₀) *
        (det (chamberDirac p γ w ρ M u₀ + (b : ℂ) • blockMean β φ) /
          det (chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ)) := by
  have hT : ∀ v, det (chamberDirac p γ w ρ M v + (b : ℂ) • blockMean β φ) ≠ 0 := fun v ↦
    ((isUnit_iff_isUnit_det _).1
      (isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hγ hρ hw hm hb.le v)).ne_zero
  have hb' : (b : ℂ) ^ Fintype.card (B × s) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hb.ne')
  rw [det_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb.le,
    det_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb.le]
  have h0 := det_chamberDirac_ne_zero p w ρ M hγ hρ hw hm u₀
  field_simp

/-! ### The doubled spins -/

omit [AddCommGroup X] [DecidableEq X] [Fintype s] [Fintype B] in
/-- **The block mean of the doubled spin** `s ⊕ s` is the block mean on each copy. -/
theorem reindex_blockMean_sum :
    reindex (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s)
        (blockMean (s := s ⊕ s) β φ) =
      fromBlocks (blockMean β φ) 0 0 (blockMean β φ) := by
  ext (⟨a, α⟩ | ⟨a, α⟩) (⟨c, α'⟩ | ⟨c, α'⟩) <;> simp [blockMean_apply]

omit [Fintype B] in
/-- **The penalized determinant is positive** for `γ_μ = diag(σ_μ, -σ_μ)`:
`det T = |det T_σ|²`, `T_σ = 𝒟_σ + b Π` invertible. -/
theorem det_chamberDirac_add_smul_blockMean_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 ≤ b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    0 < det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u +
      (b : ℂ) • blockMean (s := s ⊕ s) β φ) := by
  set e := Equiv.prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s
  set T := chamberDirac p σ w ρ M u + (b : ℂ) • blockMean (s := s) β φ
  have hTH : Tᴴ = (chamberDirac p σ w ρ M u)ᴴ + (b : ℂ) • blockMean (s := s) β φ := by
    rw [conjTranspose_add, conjTranspose_smul, (isHermitian_blockMean β φ).eq, star_def,
      conj_ofReal]
  have hre : reindex e e (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u +
      (b : ℂ) • blockMean (s := s ⊕ s) β φ) = fromBlocks T 0 0 Tᴴ := by
    have hlin : ∀ (A P : Matrix ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s))
        ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) ℂ) (c : ℂ),
        reindex e e (A + c • P) = reindex e e A + c • reindex e e P := fun A P c ↦ by
      ext i j
      simp
    rw [hTH, hlin, reindex_chamberDirac_fromBlocks_neg p w ρ M u hσ, reindex_blockMean_sum,
      fromBlocks_smul, fromBlocks_add]
    simp only [smul_zero, add_zero]
    rfl
  have hn : star T.det * T.det = (normSq T.det : ℂ) := by
    rw [normSq_eq_conj_mul_self]
    rfl
  rw [← det_reindex_self e, hre, det_fromBlocks_zero₂₁, det_conjTranspose, mul_comm, hn]
  exact zero_lt_real.2 (normSq_pos.2 ((isUnit_iff_isUnit_det _).1
    (isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hσ hρ hw hm hb u)).ne_zero)

/-- **The coarse determinant is positive** for `γ_μ = diag(σ_μ, -σ_μ)` ([TP1] Proposition 4.2). -/
theorem det_blockPenaltyDirac_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    0 < det (blockPenaltyDirac p w ρ M β φ (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) u b) := by
  have hγ : ∀ μ, (fromBlocks (σ μ) 0 0 (-σ μ)).IsHermitian := fun μ ↦
    (hσ μ).fromBlocks (by simp) (hσ μ).neg
  rw [det_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb.le,
    det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M u hσ]
  set t := det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u +
    (b : ℂ) • blockMean (s := s ⊕ s) β φ)
  have h : 0 < t := det_chamberDirac_add_smul_blockMean_pos p w ρ M β φ hσ hρ hw hm hb.le u
  have hte : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [← (lt_def.1 h).2])
  have ht : 0 < t.re := by simpa using (lt_def.1 h).1
  rw [hte, ← ofReal_pow, ← ofReal_mul, ← ofReal_div]
  exact zero_lt_real.2 (div_pos (mul_pos (pow_pos hb _) (normSq_pos.2
    (det_chamberDirac_ne_zero p w ρ M hσ hρ hw hm u))) ht)

end AffineSignedPerm
