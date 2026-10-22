/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Model.ChamberDirac.FreeResponse

/-!
# The free twisted chamber determinant as a product of symbol determinants

[TP1] §4, proof of Proposition 4.1 (`prop:term-free-pressure`), eq:term-free-product: on the
torus `(ℤ/M)^(n+1)` with a constant link field `e^{iφ}` (`constantLink`; the twist `qH_θ` and the
antiperiodic boundary character are such a field up to gauge), the Bloch transform
(`blochMatrix`, `blochMatrix_mulVec`: `(U f)(P) = f̂_P`) conjugates the chamber operator to the
block diagonal of the free symbols at the momenta `φ + 2πP/M` (`blochCoeff_chamberDirac_mulVec`),
and is injective by Parseval. Hence

  `det 𝒟[e^{iφ}] = ∏_P det 𝒟(φ + 2πP/M)` (`det_chamberDirac_constantLink_eq_prod`).

For the doubled spins `γ_μ = diag(σ_μ, -σ_μ)` and positive lattice mass every factor is positive
(`det_chamberDirac_fromBlocks_neg_pos`), so the logarithm is the sum of the logarithms of the
symbol determinants over the momentum grid (`log_det_chamberDirac_constantLink_eq_sum`), the
Riemann sum of `log 𝔡_m` whose `w = 0` aliasing term is `M^(n+1) p⁰_ch(m)`.

The error bound `|log det (D^ch[qH_θ] + m) - n³ p⁰_ch(m)| ≤ ε₅(mn)` of [TP1] Proposition 4.1
(the Fourier decay of `log 𝔡_m` in its light and heavy parts) is not proved here.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, Proposition 4.1 and eq:term-free-product.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Complex
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n M : ℕ} [NeZero M] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The Bloch matrix** `U`: the row `(P, a)` takes the Bloch coefficient `f̂_P(a)`. -/
def blochMatrix : Matrix ((Fin (n + 1) → ZMod M) × ((Unit × SignedPerm (Fin (n + 1))) × s))
    (((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  of fun a b ↦ if b.1.2 = a.2.1.2 ∧ b.2 = a.2.2 then star (ZMod.torusChar M a.1 b.1.1) else 0

theorem blochMatrix_mulVec (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (P : Fin (n + 1) → ZMod M) (a : (Unit × SignedPerm (Fin (n + 1))) × s) :
    (blochMatrix *ᵥ f) (P, a) = blochCoeff P f a := by
  simp only [mulVec, dotProduct, blochMatrix, of_apply, blochCoeff, ite_mul, zero_mul,
    Fintype.sum_prod_type, ite_and]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single a.1.2 (fun g _ hg ↦ by simp [hg]) (by simp)]
  simp

theorem injective_blochMatrix_mulVec :
    Injective (blochMatrix (n := n) (M := M) (s := s)).mulVec := by
  intro f f' h
  have h0 : ∀ P a, blochCoeff P (f - f') a = 0 := fun P a ↦ by
    rw [← blochMatrix_mulVec, mulVec_sub, h, sub_self, Pi.zero_apply]
  have hP := sum_sum_norm_blochCoeff_sq (f - f')
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at hP
  have hM : (0 : ℝ) < (M : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 (NeZero.pos M)) _
  have hS : ∑ a, ‖(f - f') a‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 hP.symm with h1 | h1
    · exact absurd h1 hM.ne'
    · exact h1
  funext a
  have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ by positivity).1 hS a (mem_univ a)
  simpa [sub_eq_zero] using this

/-- **[TP1] eq:term-free-product**: the chamber determinant of a constant link field on the torus
is the product over the momentum grid of the determinants of the free symbols. -/
theorem det_chamberDirac_constantLink_eq_prod
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M' : ℝ) (φ : Fin (n + 1) → ℝ) :
    det (chamberDirac p γ w ρ M' (constantLink φ)) =
      ∏ P : Fin (n + 1) → ZMod M, det (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M'
        (constantLink (blochMomentum φ P))) := by
  set D := chamberDirac p γ w ρ M' (constantLink φ)
  set Dp : (Fin (n + 1) → ZMod M) → Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ := fun P ↦
    chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M' (constantLink (blochMomentum φ P))
  let e : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s ≃
      (Fin (n + 1) → ZMod M) × ((Unit × SignedPerm (Fin (n + 1))) × s) :=
    { toFun := fun b ↦ (b.1.1, (((), b.1.2), b.2))
      invFun := fun a ↦ ((a.1, a.2.1.2), a.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  set Dbl := reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal Dp)
  set U := (blochMatrix (n := n) (M := M) (s := s)).submatrix id e.symm
  have hDbl : ∀ (g : (Fin (n + 1) → ZMod M) × ((Unit × SignedPerm (Fin (n + 1))) × s) → ℂ) P a,
      (Dbl *ᵥ g) (P, a) = (Dp P *ᵥ fun a' ↦ g (P, a')) a := fun g P a ↦ by
    have hE : ∀ P' a', Dbl (P, a) (P', a') * g (P', a') =
        if P = P' then Dp P a a' * g (P', a') else 0 := fun P' a' ↦ by
      simp only [Dbl, reindex_apply, submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, blockDiagonal_apply, ite_mul, zero_mul]
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [hE]
    rw [sum_eq_single P (fun P' _ hP' ↦ sum_eq_zero fun a' _ ↦ by simp [Ne.symm hP'])
      (by simp)]
    simp
  have hU : ∀ v, U *ᵥ v = blochMatrix *ᵥ (v ∘ e) := fun v ↦ by
    simp only [U, submatrix_mulVec_equiv, Equiv.symm_symm]
    rfl
  have hcomm : U * reindex e e D = Dbl * U := by
    refine (toLin' : Matrix _ _ ℂ ≃ₗ[ℂ] _).injective (LinearMap.ext fun v ↦ ?_)
    simp only [toLin'_apply, ← mulVec_mulVec]
    funext ⟨P, a⟩
    rw [hU, hDbl, blochMatrix_mulVec]
    have h1 : (reindex e e D *ᵥ v) ∘ e = D *ᵥ (v ∘ e) := by
      rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm]
      rfl
    rw [h1, blochCoeff_chamberDirac_mulVec hp]
    congr 1
    funext a'
    rw [hU, blochMatrix_mulVec]
  have hUdet : U.det ≠ 0 := by
    have hinj : Injective U.mulVec := fun v v' h ↦ by
      rw [hU, hU] at h
      have := injective_blochMatrix_mulVec h
      funext b
      simpa using congrFun this (e.symm b)
    exact (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det U).1
      (mulVec_injective_iff_isUnit.1 hinj)))
  have hdet := congrArg det hcomm
  rw [det_mul, det_mul, mul_comm (det Dbl), det_reindex_self] at hdet
  have hD : det D = det Dbl := mul_left_cancel₀ hUdet hdet
  rw [hD, det_reindex_self, det_blockDiagonal]

/-- **The symbol determinants are positive** ([TP1] §4.1): for the doubled spins and positive
lattice mass, `det 𝒟 = |det 𝒟_σ|² > 0` for every `U(1)` link field. -/
theorem det_chamberDirac_fromBlocks_neg_pos {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X) {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin (n + 2) → ℝ} {ρ M' : ℝ} (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 < M' - ρ / 2 * ∑ i, w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    0 < det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M' u) := by
  rw [det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M' u hσ]
  exact zero_lt_real.2 (normSq_pos.2 (det_chamberDirac_ne_zero p w ρ M' hσ hρ hw hm u))

/-- **The logarithm of the free twisted determinant is a Riemann sum** of the logarithms of the
symbol determinants over the momentum grid `φ + 2πP/M` (doubled spins, positive lattice mass). -/
theorem log_det_chamberDirac_constantLink_eq_sum
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin (n + 2) → ℝ}
    {ρ M' : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < M' - ρ / 2 * ∑ i, w i)
    (φ : Fin (n + 1) → ℝ) :
    Real.log (det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M'
        (constantLink φ))).re =
      ∑ P : Fin (n + 1) → ZMod M, Real.log (det (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit)
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M' (constantLink (blochMomentum φ P)))).re := by
  have hpos := fun P : Fin (n + 1) → ZMod M ↦
    det_chamberDirac_fromBlocks_neg_pos (0 : (Fin (n + 1) → ℤ) →+ Unit) hσ
    hρ hw hm (constantLink (blochMomentum φ P))
  have hre : ∀ z : ℂ, 0 < z → z = (z.re : ℂ) := fun z hz ↦
    Complex.ext (by simp) (by simp [← (lt_def.1 hz).2])
  rw [det_chamberDirac_constantLink_eq_prod hp, prod_congr rfl fun P _ ↦ hre _ (hpos P),
    ← ofReal_prod, ofReal_re, Real.log_prod fun P _ ↦ (pos_iff.1 (hpos P)).1.ne']

end AffineSignedPerm
