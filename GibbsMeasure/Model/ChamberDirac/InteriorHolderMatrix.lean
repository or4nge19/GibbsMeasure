/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedRowNorm
public import GibbsMeasure.Model.ChamberDirac.InteriorHolder
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# Hölder row bounds from a bounded Dirac source

Interior regularity applies to rectangular matrices on any finite quotient. Testing a row
against its conjugate phases turns component estimates into row sums without a volume factor.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace AffineSignedPerm

/-- A matrix and its constant-connection Dirac source control every covariant Hölder row.
Neither the column type nor the pair type enters the constant. -/
theorem exists_sum_norm_holderQuotient_mul_le_of_source
    {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ α : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C ≥ 0, ∀ {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
      (p : (Fin 3 → ℤ) →+ X) (φ : Fin 3 → ℝ) (m : ℝ), 0 ≤ m → m ≤ 1 →
      ∀ (ℓ : ℕ), 0 < ℓ → ∀ {ι : Type*} [Fintype ι]
      (A : Matrix ((X × SignedPerm (Fin 3)) × s) ι ℂ) (H S : ℝ),
      0 ≤ H → 0 ≤ S → (∀ i, ∑ j, ‖A i j‖ ≤ S) →
      (∀ i, ∑ j, ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i)
        (constantLink φ) * A) i j‖ ≤ H) →
      ∀ {Q : Type*} (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (q : Q × s),
      ∑ j, ‖(holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / ℓ) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, φ ν * ((snd q).1 ν - (fst q).1 ν)) : ℂ)) * A) q j‖ ≤
          C * (ℓ * H + S) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_sub_le_holder_constant_mul_comp_of_bounded
    γ w ρ hγ hγγ hw hρ hw0 hα0 hα1
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ p φ m hm hm1 ℓ hℓ ι _ A H S hH hS hA hDA Q fst snd q
  let d := fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (ℓ : ℝ)) ^ α
  let δ := holderQuotient (s := s)
    (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2)) d
    (fun q ↦ (Circle.exp (∑ ν, φ ν * ((snd q).1 ν - (fst q).1 ν)) : ℂ))
  let R := δ * A
  let f := fun j ↦ starRingEnd ℂ (R q j) / (‖R q j‖ : ℂ)
  have hf (j) : ‖f j‖ ≤ 1 := by
    simp only [f, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have htest {B : Matrix ((X × SignedPerm (Fin 3)) × s) ι ℂ} {K : ℝ}
      (hB : ∀ i, ∑ j, ‖B i j‖ ≤ K) (i) : ‖(B *ᵥ f) i‖ ≤ K := by
    calc
      _ ≤ ∑ j, ‖B i j‖ * ‖f j‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ j, ‖B i j‖ := sum_le_sum fun j _ ↦
        mul_le_of_le_one_right (norm_nonneg _) (hf j)
      _ ≤ K := hB i
  have hi := hbound p φ m hm hm1 ℓ hℓ (A *ᵥ f) H S hH hS (htest hA)
    (fun i ↦ by rw [mulVec_mulVec]; exact htest hDA i) (fst q.1) (snd q.1) q.2
  have hd : 0 < d q.1 := Real.rpow_pos_of_pos
    (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by exact_mod_cast hℓ)) _
  have hquot : ‖(δ *ᵥ (A *ᵥ f)) q‖ ≤ C * (ℓ * H + S) := by
    rw [holderQuotient_mulVec_apply, norm_div, RCLike.norm_ofReal, abs_of_pos hd,
      div_le_iff₀ hd]
    exact hi.trans_eq (by dsimp only [d]; ring)
  have heq : (R *ᵥ f) q = ((∑ j, ‖R q j‖ : ℝ) : ℂ) := by
    rw [mulVec, dotProduct, Complex.ofReal_sum]
    exact sum_congr rfl fun j _ ↦ mul_conj_div_norm (R q j)
  rw [mulVec_mulVec] at hquot
  change ‖(R *ᵥ f) q‖ ≤ _ at hquot
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)] at hquot
  exact hquot

end AffineSignedPerm
