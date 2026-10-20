/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Semilinear
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Berezin integration under semilinear substitutions and reversal

A semilinear substitution transforms the top coefficient by its scalar homomorphism and the
determinant of its generator images. Grade reversal contributes the sign of reversal of the
ordered top monomial. Together these formulas determine the normalization of an antilinear
fermionic reflection from its action on generators.
-/

@[expose] public section

open Module Set.powersetCard

namespace ExteriorAlgebra

variable {R S M N I : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [Fintype I] [LinearOrder I]

/-- Semilinear change of generators in a Berezin integral. -/
theorem berezin_mapSemilinear (b : Basis I R M) (b' : Basis I S N)
    {σ : R →+* S} (f : M →ₛₗ[σ] N) (x : ExteriorAlgebra R M) :
    berezin b' (mapSemilinear f x) = b'.det (f ∘ b) * σ (berezin b x) := by
  classical
  have hb (s : Finset I) :
      berezin b' (mapSemilinear f (b.ExteriorAlgebra s)) =
        b'.det (f ∘ b) * σ (berezin b (b.ExteriorAlgebra s)) := by
    by_cases hs : s = Finset.univ
    · subst hs
      rw [berezin_basis_univ, map_one, mul_one,
        basis_univ_eq_ιMulti b (monoEquivOfFin I rfl), mapSemilinear_ιMulti,
        ← Function.comp_assoc, berezin_ιMulti_comp]
    · rw [berezin_basis_of_ne b hs, map_zero, mul_zero]
      apply berezin_eq_zero_of_mem_exteriorPower b' (n := s.card)
      · rw [basis_apply_ofCard b rfl, ιMulti_family, mapSemilinear_ιMulti]
        exact ιMulti_range S _ ⟨_, rfl⟩
      · exact fun h ↦ hs (Finset.eq_univ_of_card s h)
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
  simp only [map_sum, mapSemilinear_smul, map_smul, smul_eq_mul, hb]
  conv_rhs => rw [← b.ExteriorAlgebra.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Reversal of an exterior monomial contributes one sign for each pair of generators. -/
theorem reverse_ιMulti {n : ℕ} (v : Fin n → M) :
    CliffordAlgebra.reverse (ιMulti R n v) = (-1 : R) ^ n.choose 2 • ιMulti R n v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := ιMulti_mul_ιMulti_anticomm (R := R) (Matrix.vecTail v) ![v 0]
    have hc' : ιMulti R n (Matrix.vecTail v) * ι R (v 0) =
        (-1 : R) ^ n • (ι R (v 0) * ιMulti R n (Matrix.vecTail v)) := by
      simpa [Units.smul_def, ← Int.cast_smul_eq_zsmul R] using hc
    rw [ιMulti_succ_apply, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
      ih, smul_mul_assoc, hc', smul_smul, ← pow_add]
    congr 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Grade reversal changes the Berezin integral by the sign of the top-degree reversal. -/
theorem berezin_reverse (b : Basis I R M) (x : ExteriorAlgebra R M) :
    berezin b (CliffordAlgebra.reverse x) =
      (-1 : R) ^ (Fintype.card I).choose 2 * berezin b x := by
  have key : berezin b ∘ₗ CliffordAlgebra.reverse =
      (-1 : R) ^ (Fintype.card I).choose 2 • berezin b := by
    refine b.ExteriorAlgebra.ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [basis_apply_ofCard b rfl, ιMulti_family, reverse_ιMulti, map_smul, smul_eq_mul]
    by_cases hs : s = Finset.univ
    · subst hs
      simp
    · rw [berezin_eq_zero_of_mem_exteriorPower b (ιMulti_range R _ ⟨_, rfl⟩)
        (fun h ↦ hs (Finset.eq_univ_of_card s h))]
      simp
  exact congrArg (· x) key

/-- The coefficient formula for a semilinear substitution followed by product reversal. -/
theorem berezin_reverse_mapSemilinear (b : Basis I R M) (b' : Basis I S N)
    {σ : R →+* S} (f : M →ₛₗ[σ] N) (x : ExteriorAlgebra R M) :
    berezin b' (CliffordAlgebra.reverse (mapSemilinear f x)) =
      (-1 : S) ^ (Fintype.card I).choose 2 * b'.det (f ∘ b) * σ (berezin b x) := by
  rw [berezin_reverse, berezin_mapSemilinear, mul_assoc]

end ExteriorAlgebra
