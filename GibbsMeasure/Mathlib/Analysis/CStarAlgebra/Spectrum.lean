/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Norms of conjugates by units: lower bounds from the spectrum

Conjugation by a unit preserves the spectrum (`spectrum.units_conjugate`), and the norm dominates
the spectrum (`spectrum.norm_le_norm_of_mem`). Hence the norm of `u a u⁻¹` is bounded BELOW
along the whole orbit of `a` under the units: by every point of the spectrum of `a`, and, for a
normal element of a C⋆-algebra, by `‖a‖` itself (the spectral radius of a normal element is its
norm, `IsStarNormal.spectralRadius_eq_nnnorm`). The upper bounds `‖u a u⁻¹‖ ≤ ‖u‖ ‖a‖ ‖u⁻¹‖`
need no spectrum.

## Main statements

* `spectrum.norm_le_norm_units_conj`: `‖k‖ ≤ ‖u a u⁻¹‖` for `k ∈ σ a`.
* `spectrum.norm_sub_le_norm_units_conj_add`: in a nontrivial complex Banach algebra,
  `‖c - c'‖ ≤ ‖u (a - c) u⁻¹‖ + ‖u' (a - c') u'⁻¹‖` for all units `u`, `u'`.
* `IsStarNormal.norm_le_norm_units_conj`: `‖a‖ ≤ ‖u a u⁻¹‖` for a normal element of a
  C⋆-algebra and every unit `u`.
* `Unitary.norm_sub_one_le_norm_units_conj`: `‖w - 1‖ ≤ ‖u (w - 1) u⁻¹‖` for a unitary `w`.
* `Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two`: on at least two coordinates there is
  `w ∈ SU(n)` with `‖w - 1‖ = 2` in the `L²` operator norm (`-1` on two coordinates).
* `Matrix.neg_one_mem_specialUnitaryGroup_of_even`: `-1 ∈ SU(n)` on an even number of coordinates.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace spectrum

section Normed

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  [NormOneClass A]

/-- **The spectrum bounds the norm of every conjugate**: `‖k‖ ≤ ‖u a u⁻¹‖` for `k ∈ σ a` and
every unit `u`. -/
theorem norm_le_norm_units_conj {a : A} {k : 𝕜} (hk : k ∈ spectrum 𝕜 a) (u : Aˣ) :
    ‖k‖ ≤ ‖(u : A) * a * ((u⁻¹ : Aˣ) : A)‖ :=
  norm_le_norm_of_mem (by rwa [units_conjugate])

end Normed

section Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
  [Nontrivial A]

/-- **Two shifts of one element on two orbits**: in a nontrivial complex Banach algebra,
`‖c - c'‖ ≤ ‖u (a - c) u⁻¹‖ + ‖u' (a - c') u'⁻¹‖` for all units `u`, `u'` (a point `k` of the
nonempty spectrum of `a` gives `‖k - c‖` and `‖k - c'‖` below the two norms). -/
theorem norm_sub_le_norm_units_conj_add (a : A) (c c' : ℂ) (u u' : Aˣ) :
    ‖c - c'‖ ≤ ‖(u : A) * (a - algebraMap ℂ A c) * ((u⁻¹ : Aˣ) : A)‖ +
      ‖(u' : A) * (a - algebraMap ℂ A c') * ((u'⁻¹ : Aˣ) : A)‖ := by
  obtain ⟨k, hk⟩ := spectrum.nonempty a
  have h₁ : k - c ∈ spectrum ℂ (a - algebraMap ℂ A c) := by
    rw [← sub_singleton_eq]
    exact Set.sub_mem_sub hk (Set.mem_singleton c)
  have h₂ : k - c' ∈ spectrum ℂ (a - algebraMap ℂ A c') := by
    rw [← sub_singleton_eq]
    exact Set.sub_mem_sub hk (Set.mem_singleton c')
  calc ‖c - c'‖ ≤ ‖c - k‖ + ‖k - c'‖ := norm_sub_le_norm_sub_add_norm_sub c k c'
    _ = ‖k - c‖ + ‖k - c'‖ := by rw [norm_sub_rev c k]
    _ ≤ _ := add_le_add (norm_le_norm_units_conj h₁ u) (norm_le_norm_units_conj h₂ u')

end Complex

end spectrum

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- **The norm of a normal element is bounded by the norm of each conjugate**: `‖a‖ ≤ ‖u a u⁻¹‖`
for `a` normal and every unit `u` (the spectral radius of `a` is `‖a‖` and is invariant under
conjugation, and the spectral radius of `u a u⁻¹` is at most its norm). -/
theorem IsStarNormal.norm_le_norm_units_conj (a : A) [IsStarNormal a] (u : Aˣ) :
    ‖a‖ ≤ ‖(u : A) * a * ((u⁻¹ : Aˣ) : A)‖ := by
  have hq : quasispectrum ℂ ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = quasispectrum ℂ a := by
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
      spectrum.units_conjugate]
  have h : spectralRadius ℂ a ≤ ‖(u : A) * a * ((u⁻¹ : Aˣ) : A)‖₊ := by
    have h' := spectralRadius_le_nnNorm (𝕜 := ℂ) ((u : A) * a * ((u⁻¹ : Aˣ) : A))
    unfold spectralRadius at h' ⊢
    rwa [hq] at h'
  rw [spectralRadius_eq_nnNorm] at h
  exact_mod_cast ENNReal.coe_le_coe.1 h

/-- **A unitary stays at least as far from `1` on its orbit under the units**:
`‖w - 1‖ ≤ ‖u (w - 1) u⁻¹‖` for `w` unitary and every unit `u` (`1 - w` is normal). -/
theorem Unitary.norm_sub_one_le_norm_units_conj {w : A} (hw : w ∈ unitary A) (u : Aˣ) :
    ‖w - 1‖ ≤ ‖(u : A) * (w - 1) * ((u⁻¹ : Aˣ) : A)‖ := by
  have : IsStarNormal w := isStarNormal_of_mem_unitary hw
  have h := IsStarNormal.norm_le_norm_units_conj (1 - w) u
  rw [← neg_sub w 1, mul_neg, neg_mul] at h
  simpa only [norm_neg] using h

end CStar

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **An element of `SU(n)` at distance `2` from `1`** in the `L²` operator norm, on at least two
coordinates: the diagonal matrix with `-1` at two coordinates `i ≠ j` and `1` elsewhere
(`‖w - 1‖ ≤ ‖w‖ + ‖1‖ = 2`, and `-2` is in the spectrum of `w - 1`). -/
theorem exists_mem_specialUnitaryGroup_norm_sub_one_eq_two [Nontrivial n] :
    ∃ w ∈ specialUnitaryGroup n ℂ, ‖w - 1‖ = 2 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨d, hd⟩ : ∃ d : n → ℂ,
      d = fun k ↦ (if k = i then -1 else 1) * (if k = j then -1 else 1) := ⟨_, rfl⟩
  have hdk : ∀ k, d k = -1 ∨ d k = 1 := fun k ↦ by
    rw [hd]
    by_cases hi : k = i
    · left
      simp [hi, hij]
    · by_cases hj : k = j
      · left
        simp [hj, hij.symm]
      · right
        simp [hi, hj]
  have hdd : ∀ k, star (d k) * d k = 1 := fun k ↦ by
    rcases hdk k with h | h <;> simp [h]
  have hu : diagonal d ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hdd)
  have hdet : (diagonal d).det = 1 := by
    rw [det_diagonal, hd, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  have hw : diagonal d ∈ specialUnitaryGroup n ℂ := mem_specialUnitaryGroup_iff.2 ⟨hu, hdet⟩
  refine ⟨diagonal d, hw, le_antisymm ?_ ?_⟩
  · calc ‖diagonal d - 1‖ ≤ ‖diagonal d‖ + ‖(1 : Matrix n n ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [CStarRing.norm_of_mem_unitary hu, norm_one]; norm_num
  · have hk : (-2 : ℂ) ∈ spectrum ℂ (diagonal d - 1) := by
      rw [spectrum.mem_iff, isUnit_iff_isUnit_det, algebraMap_eq_diagonal, ← diagonal_one,
        diagonal_sub, diagonal_sub, det_diagonal, isUnit_iff_ne_zero, not_not]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      norm_num [hd, hij]
    have h := spectrum.norm_le_norm_of_mem hk
    rwa [norm_neg, Complex.norm_ofNat] at h

/-- **`-1` lies in `SU(n)` on an even number of coordinates** (the witness of the hypothesis
`w = -1`; for `n = Fin 2` it is the centre element `-1` of `SU(2)`, with `‖-1 - 1‖ = 2`). -/
theorem neg_one_mem_specialUnitaryGroup_of_even (h : Even (Fintype.card n)) :
    (-1 : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    simp
  · rw [det_neg, det_one, mul_one, h.neg_one_pow]

end Matrix
