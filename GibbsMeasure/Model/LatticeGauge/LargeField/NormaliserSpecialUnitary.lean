/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIsStepChart
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryLog
public import GibbsMeasure.Mathlib.Algebra.Order.Field.MulDivAddOne

/-!
# The normaliser of a special unitary field near the flat field

T. Bałaban, CMP 98 (1985) 17, (62)/(105) with the mean over the contour family of CMP 109 p. 252
in place of the single contour `Γ_{y,x}` (the carrier's reading); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. Piece 1 of O3 (review
RV95, Ruling 6): on `SU(n)` fields near the flat field the normalising factors `exp (± ν)` are
special unitary, so the normalised member `exp (-ν(c₋)) 𝓐 (exp (i Z)) c exp (ν(c₊))` of CMP 98
(63), (89) is special unitary there.

* `coe_pathHolonomy_expField_mem_specialUnitaryGroup` — the transports of `exp (i Z)`, `Z`
  Hermitian traceless, are special unitary.
* `star_contourAverage_eq_neg`, `map_contourAverage_eq_zero` — the contour average (real weights)
  of skew-adjoint values is skew-adjoint; of values in the kernel of a `ℂ`-linear form, in the
  kernel.
* `exists_relativeLogAverageUnits_one_expField_star_eq_neg` — **the normaliser is skew-Hermitian
  and traceless**: there is `s > 0`, independent of the torus, such that for `Z` Hermitian
  traceless with `‖Z l‖ ≤ s` at every link, `ν = relativeLogAverageUnits … 1 (exp (i Z)) y` has
  `ν⋆ = -ν` and `tr ν = 0` at every site `y`, so `exp (± ν) ∈ SU(n)`
  (`Matrix.exp_mem_specialUnitaryGroup_of_star_eq_neg`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Contour

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ}

/-- **The contour average of skew-adjoint values is skew-adjoint** (its weights are real). -/
theorem star_contourAverage_eq_neg {F : (ι → ℤ) → Finset (List (ι × Bool))}
    {f : (ι → ℤ) → List (ι × Bool) → A}
    (hf : ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m, star (f m Γ) = -f m Γ) :
    star (contourAverage F L f) = -contourAverage F L f := by
  unfold contourAverage
  rw [star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [star_smul, star_trivial, star_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [star_smul, star_trivial, hf m hm Γ hΓ, smul_neg]

/-- **The contour average of values in the kernel of a `ℂ`-linear form is in the kernel** (its
weights are real). -/
theorem map_contourAverage_eq_zero {F : (ι → ℤ) → Finset (List (ι × Bool))}
    {f : (ι → ℤ) → List (ι × Bool) → A} (φ : A →ₗ[ℂ] ℂ)
    (hf : ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m, φ (f m Γ) = 0) : φ (contourAverage F L f) = 0 := by
  unfold contourAverage
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [LinearMap.map_smul_of_tower, map_sum, Finset.sum_eq_zero fun Γ hΓ ↦ ?_, smul_zero]
  rw [LinearMap.map_smul_of_tower, hf m hm Γ hΓ, smul_zero]

end Contour

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- **The transports of a special unitary field are special unitary**: for `Z` Hermitian and
traceless, the transport of `exp (i Z)` along any path lies in `SU(n)`. -/
theorem coe_pathHolonomy_expField_mem_specialUnitaryGroup {X : Type*} [AddCommGroup X]
    (e : ι → X) {Z : LatticeLink X ι → Matrix n n ℂ} (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n (LatticeLink X ι)) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField Z) x w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
      Matrix.specialUnitaryGroup n ℂ := by
  have hφ : expField Z = (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary) ∘
      specialUnitaryField Z hZ htr := by
    funext l
    refine Units.ext ?_
    rw [coe_expField, Function.comp_apply, MonoidHom.comp_apply, Unitary.val_toUnits_apply,
      Matrix.specialUnitaryGroup.coe_toUnitary, coe_specialUnitaryField]
  rw [hφ, ← map_pathHolonomy, MonoidHom.comp_apply, Unitary.val_toUnits_apply,
    Matrix.specialUnitaryGroup.coe_toUnitary]
  exact (pathHolonomy e (specialUnitaryField Z hZ htr) x w).2

variable {L : ℕ}

/-- **The normaliser of a special unitary field near the flat field is skew-Hermitian and
traceless** (piece 1 of O3; CMP 98 (62)/(105) with the mean over the contour family of CMP 109
p. 252, the carrier's reading; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed): there is `s > 0`, depending on `d`, `L` and `n` only (not on the
torus), such that for every torus `(ℤ/LM)^d`, every Hermitian traceless field `Z` with
`‖Z l‖ ≤ s` at every link and every site `y`, `ν = relativeLogAverageUnits … 1 (exp (i Z)) y`
has `ν⋆ = -ν` and `tr ν = 0`. A contour of `contourFamily m`, `m` an offset of the block, has at
most `d L` links, so its transport is within `e^{d L s} - 1` of `1`, where the local logarithm of
`SU(n)` is skew-Hermitian and traceless; the contour average has real weights. -/
theorem exists_relativeLogAverageUnits_one_expField_star_eq_neg :
    ∃ s > 0, ∀ (M : ℕ) (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ), fieldStar Z = Z →
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι) → (∀ l, ‖Z l‖ ≤ s) →
      ∀ y : ι → ZMod (L * M),
        star (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField Z) y) =
            -relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField Z) y ∧
          (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField Z) y).trace =
            0 := by
  obtain ⟨δ, hδ, hlog⟩ := Matrix.exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup (n := n)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Fintype.card ι * L := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hl0 : 0 < Real.log (1 + δ / 2) := Real.log_pos (by linarith)
  have hs0 : 0 < Real.log (1 + δ / 2) / (k + 1) := div_pos hl0 (by linarith)
  refine ⟨Real.log (1 + δ / 2) / (k + 1), hs0, fun M Z hZ htr hZs y ↦ ?_⟩
  have hterm : ∀ m ∈ blockOffsets L, ∀ Γ ∈ contourFamily m,
      star (localLog ℂ (Matrix n n ℂ) ((pathHolonomy (Pi.single · 1) (expField Z) y Γ *
          (pathHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ)
            y Γ)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        -localLog ℂ (Matrix n n ℂ) ((pathHolonomy (Pi.single · 1) (expField Z) y Γ *
          (pathHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ)
            y Γ)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∧
      (localLog ℂ (Matrix n n ℂ) ((pathHolonomy (Pi.single · 1) (expField Z) y Γ *
          (pathHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ)
            y Γ)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).trace = 0 := by
    intro m hm Γ hΓ
    rw [pathHolonomy_one, inv_one, mul_one]
    have hlen : (Γ.length : ℝ) ≤ k := by
      rw [hk, length_of_mem_contourFamily hΓ]
      have h1 : ∀ μ ∈ (univ : Finset ι), (m μ).natAbs ≤ L := fun μ _ ↦ by
        have hm' := mem_blockOffsets.1 hm μ
        have hL2 : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
        have h2 : |m μ| ≤ (L : ℤ) := abs_le.2 ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
        have h3 : ((m μ).natAbs : ℤ) ≤ L := by rw [Int.natCast_natAbs]; exact h2
        exact_mod_cast h3
      have h4 := Finset.sum_le_card_nsmul (univ : Finset ι) (fun μ ↦ (m μ).natAbs) L h1
      rw [smul_eq_mul, card_univ] at h4
      exact_mod_cast h4
    have hnear : ‖((pathHolonomy (Pi.single · 1) (expField Z) y Γ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ < δ := by
      refine (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) Z y Γ hZs).trans_lt ?_
      have h1 : (Γ.length : ℝ) * (Real.log (1 + δ / 2) / (k + 1)) ≤ Real.log (1 + δ / 2) :=
        (mul_le_mul_of_nonneg_right hlen hs0.le).trans (mul_div_add_one_lt_self hk0 hl0).le
      have h2 := Real.exp_le_exp.2 h1
      rw [Real.exp_log (by linarith)] at h2
      linarith
    obtain ⟨h1, h2, -⟩ :=
      hlog _ (coe_pathHolonomy_expField_mem_specialUnitaryGroup _ hZ htr y Γ) hnear
    exact ⟨h1, h2⟩
  refine ⟨star_contourAverage_eq_neg fun m hm Γ hΓ ↦ (hterm m hm Γ hΓ).1, ?_⟩
  change Matrix.traceLinearMap n ℂ ℂ _ = 0
  exact map_contourAverage_eq_zero _ fun m hm Γ hΓ ↦ (hterm m hm Γ hΓ).2

end SpecialUnitary

end LatticeGauge
