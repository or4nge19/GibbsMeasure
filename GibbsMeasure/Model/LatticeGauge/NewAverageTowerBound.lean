/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliserBound

/-!
# The root averages through the new averages and the normaliser: CMP 98 (159)–(163)

Said first: a READING of the print's operators at the carrier's objects (the new averages and
their normaliser over the block average (0.4) of CMP 109, CMP 98 (89)–(91)), every bound asked
on ALL links of a level (the print: on `B^j(Λ_j)`), unitary fields, any background and any
contour choice. The per-level bounds on the new averages of the finer levels, which the print
takes from (161), are PREMISES on numbers here; the last statement is a REDUCTION to them.

T. Bałaban, CMP 98 (1985), 17, p. 42: "(159) `Ū^k_b (Ū^k_0)_b^{-1} = (Ũ′)^k_b =
v_k(b₋) (\bar{\bar U}′^k)_b R̄^k_{0,b} v_k^{-1}(b₊)`", "(160) `v_k(x)` = the product of the contour
averages of the new averages of the levels below `k`", "(162)" the contour average of the
logarithms of one level at most `O(1) α₁ L^{j+1} η`, "(163) `|v_k(x) - 1| < O(1) α₁ Σ_j L^{j+1} η`".
On the carrier (159)–(160) is `towerNewAverage_eq_gaugeTransform` with `v_k = towerNewNormalizer`.

* `norm_stepNewGauge_le_of_norm_sub_le` — (162) for one step: the exponent `θ` of the correction
  at `z` is at most `(1 + ε) ℓ α` when the field is within `α` of the background on the links of
  the contours (of length at most `ℓ`) from the centre of the block of `z`.
* `norm_towerNewNormalizer_sub_one_le_of_newAverage` — (162) along the tower and (163): if the new
  average of every level `m ∈ (i, K]` is within `α m` of the root average of the background on
  every link, the normaliser of level `i` is within `Σ_{i ≤ m < K} (1 + ε) ℓ α (m + 1)` of `1`.
* `norm_levelFieldN_sub_le_towerNewNormalizer` — (159) in norm, on every link of every level.
* `norm_levelFieldN_sub_le_of_newAverage` — a REDUCTION to the per-level bounds (the print's (161)):
  the root average of level `i` within `α i + 2 Σ_{i ≤ m < K} (1 + ε) ℓ α (m + 1)` of the root
  average of the background.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: one step, on unitary fields, for any contour choice and any background; the
bound asked on the links of the contours from the centre of the block of `z`.

**CMP 98 (162) for one step** (p. 42): if the contours have length at most `ℓ`, the field `V` is
within `α` of the background `V₀` on their links, and `‖log a‖ ≤ (1 + ε) ‖a - 1‖` for
`‖a - 1‖ < δ` with `ℓ α < δ`, then the exponent of the correction of the new average at `z`
(`stepNewGauge`, the self-adjoint part of `-i` times the (105) average of the relative logarithms)
is at most `(1 + ε) ℓ α`. -/
theorem norm_stepNewGauge_le_of_norm_sub_le (F : (ι → ℤ) → Finset (List (ι × Bool))) {L : ℕ}
    [NeZero L] (hF : IsContourChoice F) {ℓ : ℕ}
    (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ) {δ ε α : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖) (hε : -1 ≤ ε)
    (hα : 0 ≤ α) (hδ : ℓ * α < δ) {M : ℕ}
    {V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (z : ι → ZMod M)
    (hV : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        ‖((V l : unitary A) : A) - V₀ l‖ ≤ α) :
    ‖stepNewGauge F L M V₀ V z‖ ≤ (1 + ε) * (ℓ * α) := by
  have hx : ‖-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z))‖ ≤
      (1 + ε) * (ℓ * α) := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact norm_relativeLogAverage_le F L _ hF hℓ hlog hε hα hδ hV
  have hsa : ((stepNewGauge F L M V₀ V z : selfAdjoint A) : A) = (⅟2 : ℝ) •
      (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)) +
        star (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)))) :=
    rfl
  calc ‖stepNewGauge F L M V₀ V z‖ = ‖((stepNewGauge F L M V₀ V z : selfAdjoint A) : A)‖ := rfl
    _ = 2⁻¹ * ‖-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)) +
          star (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)))‖ := by
      rw [hsa, norm_smul, invOf_eq_inv, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    _ ≤ 2⁻¹ * (‖-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z))‖ +
          ‖star (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V
            (torusBlockCenter L M z)))‖) := by
      gcongr
      exact norm_add_le _ _
    _ = ‖-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z))‖ := by
      rw [norm_star]
      ring
    _ ≤ (1 + ε) * (ℓ * α) := hx

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero N] in
/-- Said first: on unitary fields, for any contour choice and any background; the bounds `α m`
on the new averages of the levels `m ∈ (i, K]` (the print's (161)) are premises on numbers,
asked on ALL links of each level (the print: on `B^j(Λ_j)`); constant `1` in the step from the
corrections to their product.

**CMP 98 (162) along the tower and (163)** (p. 42): if the new average of every level
`m ∈ (i, K]` of `W` is within `α m` of the root average `Ū^{K-m}(U)` of the background on every
link (`ℓ α m < δ`), then at every site the normaliser of level `i` (`towerNewNormalizer`, a
READING of `v_k` of (160)) is within `Σ_{i ≤ m < K} (1 + ε) ℓ α (m + 1)` of `1`. -/
theorem norm_towerNewNormalizer_sub_one_le_of_newAverage (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (hF : IsContourChoice F) {ℓ : ℕ} (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ)
    {δ ε : ℝ} (hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖)
    (hε : -1 ≤ ε) (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    {α : ℕ → ℝ} (hα : ∀ m, i < m → m ≤ K → 0 ≤ α m) (hδ : ∀ m, i < m → m ≤ K → ℓ * α m < δ)
    (hW : ∀ m, i < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ‖((towerNewAverage F U W m l : unitary A) : A) - levelFieldN A L N K U m l‖ ≤ α m) :
    ∀ z : ι → ZMod (towerSize L N i),
      ‖((towerNewNormalizer F U W i z : unitary A) : A) - 1‖ ≤
        ∑ m ∈ Finset.Ico i K, (1 + ε) * (ℓ * α (m + 1)) := by
  have hmul : ∀ u e : unitary A,
      ‖((u * e : unitary A) : A) - 1‖ ≤ ‖(e : A) - 1‖ + ‖(u : A) - 1‖ := fun u e ↦ by
    have key : ((u * e : unitary A) : A) - 1 = (u : A) * ((e : A) - 1) + ((u : A) - 1) := by
      rw [Submonoid.coe_mul]
      noncomm_ring
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_coe_unitary_mul]
  have hstep : ∀ m, i ≤ m → m < K → ∀ z : ι → ZMod (towerSize L N m),
      ‖((selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N m)
        (levelFieldN A L N K U (m + 1)) (towerNewAverage F U W (m + 1)) z) : unitary A) : A) -
          1‖ ≤ (1 + ε) * (ℓ * α (m + 1)) := fun m him hmK z ↦
    (Unitary.norm_expUnitary_sub_one_le _).trans
      (norm_stepNewGauge_le_of_norm_sub_le F hF hℓ hlog hε (hα (m + 1) (by omega) (by omega))
        (hδ (m + 1) (by omega) (by omega)) z
        fun _ _ _ _ l _ ↦ hW (m + 1) (by omega) (by omega) l)
  have key : ∀ k, i ≤ k → ∀ z : ι → ZMod (towerSize L N k),
      ‖((towerNewNormalizer F U W k z : unitary A) : A) - 1‖ ≤
        ∑ m ∈ Finset.Ico k K, (1 + ε) * (ℓ * α (m + 1)) := by
    intro k hik
    induction h : K - k generalizing k with
    | zero =>
      intro z
      rw [towerNewNormalizer_of_le F U W (by omega), Finset.Ico_eq_empty_of_le (by omega),
        Finset.sum_empty]
      simp
    | succ n ih =>
      intro z
      have hk : k < K := by omega
      rw [towerNewNormalizer_of_lt F U W hk, Finset.sum_eq_sum_Ico_succ_bot hk]
      exact (hmul _ _).trans (add_le_add (hstep k hik hk z)
        (ih (k + 1) (by omega) (by omega) (torusBlockCenter L (towerSize L N k) z)))
  exact key i le_rfl

/-- Said first: on unitary fields, any background, any contour choice, every link of every level.

**CMP 98 (159) in norm** (p. 42): on every link `b` of a level `i`, the root average of `W` is
within `‖a_i(b₋) - 1‖ + ‖Ū^{K-i}_{new}(W)(b) - Ū^{K-i}(U)(b)‖ + ‖a_i(b₊) - 1‖` of the root average
of the background, `a_i = towerNewNormalizer` (from `towerNewAverage_eq_gaugeTransform`). -/
theorem norm_levelFieldN_sub_le_towerNewNormalizer (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖((levelFieldN A L N K W i b : unitary A) : A) - levelFieldN A L N K U i b‖ ≤
      ‖((towerNewNormalizer F U W i b.site : unitary A) : A) - 1‖ +
        ‖((towerNewAverage F U W i b : unitary A) : A) - levelFieldN A L N K U i b‖ +
        ‖((towerNewNormalizer F U W i (b.target (Pi.single · 1)) : unitary A) : A) - 1‖ := by
  have hw : levelFieldN A L N K W i b = towerNewNormalizer F U W i b.site *
      towerNewAverage F U W i b * (towerNewNormalizer F U W i (b.target (Pi.single · 1)))⁻¹ := by
    rw [towerNewAverage_eq_gaugeTransform F U W i, gaugeTransform_apply]
    simp only [Pi.inv_apply]
    group
  have hsplit : levelFieldN A L N K W i b * (levelFieldN A L N K U i b)⁻¹ =
      towerNewNormalizer F U W i b.site *
        (towerNewAverage F U W i b * (levelFieldN A L N K U i b)⁻¹) *
        ((levelFieldN A L N K U i b)⁻¹⁻¹ *
          (towerNewNormalizer F U W i (b.target (Pi.single · 1)))⁻¹ *
          (levelFieldN A L N K U i b)⁻¹) := by
    rw [hw]
    group
  rw [CStarRing.norm_coe_unitary_sub, hsplit,
    CStarRing.norm_coe_unitary_sub (towerNewAverage F U W i b)]
  refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans (le_of_eq ?_)
  rw [CStarRing.norm_coe_unitary_inv_mul_mul_sub_one, CStarRing.norm_coe_unitary_inv_sub_one]

/-- Said first: a REDUCTION. PREMISE, named first: the print's (161) at every level, as bounds
`α m` on the unitary new averages of the levels `m ∈ [i, K]` on ALL links (the print: on
`B^j(Λ_j)`); unitary fields, any background, any contour choice.

**The root average through the new averages and the normaliser** (CMP 98 (159)–(163), p. 42; the
line to the bound on `B_n` of CMP 99b p. 406): if the new average of every level `m ∈ [i, K]`
of `W` is within `α m` of `Ū^{K-m}(U)` on every link (`ℓ α m < δ` for `m > i`), then on every link
`b` of level `i` the root average of `W` is within `α i + 2 Σ_{i ≤ m < K} (1 + ε) ℓ α (m + 1)` of
the root average of the background. -/
theorem norm_levelFieldN_sub_le_of_newAverage (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (hF : IsContourChoice F) {ℓ : ℕ} (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ)
    {δ ε : ℝ} (hlog : ∀ a : A, ‖a - 1‖ < δ → ‖localLog ℂ A a‖ ≤ (1 + ε) * ‖a - 1‖)
    (hε : -1 ≤ ε) (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (hiK : i ≤ K) {α : ℕ → ℝ} (hα : ∀ m, i < m → m ≤ K → 0 ≤ α m)
    (hδ : ∀ m, i < m → m ≤ K → ℓ * α m < δ)
    (hW : ∀ m, i ≤ m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ‖((towerNewAverage F U W m l : unitary A) : A) - levelFieldN A L N K U m l‖ ≤ α m)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖((levelFieldN A L N K W i b : unitary A) : A) - levelFieldN A L N K U i b‖ ≤
      α i + 2 * ∑ m ∈ Finset.Ico i K, (1 + ε) * (ℓ * α (m + 1)) := by
  have ha := norm_towerNewNormalizer_sub_one_le_of_newAverage F hF hℓ hlog hε U W hα hδ
    (fun m him hmK l ↦ hW m him.le hmK l)
  have h := norm_levelFieldN_sub_le_towerNewNormalizer F U W i b
  linarith [ha b.site, ha (b.target (Pi.single · 1)), hW i le_rfl hiK b]

end LatticeGauge
