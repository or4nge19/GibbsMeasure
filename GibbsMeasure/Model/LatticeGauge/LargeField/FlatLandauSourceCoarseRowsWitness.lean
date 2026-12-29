/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverageWitness

/-!
# A witness of the retained Proposition 3 with coarse retained rows, the rows of `𝒬A` computed

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), Proposition 3, (1.40)–(1.42), PDF pp. 83, 87 ("`Q_j(U₀,
ηA) = B` on `Λ_j`"); CMP 98 (1985) 17, (125), PDF p. 36 (the linear part of the new average at
`U₀ = 1` is the line sums).

**Not shown, said first.** Curvature (the field is constant along the direction `0`: every
plaquette of `e^{iY}` is `1`); a layered domain (every site has the layer `1`); a non-abelian
field; depth `2` or more; a field with `ℛ 𝒟ᴴ A = 0` and `𝒟ᴴ A ≠ 0`; that the conclusion is
attained; the third and fourth bounds of (1.62) are not restated. Trivial at the datum: the curl
(it is `0`), the Landau rows (the divergence is `0`), the separation, the bound of `D*∂U₁` and the
bound of the datum (by the choice of `α₀`, `α₁`).

* `forall_exists_constField_landau_torus_newAverage_premises`: the premises of
  `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` at every value of its constants,
  at the depth-`1` datum with `Ω₀ = Ω₁ = T` — the statement
  `forall_exists_twistField_landau_torus_newAverage_premises` with the datum shown
  (`Y(x, μ) = (b/L) δ_{μ0} 1`, `0 < b`), so that the rows of `𝒬A` can be computed.
* `mem_retainedBonds_zero_of_univ`, `retainedBonds_last_eq_empty_of_univ`: at depth `1` with
  `Ω₀ = Ω₁ = T` every bond of the coarse level is retained and no bond of the finest level is: the
  retained rows are all COARSE.
* `levelLineSumMatrix_one_mulVec_retainedLevelBond_zero_constField`: the rows of `𝒬A` at the coarse
  retained rows, computed: `L² b` in the direction `0`, `0` in the other (the carrier's line sums
  are `m_c^d` times the print's `L^jηQ_j`, `m_c = L`: the print's row is `b`).
* `exists_twistField_landau_torus_newAverage_coarseRows_witness`: the statement
  `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` APPLIED at its own constants
  (obtained in the proof) at that datum, for every `N` with the volume condition of the chart, with
  the datum, the coarse retained rows and their computed rows of `𝒬A` in the statement.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The premises of the retained Proposition 3 at every value of its constants, at the explicit
depth-`1` datum** (CMP 99a Proposition 3, (1.40)–(1.42), PDF p. 83): the statement
`forall_exists_twistField_landau_torus_newAverage_premises` (same proof) with two conjuncts
added — `0 < b` and the datum `Y(x, μ) = (b/L) δ_{μ0} 1` itself. NOT SHOWN, as there: curvature, a
layered domain, a non-abelian field, depth `2`, attainment; the volume condition of the chart is
not used here. -/
theorem forall_exists_constField_landau_torus_newAverage_premises {L : ℕ} [NeZero L] (N : ℕ)
    [NeZero N] (B ϱ₀ ρ C₂ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hC₂ : 0 ≤ C₂) :
    ∃ ϱ : ℝ, ϱ₀ ≤ ϱ ∧
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1))) (_ : IsDomainSequence L N 1 1 ϱ Ω),
      Ω 0 = univ ∧ Ω 1 = univ ∧
    ∃ (Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
        selfAdjoint (Matrix Unit Unit ℂ))
      (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
      (α₀ α₁ b : ℝ) (Bd : (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix Unit Unit ℂ),
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2))) ∧
      (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ b ∧ b ≤ ρ ∧
      72 * (Fintype.card (Fin 2) : ℝ) * B * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      50 * (Fintype.card (Fin 2) : ℝ) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      20 * (Fintype.card (Fin 2) : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card Unit * b) +
        2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2 ≤ α₀ + α₁ ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize L N 1))) 1
          (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
        ‖(Y l : Matrix Unit Unit ℂ)‖ ≤ b * (Multiscale.layerScale L 1 Ω l.site)⁻¹) ∧
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) p‖ ≤
        b * (Multiscale.layerScale L 1 Ω p.site)⁻¹ ^ 2) ∧
      Multiscale.flatLandauCodiff (Unit × Unit) [0, 1] L 1 Ω *ᵥ A = 0 ∧
      structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) = Bd ∧
      (∀ (j : Fin (1 + 1)) (c : retainedBonds L N 1 Ω j),
        ‖Bd j c‖ ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L * α₁) ∧
      A ≠ 0 ∧ 0 < b ∧
      Y = fun l ↦ (if l.dir = 0 then b / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) := by
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)),
      Ω = fun _ ↦ univ := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N 1 1 ϱ₀ Ω := by
    subst hΩdef
    exact ⟨fun _ _ ↦ Finset.Subset.refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hℓ : ∀ x, Multiscale.layerScale L 1 Ω x = L := fun x ↦ by
    have h1 : Multiscale.layer 1 Ω x = 1 := Nat.findGreatest_eq (by rw [hΩdef]; exact mem_univ x)
    simp only [Multiscale.layerScale, h1, pow_one]
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1 : (Fintype.card Unit : ℝ) = 1 := by simp
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  have hP : 0 < 144 * (L : ℝ) ^ 3 * (B + 1) + 100 * (L : ℝ) ^ 3 := by positivity
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ,
      b = min ρ (144 * (L : ℝ) ^ 3 * (B + 1) + 100 * (L : ℝ) ^ 3)⁻¹ := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; exact lt_min hρ (inv_pos.2 hP)
  have hbρ : b ≤ ρ := by rw [hbdef]; exact min_le_left _ _
  have hbP : (144 * (L : ℝ) ^ 3 * (B + 1) + 100 * (L : ℝ) ^ 3) * b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show b ≤
      (144 * (L : ℝ) ^ 3 * (B + 1) + 100 * (L : ℝ) ^ 3)⁻¹ by
        rw [hbdef]; exact min_le_right _ _) hP.le
    rwa [mul_inv_cancel₀ hP.ne'] at h
  have hbL : (0 : ℝ) ≤ b / L := div_nonneg hb0.le hL0.le
  have hLb : 0 ≤ (L : ℝ) ^ 3 * b := mul_nonneg hL3 hb0.le
  have hBLb : 0 ≤ B * ((L : ℝ) ^ 3 * b) := mul_nonneg hB hLb
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
      selfAdjoint (Matrix Unit Unit ℂ),
      Y = fun l ↦ (if l.dir = 0 then b / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1)))
      (Unit × Unit) → ℂ,
      A = fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ⨆ l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2),
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize L N 1))) 1
        (twistField 1 Y) l‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨Bd, hBd⟩ : ∃ Bd : (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix Unit Unit ℂ,
      Bd = structureNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → unitary (Matrix Unit Unit ℂ))
        (retainedBonds L N 1 Ω) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ⨆ s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j),
      ‖Bd s.1 s.2‖ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hX : 0 ≤ (L : ℝ) ^ 3 * Fintype.card Unit * b := by positivity
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = 20 * (Fintype.card (Fin 2) : ℝ) * (S * (L : ℝ) ^ 3) *
      ((L : ℝ) ^ 3 * Fintype.card Unit * b) +
      2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2 + Q := ⟨_, rfl⟩
  have hR : 0 ≤ 20 * (Fintype.card (Fin 2) : ℝ) * (S * (L : ℝ) ^ 3) *
      ((L : ℝ) ^ 3 * Fintype.card Unit * b) +
      2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2 := by positivity
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; linarith
  refine ⟨ϱ₀, le_rfl, Ω, hΩ, by rw [hΩdef], by rw [hΩdef], Y, A, S * (L : ℝ) ^ 3, α₁, b, Bd,
    by decide, fun μ ↦ by fin_cases μ <;> simp, fun c ↦ by rw [hA], mul_nonneg hS0 hL3, hα₁0,
    hb0.le, hbρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBd.symm, ?_, ?_, hb0, hY⟩
  · rw [hc2, hc1]
    nlinarith [hbP, hBLb, hLb]
  · rw [hc2, hc1]
    nlinarith [hbP, hBLb, hLb]
  · rw [hα₁]
    linarith [mul_nonneg hS0 hL3, hQ0]
  · intro l
    rw [hℓ]
    have h := le_ciSup (f := fun l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) ↦
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize L N 1))) 1
        (twistField 1 Y) l‖) (Set.finite_range _).bddAbove l
    rw [← hS] at h
    rw [mul_inv_cancel_right₀ (pow_ne_zero 3 hL0.ne')]
    exact h
  · intro l
    rw [hℓ]
    refine (Multiscale.l2_opNorm_le_card_mul_of_forall_norm_apply_le hbL fun i j ↦ ?_).trans
      (by rw [hc1, one_mul, div_eq_mul_inv])
    rw [hY, Multiscale.smul_one_selfAdjoint_unit_apply, Complex.norm_real]
    split_ifs
    · rw [Real.norm_of_nonneg hbL]
    · simpa using hbL
  · intro p
    have hcurl : curlC (Pi.single · 1) (fun l ↦ (Y l : Matrix Unit Unit ℂ)) p = 0 := by
      rw [curlC_eq_sub]
      subst hY
      dsimp only
      abel
    rw [hcurl, _root_.norm_zero, hℓ]
    exact mul_nonneg hb0.le (by positivity)
  · unfold Multiscale.flatLandauCodiff
    rw [← mulVec_mulVec]
    have hdiv : ((Multiscale.torusDiffMatrix
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit)))).submatrix
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → _)
          (Subtype.val : {x : (Fin 2 → ZMod (towerSize L N 1)) × (Unit × Unit) //
            x.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1)))} → _))ᴴ *ᵥ A = 0 := by
      funext s
      rw [conjTranspose_submatrix, Pi.zero_apply]
      have hs := conjTranspose_torusDiffMatrix_one_mulVec_smul_one_apply
        (fun l ↦ if l.dir = 0 then b / L else 0) s.1.1 s.1.2
      have hdt : Abelian.divergence (Pi.single · 1)
          (fun l : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) ↦
            if l.dir = 0 then b / L else 0) = 0 := by
        funext x
        rw [Abelian.divergence_apply]
        simp
      rw [hdt, Pi.zero_apply, Complex.ofReal_zero] at hs
      refine Eq.trans ?_ hs
      have hall : ∀ r : ((Fin 2 → ZMod (towerSize L N 1)) × Fin 2) × (Unit × Unit),
          r.1.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) ∨
            r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) :=
        fun _ ↦ Or.inl (mem_univ _)
      subst hA hY
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
    rw [hdiv, mulVec_zero]
  · intro j c
    have h := le_ciSup (f := fun s : (Σ j : Fin (1 + 1), retainedBonds L N 1 Ω j) ↦
      ‖Bd s.1 s.2‖) (Set.finite_range _).bddAbove ⟨j, c⟩
    rw [← hQ] at h
    have h6 : Q ≤ α₁ := by rw [hα₁]; linarith
    have h7 : α₁ ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L * α₁ := by
      rw [hc2]
      nlinarith [mul_le_mul_of_nonneg_right hL1 hα₁0]
    exact h.trans (h6.trans h7)
  · intro h
    have h1 := congrFun h ⟨((0, 0), ((), ())), Or.inl (mem_univ _)⟩
    rw [hA, hY] at h1
    simp [Multiscale.smul_one_selfAdjoint_unit_apply, hb0.ne', NeZero.ne L] at h1

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**At depth `1` with `Ω₀ = Ω₁ = T` every bond of the coarse level is retained** (CMP 99a (1.12)–
(1.13), p. 78): every site has the layer `1`, so every coarse site is in `Λ₁` and none is inside a
deeper domain. -/
theorem mem_retainedBonds_zero_of_univ {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))} (h0 : Ω 0 = univ) (h1 : Ω 1 = univ)
    (c : LatticeLink (ι → ZMod (towerSize L N ((0 : Fin (1 + 1)) : ℕ))) ι) :
    c ∈ retainedBonds L N 1 Ω 0 := by
  have hlay : ∀ x, Multiscale.layer 1 Ω x = 1 := fun x ↦
    Nat.findGreatest_eq (by rw [h1]; exact mem_univ x)
  have hs : ∀ z : ι → ZMod (towerSize L N ((0 : Fin (1 + 1)) : ℕ)),
      z ∈ levelSites L N 1 Ω ((0 : Fin (1 + 1)) : ℕ) := fun z ↦
    Finset.mem_image.2 ⟨towerCorner L N 1 ((0 : Fin (1 + 1)) : ℕ) z,
      Finset.mem_filter.2 ⟨by rw [h0]; exact mem_univ _, by rw [hlay]; simp⟩,
      towerIndex_towerCorner (by simp) z⟩
  have hi : ∀ z : ι → ZMod (towerSize L N ((0 : Fin (1 + 1)) : ℕ)),
      z ∉ levelInnerSites L N 1 Ω ((0 : Fin (1 + 1)) : ℕ) := by
    intro z hz
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
    have h := (Finset.mem_filter.1 hx).2
    rw [hlay] at h
    simp at h
  exact mem_retainedBonds.2 ⟨Or.inl (hs _), hi _, hi _⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**At depth `1` with `Ω₁ = T` no bond of the finest level is retained** (CMP 99a (1.12)–(1.13),
p. 78): every site has the layer `1`, so `Λ₀` is empty. -/
theorem retainedBonds_last_eq_empty_of_univ {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))} (h1 : Ω 1 = univ) :
    retainedBonds L N 1 Ω (Fin.last 1) = ∅ := by
  have hlay : ∀ x, Multiscale.layer 1 Ω x = 1 := fun x ↦
    Nat.findGreatest_eq (by rw [h1]; exact mem_univ x)
  have hs : ∀ z, z ∉ levelSites L N 1 Ω ((Fin.last 1 : Fin (1 + 1)) : ℕ) := by
    intro z hz
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
    have h := (Finset.mem_filter.1 hx).2
    rw [hlay] at h
    simp at h
  refine Finset.eq_empty_of_forall_notMem fun b hb ↦ ?_
  rcases (mem_retainedBonds.1 hb).1 with h | h
  · exact hs _ h
  · exact hs _ h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The rows of `𝒬A` at the coarse retained rows, at the constant field** (CMP 98 (125), PDF p. 36;
CMP 99a (1.42) at `j = 1`, PDF p. 83): for `Y(x, μ) = (b/L) δ_{μ0} 1` and its vectorisation `A`,
the row of `𝒬 = levelLineSumMatrix univ [0, 1] L 1 Ω 1` at a retained row `c` of the coarse level
is `L² b` if `c` is in the direction `0` and `0` otherwise: the sum of `b/L` over the `L` links of
the `L²` lines of the block (the carrier's normalisation is `m_c^d` times the print's
`L^jηQ_j`, `m_c = L`). A THEOREM, from `levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond`
and the size of a block. -/
theorem levelLineSumMatrix_one_mulVec_retainedLevelBond_zero_constField {L : ℕ} [NeZero L]
    {N : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1))}
    (hΩ : IsDomainSequence L N 1 1 ϱ Ω) (b : ℝ)
    (Y : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) → selfAdjoint (Matrix Unit Unit ℂ))
    (hY : Y = fun l ↦ (if l.dir = 0 then b / L else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)))
    (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
    (hA : ∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2)
    (c : retainedBonds L N 1 Ω 0) (i : Unit × Unit) :
    ((Multiscale.levelLineSumMatrix univ [0, 1] L 1 Ω
        (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
          unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit)))).submatrix
        id (Subtype.val :
          Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → _) *ᵥ
        A) (retainedLevelBond hΩ 0 c, i) = if c.1.dir = 0 then (L : ℂ) ^ 2 * (b : ℂ) else 0 := by
  rw [levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond hΩ [0, 1]
    (fun l ↦ (Y l : Matrix Unit Unit ℂ)) A hA 0 c i]
  have hLn : L ^ (1 - ((0 : Fin (1 + 1)) : ℕ)) ∣ towerSize L N 1 := by
    rw [show 1 - ((0 : Fin (1 + 1)) : ℕ) = 1 by simp, pow_one]
    exact Dvd.intro (towerSize L N 0) rfl
  have hcard := Multiscale.card_filter_blockCorner_eq (ι := Fin 2) (NeZero.pos L) hLn
    (towerCorner L N 1 ((0 : Fin (1 + 1)) : ℕ) c.1.site)
  rw [blockCorner_towerCorner (K := 1) (i := ((0 : Fin (1 + 1)) : ℕ)) (by simp) c.1.site]
    at hcard
  have hterm : ∀ (x : Fin 2 → ZMod (towerSize L N 1)) (t : ℕ),
      (Y ⟨x + t • Pi.single c.1.dir 1, c.1.dir⟩ : Matrix Unit Unit ℂ) i.1 i.2 =
        ((if c.1.dir = 0 then b / L else 0 : ℝ) : ℂ) := by
    intro x t
    rw [hY]
    exact Multiscale.smul_one_selfAdjoint_unit_apply _ _ _
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_card_nsmul fun x _ ↦ Finset.sum_eq_card_nsmul fun t _ ↦ hterm x t, hcard,
    Finset.card_range]
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  split_ifs with h
  · simp only [Fin.val_zero, Nat.sub_zero, pow_one, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · simp

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated. The
statement binds `B`, `α₀`, `α₁` existentially and carries no premise on `α₀`, `α₁`: as a statement
it holds for every `B > 0` (take `α₀` large). The application of the theorem at its own constants is
in the proof only. What the statement itself shows: (:254) `N = 15` satisfies the volume condition
at `d = 2`; (:321) at the datum every coarse bond is a retained row, no fine bond is, and the rows
of `𝒬A` are `L² b` and `0`. The witness of the hypotheses at the theorem's constants is the premises
statement. **The retained Proposition 3 APPLIED at its own constants, at a datum whose retained rows
are all coarse, with the rows of `𝒬A` computed there** (the statement
`exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` at `d = 2`, colours `Unit`; CMP 99a
Proposition 3, PDF p. 87). Said first: `B` is bound EXISTENTIALLY in this statement; in the proof it
is the `B` of that statement, whose `ϱ₀`, `ρ`, `C₂` are obtained with it, and the datum is built at
exactly those constants. NOT SHOWN: curvature, a layered domain, a non-abelian field, depth `2`,
attainment; the third and fourth bounds of (1.62) are not restated. TRIVIAL at the datum: the curl,
the Landau rows, the separation, the bounds of `D*∂U₁` and of the datum. What it shows: for every
`N` with the volume condition `2 (R + 1) ≤ L N` of the chart (a hypothesis), at the datum `A(x, μ) =
(b/L) δ_{μ0}` (`0 < b`) of depth `1` with `Ω₀ = Ω₁ = T`, every coarse bond is a retained row and no
fine bond is, the rows of `𝒬A` there are `L² b` (direction `0`) and `0` (direction `1`), the first
two bounds of (1.62) hold, and `B > 0`. -/
theorem exists_twistField_landau_torus_newAverage_coarseRows_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B : ℝ, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N →
    0 < B ∧ ∃ (ϱ : ℝ) (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)))
      (hΩ : IsDomainSequence L N 1 1 ϱ Ω), Ω 0 = univ ∧ Ω 1 = univ ∧
    ∃ (b : ℝ)
      (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
      (α₀ α₁ : ℝ), 0 < b ∧
      (∀ c, A c = if c.1.1.2 = 0 then ((b / L : ℝ) : ℂ) else 0) ∧
      (∀ c : LatticeLink (Fin 2 → ZMod (towerSize L N ((0 : Fin (1 + 1)) : ℕ))) (Fin 2),
        c ∈ retainedBonds L N 1 Ω 0) ∧
      retainedBonds L N 1 Ω (Fin.last 1) = ∅ ∧
      (∀ (c : retainedBonds L N 1 Ω 0) (i : Unit × Unit),
        ((Multiscale.levelLineSumMatrix univ [0, 1] L 1 Ω
          (1 : LatticeLink (Fin 2 → ZMod (towerSize L N 1)) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix
          id (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → _) *ᵥ
          A) (retainedLevelBond hΩ 0 c, i) = if c.1.dir = 0 then (L : ℂ) ^ 2 * (b : ℂ) else 0) ∧
      (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (α₀ + α₁)) *
          (Multiscale.layerScale L 1 Ω x)⁻¹) ∧
      (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (α₀ + α₁)) *
          (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_le_card_mul_of_twistField_landau_torus_newAverage (Fin 2) hL
  obtain ⟨ρ, hρ, C₂, hC₂, H'⟩ := H Unit
  refine ⟨B, fun N _ hN ↦ ?_⟩
  obtain ⟨ϱ, hϱ, Ω, hΩ, h0, h1, Y, A, α₀, α₁, b, Bd, ho, ho', hA, hα₀, hα₁, hb, hbρ, hs₁, hs₂,
    h161, hD, hY, hcurl, hlan, hQ, hBd, hA0, hb0, hYdef⟩ :=
    forall_exists_constField_landau_torus_newAverage_premises (L := L) N B ϱ₀ ρ C₂ hB hρ hC₂
  have key := H' ϱ hϱ N 1 1 Ω hΩ h0 hN [0, 1] ho ho' Y A α₀ α₁ b Bd hA hα₀ hα₁ hb hbρ hs₁ hs₂
    h161 hD hY hcurl hlan hQ hBd
  refine ⟨lt_of_le_of_ne hB fun hB0 ↦ hA0 ?_, ϱ, Ω, hΩ, h0, h1, b, A, α₀, α₁, hb0, fun c ↦ ?_,
    mem_retainedBonds_zero_of_univ h0 h1, retainedBonds_last_eq_empty_of_univ h1,
    levelLineSumMatrix_one_mulVec_retainedLevelBond_zero_constField hΩ b Y hYdef A hA, key.1,
    key.2.1⟩
  · funext c
    have hc := key.1 c.1.1.1 c.1.1.2 c.1.2
    rw [← hB0] at hc
    simp only [mul_zero, zero_mul] at hc
    exact norm_le_zero_iff.1 hc
  · rw [hA, hYdef]
    by_cases h : c.1.1.2 = 0 <;> simp [h, Multiscale.smul_one_selfAdjoint_unit_apply]

end LatticeGauge
