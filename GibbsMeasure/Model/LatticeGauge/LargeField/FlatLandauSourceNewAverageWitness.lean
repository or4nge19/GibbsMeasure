/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceTorusWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverageCounterexample

/-!
# The rows of the line sums on the finest level, and a witness of the retained Proposition 3

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), (1.42), PDF p. 83 ("`Q_j(U₀, ηA) = B` on `Λ_j`"); CMP 98
(1985) 17, (125), PDF p. 36 (the linear part of the new average at `U₀ = 1` is the line sums).

* `levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond_last`: on a retained row of the
  finest level, the line sums `𝒬` read the field itself (the line sum of depth `0`); at the domain
  sequence `Ω₀ = T`, `Ω₁ = ∅` every link is such a row (`mem_retainedBonds_last_of_trivial`), so
  the rows of `𝒬A` are the field.
* `forall_exists_twistField_landau_torus_newAverage_premises`: at EVERY value of the constants
  of `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` (at `d = 2`, every `L` and
  every `N`) there is a datum of depth `1` with
  `Ω₀ = Ω₁ = T` and a non-zero (constant, flat) field at which all its premises hold.
* `exists_twistField_landau_torus_newAverage_witness`: that statement APPLIED at that datum, at the
  constants it produces: its first two bounds at a non-zero field, and its `B` is positive.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The line sums on a retained row of the finest level read the field** (CMP 98 (125), PDF
p. 36, at the depth `0`; CMP 99a (1.42) at `j = 0`, PDF p. 83). At the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed. For a field `Y` with values in
`m × m` matrices and its vectorisation `A` on the bonds of the torus, the row
`retainedLevelBond hΩ (Fin.last K) b` of `𝒬 = levelLineSumMatrix univ o L K Ω 1` reads, at the
colour `(a, a′)`, the entry `(a, a′)` of `Y b`: the block of the corner of `b` is one site and its
line has one link. A THEOREM, from `levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond` at
`j = K`. -/
theorem levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond_last {L : ℕ} [NeZero L]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {m : Type*} [Fintype m] [DecidableEq m]
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix m m ℂ)
    (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
    (hA : ∀ c, A c = Y ⟨c.1.1.1, c.1.1.2⟩ c.1.2.1 c.1.2.2)
    (b : retainedBonds L N K Ω (Fin.last K)) (i : m × m) :
    ((Multiscale.levelLineSumMatrix univ o L K Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix id
        (Subtype.val :
          Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _) *ᵥ A)
        (retainedLevelBond hΩ (Fin.last K) b, i) = Y b.1 i.1 i.2 := by
  rw [levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond hΩ o Y A hA]
  have hK : K - ((Fin.last K : Fin (K + 1)) : ℕ) = 0 := by simp
  rw [hK, pow_zero, range_one, Multiscale.filter_blockCorner_zero_eq]
  simp only [sum_singleton, zero_smul, add_zero]
  exact congrArg (fun s ↦ Y ⟨s, b.1.dir⟩ i.1 i.2) (towerCorner_self (L := L) (N := N) b.1.site)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated.
**The premises of the retained Proposition 3 at every value of its constants, at depth `1` with `Ω₀
= Ω₁ = T`** (the statement `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` at `d =
2`; CMP 99a Proposition 3, (1.40)–(1.42), PDF p. 83). NOT SHOWN, said first: curvature (the field is
constant along the direction `0`: every plaquette of `e^{iY}` is `1`); a layered domain (every site
has the layer `1`, the separation clause is vacuous); a non-abelian field; depth `2` or more; a
field with `ℛ 𝒟ᴴ A = 0` and `𝒟ᴴ A ≠ 0`; the rows of `𝒬A` (not computed); that the conclusion is
attained. TRIVIAL at the datum: the curl bound (the curl is `0`), the Landau rows (the divergence is
`0`), the separation, the bound of `D*∂U₁` (`α₀` is `L³` times its largest value), the bound of the
datum (`α₁` is the left side of (1.61) plus the largest row of the chart). For every `L`, every `N`
(the volume condition `2 (R + 1) ≤ L N` of the chart is not used here) and EVERY `B ≥ 0`, `ϱ₀`, `ρ >
0`, `C₂ ≥ 0` — so at the constants of that statement, whatever they are — there are a separation `ϱ
≥ ϱ₀` and a datum (colours `Unit`, order `[0, 1]`, `Mc = 1`, `Y(x, μ) = (b/L) δ_{μ0} • 1`, `b = min
ρ (144 L³ (B + 1) + 100 L³)⁻¹`) at which every premise of that statement holds, in its order, and `A
≠ 0`. -/
theorem forall_exists_twistField_landau_torus_newAverage_premises {L : ℕ} [NeZero L] (N : ℕ)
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
      A ≠ 0 := by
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
    hb0.le, hbρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBd.symm, ?_, ?_⟩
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

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated. The
statement binds `B`, `α₀`, `α₁` existentially and carries no premise on `α₀`, `α₁`: as a statement
it holds for every `B > 0` (take `α₀` large). The application of the theorem at its own constants is
in the proof only. What the statement itself shows: (:254) `N = 15` satisfies the volume condition
at `d = 2`; (:321) at the datum every coarse bond is a retained row, no fine bond is, and the rows
of `𝒬A` are `L² b` and `0`. The witness of the hypotheses at the theorem's constants is the premises
statement. **The retained Proposition 3 APPLIED at a non-zero field, at its own constants** (the
statement `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage` at `d = 2`; CMP 99a
Proposition 3, PDF p. 87). Said first: `B` is bound EXISTENTIALLY in this statement; in the proof it
is the `B` of that statement, whose `ρ`, `C₂` (at the colours `Unit`) are obtained with it, and for
every admissible `N` the datum is the one of
`forall_exists_twistField_landau_torus_newAverage_premises` at exactly those constants (that
statement holds at every value of the constants). NOT SHOWN: as there (no curvature, `Ω₀ = Ω₁ = T`,
abelian, depth `1`, the rows of `𝒬A`, attainment); the third and fourth bounds of (1.62) are not
restated. What it shows: `N = 15` satisfies the volume condition of the chart at every `L ≥ 2`, and
for every admissible `N` the conclusion of that statement holds at a datum with `A ≠ 0`, and its `B`
is POSITIVE (`B = 0` would force `A = 0` by the first bound). -/
theorem exists_twistField_landau_torus_newAverage_witness {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B : ℝ, 2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * 15 ∧
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius (Fin 2) L + 1) ≤ L * N →
    0 < B ∧ ∃ (ϱ : ℝ) (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N 1)))
      (_ : IsDomainSequence L N 1 1 ϱ Ω), Ω 0 = univ ∧ Ω 1 = univ ∧
    ∃ (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize L N 1))) (Unit × Unit) → ℂ)
      (α₀ α₁ : ℝ), A ≠ 0 ∧
      (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (α₀ + α₁)) *
          (Multiscale.layerScale L 1 Ω x)⁻¹) ∧
      (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (5 * (Fintype.card (Fin 2) : ℝ) * L * B * (α₀ + α₁)) *
          (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_le_card_mul_of_twistField_landau_torus_newAverage (Fin 2) hL
  obtain ⟨ρ, hρ, C₂, hC₂, H'⟩ := H Unit
  refine ⟨B, by unfold coarsePlaquetteRadius; simp only [Fintype.card_fin]; omega,
    fun N _ hN ↦ ?_⟩
  obtain ⟨ϱ, hϱ, Ω, hΩ, h0, h1, Y, A, α₀, α₁, b, Bd, ho, ho', hA, hα₀, hα₁, hb, hbρ, hs₁, hs₂,
    h161, hD, hY, hcurl, hlan, hQ, hBd, hA0⟩ :=
    forall_exists_twistField_landau_torus_newAverage_premises (L := L) N B ϱ₀ ρ C₂ hB hρ hC₂
  have key := H' ϱ hϱ N 1 1 Ω hΩ h0 hN [0, 1] ho ho' Y A α₀ α₁ b Bd hA hα₀ hα₁ hb hbρ hs₁ hs₂
    h161 hD hY hcurl hlan hQ hBd
  refine ⟨lt_of_le_of_ne hB fun hB0 ↦ hA0 ?_, ϱ, Ω, hΩ, h0, h1, A, α₀, α₁, hA0, key.1,
    key.2.1⟩
  funext c
  have hc := key.1 c.1.1.1 c.1.1.2 c.1.2
  rw [← hB0] at hc
  simp only [mul_zero, zero_mul] at hc
  exact norm_le_zero_iff.1 hc

end LatticeGauge
