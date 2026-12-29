/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceTorus
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceWitness
public import GibbsMeasure.Model.LatticeGauge.Abelian.RootAverageLoop
public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition

/-!
# A witness of CMP 99a Proposition 3 at the torus-rooted tower of depth 1

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
C.md:221 (Proposition 3), (1.42) C.md:65 (PDF p. 83), (1.56)-(1.58) C.md:167-187 (PDF p. 86): the
premises of `exists_norm_le_card_mul_of_twistField_landau_torus` hold at a datum of depth `1` whose
field is a divergence-free loop inside a block with vanishing line sums.

NOT SHOWN, said first: a tower of depth `2` or more; a layered domain (here `Ω₁ = ∅`, every site
is in the layer `0` and the separation clause of the domain sequence is vacuous); a non-abelian
field; a field with `ℛ 𝒟ᴴ A = 0` and `𝒟ᴴ A ≠ 0`; a non-zero datum `B₁`; that the bounds of the
conclusion are attained. The data premise (R2) holds here because `α₁` is taken at least the
largest row of `𝒬A` (no row of `𝒬A` is computed). At `Ω₁ = ∅` every retained row is a row of the
finest level (`mem_retainedBonds_last_of_trivial`), whose line sum has depth `0` and is the field
itself: the rows of `𝒬A` equal the field `A` there, so `B₁` is NOT zero (not compiled here: BY
HAND from `levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond` at the finest level).
Trivial at the datum: the Landau rows (`𝒟ᴴ A = 0`), `C₂ = 0`, the separation.

* `conjTranspose_torusDiffMatrix_one_mulVec_smul_one_apply`: the adjoint flat differences of the
  vectorised `1 × 1` field `a • 1` are the divergence of `a`.
* `exists_twistField_landau_torus_witness`: the witness.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The adjoint flat differences of a vectorised `1 × 1` field are its divergence**: for a real
field `a` on the links of `(ℤ/n)²`, `((torusDiffMatrix 1)ᴴ (vec (a • 1)))(y, i)` is the divergence
`∑_μ (a(y - e_μ, μ) - a(y, μ))` of `a` at `y`. -/
theorem conjTranspose_torusDiffMatrix_one_mulVec_smul_one_apply {n : ℕ} [NeZero n]
    (a : LatticeLink (Fin 2 → ZMod n) (Fin 2) → ℝ) (y : Fin 2 → ZMod n) (i : Unit × Unit) :
    ((Multiscale.torusDiffMatrix (1 : LatticeLink (Fin 2 → ZMod n) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit))))ᴴ *ᵥ
      fun r : ((Fin 2 → ZMod n) × Fin 2) × (Unit × Unit) ↦
        (((a ⟨r.1.1, r.1.2⟩ • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :
          selfAdjoint (Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) r.2.1 r.2.2)) (y, i) =
      ((Abelian.divergence (Pi.single · 1) a y : ℝ) : ℂ) := by
  have h := congrArg (fun v : EuclideanSpace ℂ (Unit × Unit) ↦ v i)
    (Multiscale.euclideanField_conjTranspose_covariantDiffMatrix_mulVec
      (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod n)) 1
      (fun r : ((Fin 2 → ZMod n) × Fin 2) × (Unit × Unit) ↦
        (((a ⟨r.1.1, r.1.2⟩ • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :
          selfAdjoint (Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) r.2.1 r.2.2)) y)
  rw [Abelian.divergence_apply]
  push_cast
  simpa [euclideanField, Fin.sum_univ_two, Multiscale.smul_one_selfAdjoint_unit_apply] using h

/-- **A witness of `exists_norm_le_card_mul_of_twistField_landau_torus` at depth `1`** (CMP 99a
Proposition 3, C.md:221, the extract). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. NOT SHOWN, said first: depth `2` or more; a layered domain
(`Ω₁ = ∅`: every site is in the layer `0`, the separation clause is vacuous); a non-abelian field;
`ℛ 𝒟ᴴ A = 0` with `𝒟ᴴ A ≠ 0`; a non-zero `B₁`; that the conclusion is attained. The data premise
holds with `α₁` at least the largest row of `𝒬A`; no row of `𝒬A` is computed. At `Ω₁ = ∅` every
retained row is a row of the finest level, whose line sum is the field itself: the rows of `𝒬A`
equal the field there and `B₁` is NOT zero (not compiled here: BY HAND from
`mem_retainedBonds_last_of_trivial` and
`levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond` at the finest level).
Datum (`d = 2`, `L = 5`, `N = 2`, depth `K = 1`, `Mc = 1`, every separation `ϱ`): the domains
`Ω₀ = T`, `Ω₁ = ∅` (`isDomainSequence_univ_empty`), the order `[0, 1]`, the colours `Unit`, the
field `Y = (t a) • 1` with `a` the unit plaquette loop of the block `0` of
`Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage` (divergence `0`,
every line sum `0`, root average `1/10`); the constants named after `B` is given:
`t = (72000 (B + 1))⁻¹`, `b = 4t`, `C₂ = 0`, `α₀` the largest `abs(D*∂ e^{iY})`, `α₁` the left side
of (1.61) plus the largest row of `𝒬A`. Then every premise holds, `A ≠ 0`, and the scalar loop has
divergence `0` and line sums `0`. -/
theorem exists_twistField_landau_torus_witness (B : ℝ) (hB : 0 ≤ B) (ϱ : ℝ) :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 5 2 1))) (hΩ : IsDomainSequence 5 2 1 1 ϱ Ω),
      Ω 0 = univ ∧ Ω 1 = ∅ ∧
    ∃ (Y : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) → selfAdjoint (Matrix Unit Unit ℂ))
      (A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))) (Unit × Unit) → ℂ)
      (α₀ α₁ b C₂ : ℝ),
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2))) ∧
      (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ b ∧ 0 ≤ C₂ ∧
      72 * (Fintype.card (Fin 2) : ℝ) * B * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      50 * (Fintype.card (Fin 2) : ℝ) * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      20 * (Fintype.card (Fin 2) : ℝ) * α₀ * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * b) +
        2 * (1 + C₂) * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2 ≤ α₀ + α₁ ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2),
        ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize 5 2 1))) 1
          (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale 5 1 Ω l.site ^ 3)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2),
        ‖(Y l : Matrix Unit Unit ℂ)‖ ≤ b * (Multiscale.layerScale 5 1 Ω l.site)⁻¹) ∧
      Multiscale.flatLandauCodiff (Unit × Unit) [0, 1] 5 1 Ω *ᵥ A = 0 ∧
      (∀ (s : Σ j : Fin (1 + 1), retainedBonds 5 2 1 Ω j) (i : Unit × Unit),
        ((((5 : ℕ) : ℝ) ^ (1 - (s.1 : ℕ))) ^ Fintype.card (Fin 2))⁻¹ *
          ‖((Multiscale.levelLineSumMatrix univ [0, 1] 5 1 Ω
            (1 : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
              unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
                EuclideanSpace ℂ (Unit × Unit)))).submatrix id
            (Subtype.val :
              Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
                (Unit × Unit) → _) *ᵥ A)
            (retainedLevelBond hΩ s.1 s.2, i)‖ ≤
          2 * (Fintype.card (Fin 2) : ℝ) * ((5 : ℕ) : ℝ) * α₁ +
            C₂ * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2) ∧
      A ≠ 0 ∧
      ∃ (a : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) → ℝ) (t : ℝ), 0 < t ∧
        (∀ l, Y l = (t * a l) • (1 : selfAdjoint (Matrix Unit Unit ℂ))) ∧
        Abelian.divergence (Pi.single · 1) a = 0 ∧ Abelian.torusLineAverage 5 2 a = 0 ∧
        ∀ μ, Abelian.torusBlockAverage 5 2 a ⟨0, μ⟩ = 1 / 10 := by
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 5 2 1)),
      Ω = fun j ↦ if j = 0 then univ else ∅ := ⟨_, rfl⟩
  have hΩ : IsDomainSequence 5 2 1 1 ϱ Ω := hΩdef ▸ isDomainSequence_univ_empty
  have hlayer : ∀ x, Multiscale.layer 1 Ω x = 0 := fun x ↦
    Nat.findGreatest_eq_zero_iff.2 fun j hj hj1 ↦ by
      obtain rfl : j = 1 := by omega
      rw [hΩdef]
      simp
  have hℓ : ∀ x, Multiscale.layerScale 5 1 Ω x = 1 := fun x ↦ by
    rw [Multiscale.layerScale, hlayer, pow_zero]
  refine ⟨Ω, hΩ, by rw [hΩdef]; simp, by rw [hΩdef]; simp, ?_⟩
  have hP : 0 < 72000 * (B + 1) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (72000 * (B + 1))⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.2 hP
  have hPt : 72000 * (B + 1) * t = 1 := by rw [ht]; exact mul_inv_cancel₀ hP.ne'
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1 : (Fintype.card Unit : ℝ) = 1 := by simp
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  obtain ⟨a, ha⟩ : ∃ a : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) → ℝ,
      a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
        (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
        (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
        (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) := ⟨_, rfl⟩
  have ha4 : ∀ l, ‖a l‖ ≤ 4 := fun l ↦ by
    rw [ha]
    dsimp only
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> split_ifs <;> norm_num
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
      selfAdjoint (Matrix Unit Unit ℂ),
      Y = fun l ↦ (t * a l) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
      (Unit × Unit) → ℂ,
      A = fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = ⨆ l : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2),
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize 5 2 1))) 1
        (twistField 1 Y) l‖ := ⟨_, rfl⟩
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ⨆ q : Multiscale.LevelBond
      (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
      5 1 Ω × (Unit × Unit),
      ‖((Multiscale.levelLineSumMatrix univ [0, 1] 5 1 Ω
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
              (Unit × Unit) → _) *ᵥ A) q‖ :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hX : 0 ≤ (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * (4 * t)) := by positivity
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = 20 * (Fintype.card (Fin 2) : ℝ) * α₀ *
      (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * (4 * t)) +
      2 * (1 + 0) * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * (4 * t)) ^ 2 + Q := ⟨_, rfl⟩
  have hR : 0 ≤ 20 * (Fintype.card (Fin 2) : ℝ) * α₀ *
      (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * (4 * t)) +
      2 * (1 + 0) * (((5 : ℕ) : ℝ) ^ 3 * Fintype.card Unit * (4 * t)) ^ 2 := by positivity
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; linarith
  have hloop := Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage a ha
  refine ⟨Y, A, α₀, α₁, 4 * t, 0, by decide, fun μ ↦ by fin_cases μ <;> simp,
    fun c ↦ by rw [hA], hα₀0, hα₁0, by positivity, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    a, t, ht0, fun l ↦ by rw [hY], hloop.1, hloop.2.1, hloop.2.2.2⟩
  · rw [hc2, hc1, h5]
    nlinarith
  · rw [hc2, hc1, h5]
    nlinarith
  · rw [hα₁]
    linarith
  · intro l
    rw [hℓ, one_pow, inv_one, mul_one, hα₀]
    exact le_ciSup (Set.finite_range fun l : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) ↦
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize 5 2 1))) 1
        (twistField 1 Y) l‖).bddAbove l
  · intro l
    rw [hℓ, inv_one, mul_one]
    have h4t : 0 ≤ 4 * t := by positivity
    refine (Multiscale.l2_opNorm_le_card_mul_of_forall_norm_apply_le h4t fun i j ↦ ?_).trans
      (by rw [hc1, one_mul])
    rw [hY, Multiscale.smul_one_selfAdjoint_unit_apply, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg ht0.le]
    nlinarith [ha4 l]
  · unfold Multiscale.flatLandauCodiff
    rw [← mulVec_mulVec]
    have hdiv : ((Multiscale.torusDiffMatrix
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit)))).submatrix
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))) (Unit × Unit) → _)
          (Subtype.val : {x : (Fin 2 → ZMod (towerSize 5 2 1)) × (Unit × Unit) //
            x.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))} → _))ᴴ *ᵥ A = 0 := by
      funext s
      rw [conjTranspose_submatrix, Pi.zero_apply]
      have hs := conjTranspose_torusDiffMatrix_one_mulVec_smul_one_apply (fun l ↦ t * a l)
        s.1.1 s.1.2
      have hdt : Abelian.divergence (Pi.single · 1) (fun l ↦ t * a l) = 0 := by
        have e : (fun l ↦ t * a l) = t • a := rfl
        rw [e, map_smul]
        exact (congrArg (fun f ↦ t • f) hloop.1).trans (smul_zero t)
      rw [hdt, Pi.zero_apply, Complex.ofReal_zero] at hs
      refine Eq.trans ?_ hs
      have hall : ∀ r : ((Fin 2 → ZMod (towerSize 5 2 1)) × Fin 2) × (Unit × Unit),
          r.1.1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))) ∨
            r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))) :=
        fun _ ↦ Or.inl (mem_univ _)
      subst hA hY
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
    rw [hdiv, mulVec_zero]
  · intro s i
    have h := le_ciSup (f := fun q : Multiscale.LevelBond
        (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
        5 1 Ω × (Unit × Unit) ↦
      ‖((Multiscale.levelLineSumMatrix univ [0, 1] 5 1 Ω
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
              (Unit × Unit) → _) *ᵥ A) q‖)
      (Set.finite_range _).bddAbove (retainedLevelBond hΩ s.1 s.2, i)
    rw [← hQ] at h
    have hfac : ((((5 : ℕ) : ℝ) ^ (1 - (s.1 : ℕ))) ^ Fintype.card (Fin 2))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    have hnn := norm_nonneg (((Multiscale.levelLineSumMatrix univ [0, 1] 5 1 Ω
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))
              (Unit × Unit) → _) *ᵥ A)
          (retainedLevelBond hΩ s.1 s.2, i))
    have h6 : Q ≤ α₁ := by rw [hα₁]; linarith
    rw [hc2, h5, zero_mul, add_zero]
    calc ((((5 : ℕ) : ℝ) ^ (1 - (s.1 : ℕ))) ^ Fintype.card (Fin 2))⁻¹ * _ ≤ 1 * _ :=
          mul_le_mul_of_nonneg_right hfac hnn
      _ ≤ α₁ := by linarith
      _ ≤ 2 * 2 * 5 * α₁ := by linarith
  · intro h
    have h1 := congrFun h ⟨((![3, 2], 0), ((), ())), Or.inl (mem_univ _)⟩
    have h23 : (2 : ZMod (towerSize 5 2 1)) ≠ 3 := by decide
    have h34 : (3 : ZMod (towerSize 5 2 1)) ≠ 4 := by decide
    rw [hA, hY, ha] at h1
    simp [Multiscale.smul_one_selfAdjoint_unit_apply, ht0.ne', h23, h34] at h1

end LatticeGauge
