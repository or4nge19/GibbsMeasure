/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceProposition
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion

/-!
# A witness of CMP 99a Proposition 3 at the flat background with a non-zero field and source

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
C.md:221 (Proposition 3): the premises of `exists_norm_le_card_mul_of_twistField_landau` are met
by a non-zero field whose source `J = Δ₁ A` is non-zero, on the torus `(ℤ/3)²` at depth `0`.

* `exists_twistField_landau_witness`: for every `L ≥ 2` and every constant `B ≥ 0`, the `1 × 1`
  Hermitian field `Y(x, μ) = t` if `μ = 0` and `x₂ = 0`, `0` otherwise
  (`t = (144 L³ (B + 1))⁻¹`), meets every premise of the proposition at suitable constants, its
  vectorisation is non-zero and divergence-free, and its source is non-zero (`Δ₁ A = 2t` at the
  bond `(0, e₁)`).

NOT SHOWN by the witness: a field at depth `k ≥ 1` (several layers; the separation clause is vacuous
at depth `0`); a non-abelian field; a field with `ℛ 𝒟ᴴ A = 0` and `𝒟ᴴ A ≠ 0`; that the bounds of the
conclusion are attained or sharp.
At depth `0` every bond is a constraint row (`Q₀ = 1`), so `H B = A` and the fluctuation `A − H B`
of (1.57)–(1.59) is `0`: the witness shows that the premises are jointly satisfiable with `A ≠ 0`
and `Δ₁ A ≠ 0`; it does not exercise the fluctuation bound, the Landau rows or the layers.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

/-- A real multiple of the unit `1 × 1` matrix, read as a self-adjoint element: its entry is the
real number. -/
theorem smul_one_selfAdjoint_unit_apply (s : ℝ) (i j : Unit) :
    (((s • (1 : selfAdjoint (Matrix Unit Unit ℂ)) : selfAdjoint (Matrix Unit Unit ℂ)) :
      Matrix Unit Unit ℂ) i j) = (s : ℂ) := by
  simp [selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.smul_apply, Complex.real_smul]

/-- The divergence of the vectorised witness field vanishes: the field along `e₁` does not depend on
the first coordinate. -/
theorem witnessField_divergence_eq_zero (t : ℝ) (y : Fin 2 → ZMod 3) (i : Unit × Unit) :
    ((torusDiffMatrix (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit))))ᴴ *ᵥ
      fun r : ((Fin 2 → ZMod 3) × Fin 2) × (Unit × Unit) ↦
        ((((if r.1.2 = 0 ∧ r.1.1 1 = 0 then t else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :
          selfAdjoint (Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) r.2.1 r.2.2)) (y, i) = 0 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (Unit × Unit) ↦ v i)
    (euclideanField_conjTranspose_covariantDiffMatrix_mulVec
      (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3)) 1
      (fun r : ((Fin 2 → ZMod 3) × Fin 2) × (Unit × Unit) ↦
        ((((if r.1.2 = 0 ∧ r.1.1 1 = 0 then t else 0) • (1 : selfAdjoint (Matrix Unit Unit ℂ)) :
          selfAdjoint (Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) r.2.1 r.2.2)) y)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa [euclideanField, Fin.sum_univ_two, Pi.single_apply, h10, smul_one_selfAdjoint_unit_apply]
    using h

/-- The source of the witness at the bond `(0, e₁)`: `(∂*∂ Y)(0, e₁) = 2t`. -/
theorem witnessField_curlAdjointCurl_apply (t : ℝ) :
    curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3))
        (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → unitary (Matrix Unit Unit ℂ)) 1
        (fun l ↦ ((((if l.dir = 0 ∧ l.site 1 = 0 then t else 0) •
          (1 : selfAdjoint (Matrix Unit Unit ℂ)) : selfAdjoint (Matrix Unit Unit ℂ)) :
            Matrix Unit Unit ℂ))) ⟨0, 0⟩ () () = 2 * (t : ℂ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hz1 : (1 : ZMod 3) ≠ 0 := by decide
  have hzm : (-1 : ZMod 3) ≠ 0 := by decide
  rw [curlAdjointCurl_eq]
  simp only [one_pow, inv_one, one_smul, Fin.sum_univ_two, covariantSquareCurl_apply,
    Pi.one_apply, unitaryConj_apply, OneMemClass.coe_one, star_one, one_mul, mul_one,
    Matrix.sub_apply, Matrix.add_apply, smul_one_selfAdjoint_unit_apply]
  simp [h10, hz1, hzm]
  ring

/-- **A witness of `exists_norm_le_card_mul_of_twistField_landau` with a non-zero field and a
non-zero source** (CMP 99a Proposition 3 at the flat background, C.md:221, the extract). At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. For every
`L ≥ 2` and every value `B ≥ 0` of the constant of the proposition, on the torus `(ℤ/3)²` at depth
`0` (`Ω_j` the whole torus; the separation clause of the proposition is vacuous at depth `0`) with
the axial order `[0, 1]`, the `1 × 1` Hermitian field `Y(x, μ) = t` for `μ = 0` and `x₂ = 0`, `0`
otherwise, `t = (144 L³ (B + 1))⁻¹`, satisfies every other premise of the proposition with
`b = t`, `C₂ = 0`, `α₀` the largest `|D*∂ e^{iY}|` and `α₁` large enough for (1.61) and the data
bound; its vectorisation `A` is non-zero and divergence-free, and its source `Δ₁ A` is non-zero.
NOT SHOWN: a field at depth `k ≥ 1` (several layers, the separation and the multiscale averages in
play); a non-abelian field; a field with `ℛ 𝒟ᴴ A = 0` and `𝒟ᴴ A ≠ 0`; that the bounds of the
conclusion are attained.
At depth `0` every bond is a constraint row (`Q₀ = 1`), so `H B = A` and the fluctuation `A − H B`
of (1.57)–(1.59) is `0`: the witness shows that the premises are jointly satisfiable with `A ≠ 0`
and `Δ₁ A ≠ 0`; it does not exercise the fluctuation bound, the Landau rows or the layers. -/
theorem exists_twistField_landau_witness {L : ℕ} (hL : 2 ≤ L) (B : ℝ) (hB : 0 ≤ B) :
    ∃ (Y : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → selfAdjoint (Matrix Unit Unit ℂ))
      (A : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → ℂ) (α₀ α₁ b C₂ : ℝ),
      IsMultiscaleGeometry L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) ∧
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2))) ∧
      (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2) ∧
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ b ∧ 0 ≤ C₂ ∧
      72 * (Fintype.card (Fin 2) : ℝ) * B * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      50 * (Fintype.card (Fin 2) : ℝ) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ≤ 1 ∧
      20 * (Fintype.card (Fin 2) : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card Unit * b) +
        2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2 ≤ α₀ + α₁ ∧
      (∀ l : LatticeLink (Fin 2 → ZMod 3) (Fin 2),
        ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3)) 1 (twistField 1 Y) l‖ ≤
          α₀ * (layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) l.site ^ 3)⁻¹) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod 3) (Fin 2), ‖(Y l : Matrix Unit Unit ℂ)‖ ≤
        b * (layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) l.site)⁻¹) ∧
      flatLandauCodiff (Unit × Unit) [0, 1] L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) *ᵥ
        A = 0 ∧
      (∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card (Fin 2))⁻¹ *
        ‖((levelLineSumMatrix univ [0, 1] L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3)))
          (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _) *ᵥ A) (c, i)‖ ≤
        2 * (Fintype.card (Fin 2) : ℝ) * L * α₁ + C₂ * ((L : ℝ) ^ 3 * Fintype.card Unit * b) ^ 2) ∧
      A ≠ 0 ∧
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3))
          (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit))))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _)
        (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _) *ᵥ A) ≠ 0 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hP : 0 < 144 * (L : ℝ) ^ 3 * (B + 1) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (144 * (L : ℝ) ^ 3 * (B + 1))⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.2 hP
  have hPt : 144 * (L : ℝ) ^ 3 * (B + 1) * t = 1 := by rw [ht]; exact mul_inv_cancel₀ hP.ne'
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hc1 : (Fintype.card Unit : ℝ) = 1 := by simp
  have hℓ : ∀ x : Fin 2 → ZMod 3,
      layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) x = 1 := fun x ↦ by
    simp [layerScale, layer]
  have hX : 0 ≤ 144 * (L : ℝ) ^ 3 * t := mul_nonneg (by positivity) ht0.le
  have hBX : 0 ≤ B * (144 * (L : ℝ) ^ 3 * t) := mul_nonneg hB hX
  have e2 : 144 * (L : ℝ) ^ 3 * (B + 1) * t = B * (144 * (L : ℝ) ^ 3 * t) +
      144 * (L : ℝ) ^ 3 * t := by ring
  -- the field and its constants
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → selfAdjoint (Matrix Unit Unit ℂ),
      Y = fun l ↦ (if l.dir = 0 ∧ l.site 1 = 0 then t else 0) •
        (1 : selfAdjoint (Matrix Unit Unit ℂ)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → ℂ,
      A = fun c ↦ (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix Unit Unit ℂ) c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = ⨆ l : LatticeLink (Fin 2 → ZMod 3) (Fin 2),
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3)) 1 (twistField 1 Y) l‖ :=
    ⟨_, rfl⟩
  have hα₀0 : 0 ≤ α₀ := by rw [hα₀]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ⨆ q : LevelBond (univ : Finset (Fin 2 → ZMod 3)) L 0
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) × (Unit × Unit),
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ Fintype.card (Fin 2))⁻¹ *
        ‖((levelLineSumMatrix univ [0, 1] L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3)))
          (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _) *ᵥ A) q‖ :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact Real.iSup_nonneg fun _ ↦ mul_nonneg (inv_nonneg.2 (by positivity)) (norm_nonneg _)
  have hR : 0 ≤ 20 * (Fintype.card (Fin 2) : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card Unit * t) +
      2 * (1 + 0) * ((L : ℝ) ^ 3 * Fintype.card Unit * t) ^ 2 := by
    have h1 : 0 ≤ (L : ℝ) ^ 3 * Fintype.card Unit * t := mul_nonneg (by positivity) ht0.le
    have h2 : 0 ≤ 20 * (Fintype.card (Fin 2) : ℝ) * α₀ := mul_nonneg (by positivity) hα₀0
    nlinarith [mul_nonneg h2 h1, sq_nonneg ((L : ℝ) ^ 3 * Fintype.card Unit * t)]
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = 20 * (Fintype.card (Fin 2) : ℝ) * α₀ *
      ((L : ℝ) ^ 3 * Fintype.card Unit * t) +
      2 * (1 + 0) * ((L : ℝ) ^ 3 * Fintype.card Unit * t) ^ 2 + Q := ⟨_, rfl⟩
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; linarith
  refine ⟨Y, A, α₀, α₁, t, 0, ⟨by omega, by simp, fun j _ h ↦ absurd h (Nat.not_lt_zero _),
    fun j h1 h2 ↦ absurd (h1.trans h2) (by norm_num)⟩, by decide, by decide,
    fun c ↦ by rw [hA], hα₀0, hα₁0, ht0.le, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc2, hc1]
    have e : 72 * 2 * B * ((L : ℝ) ^ 3 * 1 * t) = B * (144 * (L : ℝ) ^ 3 * t) := by ring
    linarith
  · rw [hc2, hc1]
    have e : 50 * 2 * ((L : ℝ) ^ 3 * 1 * t) = 100 / 144 * (144 * (L : ℝ) ^ 3 * t) := by ring
    linarith
  · rw [hα₁]
    linarith
  · intro l
    rw [hℓ, one_pow, inv_one, mul_one, hα₀]
    exact le_ciSup (Set.finite_range fun l : LatticeLink (Fin 2 → ZMod 3) (Fin 2) ↦
      ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3)) 1
        (twistField 1 Y) l‖).bddAbove l
  · intro l
    rw [hℓ, inv_one, mul_one]
    refine (l2_opNorm_le_card_mul_of_forall_norm_apply_le ht0.le fun i j ↦ ?_).trans
      (by rw [hc1, one_mul])
    rw [hY, smul_one_selfAdjoint_unit_apply, Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · exact (abs_of_pos ht0).le
    · simpa using ht0.le
  · unfold flatLandauCodiff
    rw [← mulVec_mulVec]
    have hdiv : ((torusDiffMatrix (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
        unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ] EuclideanSpace ℂ (Unit × Unit)))).submatrix
          (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _)
          (Subtype.val : {x : (Fin 2 → ZMod 3) × (Unit × Unit) //
            x.1 ∈ (univ : Finset (Fin 2 → ZMod 3))} → _))ᴴ *ᵥ A = 0 := by
      funext s
      rw [conjTranspose_submatrix, Pi.zero_apply]
      refine Eq.trans ?_ (witnessField_divergence_eq_zero t s.1.1 s.1.2)
      have hall : ∀ r : ((Fin 2 → ZMod 3) × Fin 2) × (Unit × Unit),
          r.1.1 ∈ (univ : Finset (Fin 2 → ZMod 3)) ∨
            r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (Fin 2 → ZMod 3)) :=
        fun _ ↦ Or.inl (mem_univ _)
      subst hA hY
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
    rw [hdiv, mulVec_zero]
  · intro c i
    have h := le_ciSup (f := fun q : LevelBond (univ : Finset (Fin 2 → ZMod 3)) L 0
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3))) × (Unit × Unit) ↦
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ Fintype.card (Fin 2))⁻¹ *
        ‖((levelLineSumMatrix univ [0, 1] L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 3)))
          (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) →
            unitary (EuclideanSpace ℂ (Unit × Unit) →L[ℂ]
              EuclideanSpace ℂ (Unit × Unit)))).submatrix id
          (Subtype.val : BondOn (univ : Finset (Fin 2 → ZMod 3)) (Unit × Unit) → _) *ᵥ A) q‖)
      (Set.finite_range _).bddAbove (c, i)
    rw [← hQ] at h
    have h4 : (1 : ℝ) ≤ 2 * (Fintype.card (Fin 2) : ℝ) * L := by rw [hc2]; nlinarith
    have h5 := le_mul_of_one_le_left hα₁0 h4
    have h6 : Q ≤ α₁ := by rw [hα₁]; linarith
    have h7 : (0 : ℝ) * ((L : ℝ) ^ 3 * Fintype.card Unit * t) ^ 2 = 0 := zero_mul _
    linarith
  · intro h
    have h1 := congrFun h ⟨((0, 0), ((), ())), Or.inl (mem_univ _)⟩
    rw [hA, hY] at h1
    simp [smul_one_selfAdjoint_unit_apply, ht0.ne'] at h1
  · intro h
    have h1 : curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod 3))
        (1 : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → unitary (Matrix Unit Unit ℂ)) 1
        (fun l ↦ (Y l : Matrix Unit Unit ℂ)) ⟨0, 0⟩ () () = 0 := by
      refine (curlForm_mulVec_vec_apply (fun l ↦ (Y l : Matrix Unit Unit ℂ)) 0 0 () ()).symm.trans
        ?_
      rw [← hA]
      exact congrFun h _
    rw [hY, witnessField_curlAdjointCurl_apply] at h1
    simp [ht0.ne'] at h1

end LatticeGauge.Multiscale
