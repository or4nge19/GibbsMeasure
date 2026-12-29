/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSpinLieAlgebra
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowSum
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Kronecker
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerCoercive

/-!
# Coercivity of the flat tower: the one-step axial bound for every field

The Gaussian tower of lattice gauge theory at the flat background is the abelian tower tensored
with the identity of the Lie algebra. This file owns the one-step input of its coercivity: the
axial-gauge bound for EVERY abelian field, the part on the axial trees included.

## Main results

* `LatticeGauge.Abelian.sum_sq_torusBlockAverage_le`: `‖Q B‖² ≤ c_Q ‖B‖²` for the double-contour
  average `Q = torusBlockAverage`, `c_Q = R · d R`, `R = 2 (2 d L + 2 L)`.
* `LatticeGauge.Abelian.sum_sq_le_of_torusAxialLink`: for every field `B` on `(ℤ/LN)^ι`,
  `‖B‖² ≤ 2 C₁ ‖curl B‖² + 4 L^d ‖Q B‖² + c_σ ∑_x B(l_x)²`, `l_x` the axial link of the site `x`,
  `C₁ = axialCurlConstant L d`, `c_σ = 1 + 32 d C₁ + 4 L^d c_Q`. The constants do not depend on
  `N`. With `Matrix.dotProduct_self_le_pow_mul_towerConstraint` and the curl contraction
  `LatticeGauge.Abelian.sum_sq_curl_torusBlockAverage_le` it gives the coercivity of the tower.
* `LatticeGauge.toMatrix_levelBasis_stepAverageDeriv_one`: at the flat background the matrix of
  the one-step linearised average of the tower in the bases `levelBasis b` is `Q ⊗ₖ 1`,
  `Q = Abelian.blockAverageMatrix`.
* `LatticeGauge.dotProduct_self_le_toMatrix_stepAverageDeriv_one`: the one-step bound in the real
  coordinates of the fields of a level, coordinate by coordinate of the Lie algebra.
* `LatticeGauge.dotProduct_curl_toMatrix_stepAverageDeriv_one_le`: the flat one-step matrix
  contracts the curl form by `L⁴ / L^d`.
* `LatticeGauge.dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one`: at the flat
  background the quadratic form of the Hessian matrix of the tower is the curl form.
* `LatticeGauge.dotProduct_levelAxialSlice_mulVec`: the axial slice of depth `j` measures the
  field on the axial links of the sites of level `K - j`.
* `LatticeGauge.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one`: **the flat tower is
  coercive, uniformly in the volume**:
  `min(1, w) Λ^{-k} ‖x‖² ≤ ⟨x, (H(1) + Sᵀ S + w Q_kᵀ Q_k) x⟩`, `Λ` independent of `N` and `K`.
* `LatticeGauge.Abelian.dotProduct_self_le_transpose_blockAverageMatrix_mulVec`,
  `LatticeGauge.dotProduct_self_le_pow_mul_transpose_towerConstraint_one`: the transposed constraint
  of the flat tower is bounded below, `‖η‖² ≤ (L^d)^k ‖Q_kᵀ η‖²` (the face field is a right
  inverse of the block average).

Searched (ONE-LOOP r15 `searches.txt`, entries 4-*, 4m): no norm bound of `torusBlockAverage` in
this form and no axial bound for fields that do not vanish on the trees in the carrier, lgt or
Mathlib at the pin (`LatticeGauge.Abelian.sum_sq_le_of_axial` assumes the vanishing).

## References

* T. Bałaban, CMP 95 (1984), §1, (1.69)–(1.72) (the axial gauge holds the gauge directions).
-/

@[expose] public section

open Finset Matrix
open scoped Kronecker

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The double-contour average is bounded**: `‖Q B‖² ≤ c_Q ‖B‖²`,
`c_Q = R · d R`, `R = 2 (2 d L + 2 L)` (the Schur bound
`LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le` of its matrix). -/
theorem sum_sq_torusBlockAverage_le (B : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∑ c, torusBlockAverage L N B c ^ 2 ≤
      2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * ∑ l, B l ^ 2 := by
  have h := LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le (L := L) (N := N) B
  rwa [blockAverageMatrix_mulVec] at h

/-- **The one-step axial bound for every field**: for every field `B` on `(ℤ/LN)^ι`,
`‖B‖² ≤ 2 C₁ ‖curl B‖² + 4 L^d ‖Q B‖² + c_σ ∑_x B(l_x)²`, `l_x` the link of the axial tree at `x`
(`torusAxialLink`), `C₁ = axialCurlConstant L d`, `c_σ = 1 + 32 d C₁ + 4 L^d c_Q`, `c_Q` the
constant of `sum_sq_torusBlockAverage_le`: the part of `B` off the axial trees obeys
`sum_sq_le_of_axial`, its tree part is bounded by the sum over the sites, and the curl and the
average are bounded (`sum_sq_curl_le`, `sum_sq_torusBlockAverage_le`). -/
theorem sum_sq_le_of_torusAxialLink {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∑ l, B l ^ 2 ≤ 2 * axialCurlConstant L (Fintype.card ι) * ∑ p, curl (Pi.single · 1) B p ^ 2 +
      4 * (L : ℝ) ^ Fintype.card ι * ∑ c, torusBlockAverage L N B c ^ 2 +
      (1 + 32 * Fintype.card ι * axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
          (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) *
        ∑ x, (torusAxialLink o x).elim 0 fun l ↦ B l ^ 2 := by
  classical
  set d := Fintype.card ι
  set C₁ := axialCurlConstant L d with hC₁def
  set cQ : ℝ := 2 * (2 * d * L + 2 * L) * (d * (2 * (2 * d * L + 2 * L))) with hcQ
  have hC₁ : 0 ≤ C₁ := by rw [hC₁def, axialCurlConstant]; positivity
  have hcQ0 : 0 ≤ cQ := by positivity
  have hLd : 0 ≤ (L : ℝ) ^ d := by positivity
  set Bt : LatticeLink (ι → ZMod (L * N)) ι → ℝ :=
    fun l ↦ if ∃ x, torusAxialLink o x = some l then B l else 0 with hBt
  have hB' : ∀ x l, torusAxialLink o x = some l → (B - Bt) l = 0 := fun x l h ↦ by
    simp only [Pi.sub_apply, hBt, ite_eq_left (⟨x, h⟩ : ∃ x, torusAxialLink o x = some l), sub_self]
  have hax := sum_sq_le_of_axial ho ho' hB'
  have hsplit : ∑ l, B l ^ 2 = ∑ l, (B - Bt) l ^ 2 + ∑ l, Bt l ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases h : ∃ x, torusAxialLink o x = some l
    · simp only [Pi.sub_apply, hBt, ite_eq_left h, sub_self]
      ring
    · simp only [Pi.sub_apply, hBt, ite_eq_right h, sub_zero]
      ring
  have htree : ∑ l, Bt l ^ 2 ≤ ∑ x, (torusAxialLink o x).elim 0 fun l ↦ B l ^ 2 := by
    calc ∑ l, Bt l ^ 2 ≤ ∑ l, ∑ x, (if torusAxialLink o x = some l then B l ^ 2 else 0) := by
          refine sum_le_sum fun l _ ↦ ?_
          by_cases h : ∃ x, torusAxialLink o x = some l
          · obtain ⟨x₀, hx₀⟩ := h
            have h1 := single_le_sum (f := fun x ↦ if torusAxialLink o x = some l then B l ^ 2
              else 0) (fun x _ ↦ by split_ifs <;> positivity) (mem_univ x₀)
            simp only [hBt, ite_eq_left (⟨x₀, hx₀⟩ : ∃ x, torusAxialLink o x = some l),
              ite_eq_left hx₀] at h1 ⊢
            exact h1
          · simp only [hBt, ite_eq_right h]
            rw [zero_pow two_ne_zero]
            exact sum_nonneg fun x _ ↦ by split_ifs <;> positivity
      _ = ∑ x, ∑ l, (if torusAxialLink o x = some l then B l ^ 2 else 0) := sum_comm
      _ = ∑ x, (torusAxialLink o x).elim 0 fun l ↦ B l ^ 2 := by
          refine sum_congr rfl fun x _ ↦ ?_
          cases h : torusAxialLink o x with
          | none => simp
          | some l₀ => simp
  have hsq : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
    nlinarith [sq_nonneg (u + v)]
  have hcurl : ∑ p, curl (Pi.single · 1) (B - Bt) p ^ 2 ≤
      2 * ∑ p, curl (Pi.single · 1) B p ^ 2 + 2 * (16 * d * ∑ l, Bt l ^ 2) := by
    have h16 := sum_sq_curl_le (M := L * N) Bt
    calc ∑ p, curl (Pi.single · 1) (B - Bt) p ^ 2 ≤
          ∑ p, (2 * curl (Pi.single · 1) B p ^ 2 + 2 * curl (Pi.single · 1) Bt p ^ 2) := by
          refine sum_le_sum fun p _ ↦ ?_
          rw [map_sub, Pi.sub_apply]
          exact hsq _ _
      _ = 2 * ∑ p, curl (Pi.single · 1) B p ^ 2 + 2 * ∑ p, curl (Pi.single · 1) Bt p ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by linarith
  have hQ : ∑ c, torusBlockAverage L N (B - Bt) c ^ 2 ≤
      2 * ∑ c, torusBlockAverage L N B c ^ 2 + 2 * (cQ * ∑ l, Bt l ^ 2) := by
    have hq := sum_sq_torusBlockAverage_le (L := L) (N := N) Bt
    calc ∑ c, torusBlockAverage L N (B - Bt) c ^ 2 ≤
          ∑ c, (2 * torusBlockAverage L N B c ^ 2 + 2 * torusBlockAverage L N Bt c ^ 2) := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [map_sub, Pi.sub_apply]
          exact hsq _ _
      _ = 2 * ∑ c, torusBlockAverage L N B c ^ 2 + 2 * ∑ c, torusBlockAverage L N Bt c ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by linarith
  have p1 := mul_le_mul_of_nonneg_left hcurl hC₁
  have p2 := mul_le_mul_of_nonneg_left hQ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLd)
  have hσ : 0 ≤ 1 + 32 * (d : ℝ) * C₁ + 4 * (L : ℝ) ^ d * cQ := by positivity
  have p3 := mul_le_mul_of_nonneg_left htree hσ
  have hBt0 : 0 ≤ ∑ l, Bt l ^ 2 := sum_nonneg fun l _ ↦ sq_nonneg _
  nlinarith [hax, hsplit, p1, p2, p3]

/-- **The transposed double-contour average is bounded below**: `‖η‖² ≤ L^d ‖Qᵀ η‖²` for the
matrix `Q` of `torusBlockAverage`: the face field is a right inverse of `Q`
(`torusBlockAverage_faceField`) with `‖faceField B‖² ≤ L^d ‖B‖²` (`sum_sq_faceField_le`). -/
theorem dotProduct_self_le_transpose_blockAverageMatrix_mulVec
    (η : LatticeLink (ι → ZMod N) ι → ℝ) :
    η ⬝ᵥ η ≤ (L : ℝ) ^ Fintype.card ι *
      ((blockAverageMatrix ι L N)ᵀ *ᵥ η ⬝ᵥ (blockAverageMatrix ι L N)ᵀ *ᵥ η) := by
  refine Matrix.dotProduct_self_le_mul_transpose_mulVec_of_mul_eq_one
    (Q := blockAverageMatrix ι L N) (J := LinearMap.toMatrix' (faceField L N)) ?_ (fun y ↦ ?_) η
  · rw [blockAverageMatrix, ← LinearMap.toMatrix'_comp]
    have h : torusBlockAverage (ι := ι) L N ∘ₗ faceField (ι := ι) L N = LinearMap.id :=
      LinearMap.ext fun B ↦ torusBlockAverage_faceField B
    rw [h, LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec]
    simpa only [dotProduct, sq] using sum_sq_faceField_le (L := L) (N := N) y

end LatticeGauge.Abelian

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

/-- **At the flat background the one-step matrix of the tower is the abelian block average
tensored with the identity**: in the bases `levelBasis b`, the matrix of the linearised average
`q(1)` from level `n + 1` to level `n` is `Q ⊗ₖ 1`, `Q = Abelian.blockAverageMatrix`
(`coe_stepAverageDeriv_one`, `linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul`). -/
theorem toMatrix_levelBasis_stepAverageDeriv_one (n : ℕ) :
    LinearMap.toMatrix (levelBasis b (n + 1)) (levelBasis b n)
      (stepAverageDeriv L (towerSize L N n)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)).toLinearMap =
      Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ) := by
  ext ⟨c, a⟩ ⟨l, a'⟩
  erw [LinearMap.toMatrix_apply]
  rw [levelBasis_repr_apply, levelBasis_apply]
  have hx : (fun l'' ↦ ∑ a'', (Pi.single (l, a') (1 : ℝ) :
      LatticeLink (ι → ZMod (L * towerSize L N n)) ι × κ → ℝ) (l'', a'') • (b a'' : A)) =
      fun l'' ↦ (((Pi.single l (b a') :
        LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A) l'' : selfAdjoint A) :
          A) := by
    funext l''
    by_cases h : l'' = l
    · subst h
      simp [Pi.single_apply]
    · have h1 : ∀ x, (Pi.single (l, a') (1 : ℝ) :
          LatticeLink (ι → ZMod (L * towerSize L N n)) ι × κ → ℝ) (l'', x) = 0 := fun x ↦
        Pi.single_eq_of_ne (fun hx ↦ h (congrArg Prod.fst hx)) _
      simp only [h1, zero_smul, Finset.sum_const_zero]
      rw [Pi.single_eq_of_ne h]
      rfl
  have key := linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul (L := L)
    (N := towerSize L N n) (fun a'' ↦ (b a'' : A)) (Pi.single (l, a') 1) c
  rw [hx, ← coe_stepAverageDeriv_one] at key
  have key2 : stepAverageDeriv L (towerSize L N n)
      (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A) (Pi.single l (b a')) c =
      ∑ a'', (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ))
        (c, a'') (l, a') • b a'' := by
    apply Subtype.ext
    rw [key]
    simp [mulVec_single]
  change b.repr (stepAverageDeriv L (towerSize L N n)
      (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A) (Pi.single l (b a')) c) a =
    (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ)) (c, a) (l, a')
  rw [key2, ← b.equivFun_symm_apply, ← b.equivFun_apply, b.equivFun.apply_symm_apply]

/-- **The one-step axial bound of the flat tower in the coordinates of the fields**: for levels
`m = n + 1`, every coordinate vector `x` of the fields of level `m` satisfies
`‖x‖² ≤ 2 C₁ ‖(curl ⊗ 1) x‖² + 4 L^d ‖q x‖² + c_σ ∑_a ∑_z x(l_z, a)²`, `q` the matrix of the
one-step linearised average at the flat background (through `levelCast`), `l_z` the axial link of
the site `z` of level `m` (`levelAxialLink`), with the constants of
`Abelian.sum_sq_le_of_torusAxialLink`: in every coordinate `a` of the Lie algebra it is the
abelian bound (`toMatrix_levelBasis_stepAverageDeriv_one`, `Matrix.kronecker_one_mulVec_apply`). -/
theorem dotProduct_self_le_toMatrix_stepAverageDeriv_one {K : ℕ} {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {m n : ℕ} (hm : m = n + 1) (x : levelCoordIndex ι κ L N m → ℝ) :
    x ⬝ᵥ x ≤ 2 * Abelian.axialCurlConstant L (Fintype.card ι) *
        ((LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N m)) (Pi.single · 1)) ⊗ₖ
          (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
            (X := ι → ZMod (towerSize L N m)) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) +
      4 * (L : ℝ) ^ Fintype.card ι *
        ((LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap)) *ᵥ x ⬝ᵥ
          (LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap)) *ᵥ x) +
      (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
          (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) *
        ∑ a, ∑ z, (levelAxialLink L N o m z).elim 0 fun l ↦ x (l, a) ^ 2 := by
  subst hm
  have hcast : (stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
      (levelCast ι A L N (rfl : n + 1 = n + 1)).toLinearMap =
      (stepAverageDeriv L (towerSize L N n)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)).toLinearMap := by
    rw [levelFieldN_one]
    rfl
  rw [hcast, toMatrix_levelBasis_stepAverageDeriv_one]
  have e1 : x ⬝ᵥ x = ∑ a, ∑ l, x (l, a) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, sq]
    exact sum_comm
  have e2 : (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (n + 1)))
      (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
        (X := ι → ZMod (towerSize L N (n + 1))) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x =
      ∑ a, ∑ p, Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_one_mulVec_apply,
      LinearMap.toMatrix'_mulVec, sq]
    exact sum_comm
  have e3 : (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ
      (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x =
      ∑ a, ∑ c, Abelian.torusBlockAverage L (towerSize L N n) (fun l ↦ x (l, a)) c ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_
    have h := kronecker_one_mulVec_apply (Abelian.blockAverageMatrix ι L (towerSize L N n))
      (x : LatticeLink (ι → ZMod (L * towerSize L N n)) ι × κ → ℝ) c a
    rw [Abelian.blockAverageMatrix_mulVec] at h
    rw [sq]
    exact congrArg₂ (· * ·) h h
  have key : ∑ a, ∑ l, x (l, a) ^ 2 ≤ 2 * Abelian.axialCurlConstant L (Fintype.card ι) *
        ∑ a, ∑ p, Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p ^ 2 +
      4 * (L : ℝ) ^ Fintype.card ι *
        ∑ a, ∑ c, Abelian.torusBlockAverage L (towerSize L N n) (fun l ↦ x (l, a)) c ^ 2 +
      (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
          (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) *
        ∑ a, ∑ z, (levelAxialLink L N o (n + 1) z).elim 0 fun l ↦ x (l, a) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun a _ ↦ Abelian.sum_sq_le_of_torusAxialLink (N := towerSize L N n) ho ho'
      (fun l ↦ x (l, a))
  rw [← e1, ← e2, ← e3] at key
  exact key

/-- **The flat one-step matrix of the tower contracts the curl**: for levels `m = n + 1`,
`‖(curl ⊗ 1) q x‖² ≤ (L⁴ / L^d) ‖(curl ⊗ 1) x‖²`, `q` the matrix of the one-step linearised
average at the flat background (through `levelCast`): coordinate by coordinate of the Lie algebra
this is `Abelian.sum_sq_curl_torusBlockAverage_le`. -/
theorem dotProduct_curl_toMatrix_stepAverageDeriv_one_le {K : ℕ} {m n : ℕ} (hm : m = n + 1)
    (x : levelCoordIndex ι κ L N m → ℝ) :
    (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N n)) (Pi.single · 1)) ⊗ₖ
        (1 : Matrix κ κ ℝ)) *ᵥ ((LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap)) *ᵥ x) ⬝ᵥ
      (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N n)) (Pi.single · 1)) ⊗ₖ
        (1 : Matrix κ κ ℝ)) *ᵥ ((LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap)) *ᵥ x) ≤
      (L : ℝ) ^ 4 / (L : ℝ) ^ Fintype.card ι *
        ((LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N m)) (Pi.single · 1)) ⊗ₖ
          (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
            (X := ι → ZMod (towerSize L N m)) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) := by
  subst hm
  have hcast : (stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
      (levelCast ι A L N (rfl : n + 1 = n + 1)).toLinearMap =
      (stepAverageDeriv L (towerSize L N n)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)).toLinearMap := by
    rw [levelFieldN_one]
    rfl
  rw [hcast, toMatrix_levelBasis_stepAverageDeriv_one]
  have e2 : (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (n + 1)))
      (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
        (X := ι → ZMod (towerSize L N (n + 1))) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x =
      ∑ a, ∑ p, Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_one_mulVec_apply,
      LinearMap.toMatrix'_mulVec, sq]
    exact sum_comm
  have hQa : ∀ a, (fun y ↦ ((Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ
      (1 : Matrix κ κ ℝ)) *ᵥ x) (y, a)) =
      Abelian.torusBlockAverage L (towerSize L N n) (fun l ↦ x (l, a)) := fun a ↦ funext fun c ↦ by
    have h := kronecker_one_mulVec_apply (Abelian.blockAverageMatrix ι L (towerSize L N n))
      (x : LatticeLink (ι → ZMod (L * towerSize L N n)) ι × κ → ℝ) c a
    rw [Abelian.blockAverageMatrix_mulVec] at h
    exact h
  have e4 : (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N n)) (Pi.single · 1)) ⊗ₖ
      (1 : Matrix κ κ ℝ)) *ᵥ ((Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ
        (1 : Matrix κ κ ℝ)) *ᵥ x) ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
          (X := ι → ZMod (towerSize L N n)) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ
        ((Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) =
      ∑ a, ∑ p, Abelian.curl (Pi.single · 1)
        (Abelian.torusBlockAverage L (towerSize L N n) (fun l ↦ x (l, a))) p ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun p _ ↦ ?_
    have h := kronecker_one_mulVec_apply (LinearMap.toMatrix' (Abelian.curl
      (X := ι → ZMod (towerSize L N n)) (Pi.single · 1)))
      ((Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x) p a
    rw [hQa a, LinearMap.toMatrix'_mulVec] at h
    rw [sq]
    exact congrArg₂ (· * ·) h h
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have key : (L : ℝ) ^ Fintype.card ι * ∑ a, ∑ p, Abelian.curl (Pi.single · 1)
      (Abelian.torusBlockAverage L (towerSize L N n) (fun l ↦ x (l, a))) p ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ a, ∑ p, Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p ^ 2 := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun a _ ↦ Abelian.sum_sq_curl_torusBlockAverage_le (N := towerSize L N n)
      (fun l ↦ x (l, a))
  rw [← e4, ← e2] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  exact (mul_comm _ _).trans_le key

/-- **At the flat background the quadratic form of the Hessian matrix of the tower is the curl
form**: for a cyclic `τ` and a basis `b` orthonormal for `τ`,
`‖(curl ⊗ 1) x‖² = xᵀ H(1) x` in the coordinates `levelBasis b` (`backgroundHessian_one`: the
form is `∑_p τ (F_p²)`, and `F_p = ∑_a (curl x^a)_p b_a`). -/
theorem dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one {K : ℕ}
    {τ : A →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (m : ℕ)
    (x : levelCoordIndex ι κ L N K → ℝ) :
    (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N K)) (Pi.single · 1)) ⊗ₖ
        (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
          (X := ι → ZMod (towerSize L N K)) (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x =
      x ⬝ᵥ (towerHessianMatrix b τ Finset.univ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m 0 *ᵥ x) := by
  rw [dotProduct_towerHessianMatrix_mulVec, backgroundHessian_one _ τ hτ]
  set Y := (levelBasis b K).equivFun.symm x
  have hr (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a : κ) :
      b.equivFun (Y l) a = x (l, a) := by
    rw [Module.Basis.equivFun_apply, ← levelBasis_repr_apply b Y (l, a),
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hF (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      (flatCurl (Pi.single · 1) Y p : A) =
        ∑ a, Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p • (b a : A) := by
    have h1 : flatCurl (Pi.single · 1) Y p =
        b.equivFun.symm (fun a ↦ Abelian.curl (Pi.single · 1) (fun l ↦ x (l, a)) p) := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext a
      rw [flatCurl_apply, map_sub, map_sub, map_add, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
        hr, hr, hr, hr, Abelian.curl_apply]
    rw [h1, b.equivFun_symm_apply]
    push_cast
    rfl
  simp only [dotProduct, Fintype.sum_prod_type, kronecker_one_mulVec_apply,
    LinearMap.toMatrix'_mulVec]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hF p, sum_mul_sum, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

section AxialSlice

variable {K : ℕ}

omit [Fintype ι] [DecidableEq κ] in
/-- **The centres carry no axial link**: a site `z` of level `m = n + 1` whose embedding is the
embedding of a site of level `n` is the centre of its block, which has no axial link. -/
theorem levelAxialLink_eq_none_of_levelEmbedN_eq {o : List ι} {m n : ℕ} (hm : m = n + 1)
    (hmK : m ≤ K) {z : ι → ZMod (towerSize L N m)} {w : ι → ZMod (towerSize L N n)}
    (hw : levelEmbedN L N K n w = levelEmbedN L N K m z) : levelAxialLink L N o m z = none := by
  subst hm
  have h1 := (levelEmbedN_succ_torusBlockCenter (L := L) (N := N) (K := K) (by omega) w).trans hw
  have h2 := levelEmbedN_injective hmK h1
  subst h2
  exact torusAxialLink_torusBlockCenter (L := L) (N := towerSize L N n) o w

/-- The axial slice applied to a vector: the coordinate `(l_x, a)`, `0` when the site has no axial
link. -/
theorem levelAxialSlice_mulVec_apply {o : List ι} {k d : ℕ}
    (x : levelCoordIndex ι κ L N (K - d) → ℝ) (g : towerGaugeIndex ι κ L N K k d) :
    (levelAxialSlice ι κ L N K o k d *ᵥ x) g =
      (levelAxialLink L N o (K - d) (towerIndex L N K (K - d) g.1.1)).elim 0
        fun l ↦ x (l, g.2) := by
  rcases h : levelAxialLink L N o (K - d) (towerIndex L N K (K - d) g.1.1) with _ | l
  · simp [mulVec, dotProduct, levelAxialSlice, h]
  · rw [Option.elim_some, mulVec, dotProduct, Finset.sum_eq_single (l, g.2)]
    · simp [levelAxialSlice, h]
    · rintro ⟨l', a'⟩ - hne
      simp only [levelAxialSlice, of_apply, h, Option.some.injEq]
      rw [ite_eq_right_iff.2, zero_mul]
      rintro ⟨rfl, rfl⟩
      exact absurd rfl hne
    · simp

/-- **The axial slice of depth `j` measures the field on the axial trees of level `K - j`**: for
`j < k ≤ K`, `‖σ_j x‖² = ∑_a ∑_z x(l_z, a)²`, `l_z` the axial link of the site `z` of level
`K - j` (`levelAxialLink`, `none` at the centres): the rows of `σ_j` are the sites of depth `j`,
which are the embeddings of the sites of level `K - j` that are not centres
(`towerIndex_levelEmbedN`, `mem_towerRoots_iff`, `levelAxialLink_eq_none_of_levelEmbedN_eq`). -/
theorem dotProduct_levelAxialSlice_mulVec {o : List ι} {k j : ℕ} (hj : j < k) (hk : k ≤ K)
    (x : levelCoordIndex ι κ L N (K - j) → ℝ) :
    (levelAxialSlice ι κ L N K o k j *ᵥ x) ⬝ᵥ (levelAxialSlice ι κ L N K o k j *ᵥ x) =
      ∑ a, ∑ z, (levelAxialLink L N o (K - j) z).elim 0 fun l ↦ x (l, a) ^ 2 := by
  set F : (ι → ZMod (towerSize L N (K - j))) → ℝ :=
    fun z ↦ ∑ a, (levelAxialLink L N o (K - j) z).elim 0 fun l ↦ x (l, a) ^ 2 with hF
  have e1 : (levelAxialSlice ι κ L N K o k j *ᵥ x) ⬝ᵥ (levelAxialSlice ι κ L N K o k j *ᵥ x) =
      ∑ g : towerDepthSites ι L N K k j, F (towerIndex L N K (K - j) g.1) := by
    simp only [dotProduct, Fintype.sum_prod_type, levelAxialSlice_mulVec_apply, hF]
    refine sum_congr rfl fun g _ ↦ sum_congr rfl fun a _ ↦ ?_
    cases levelAxialLink L N o (K - j) (towerIndex L N K (K - j) g.1) <;> simp [sq]
  have hrt (g : towerDepthSites ι L N K k j) :
      levelEmbedN L N K (K - j) (towerIndex L N K (K - j) g.1) = g.1 := by
    obtain ⟨w, hw⟩ := (mem_towerRoots_iff rfl).1 g.2.1
    rw [← hw, towerIndex_levelEmbedN (Nat.sub_le K j)]
  rw [e1]
  conv_rhs => rw [sum_comm]
  refine sum_of_injOn (fun g : towerDepthSites ι L N K k j ↦ towerIndex L N K (K - j) g.1)
    (fun g _ g' _ h ↦ Subtype.ext ((hrt g).symm.trans
      ((congrArg (levelEmbedN L N K (K - j)) h).trans (hrt g'))))
    (fun g _ ↦ mem_coe.2 (mem_univ _)) (fun z _ hz ↦ ?_) (fun g _ ↦ rfl)
  have hnone : levelAxialLink L N o (K - j) z = none := by
    by_contra hne
    refine hz ⟨⟨levelEmbedN L N K (K - j) z, (mem_towerRoots_iff rfl).2 ⟨z, rfl⟩,
      fun hmem ↦ hne ?_, hj⟩, mem_coe.2 (mem_univ _), towerIndex_levelEmbedN (Nat.sub_le K j) z⟩
    obtain ⟨w, hw⟩ := (mem_towerRoots_iff rfl).1 hmem
    exact levelAxialLink_eq_none_of_levelEmbedN_eq (by omega) (Nat.sub_le K j) hw
  simp only [hnone, Option.elim_none, sum_const_zero]

/-- **The flat tower is coercive, uniformly in the volume**: for a cyclic `τ`, a basis `b`
orthonormal for `τ`, an ordering `o` of the directions, `k ≤ K` and `w > 0`, the augmented
matrix of the Gaussian tower at the flat background satisfies
`min(1, w) Λ^{-k} ‖x‖² ≤ ⟨x, (H(1) + Sᵀ S + w Q_kᵀ Q_k) x⟩`, `S` the axial slice of the tower,
`Q_k` its composed constraint, `Λ = 1 + 2 C₁ + 4 L^d + c_σ + 4 L⁴`, `C₁ = axialCurlConstant L d`,
`c_σ` the constant of `Abelian.sum_sq_le_of_torusAxialLink`. `Λ` does not depend on `N` or `K`
(`Matrix.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice` with the one-step bound
`dotProduct_self_le_toMatrix_stepAverageDeriv_one`, the slice form
`dotProduct_levelAxialSlice_mulVec`, the curl contraction
`dotProduct_curl_toMatrix_stepAverageDeriv_one_le` and the curl form of the Hessian
`dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one`). -/
theorem div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one
    {τ : A →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {k : ℕ} (hk : k ≤ K) (m : ℕ) {w : ℝ} (hw : 0 < w)
    (x : levelCoordIndex ι κ L N K → ℝ) :
    min 1 w / (1 + 2 * Abelian.axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι +
        (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
          4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
            (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) +
        4 * (L : ℝ) ^ 4) ^ k * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((towerHessianMatrix b τ Finset.univ
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m 0 +
        (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
          (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
        Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
          (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k +
        w • ((Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
            k)ᵀ *
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
            k)) *ᵥ x) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hC₁ : 0 ≤ Abelian.axialCurlConstant L (Fintype.card ι) := by
    rw [Abelian.axialCurlConstant]; positivity
  have h1 : ∀ j < k, ∀ x : levelCoordIndex ι κ L N (K - j) → ℝ,
      x ⬝ᵥ x ≤ 2 * Abelian.axialCurlConstant L (Fintype.card ι) *
        ((LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (K - j)))
          (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
            (X := ι → ZMod (towerSize L N (K - j))) (Pi.single · 1)) ⊗ₖ
              (1 : Matrix κ κ ℝ)) *ᵥ x) +
      4 * (L : ℝ) ^ Fintype.card ι *
        ((gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j *ᵥ
          x) ⬝ᵥ (gaussianStepMatrix b
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j *ᵥ x)) +
      (1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
          (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) *
        ((levelAxialSlice ι κ L N K o k j *ᵥ x) ⬝ᵥ (levelAxialSlice ι κ L N K o k j *ᵥ x)) := by
    intro j hj x
    have h := dotProduct_self_le_toMatrix_stepAverageDeriv_one b (K := K) ho ho'
      (m := K - j) (n := K - (j + 1)) (by omega) x
    rw [← dotProduct_levelAxialSlice_mulVec (o := o) hj hk x] at h
    rw [gaussianStepMatrix, dite_eq_left (show j < K by omega)]
    exact h
  have h2 : ∀ j < k, ∀ x : levelCoordIndex ι κ L N (K - j) → ℝ,
      (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (K - (j + 1))))
        (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ (gaussianStepMatrix b
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j *ᵥ x) ⬝ᵥ
      (LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (K - (j + 1))))
        (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ (gaussianStepMatrix b
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j *ᵥ x) ≤
      (L : ℝ) ^ 4 / (L : ℝ) ^ Fintype.card ι *
        ((LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (K - j)))
          (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ x ⬝ᵥ (LinearMap.toMatrix' (Abelian.curl
            (X := ι → ZMod (towerSize L N (K - j))) (Pi.single · 1)) ⊗ₖ
              (1 : Matrix κ κ ℝ)) *ᵥ x) := by
    intro j hj x
    rw [gaussianStepMatrix, dite_eq_left (show j < K by omega)]
    exact dotProduct_curl_toMatrix_stepAverageDeriv_one_le b (K := K) (m := K - j)
      (n := K - (j + 1)) (by omega) x
  have key := Matrix.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice
    (a := 2 * Abelian.axialCurlConstant L (Fintype.card ι))
    (b := 4 * (L : ℝ) ^ Fintype.card ι)
    (s := 1 + 32 * Fintype.card ι * Abelian.axialCurlConstant L (Fintype.card ι) +
        4 * (L : ℝ) ^ Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L) *
          (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L)))))
    (ρ := (L : ℝ) ^ 4 / (L : ℝ) ^ Fintype.card ι) (by positivity) (by positivity)
    (by positivity) (by positivity) hw k (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
    (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
    (fun j ↦ LinearMap.toMatrix' (Abelian.curl (X := ι → ZMod (towerSize L N (K - j)))
      (Pi.single · 1)) ⊗ₖ (1 : Matrix κ κ ℝ))
    (fun j ↦ levelAxialSlice ι κ L N K o k j) h1 h2
    (A := towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m 0)
    (fun x ↦ (dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one b hτ hb m x).le) x
  have hbρ : 4 * (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ 4 / (L : ℝ) ^ Fintype.card ι) =
      4 * (L : ℝ) ^ 4 := by
    field_simp
  rw [hbρ] at key
  exact key

end AxialSlice

/-- **The transposed flat one-step matrix of the tower is bounded below**: for levels
`m = n + 1`, `‖η‖² ≤ L^d ‖qᵀ η‖²` for the matrix `q` of the one-step linearised average at the
flat background (through `levelCast`), coordinate by coordinate of the Lie algebra
(`toMatrix_levelBasis_stepAverageDeriv_one`,
`Abelian.dotProduct_self_le_transpose_blockAverageMatrix_mulVec`). -/
theorem dotProduct_self_le_transpose_toMatrix_stepAverageDeriv_one {K : ℕ} {m n : ℕ}
    (hm : m = n + 1) (η : levelCoordIndex ι κ L N n → ℝ) :
    η ⬝ᵥ η ≤ (L : ℝ) ^ Fintype.card ι *
      ((LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap))ᵀ *ᵥ η ⬝ᵥ
        (LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
          ((stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
            (levelCast ι A L N hm).toLinearMap))ᵀ *ᵥ η) := by
  subst hm
  have hcast : (stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K 1 (n + 1))).toLinearMap ∘ₗ
      (levelCast ι A L N (rfl : n + 1 = n + 1)).toLinearMap =
      (stepAverageDeriv L (towerSize L N n)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)).toLinearMap := by
    rw [levelFieldN_one]
    rfl
  rw [hcast, toMatrix_levelBasis_stepAverageDeriv_one]
  have ht : (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ))ᵀ =
      (Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ ⊗ₖ (1 : Matrix κ κ ℝ) := by
    rw [← kroneckerMap_transpose, transpose_one]
  have e1 : η ⬝ᵥ η = ∑ a, (fun c ↦ η (c, a)) ⬝ᵥ (fun c ↦ η (c, a)) := by
    simp only [dotProduct, Fintype.sum_prod_type]
    exact sum_comm
  have e2 : ((Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ η ⬝ᵥ
      ((Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ η =
      ∑ a, ((Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ *ᵥ fun c ↦ η (c, a)) ⬝ᵥ
        ((Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ *ᵥ fun c ↦ η (c, a)) := by
    rw [dotProduct, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun l _ ↦ ?_
    have h := kronecker_one_mulVec_apply (Abelian.blockAverageMatrix ι L (towerSize L N n))ᵀ
      (η : LatticeLink (ι → ZMod (towerSize L N n)) ι × κ → ℝ) l a
    exact congrArg₂ (· * ·) h h
  have key : η ⬝ᵥ η ≤ (L : ℝ) ^ Fintype.card ι *
      ((Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ))ᵀ *ᵥ η ⬝ᵥ
        (Abelian.blockAverageMatrix ι L (towerSize L N n) ⊗ₖ (1 : Matrix κ κ ℝ))ᵀ *ᵥ η) := by
    rw [ht, e1, e2, mul_sum]
    exact sum_le_sum fun a _ ↦
      Abelian.dotProduct_self_le_transpose_blockAverageMatrix_mulVec (N := towerSize L N n) _
  exact key

/-- **The transposed composed constraint of the flat tower is bounded below**: for `k ≤ K`,
`‖η‖² ≤ (L^d)^k ‖Q_kᵀ η‖²` on the fields of level `K - k`, `Q_k` the composed constraint of the
Gaussian tower at the flat background
(`Matrix.dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec`,
`dotProduct_self_le_transpose_toMatrix_stepAverageDeriv_one`). -/
theorem dotProduct_self_le_pow_mul_transpose_towerConstraint_one {K k : ℕ} (hk : k ≤ K)
    (η : levelCoordIndex ι κ L N (K - k) → ℝ) :
    η ⬝ᵥ η ≤ ((L : ℝ) ^ Fintype.card ι) ^ k *
      ((Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
            k)ᵀ *ᵥ η ⬝ᵥ
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
            k)ᵀ *ᵥ η) := by
  refine Matrix.dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec (by positivity)
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
    (gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)) k
    (fun j hj η ↦ ?_) η
  rw [gaussianStepMatrix, dite_eq_left (show j < K by omega)]
  exact dotProduct_self_le_transpose_toMatrix_stepAverageDeriv_one b (K := K) (m := K - j)
    (n := K - (j + 1)) (by omega) η

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.sum_sq_torusBlockAverage_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_torusBlockAverage_le

/-- info:
'LatticeGauge.Abelian.sum_sq_le_of_torusAxialLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_le_of_torusAxialLink

/-- info:
'LatticeGauge.toMatrix_levelBasis_stepAverageDeriv_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_levelBasis_stepAverageDeriv_one

/-- info:
'LatticeGauge.dotProduct_self_le_toMatrix_stepAverageDeriv_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_self_le_toMatrix_stepAverageDeriv_one

/-- info:
'LatticeGauge.dotProduct_curl_toMatrix_stepAverageDeriv_one_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_curl_toMatrix_stepAverageDeriv_one_le

/-- info:
'LatticeGauge.dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_curl_kronecker_eq_dotProduct_towerHessianMatrix_one

/-- info:
'LatticeGauge.levelAxialLink_eq_none_of_levelEmbedN_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelAxialLink_eq_none_of_levelEmbedN_eq

/-- info:
'LatticeGauge.levelAxialSlice_mulVec_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelAxialSlice_mulVec_apply

/-- info:
'LatticeGauge.dotProduct_levelAxialSlice_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_levelAxialSlice_mulVec

/-- info:
'LatticeGauge.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice_one

/-- info:
'LatticeGauge.Abelian.dotProduct_self_le_transpose_blockAverageMatrix_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.dotProduct_self_le_transpose_blockAverageMatrix_mulVec

/-- info:
'LatticeGauge.dotProduct_self_le_transpose_toMatrix_stepAverageDeriv_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_self_le_transpose_toMatrix_stepAverageDeriv_one

/-- info:
'LatticeGauge.dotProduct_self_le_pow_mul_transpose_towerConstraint_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_self_le_pow_mul_transpose_towerConstraint_one
