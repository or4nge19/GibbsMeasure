/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex

/-!
# Products of pieces and defects at far cutoffs vanish

The pieces `P_k = h_k S_k h_k` and the defects `T_k = ⁅h_k, F'⁆ S_k h_k` of the perturbation
expansion of an operator `F'` of finite sup range `r`: their columns lie over the support of the
cutoff `h_k`, the rows of a piece over the support of `h_k`, and the rows of a defect within `r`
of it (`(h(a) - h(d)) F'(a, d) ≠ 0` needs `F'(a, d) ≠ 0` and `h(a) ≠ 0` or `h(d) ≠ 0`). Hence
`X_k Y_{k'} = 0` for `X, Y ∈ {P, T}` as soon as the supports of `h_k` and `h_{k'}` are farther
apart than `r` (the walk products of ruling 39 (c): only the factors at close cutoffs survive).
The penalized operator `penalizedOperatorC` has sup range `L ℓ₁` at aligned unit blocks whose
labels are the aligned blocks of side `L ℓ₁`, in every dimension.

* `mul_eq_zero_of_cosCubePartition_far`: the product of two matrices whose column and row
  supports are far apart vanishes.
* `cosCubePartition_ne_zero_of_perturbedParametrixPiece_ne_zero_right` (`_left`),
  `cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_right`,
  `exists_cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_left`: the supports.
* `perturbedParametrix_mul_eq_zero_of_far`: the four products vanish at far cutoffs.
* `torusSupDist_le_of_penalizedOperatorC_ne_zero`: the range of the penalized operator.
* `perturbedParametrix_penalizedOperatorC_mul_eq_zero_of_far`: the products at the chain's
  operator, for cutoffs farther apart than `L ℓ₁`.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell

namespace AffineSignedPerm

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

omit [DecidableEq s] in
/-- **Products across far cutoffs vanish**: if the columns of `A` lie over the support of the
cutoff of `k`, every row of `B` lies within `r` of the support of the cutoff of `k'`, and the two
supports are farther apart than `r`, then `A B = 0`. -/
theorem mul_eq_zero_of_cosCubePartition_far (sc : ℕ) (k k' : Fin (n + 1) → ZMod K) {r : ℕ}
    {A B : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hA : ∀ a c, A a c ≠ 0 → cosCubePartition sc k c.1.1 ≠ 0)
    (hB : ∀ c b, B c b ≠ 0 → ∃ d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cosCubePartition sc k' d.1.1 ≠ 0 ∧ ZMod.torusSupDist c.1.1 d.1.1 ≤ r)
    (hfar : ∀ x y : Fin (n + 1) → ZMod N, cosCubePartition sc k x ≠ 0 →
      cosCubePartition sc k' y ≠ 0 →
      r < ZMod.torusSupDist x y) :
    A * B = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_contra h
  obtain ⟨d, hd, hcd⟩ := hB c b (right_ne_zero_of_mul h)
  exact absurd hcd (not_le.2 (hfar _ _ (hA a c (left_ne_zero_of_mul h)) hd))

variable (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
  (R : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- The columns of a piece lie over the support of its cutoff. -/
theorem cosCubePartition_ne_zero_of_perturbedParametrixPiece_ne_zero_right
    (k : Fin (n + 1) → ZMod K) {a c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixPiece L ℓ₁ J sc R F' k a c ≠ 0) : cosCubePartition sc k c.1.1 ≠ 0 := by
  rw [perturbedParametrixPiece, cutoffMatrix, mul_diagonal] at h
  exact Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h)

/-- The rows of a piece lie over the support of its cutoff. -/
theorem cosCubePartition_ne_zero_of_perturbedParametrixPiece_ne_zero_left
    (k : Fin (n + 1) → ZMod K) {c b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixPiece L ℓ₁ J sc R F' k c b ≠ 0) : cosCubePartition sc k c.1.1 ≠ 0 := by
  rw [perturbedParametrixPiece, cutoffMatrix, mul_diagonal, diagonal_mul] at h
  exact Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h))

/-- The columns of a defect lie over the support of its cutoff. -/
theorem cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_right
    (k : Fin (n + 1) → ZMod K) {a c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixDefect L ℓ₁ J sc R F' k a c ≠ 0) : cosCubePartition sc k c.1.1 ≠ 0 := by
  rw [perturbedParametrixDefect, cutoffMatrix, mul_diagonal] at h
  exact Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h)

/-- **The rows of a defect lie within the range of the operator of the support of its cutoff**:
for `F'` of sup range `r`, a nonzero entry `T_k(c, b)` has a site `d` with `h_k(d) ≠ 0` within
`r` of `c`. -/
theorem exists_cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_left {r : ℕ}
    (hF' : ∀ a d, F' a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r) (k : Fin (n + 1) → ZMod K)
    {c b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixDefect L ℓ₁ J sc R F' k c b ≠ 0) :
    ∃ d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cosCubePartition sc k d.1.1 ≠ 0 ∧ ZMod.torusSupDist c.1.1 d.1.1 ≤ r := by
  rw [perturbedParametrixDefect, Matrix.mul_assoc, Matrix.mul_apply] at h
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hd
  rw [Ring.lie_def, Matrix.sub_apply, cutoffMatrix, diagonal_mul, mul_diagonal] at h1
  by_cases hc : cosCubePartition sc k c.1.1 = 0
  · rw [hc, Complex.ofReal_zero, zero_mul, zero_sub, neg_ne_zero] at h1
    exact ⟨d, Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul h1), hF' c d (left_ne_zero_of_mul h1)⟩
  · exact ⟨c, hc, (ZMod.torusSupDist_self _).trans_le (Nat.zero_le r)⟩

/-- **(W) The products of pieces and defects at far cutoffs vanish** (ruling 39 (c)): for `F'` of
sup range `r` and corners `k`, `k'` whose cutoffs have supports farther apart than `r`,
`X_k Y_{k'} = 0` for `X, Y` the pieces or the defects. -/
theorem perturbedParametrix_mul_eq_zero_of_far {r : ℕ}
    (hF' : ∀ a d, F' a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r) (k k' : Fin (n + 1) → ZMod K)
    (hfar : ∀ x y : Fin (n + 1) → ZMod N, cosCubePartition sc k x ≠ 0 →
      cosCubePartition sc k' y ≠ 0 →
      r < ZMod.torusSupDist x y) :
    perturbedParametrixPiece L ℓ₁ J sc R F' k * perturbedParametrixPiece L ℓ₁ J sc R F' k' = 0 ∧
      perturbedParametrixPiece L ℓ₁ J sc R F' k * perturbedParametrixDefect L ℓ₁ J sc R F' k' =
        0 ∧
      perturbedParametrixDefect L ℓ₁ J sc R F' k * perturbedParametrixPiece L ℓ₁ J sc R F' k' =
        0 ∧
      perturbedParametrixDefect L ℓ₁ J sc R F' k * perturbedParametrixDefect L ℓ₁ J sc R F' k' =
        0 := by
  have hP : ∀ c b, perturbedParametrixPiece L ℓ₁ J sc R F' k' c b ≠ 0 →
      ∃ d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k' d.1.1 ≠ 0 ∧ ZMod.torusSupDist c.1.1 d.1.1 ≤ r := fun c b h ↦
    ⟨c, cosCubePartition_ne_zero_of_perturbedParametrixPiece_ne_zero_left L ℓ₁ J sc R F' k' h,
      (ZMod.torusSupDist_self _).trans_le (Nat.zero_le r)⟩
  have hT : ∀ c b, perturbedParametrixDefect L ℓ₁ J sc R F' k' c b ≠ 0 →
      ∃ d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k' d.1.1 ≠ 0 ∧ ZMod.torusSupDist c.1.1 d.1.1 ≤ r := fun c b h ↦
    exists_cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_left L ℓ₁ J sc R F' hF'
      k' h
  have hP' : ∀ a c, perturbedParametrixPiece L ℓ₁ J sc R F' k a c ≠ 0 →
      cosCubePartition sc k c.1.1 ≠ 0 := fun a c h ↦
    cosCubePartition_ne_zero_of_perturbedParametrixPiece_ne_zero_right L ℓ₁ J sc R F' k h
  have hT' : ∀ a c, perturbedParametrixDefect L ℓ₁ J sc R F' k a c ≠ 0 →
      cosCubePartition sc k c.1.1 ≠ 0 := fun a c h ↦
    cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_right L ℓ₁ J sc R F' k h
  exact ⟨mul_eq_zero_of_cosCubePartition_far sc k k' hP' hP hfar,
    mul_eq_zero_of_cosCubePartition_far sc k k' hP' hT hfar,
    mul_eq_zero_of_cosCubePartition_far sc k k' hT' hP hfar,
    mul_eq_zero_of_cosCubePartition_far sc k k' hT' hT hfar⟩

section Range

variable {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)

/-- **The penalized operator has sup range `L ℓ₁` at aligned blocks**, in every dimension: if the
labels `π ∘ β₁` of the unit blocks are the aligned blocks of side `L ℓ₁` of `(ℤ/N)^{n+1}`, the
penalized operator joins only sites within `L ℓ₁`, at every complex link field `z`, phases `ψ`,
`ψ_L` and penalty coefficients `cf` (the Dirac part has range `1`, the penalty pieces live on the
coarse blocks; the case `n = 2` at `torusBlockIndex` is
`torusSupDist_le_of_penalizedOperatorC_torusBlocks`). -/
theorem torusSupDist_le_of_penalizedOperatorC_ne_zero {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    {π : B₁ → Bc} (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁)) (ψL : B₁ → ℂˣ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    {d e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf d e ≠ 0) :
    ZMod.torusSupDist d.1.1 e.1.1 ≤ L * ℓ₁ := by
  have hp : ∀ μ : Fin (n + 1), ZMod.torusCast N (Pi.single μ 1) = Pi.single μ 1 :=
    ZMod.torusCast_single N
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  unfold penalizedOperatorC at h
  refine torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M hp hLℓ
    (fun a x e' h' ↦ ?_) h
  have hb := eq_of_penaltyPiece_ne_zero
    (β := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ π (β₁ v.1)) Γ
    (fun a b h ↦ congrArg π (eq_of_blockLiftUnits_mul_blockAverageUnits_ne_zero β₁ ψ h))
    (fun a b h ↦ eq_of_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_ne_zero β₁ π ψL ψ
      h) a h'
  exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp (β := π ∘ β₁)
    (fun x ↦ hπ.exists_photonCube hLℓ hp x) hb ν).le

/-- **(W) at the chain's operator**: for the penalized operator at aligned blocks (sup range
`L ℓ₁`) and corners whose cutoffs have supports farther apart than `L ℓ₁`, the products of its
pieces and defects at the two corners vanish. -/
theorem perturbedParametrix_penalizedOperatorC_mul_eq_zero_of_far
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → Bc} (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁))
    (ψL : B₁ → ℂˣ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k k' : Fin (n + 1) → ZMod K)
    (hfar : ∀ x y : Fin (n + 1) → ZMod N, cosCubePartition sc k x ≠ 0 →
      cosCubePartition sc k' y ≠ 0 →
      L * ℓ₁ < ZMod.torusSupDist x y) :
    perturbedParametrixPiece L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k *
        perturbedParametrixPiece L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k' = 0 ∧
      perturbedParametrixPiece L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k *
        perturbedParametrixDefect L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k' = 0 ∧
      perturbedParametrixDefect L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k *
        perturbedParametrixPiece L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k' = 0 ∧
      perturbedParametrixDefect L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k *
        perturbedParametrixDefect L ℓ₁ J sc R
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k' = 0 :=
  perturbedParametrix_mul_eq_zero_of_far L ℓ₁ J sc R _
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ ψL z ψ cf h) k k'
    hfar

end Range

end AffineSignedPerm
