/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedOperator

/-!
# Theorem F at the operators of the chain: a witness at a cover of degree three with the deep cutoff

ROUTE NOTE: theorem F is NOT in the print (the lane's route to the fermion half of
prop:rgcov-projected-system, QED3.tex 31a47c5 l.12941–13054). The hypotheses of
`penalizedOperatorC_signedPullback_chartIndex_eq` (`hF`) and of
`isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC` (the image level) are inhabited
at a cover of degree `J = 3` with the deep cutoff `3 s_c + 3 ≤ 4 L ℓ₁ J_c`: `L = 3`, `ℓ₁ = 2`,
`J_c = 1`, `s_c = 6`, `K = 4`, `N = 24` (`2 L ℓ₁ (J_c + 1) = 24 ≤ N`, `21 ≤ 24`, `6 · 4 = 24`),
unit blocks of side `2` and coarse blocks of side `6` (`torusCoarse`), on `(ℤ/24)^{n+1}` and on
its three-sheeted cover `(ℤ/72)^{n+1}`, and the rows of the cutoff are nonempty at every corner.

* `LatticeGauge.cosCubePartition_centre_eq_one`: the cutoff of a cube is `1` at its centre.
* `AffineSignedPerm.chartRows_nonempty`: under the cutoff window the rows of every corner are
  nonempty.
* `OddCover.penalizedOperatorC_signedPullback_chartIndex_eq_torusCoarse`: `hF` at the numbers.
* `OddCover.chartRows_nonempty_torusCoarse`: the rows of `hF` at the numbers are nonempty.
* `OddCover.isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC_torusCoarse`: the
  image level at the numbers.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace LatticeGauge

/-- **The cutoff of a cube is `1` at its centre** `s c + ⌊s/2⌋`. -/
theorem cosCubePartition_centre_eq_one {ι : Type*} [Fintype ι] {n : ℕ} (s : ℕ) {N : ℕ}
    (c : ι → ZMod N) :
    cosCubePartition s c (fun μ ↦ cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)) = 1 := by
  unfold cosCubePartition
  refine Finset.prod_eq_one fun μ _ ↦ ?_
  rw [sub_self]
  exact cosCutoff_eq_one (by norm_num [circleDist])

end LatticeGauge

namespace AffineSignedPerm

/-- **The rows of the cutoff are nonempty** at every corner: for `s_c K = N`, charts embedded in
the torus (`2 a (J + 1) ≤ N`) and the cutoff window `3 s_c + 3 ≤ 4 a J`, the chamber spinor over
the centre of the cube of `k` lies under the cutoff, and its chart preimage is a row. -/
theorem chartRows_nonempty {n N K : ℕ} {s : Type*} [Fintype s] [Nonempty s] {a J sc : ℕ}
    [NeZero a]
    (hNK : sc * K = N) (hE : 2 * (a * (J + 1)) ≤ N) (hwin : 3 * sc + 3 ≤ 4 * (a * J))
    (k : Fin (n + 1) → ZMod K) : (chartRows s N a J sc k).Nonempty := by
  classical
  obtain ⟨x, hx, -⟩ := exists_mem_chartRows_cornerChart_eq_some (s := s) (k := k) (a := a)
    hNK hE (R := 0) (by omega)
    (i := (((fun μ ↦ cubeCorner sc N (k μ) + ((sc / 2 : ℕ) : ZMod N)), 1),
      Classical.arbitrary s))
    (by rw [cosCubePartition_centre_eq_one]; exact one_ne_zero)
  exact ⟨x, hx⟩

end AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {s : Type*} [DecidableEq s]

theorem surjective_torusCoarse (a T : ℕ) [NeZero a] [NeZero T] :
    Surjective (EuclideanSpace.torusCoarse (ι := Fin (n + 1)) a T) := fun e ↦ by
  refine ⟨fun i ↦ ((a * (e i).val : ℕ) : ZMod (a * T)), funext fun i ↦ ?_⟩
  have hlt : a * (e i).val < a * T :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (e i)) (NeZero.pos a)
  simp only [EuclideanSpace.torusCoarse]
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (NeZero.pos a),
    ZMod.natCast_zmod_val]

/-- **Witness of `hF` at a cover of degree three with the deep cutoff** (ROUTE NOTE: theorem F
is not in the print): at `L = 3`, `ℓ₁ = 2`, `J_c = 1`, `s_c = 6`, `K = 4`, `N = 24`
(`3 s_c + 3 = 21 ≤ 24 = 4 L ℓ₁ J_c`), unit blocks of side `2` and coarse blocks of side `6` of
`(ℤ/24)^{n+1}` and of its three-sheeted cover `(ℤ/72)^{n+1}`, coarse phases of the cover read
through `ℤ/12 ← ℤ/36`, every hypothesis of `penalizedOperatorC_signedPullback_chartIndex_eq`
other than the row and the column holds, for every link field and fine and coarse phases; the
rows are nonempty (`chartRows_nonempty_torusCoarse`). -/
theorem penalizedOperatorC_signedPullback_chartIndex_eq_torusCoarse [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod 24) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod 24) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (ψL₁ : (Fin (n + 1) → ZMod 12) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod 4) (k : Fin (n + 1) → ZMod (3 * 4)) (hk : siteProj 3 4 k = k₁)
    {x y : ((Fin (n + 1) → ZMod (chartSide (3 * 2) 1)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x ∈ chartRows s 24 (3 * 2) 1 6 k₁) (hy : y.1.1 ∈ chartWindow 24 (3 * 2) 1) :
    penalizedOperatorC γ w ρ (ZMod.torusCast (3 * 24))
        (EuclideanSpace.torusCoarse 2 36 : (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36)
        M Γ
        (EuclideanSpace.torusCoarse 3 12 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 12)
        (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
        ((fun c ↦ z₁ (linkEquiv (siteProj 3 24 (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 24))
            (fermionSignCircle (J := 3) (N := 24)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj 3 24 v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := 3) (N := 24) v.1)) cf
        (chartIndex (chartSite (ZMod.torusCast (3 * 24)) (3 * 2) 1 6 k) x)
        (chartIndex (chartSite (ZMod.torusCast (3 * 24)) (3 * 2) 1 6 k) y) =
      star (fermionSignCircle (chartSite (ZMod.torusCast (3 * 24)) (3 * 2) 1 6 k x.1.1) : ℂ) *
        penalizedOperatorC γ w ρ (ZMod.torusCast 24)
          (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
          M Γ
          (EuclideanSpace.torusCoarse 3 4 : (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 4)
          ψL₁ z₁ ψ₁ cf
          (chartIndex (chartSite (ZMod.torusCast 24) (3 * 2) 1 6 k₁) x)
          (chartIndex (chartSite (ZMod.torusCast 24) (3 * 2) 1 6 k₁) y) *
        fermionSignCircle (chartSite (ZMod.torusCast (3 * 24)) (3 * 2) 1 6 k y.1.1) := by
  refine penalizedOperatorC_signedPullback_chartIndex_eq (J := 3) (N := 24) (K := 4) (L := 3)
    (ℓ₁ := 2) (Jc := 1) (sc := 6) γ w ρ M Γ
    (β₁ := EuclideanSpace.torusCoarse 2 12) (β₂ := EuclideanSpace.torusCoarse 2 36)
    (π₁ := EuclideanSpace.torusCoarse 3 4) (π₂ := EuclideanSpace.torusCoarse 3 12)
    (ψL₂ := fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
    (isTorusBlocks_torusCoarse 2 12) (isTorusBlocks_torusCoarse 2 36)
    (surjective_torusCoarse 2 12) (surjective_torusCoarse 2 36)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 4) (isTorusBlocks_torusCoarse_torusCoarse 2 3 12)
    (fun x ↦ congrArg ψL₁ (funext fun ν ↦ ?_)) rfl (by norm_num) (by norm_num) z₁ ψ₁ cf k₁ k hk
    hx hy
  simp only [EuclideanSpace.torusCoarse, ZMod.val_natCast, val_siteProj]
  rw [ZMod.natCast_eq_natCast_iff']
  omega

/-- **The rows of `hF` at the witness are nonempty**, at every corner of `(ℤ/24)^{n+1}`
(`chartRows_nonempty`: `6 · 4 = 24`, `2 · 6 · 2 ≤ 24`, `3 · 6 + 3 ≤ 4 · 6`). -/
theorem chartRows_nonempty_torusCoarse {s : Type*} [Fintype s] [Nonempty s]
    (k₁ : Fin (n + 1) → ZMod 4) : (chartRows s 24 (3 * 2) 1 6 k₁).Nonempty :=
  chartRows_nonempty (N := 24) (K := 4) (a := 3 * 2) (J := 1) (sc := 6) rfl (by norm_num)
    (by norm_num) k₁

/-- **Witness of the image level at a cover of degree three with the deep cutoff**
(ROUTE NOTE: theorem F is not in the print): at the data of
`penalizedOperatorC_signedPullback_chartIndex_eq_torusCoarse`, every hypothesis of
`isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC` holds, for every link field,
fine and coarse phases and penalty coefficients of `(ℤ/24)^{n+1}`: the sum over the three lifts
of a corner of the pieces of the chain's operators of `(ℤ/72)^{n+1}` is the `fermionSign`-weighted
image of the piece of `(ℤ/24)^{n+1}`. -/
theorem isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC_torusCoarse [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod 24) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod 24) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (ψL₁ : (Fin (n + 1) → ZMod 12) → ℂˣ) (cf : Bool × Bool → ℂ) (k₁ : Fin (n + 1) → ZMod 4) :
    IsWeightedImage (chamberProj 3 24) (fun a ↦ fermionSign 3 24 a.1.1)
      (∑ k ∈ univ.filter (fun k : Fin (n + 1) → ZMod (3 * 4) ↦ siteProj 3 4 k = k₁),
        perturbedParametrixPiece 3 2 1 6
          (chartPenalizedOperatorC γ w ρ 3 2
            (EuclideanSpace.torusCoarse 2 36 :
              (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36) M 1 6 Γ
            (EuclideanSpace.torusCoarse 3 12 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 12)
            (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
            ((fun c ↦ z₁ (linkEquiv (siteProj 3 24 (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 24))
                (fermionSignCircle (J := 3) (N := 24)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj 3 24 v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := 3) (N := 24) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (3 * 24))
            (EuclideanSpace.torusCoarse 2 36 :
              (Fin (n + 1) → ZMod (3 * 24)) → Fin (n + 1) → ZMod 36) M Γ
            (EuclideanSpace.torusCoarse 3 12 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 12)
            (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
            ((fun c ↦ z₁ (linkEquiv (siteProj 3 24 (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 24))
                (fermionSignCircle (J := 3) (N := 24)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj 3 24 v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := 3) (N := 24) v.1)) cf) k)
      (perturbedParametrixPiece 3 2 1 6
        (chartPenalizedOperatorC γ w ρ 3 2
          (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
          M 1 6 Γ
          (EuclideanSpace.torusCoarse 3 4 : (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 4)
          ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast 24)
          (EuclideanSpace.torusCoarse 2 12 : (Fin (n + 1) → ZMod 24) → Fin (n + 1) → ZMod 12)
          M Γ
          (EuclideanSpace.torusCoarse 3 4 : (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 4)
          ψL₁ z₁ ψ₁ cf) k₁) := by
  refine isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC (J := 3) (N := 24)
    (K := 4) (L := 3) (ℓ₁ := 2) (Jc := 1) (sc := 6) γ w ρ M Γ
    (β₁ := EuclideanSpace.torusCoarse 2 12) (β₂ := EuclideanSpace.torusCoarse 2 36)
    (π₁ := EuclideanSpace.torusCoarse 3 4) (π₂ := EuclideanSpace.torusCoarse 3 12)
    (ψL₂ := fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 12))
    (isTorusBlocks_torusCoarse 2 12) (isTorusBlocks_torusCoarse 2 36)
    (surjective_torusCoarse 2 12) (surjective_torusCoarse 2 36)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 4) (isTorusBlocks_torusCoarse_torusCoarse 2 3 12)
    (fun x ↦ congrArg ψL₁ (funext fun ν ↦ ?_)) rfl (by norm_num) (by norm_num) z₁ ψ₁ cf k₁
  simp only [EuclideanSpace.torusCoarse, ZMod.val_natCast, val_siteProj]
  rw [ZMod.natCast_eq_natCast_iff']
  omega

end AbelianGauge.OddCover
