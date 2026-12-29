/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CubePoincare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import GibbsMeasure.Mathlib.Algebra.Order.Chebyshev

/-! # Diamagnetic and weighted Poincaré inequalities on photon cubes -/

@[expose] public section

noncomputable section

open Function Finset CubicalCell Matrix

namespace AffineSignedPerm

/-- Along a magnetic bond the variation of the spinor modulus is bounded by the magnetic
difference of the spinor in the Euclidean fiber. -/
theorem sq_sub_norm_le_sum_norm_sub_circle_mul {s : Type*} [Fintype s] (u : Circle)
    (f g : EuclideanSpace ℂ s) :
    ‖((‖f‖ : ℝ) : ℂ) - (‖g‖ : ℂ)‖ ^ 2 ≤ ∑ a, ‖f a - (u : ℂ) * g a‖ ^ 2 := by
  have h := abs_norm_sub_norm_le f ((u : ℂ) • g)
  rw [norm_smul, Circle.norm_coe, one_mul] at h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (sq_le_sq' (by linarith only [h, abs_nonneg (‖f‖ - ‖g‖)]) h).trans_eq
    (EuclideanSpace.norm_sq_eq (f - (u : ℂ) • g))

variable {n : ℕ} {X s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The unrestricted magnetic link field can only increase the local chamber energy compared
with the flat scalar field obtained by taking the Euclidean norm of each spinor. -/
theorem chamberEnergyOn_norm_le (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 ≤ w i) (E : Finset X)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    let F := fun x ↦ WithLp.toLp 2 (fun a ↦ f (x, a))
    let m := fun a : (X × SignedPerm (Fin (n + 1))) × Unit ↦ ((‖F a.1‖ : ℝ) : ℂ)
    chamberEnergyOn p (fun _ ↦ 1) w E m ≤ chamberEnergyOn p u w E f := by
  intro F m
  unfold chamberEnergyOn
  apply add_le_add
  · apply sum_le_sum
    intro k _
    simp only [Fintype.sum_unique, clusterEnergy]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hw _) zero_le_two)
    rw [sum_comm]
    exact sum_le_sum fun g _ ↦ by
      simpa only [Circle.coe_one, one_mul] using
        sq_sub_norm_le_sum_norm_sub_circle_mul 1 (F (k, g))
          (F (k, g * (wallReflection i.castSucc).right))
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (hw _) zero_le_two)
    simp only [sum_filter, Fintype.sum_prod_type, Fintype.sum_unique, sub_mulVec, one_mulVec,
      Pi.sub_apply, bondTransport_mulVec_apply]
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro g _
    split_ifs with h
    · have hu : bondPhase p (fun _ ↦ 1) (k, g) (Fin.last (n + 1)) = 1 := by simp [bondPhase]
      simp only [hu, Circle.coe_one, one_mul]
      exact sq_sub_norm_le_sum_norm_sub_circle_mul _ (F (k, g))
        (F (chamberNeighbor p (k, g) (Fin.last (n + 1))))
    · simp only [sum_const_zero, le_refl]

/-- Magnetic Poincaré on every embedded photon cube: its scalar modulus sees no phase, and
the covariant energy of the spinor controls it with the same flat chamber constant. -/
theorem sum_sq_sub_mean_norm_le_chamberEnergyOn (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 < w i) (k₀ : X) {ℓ : ℕ} [NeZero ℓ]
    (hinj : Injective (photonCubeSite p k₀ ℓ))
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    let E := photonCube p k₀ ℓ
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin (n + 1))))
    let F := fun x ↦ ‖WithLp.toLp 2 (fun a ↦ f (x, a))‖
    let m := (∑ x ∈ S, F x) / S.card
    let C := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
      (internalGap w)⁻¹
    ∑ x ∈ S, (F x - m) ^ 2 ≤ C * ℓ ^ 2 * chamberEnergyOn p u w E f := by
  intro E S F m C
  let g := fun a : (X × SignedPerm (Fin (n + 1))) × Unit ↦ (F a.1 : ℂ)
  have hflat := sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube p hw
    (fun _ ↦ 1) k₀ hinj (fun _ _ _ ↦ rfl) g
  have hmag := chamberEnergyOn_norm_le p u (fun i ↦ (hw i).le) E f
  have hC : 0 ≤ C := by
    have hi := internalGap_pos fun i ↦ hw i.castSucc
    have hmin := lt_min (hw (Fin.last (n + 1))) hi
    dsimp only [C]
    positivity
  have hm (a : Unit) : (E.card : ℂ)⁻¹ * ∑ k ∈ E, clusterMean g (k, a) = (m : ℂ) := by
    dsimp only [m, S, clusterMean, g]
    simp only [sum_product, card_product, card_univ]
    push_cast
    simp only [← mul_sum, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  change (∑ k ∈ E, ∑ r, ∑ a : Unit, ‖g ((k, r), a) -
    (E.card : ℂ)⁻¹ * ∑ k' ∈ E, clusterMean g (k', a)‖ ^ 2) ≤
      C * ℓ ^ 2 * chamberEnergyOn p (fun _ ↦ 1) w E g at hflat
  simp only [hm, g, Fintype.sum_unique, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hflat
  rw [show S = E ×ˢ univ by rfl, sum_product]
  exact hflat.trans (mul_le_mul_of_nonneg_left hmag (mul_nonneg hC (sq_nonneg _)))

/-- Multiplication by the square root of a nonnegative chamber-site weight on a magnetic
cube. The constant part sees the mean weight and the oscillation sees its pointwise bound. -/
theorem sum_mul_sq_norm_le_chamberEnergyOn_photonCube
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 < w i)
    (k₀ : X) {ℓ : ℕ} [NeZero ℓ] (hinj : Injective (photonCubeSite p k₀ ℓ))
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (τ : X × SignedPerm (Fin (n + 1)) → ℝ) (T : ℝ) :
    let E := photonCube p k₀ ℓ
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin (n + 1))))
    let C := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
      (internalGap w)⁻¹
    (∀ x ∈ S, 0 ≤ τ x) → (∀ x ∈ S, τ x ≤ T) →
      ∑ x ∈ S, τ x * (∑ a, ‖f (x, a)‖ ^ 2) ≤
        2 * ((∑ x ∈ S, τ x) / S.card) * (∑ x ∈ S, ∑ a, ‖f (x, a)‖ ^ 2) +
          2 * T * (C * ℓ ^ 2 * chamberEnergyOn p u w E f) := by
  intro E S C hτ hT
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hsite : (photonCubeSite p k₀ ℓ 0, (1 : SignedPerm (Fin (n + 1)))) ∈ S := by
      exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_univ _⟩
    simp [hS] at hsite
  let F := fun x ↦ ‖WithLp.toLp 2 (fun a ↦ f (x, a))‖
  obtain ⟨x, hx⟩ := hS
  have hT0 := (hτ x hx).trans (hT x hx)
  have h := sum_mul_sq_le_mean_add_variance S F τ hτ hT
  have hP := sum_sq_sub_mean_norm_le_chamberEnergyOn p u hw k₀ hinj f
  have hF (x) : F x ^ 2 = ∑ a, ‖f (x, a)‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  simp only [← hF]
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hP (by positivity)) _)

/-- At the endpoints of a bond with phase minus one, the moduli 1 and 2 have squared
difference 1 while the magnetic squared difference is 9. -/
example : ∃ f g : EuclideanSpace ℂ Unit, ‖f‖ = 1 ∧ ‖g‖ = 2 ∧
    ∑ i, ‖f i - (-1 : ℂ) * g i‖ ^ 2 = 9 := by
  exact ⟨WithLp.toLp 2 (fun _ ↦ 1), WithLp.toLp 2 (fun _ ↦ 2), by
    norm_num [EuclideanSpace.norm_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)⟩

end AffineSignedPerm

/-- info: 'AffineSignedPerm.sq_sub_norm_le_sum_norm_sub_circle_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sq_sub_norm_le_sum_norm_sub_circle_mul

/-- info: 'AffineSignedPerm.chamberEnergyOn_norm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergyOn_norm_le

/-- info: 'AffineSignedPerm.sum_sq_sub_mean_norm_le_chamberEnergyOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_sq_sub_mean_norm_le_chamberEnergyOn

/-- info: 'AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergyOn_photonCube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergyOn_photonCube
