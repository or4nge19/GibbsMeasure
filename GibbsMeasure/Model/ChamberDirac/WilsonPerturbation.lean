/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Model.ChamberDirac.ComplexNorm

/-! # Wilson energy under a change of link field -/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
  (u v : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- Taking the external bond in either orientation gives the same distance between two
unitary link fields. -/
theorem norm_bondPhase_sub_last (x : X × SignedPerm (Fin (n + 1))) :
    ‖(bondPhase p u x (Fin.last (n + 1)) : ℂ) - bondPhase p v x (Fin.last (n + 1))‖ =
      ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) - v (linkEquiv (bondLinkCoord p x))‖ := by
  by_cases h : x.2.left (x.2.right 0) = 1
  · simp [bondPhase, bondLinkCoord, h]
  · simp only [bondPhase, bondLinkCoord, h, ite_true, ite_false, Circle.coe_inv_eq_conj,
      ← map_sub, Complex.norm_conj]

variable [DecidableEq X] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s]

/-- Changing a unitary link field perturbs the chamber energy only through the single
external bond at each chamber. The coefficient is its weight and is independent of volume. -/
theorem chamberEnergy_le_two_mul_add_link_sub (w : Fin (n + 2) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p u w f ≤ 2 * chamberEnergy p v w f +
      w (Fin.last (n + 1)) * ∑ x, ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) -
        v (linkEquiv (bondLinkCoord p x))‖ ^ 2 * ∑ α, ‖f (x, α)‖ ^ 2 := by
  let i := Fin.last (n + 1)
  let T := fun (z : CubicalCell X (Fin (n + 1)) 1 → Circle) ↦
    (1 - bondTransport p z i) *ᵥ f
  let d := fun x ↦ ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) - v (linkEquiv (bondLinkCoord p x))‖
  let g := fun (x : X × SignedPerm (Fin (n + 1))) ↦ ∑ α, ‖f (x, α)‖ ^ 2
  have point (x : X × SignedPerm (Fin (n + 1))) (α : s) :
      ‖T u (x, α)‖ ^ 2 ≤ 2 * ‖T v (x, α)‖ ^ 2 +
        2 * (d x ^ 2 * ‖f (chamberNeighbor p x i, α)‖ ^ 2) := by
    let a := ((bondPhase p u x i : ℂ) - bondPhase p v x i) * f (chamberNeighbor p x i, α)
    have he : T u (x, α) = T v (x, α) - a := by
      simp only [T, a, sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply]
      ring
    rw [he]
    simpa only [a, norm_mul, mul_pow, i, norm_bondPhase_sub_last, d] using
      norm_sub_sq_le_two_mul_add (T v (x, α)) a
  have swap : ∑ x, d x ^ 2 * g (chamberNeighbor p x i) = ∑ x, d x ^ 2 * g x := by
    refine Fintype.sum_equiv (chamberNeighbor_involutive p i).toPerm _ _ fun x ↦ ?_
    simp only [Function.Involutive.coe_toPerm, d, i, bondLinkCoord_chamberNeighbor_last]
  have ext : ∑ a, ‖T u a‖ ^ 2 ≤ 2 * ∑ a, ‖T v a‖ ^ 2 + 2 * ∑ x, d x ^ 2 * g x := by
    rw [← swap, Fintype.sum_prod_type (fun a ↦ ‖T u a‖ ^ 2),
      Fintype.sum_prod_type (fun a ↦ ‖T v a‖ ^ 2)]
    simp only [g, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ sum_le_sum fun α _ ↦ point x α
  let I := ∑ k, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α))
  have hi : 0 ≤ I := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    clusterEnergy_nonneg (fun j ↦ hw j.castSucc) _
  rw [chamberEnergy_eq_sum_clusterEnergy_add, chamberEnergy_eq_sum_clusterEnergy_add]
  change I + w i / 2 * _ ≤ 2 * (I + w i / 2 * _) + w i * (∑ x, d x ^ 2 * g x)
  linarith only [hi, mul_le_mul_of_nonneg_left ext (div_nonneg (hw i) (by norm_num) : 0 ≤ w i / 2)]

open scoped Matrix.Norms.L2Operator

/-- The difference of two Wilson--Dirac operators satisfies the local phase multiplier
bound with the Clifford norm of one external hopping block. -/
theorem sum_norm_chamberDirac_sub_mulVec_sq_le
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖((chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M v) *ᵥ f) a‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 *
        ∑ x, ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) - v (linkEquiv (bondLinkCoord p x))‖ ^ 2 *
          ∑ α, ‖f (x, α)‖ ^ 2 := by
  let i := Fin.last (n + 1)
  let B := fun x : X × SignedPerm (Fin (n + 1)) ↦ bondHopping γ w ρ x.2 i
  let a := fun x ↦ (bondPhase p v x i : ℂ) - bondPhase p u x i
  let d := fun x ↦ ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) - v (linkEquiv (bondLinkCoord p x))‖
  let g := fun (x : X × SignedPerm (Fin (n + 1))) ↦ ∑ α, ‖f (x, α)‖ ^ 2
  let H := |w i| / 2 * (|ρ| + 1)
  have hd (x) : ‖a x‖ = d x := (norm_sub_rev _ _).trans (norm_bondPhase_sub_last p u v x)
  have he : chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M v =
      hoppingMatrix (chamberNeighbor p · i) (fun x ↦ a x • B x) := by
    rw [← chamberDiracC_coe, ← chamberDiracC_coe, chamberDiracC_sub_eq_hoppingMatrix]
    simp only [bondPhaseC_coe, a, B, i]
  rw [he, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, H ^ 2 * (d x ^ 2 * g (chamberNeighbor p x i)) := by
      refine sum_le_sum fun x _ ↦ ?_
      simp only [hoppingMatrix_mulVec_apply, smul_mulVec, Pi.smul_apply, norm_smul, mul_pow, hd,
        ← mul_sum]
      have hb := sum_norm_mulVec_sq_le (B x) (fun α ↦ f (chamberNeighbor p x i, α))
      have hb' := pow_le_pow_left₀ (norm_nonneg (B x)) (l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 i) 2
      have hs := hb.trans (mul_le_mul_of_nonneg_right hb' (sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by dsimp [g, H]; ring)
    _ = _ := by
      rw [← mul_sum]
      apply congrArg (H ^ 2 * ·)
      refine Fintype.sum_equiv (chamberNeighbor_involutive p i).toPerm _ _ fun x ↦ ?_
      simp only [Function.Involutive.coe_toPerm, d, i, g, bondLinkCoord_chamberNeighbor_last]


/-- Wilson energy in a unitary link field, compared to the massive response at arbitrary
real mass shift and any flat character. The constants are uniform in torus size. -/
theorem chamberEnergy_le_massive_response_add_link_sub {N : ℕ} [NeZero N]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (φ : Fin (n + 1) → ℝ)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin (n + 2) → ℝ} (hw : ∀ g, ∑ i, w i • bondDirection g i = 0) (hw0 : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    let c := freeCoercivityConst w ρ
    let wlast := w (Fin.last (n + 1))
    let H := |wlast| / 2 * (|ρ| + 1)
    let D := chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i + μ) u
    let τ := fun x ↦ ‖(u (linkEquiv (bondLinkCoord p x)) : ℂ) -
      constantLink φ (linkEquiv (bondLinkCoord p x))‖ ^ 2
    chamberEnergy p u w f ≤ 6 / c * ((∑ a, ‖(D *ᵥ f) a‖ ^ 2) + μ ^ 2 * ∑ a, ‖f a‖ ^ 2) +
      (6 / c * H ^ 2 + wlast) * ∑ x, τ x * ∑ α, ‖f (x, α)‖ ^ 2 := by
  intro c wlast H D τ
  let mass := ρ / 2 * ∑ i, w i
  let U := chamberDirac p γ w ρ mass u
  let V := chamberDirac p γ w ρ mass (constantLink φ)
  let Z := ∑ x, τ x * ∑ α, ‖f (x, α)‖ ^ 2
  have hc : 0 < c := freeCoercivityConst_pos hρ hw0
  have hDV : D = U + (μ : ℂ) • 1 := by
    simp only [D, U, mass, chamberDirac, Complex.ofReal_add, add_smul]
    abel
  have hv (a) : (V *ᵥ f) a = (D *ᵥ f) a + (-((μ : ℂ) * f a)) + (-(((U - V) *ᵥ f) a)) := by
    rw [hDV, add_mulVec, smul_mulVec, one_mulVec, sub_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    abel
  have hsum : ∑ a, ‖(V *ᵥ f) a‖ ^ 2 ≤
      3 * ((∑ a, ‖(D *ᵥ f) a‖ ^ 2) + μ ^ 2 * ∑ a, ‖f a‖ ^ 2 + ∑ a, ‖((U - V) *ᵥ f) a‖ ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    rw [hv a]
    simpa only [norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      norm_add_add_sq_le ((D *ᵥ f) a) (-((μ : ℂ) * f a)) (-(((U - V) *ᵥ f) a))
  have hpert : ∑ a, ‖((U - V) *ᵥ f) a‖ ^ 2 ≤ H ^ 2 * Z :=
    sum_norm_chamberDirac_sub_mulVec_sq_le p u (constantLink φ) hγ hγγ w ρ mass f
  have hfree : c * chamberEnergy p (constantLink φ) w f ≤ ∑ a, ‖(V *ᵥ f) a‖ ^ 2 := by
    simpa only [zero_add] using
      freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq hγ hγγ hw hρ hw0
        (le_refl 0) N p hp φ f
  have hE := chamberEnergy_le_two_mul_add_link_sub p u (constantLink φ) w (fun i ↦ (hw0 i).le) f
  change chamberEnergy p u w f ≤ 2 * chamberEnergy p (constantLink φ) w f + wlast * Z at hE
  change _ ≤ _ + _ * Z
  apply hE.trans
  have h : chamberEnergy p (constantLink φ) w f ≤
      3 * ((∑ a, ‖(D *ᵥ f) a‖ ^ 2) + μ ^ 2 * (∑ a, ‖f a‖ ^ 2) + H ^ 2 * Z) / c := by
    apply (le_div_iff₀ hc).2
    rw [mul_comm]
    linarith only [hfree, hsum, hpert]
  calc _ ≤ 2 * (3 * _ / c) + wlast * Z := by gcongr
    _ = _ := by ring

/-- Exact energy of the constant spinor in a constant link field. Taking phases one and
minus one realizes zero and positive energy for nonempty spin and positive external weight. -/
theorem chamberEnergy_const_phase_const_spinor (a : Circle) (w : Fin (n + 2) → ℝ) :
    chamberEnergy p (fun _ ↦ a) w
      (fun _ : (X × SignedPerm (Fin (n + 1))) × s ↦ (1 : ℂ)) =
      w (Fin.last (n + 1)) / 2 * Fintype.card ((X × SignedPerm (Fin (n + 1))) × s) *
        ‖(a : ℂ) - 1‖ ^ 2 := by
  let i := Fin.last (n + 1)
  have hd (x : X × SignedPerm (Fin (n + 1))) :
      ‖1 - (bondPhase p (fun _ ↦ a) x i : ℂ)‖ = ‖(a : ℂ) - 1‖ := by
    have h := norm_bondPhase_sub_last p (fun _ ↦ a) (fun _ ↦ 1) x
    have h1 : bondPhase p (fun _ ↦ 1) x i = 1 := by simp [bondPhase, i]
    rw [h1, Circle.coe_one] at h
    exact (norm_sub_rev _ _).trans h
  rw [chamberEnergy_eq_sum_clusterEnergy_add]
  simp only [clusterEnergy, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
    mul_zero, zero_add]
  have he (y : (X × SignedPerm (Fin (n + 1))) × s) :
      ‖((1 - bondTransport p (fun _ ↦ a) i) *ᵥ fun _ ↦ (1 : ℂ)) y‖ = ‖(a : ℂ) - 1‖ := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply, mul_one]
    exact hd _
  dsimp only [i] at he
  simp only [he, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- For a nonempty spin space, changing the constant phase from one to minus one strictly
increases the constant-spinor energy at positive external weight. -/
theorem chamberEnergy_one_lt_neg_one_const_spinor [Nonempty s] (w : Fin (n + 2) → ℝ)
    (hw : 0 < w (Fin.last (n + 1))) :
    let f := fun _ : (X × SignedPerm (Fin (n + 1))) × s ↦ (1 : ℂ)
    chamberEnergy p (fun _ ↦ 1) w f = 0 ∧
      0 < chamberEnergy p (fun _ ↦ -1) w f := by
  dsimp only
  rw [chamberEnergy_const_phase_const_spinor, chamberEnergy_const_phase_const_spinor]
  constructor
  · simp
  · have h : 0 < ‖(((-1 : Circle) : ℂ) - 1)‖ := norm_pos_iff.2 (by norm_num)
    positivity

end AffineSignedPerm

/-- info: 'AffineSignedPerm.norm_bondPhase_sub_last'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.norm_bondPhase_sub_last

/-- info: 'AffineSignedPerm.chamberEnergy_le_two_mul_add_link_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_le_two_mul_add_link_sub

/-- info: 'AffineSignedPerm.sum_norm_chamberDirac_sub_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_norm_chamberDirac_sub_mulVec_sq_le

/-- info: 'AffineSignedPerm.chamberEnergy_le_massive_response_add_link_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_le_massive_response_add_link_sub

/-- info: 'AffineSignedPerm.chamberEnergy_const_phase_const_spinor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_const_phase_const_spinor

/-- info: 'AffineSignedPerm.chamberEnergy_one_lt_neg_one_const_spinor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_one_lt_neg_one_const_spinor
