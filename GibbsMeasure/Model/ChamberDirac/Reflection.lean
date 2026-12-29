/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Determinant
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection

/-!
# Reflections of the chamber Dirac matrix

A reflection `θ` of the photon lattice `X` (a `CubicalCochain.LatticeReflection` along the unit
steps `p eᵢ`: `θ (x + p eᵢ) = θ x + sᵢ p e_{σ i}`) has the linear part `R = ⟨s, σ⟩`, the signed
permutation `eᵢ ↦ sᵢ e_{σ i}` (`LatticeReflection.signedPerm`). It lifts to the chamber sites of
`Model/ChamberDirac` by `(k, r) ↦ (θ k, R r)` (`chamberReflect`): on the fermion sites `g • v₀` of
the chamber lattice this is `g ↦ θ g`. This file owns the transformation of the chamber Dirac
matrix under such a reflection, when `R` is the orthogonal reflection `r_n` in an integer normal
`n` (`n ⬝ᵥ n ∣ 2`).

## Main results

* `chamberReflect_chamberNeighbor`, `chamberReflect_chamberReflect`: the lift commutes with the
  bonds of every type and is an involution.
* `bondPhase_chamberReflect`: the bond phases of the reflected sites are those of the reflected
  link field `θ* u`, `(θ* u)(b) = u (θ b) ^ (±1)` with the orientation sign of `b`
  (`reflectLinkField`).
* `spinMatrix`: `γ_v = ∑ μ, v μ γ_μ`; for a Hermitian Clifford family it is Hermitian, squares to
  `‖v‖²`, and the spin reflection `J = γ_{n̂}` satisfies `J γ_v J = -γ_{r_n v}`
  (`spinMatrix_unitNormal_mul_spinMatrix_mul`, [M] (2.12)).
* `submatrix_chamberDirac_reflectLinkField` ([M] Proposition 2.18): the blocks of the chamber
  Dirac matrix of `θ* u` are `𝒟_{θ* u}(x, y) = J 𝒟_u(θ y, θ x)ᴴ J`.
* `gramFactor_mul_conjTranspose`: for `|t| ≤ 1`, `a ≥ 0` and a Hermitian `J` with `J² = 1`,
  `a (1 - t J) = G Gᴴ` with the explicit factor `G = √(a (1-t)) P⁺ + √(a (1+t)) P⁻`,
  `P^± = (1 ± J)/2`: the positive crossing blocks of [M] Proposition 4.1.

## References

* [M] the QED₃ manuscript, Definitions 2.16, Proposition 2.18, Proposition 4.1.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell Finset

namespace CubicalCochain.LatticeReflection

variable {X ι : Type*} [AddCommGroup X] {e : ι → X} (θ : LatticeReflection e)

/-- **The linear part of a lattice reflection**: the signed permutation `eᵢ ↦ sᵢ e_{σ i}` of the
directions. -/
def signedPerm : SignedPerm ι :=
  ⟨θ.sign, θ.dirs⟩

@[simp]
theorem signedPerm_left : θ.signedPerm.left = θ.sign :=
  rfl

@[simp]
theorem signedPerm_right : θ.signedPerm.right = θ.dirs :=
  rfl

theorem signedPerm_mul_self : θ.signedPerm * θ.signedPerm = 1 := by
  refine SemidirectProduct.ext (funext fun i ↦ ?_) (Equiv.ext fun i ↦ θ.dirs_dirs i)
  rw [SignedPerm.mul_left_apply, signedPerm_left, signedPerm_right]
  have h : θ.dirs⁻¹ i = θ.dirs i := θ.dirs_symm_apply i
  rw [h, θ.sign_dirs, Int.units_mul_self]
  rfl

/-- The linear part acts on `ℤ^ι` as the additive signed permutation `CubicalCochain.signedPerm`
of the directions and signs. -/
theorem signedPerm_smul_eq (x : ι → ℤ) :
    θ.signedPerm • x = CubicalCochain.signedPerm θ.dirs θ.sign x := by
  ext i
  rw [SignedPerm.smul_apply, CubicalCochain.signedPerm_apply, signedPerm_left, signedPerm_right,
    Units.smul_def, smul_eq_mul, Equiv.Perm.inv_def, θ.dirs_symm_apply, θ.sign_dirs]

theorem signedPerm_smul_single [DecidableEq ι] (i : ι) :
    θ.signedPerm • (Pi.single i 1 : ι → ℤ) = (θ.sign i : ℤ) • Pi.single (θ.dirs i) 1 := by
  rw [SignedPerm.smul_single, signedPerm_left, signedPerm_right, θ.sign_dirs, Units.smul_def,
    ← Pi.single_smul, smul_eq_mul, mul_one]

section Lattice

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))

/-- A step back along `e i`: `θ (x - p eᵢ) = θ x - sᵢ p e_{σ i}`. -/
theorem toFun_sub_single (x : X) (i : Fin (n + 1)) :
    θ.toFun (x - p (Pi.single i 1)) =
      θ.toFun x - (θ.sign i : ℤ) • p (Pi.single (θ.dirs i) 1) := by
  have h := θ.map_add_step (x - p (Pi.single i 1)) i
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem toFun_add_zsmul_single (x : X) (i : Fin (n + 1)) (j : ℤ) :
    θ.toFun (x + j • p (Pi.single i 1)) =
      θ.toFun x + j • ((θ.sign i : ℤ) • p (Pi.single (θ.dirs i) 1)) := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ j ih =>
    rw [add_smul, one_smul, ← add_assoc, θ.map_add_step, ih, add_smul, one_smul, add_assoc]
  | pred j ih =>
    rw [sub_smul, one_smul, ← add_sub_assoc, toFun_sub_single θ, ih,
      sub_smul, one_smul, add_sub_assoc]

/-- **The reflection is affine with linear part `R`**: `θ (x + p v) = θ x + p (R • v)`. -/
theorem toFun_add (x : X) (v : Fin (n + 1) → ℤ) :
    θ.toFun (x + p v) = θ.toFun x + p (θ.signedPerm • v) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin (n + 1) → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ s : Finset (Fin (n + 1)), ∀ x : X,
      θ.toFun (x + p (∑ i ∈ s, v i • (Pi.single i 1 : Fin (n + 1) → ℤ))) =
        θ.toFun x + p (θ.signedPerm • ∑ i ∈ s, v i • (Pi.single i 1 : Fin (n + 1) → ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro x
      rw [Finset.sum_insert ha, map_add, ← add_assoc, ih, map_zsmul,
        toFun_add_zsmul_single, smul_add, map_add, smul_comm θ.signedPerm,
        signedPerm_smul_single, map_zsmul, map_zsmul, add_assoc]
  conv_lhs => rw [hv]
  rw [key, ← hv]

end Lattice

end CubicalCochain.LatticeReflection

namespace AffineSignedPerm

/-! ### The lift to the chamber sites -/

section Sites

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))

/-- **The lift of a reflection to the chamber sites**, `(k, r) ↦ (θ k, R r)`: on the fermion sites
`g • v₀` it is left multiplication by the reflection. -/
def chamberReflect (x : X × SignedPerm (Fin (n + 1))) : X × SignedPerm (Fin (n + 1)) :=
  (θ.toFun x.1, θ.signedPerm * x.2)

@[simp]
theorem chamberReflect_fst (x : X × SignedPerm (Fin (n + 1))) :
    (chamberReflect θ x).1 = θ.toFun x.1 :=
  rfl

@[simp]
theorem chamberReflect_snd (x : X × SignedPerm (Fin (n + 1))) :
    (chamberReflect θ x).2 = θ.signedPerm * x.2 :=
  rfl

@[simp]
theorem chamberReflect_chamberReflect (x : X × SignedPerm (Fin (n + 1))) :
    chamberReflect θ (chamberReflect θ x) = x := by
  simp [chamberReflect, θ.toFun_toFun, ← mul_assoc, θ.signedPerm_mul_self]

theorem chamberReflect_involutive : Function.Involutive (chamberReflect θ) :=
  chamberReflect_chamberReflect θ

/-- **The lift commutes with the bonds of every type.** -/
theorem chamberReflect_chamberNeighbor (p : (Fin (n + 1) → ℤ) →+ X)
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    chamberReflect θ (chamberNeighbor p x i) = chamberNeighbor p (chamberReflect θ x) i := by
  simp only [chamberReflect, chamberNeighbor, chamberAct, θ.toFun_add,
    mul_smul, mul_assoc]

end Sites

/-! ### Reflected link fields and bond phases -/

section LinkField

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))

/-- **The reflected link field** `θ* u`: `(θ* u)(b) = u (θ b) ^ (±1)`, the sign the orientation sign
of `b` (`-1` exactly when the reflection reverses the link). On the link field `exp (i q A)` of a
configuration it is the link field of the reflected configuration. -/
noncomputable def reflectLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun b ↦ u (θ.cellMap b) ^ (orientation (R := ℤ) θ.dirs θ.sign (b.dirs : Finset (Fin (n + 1))))

theorem reflectLinkField_one :
    reflectLinkField θ (1 : CubicalCell X (Fin (n + 1)) 1 → Circle) = 1 :=
  funext fun _ ↦ one_zpow _

theorem reflectLinkField_mul (u v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    reflectLinkField θ (u * v) = reflectLinkField θ u * reflectLinkField θ v :=
  funext fun _ ↦ mul_zpow _ _ _

theorem orientation_singleton (ν : Fin (n + 1)) :
    orientation (R := ℤ) θ.dirs θ.sign ({ν} : Finset (Fin (n + 1))) = θ.sign ν := by
  simp [orientation]

/-- The image of the link `k → k + e ν`. -/
theorem cellMap_linkEquiv (k : X) (ν : Fin (n + 1)) :
    θ.cellMap (linkEquiv (k, ν)) =
      linkEquiv (θ.toFun k - (if θ.sign ν = -1 then p (Pi.single (θ.dirs ν) 1) else 0),
        θ.dirs ν) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp only [LatticeReflection.cellMap_site, linkEquiv_apply, Set.powersetCard.val_ofCard,
      Finset.sum_filter, Finset.sum_singleton]
  · simp [LatticeReflection.coe_cellMap_dirs]

theorem reflectLinkField_linkEquiv (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (k : X) (ν : Fin (n + 1)) :
    reflectLinkField θ u (linkEquiv (k, ν)) =
      u (linkEquiv (θ.toFun k - (if θ.sign ν = -1 then p (Pi.single (θ.dirs ν) 1) else 0),
        θ.dirs ν)) ^ ((θ.sign ν : ℤˣ) : ℤ) := by
  rw [reflectLinkField, cellMap_linkEquiv]
  congr 1
  simpa using orientation_singleton θ ν

theorem bondPhase_last (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) :
    bondPhase p u x (Fin.last (n + 1)) =
      if x.2.left (x.2.right 0) = 1 then u (linkEquiv (x.1, x.2.right 0))
      else (u (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)))⁻¹ := by
  simp only [bondPhase, ite_true]

/-- **The bond phases of the reflected sites** are those of the reflected link field. -/
theorem bondPhase_chamberReflect (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p u (chamberReflect θ x) i = bondPhase p (reflectLinkField θ u) x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    obtain ⟨k, r⟩ := x
    set ν := r.right 0 with hν
    have hR : (θ.signedPerm * r).right 0 = θ.dirs ν := rfl
    have hL : (θ.signedPerm * r).left (θ.dirs ν) = θ.sign ν * r.left ν := by
      rw [SignedPerm.mul_left_apply, LatticeReflection.signedPerm_left,
        LatticeReflection.signedPerm_right, θ.sign_dirs]
      congr 2
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hsub := θ.toFun_sub_single k ν
    have hone : (-1 : ℤˣ) ≠ 1 := by decide
    rw [bondPhase_last, bondPhase_last, chamberReflect_fst, chamberReflect_snd, hR, hL]
    simp only [← hν]
    have hone' : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (θ.sign ν) with hs | hs <;>
      rcases Int.units_eq_one_or (r.left ν) with hε | hε
    · rw [ite_eq_left (by rw [hs, hε]; rfl), ite_eq_left hε,
        reflectLinkField_linkEquiv, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide),
        ite_eq_right (by rw [hε]; decide), reflectLinkField_linkEquiv, hs, hsub, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide), ite_eq_left hε,
        reflectLinkField_linkEquiv, hs]
      simp
    · rw [ite_eq_left (by rw [hs, hε]; rfl),
        ite_eq_right (by rw [hε]; decide), reflectLinkField_linkEquiv, hs, hsub, hs]
      simp
  · simp [bondPhase, hi]

end LinkField

/-! ### Spin matrices and the spin reflection -/

section Spin

variable {n : ℕ} {s : Type*}

/-- The **spin matrix** `γ_v = ∑ μ, v μ γ_μ` of a real vector `v`. -/
noncomputable def spinMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (v : Fin (n + 1) → ℝ) :
    Matrix s s ℂ :=
  ∑ μ, (v μ : ℂ) • γ μ

theorem bondHopping_eq_spinMatrix [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ w ρ r i =
      ((w i / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - spinMatrix γ (bondDirection r i)) :=
  rfl

variable {γ : Fin (n + 1) → Matrix s s ℂ}

theorem spinMatrix_add (v v' : Fin (n + 1) → ℝ) :
    spinMatrix γ (v + v') = spinMatrix γ v + spinMatrix γ v' := by
  simp [spinMatrix, add_smul, Finset.sum_add_distrib]

theorem spinMatrix_smul (c : ℝ) (v : Fin (n + 1) → ℝ) :
    spinMatrix γ (c • v) = (c : ℂ) • spinMatrix γ v := by
  simp only [spinMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  push_cast
  rfl

theorem spinMatrix_neg (v : Fin (n + 1) → ℝ) : spinMatrix γ (-v) = -spinMatrix γ v := by
  simp [spinMatrix, Finset.sum_neg_distrib]

theorem spinMatrix_sub (v v' : Fin (n + 1) → ℝ) :
    spinMatrix γ (v - v') = spinMatrix γ v - spinMatrix γ v' := by
  rw [sub_eq_add_neg, spinMatrix_add, spinMatrix_neg, ← sub_eq_add_neg]

theorem spinMatrix_isHermitian (hγ : ∀ μ, (γ μ).IsHermitian) (v : Fin (n + 1) → ℝ) :
    (spinMatrix γ v).IsHermitian := by
  simp only [IsHermitian, spinMatrix, conjTranspose_sum, conjTranspose_smul, (hγ _).eq,
    Complex.star_def, Complex.conj_ofReal]

variable [Fintype s] [DecidableEq s]
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
include hγγ

/-- A spin matrix squares to the squared length of its vector. -/
theorem spinMatrix_mul_self (a : Fin (n + 1) → ℝ) :
    spinMatrix γ a * spinMatrix γ a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  rw [spinMatrix, sum_smul_mul_sum_smul_of_anticomm hγγ]
  simp [dotProduct]

/-- **The Clifford relation for spin matrices**: `γ_a γ_b + γ_b γ_a = 2 (a ⬝ᵥ b)`. -/
theorem spinMatrix_mul_spinMatrix_add (a b : Fin (n + 1) → ℝ) :
    spinMatrix γ a * spinMatrix γ b + spinMatrix γ b * spinMatrix γ a =
      ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) • 1 := by
  have h := spinMatrix_mul_self hγγ (a + b)
  rw [spinMatrix_add, add_mul, mul_add, mul_add, spinMatrix_mul_self hγγ,
    spinMatrix_mul_self hγγ] at h
  have h' : (((a + b) ⬝ᵥ (a + b) : ℝ) : ℂ) • (1 : Matrix s s ℂ) =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 + ((b ⬝ᵥ b : ℝ) : ℂ) • 1 + ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm b a]
    push_cast
    ring
  rw [h'] at h
  calc spinMatrix γ a * spinMatrix γ b + spinMatrix γ b * spinMatrix γ a =
        (((a ⬝ᵥ a : ℝ) : ℂ) • 1 + spinMatrix γ a * spinMatrix γ b +
          (spinMatrix γ b * spinMatrix γ a + ((b ⬝ᵥ b : ℝ) : ℂ) • 1)) -
            ((a ⬝ᵥ a : ℝ) : ℂ) • 1 - ((b ⬝ᵥ b : ℝ) : ℂ) • 1 := by abel
    _ = _ := by rw [h]; abel

/-- A unit spin matrix is an involution. -/
theorem spinMatrix_mul_self_of_dotProduct {a : Fin (n + 1) → ℝ} (ha : a ⬝ᵥ a = 1) :
    spinMatrix γ a * spinMatrix γ a = 1 := by
  rw [spinMatrix_mul_self hγγ, ha, Complex.ofReal_one, one_smul]

/-- **Conjugation by a unit spin matrix is the reflection**:
`γ_a γ_v γ_a = -γ_{v - 2 (a ⬝ᵥ v) a}` for a unit vector `a` ([M] (2.12)). -/
theorem spinMatrix_mul_spinMatrix_mul {a : Fin (n + 1) → ℝ} (ha : a ⬝ᵥ a = 1)
    (v : Fin (n + 1) → ℝ) :
    spinMatrix γ a * spinMatrix γ v * spinMatrix γ a =
      -spinMatrix γ (v - (2 * (a ⬝ᵥ v)) • a) := by
  have h := spinMatrix_mul_spinMatrix_add hγγ a v
  have hJ := spinMatrix_mul_self_of_dotProduct hγγ ha
  rw [spinMatrix_sub, spinMatrix_smul, neg_sub]
  calc spinMatrix γ a * spinMatrix γ v * spinMatrix γ a =
        (spinMatrix γ a * spinMatrix γ v + spinMatrix γ v * spinMatrix γ a) * spinMatrix γ a -
          spinMatrix γ v * (spinMatrix γ a * spinMatrix γ a) := by noncomm_ring
    _ = _ := by rw [h, hJ, smul_mul_assoc, one_mul, mul_one]

end Spin


/-! ### The unit normal and the orthogonal reflection -/

section Normal

variable {n : ℕ}

/-- The **unit normal** `m / |m|` of an integer vector `m`. -/
noncomputable def unitNormal (m : Fin (n + 1) → ℤ) : Fin (n + 1) → ℝ :=
  (√((m ⬝ᵥ m : ℤ) : ℝ))⁻¹ • fun μ ↦ (m μ : ℝ)

theorem unitNormal_dotProduct_self {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2) :
    unitNormal m ⬝ᵥ unitNormal m = 1 := by
  have hpos : (0 : ℝ) < ((m ⬝ᵥ m : ℤ) : ℝ) := by
    rcases dotProduct_self_eq_one_or_two hm with h | h <;> rw [h] <;> norm_num
  rw [unitNormal, dotProduct_smul, smul_dotProduct, intCast_dotProduct_intCast, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **The orthogonal reflection in `m` on real vectors**: `r_m v = v - 2 (m̂ ⬝ᵥ v) m̂`. -/
theorem reflection_smul_eq {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2) (v : Fin (n + 1) → ℝ) :
    SignedPerm.reflection m hm • v = v - (2 * (unitNormal m ⬝ᵥ v)) • unitNormal m := by
  have hpos : (0 : ℝ) < ((m ⬝ᵥ m : ℤ) : ℝ) := by
    rcases dotProduct_self_eq_one_or_two hm with h | h <;> rw [h] <;> norm_num
  have hc := intCast_two_div_mul_dotProduct_self hm
  rw [intCast_dotProduct_intCast] at hc
  rw [SignedPerm.reflection_smul, unitNormal, smul_dotProduct, smul_smul, smul_eq_mul]
  congr 2
  have hs : (√((m ⬝ᵥ m : ℤ) : ℝ))⁻¹ * (√((m ⬝ᵥ m : ℤ) : ℝ))⁻¹ = (((m ⬝ᵥ m : ℤ) : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hc' : ((2 / (m ⬝ᵥ m) : ℤ) : ℝ) = 2 * (((m ⬝ᵥ m : ℤ) : ℝ))⁻¹ := by
    field_simp
    linarith
  rw [hc', ← hs]
  ring

/-- The bond directions transform linearly: `d (R r, i) = R d (r, i)`. -/
theorem bondDirection_mul (R r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondDirection (R * r) i = R • bondDirection r i := by
  rw [bondDirection, bondDirection, mul_smul, smul_neg,
    smul_comm R ((√((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ))⁻¹)]

end Normal

/-! ### Reflection covariance of the chamber Dirac matrix -/

section Covariance

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  {a : Fin (n + 1) → ℝ} (ha : a ⬝ᵥ a = 1) {R : SignedPerm (Fin (n + 1))}
  (hR : ∀ v : Fin (n + 1) → ℝ, R • v = v - (2 * (a ⬝ᵥ v)) • a)

omit [Fintype s] in
include hγ in
theorem conjTranspose_bondHopping_self (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (bondHopping γ w ρ r i)ᴴ = bondHopping γ w ρ r i := by
  rw [bondHopping_eq_spinMatrix, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, (spinMatrix_isHermitian hγ _).eq]
  simp [Complex.conj_ofReal]

include hγ hγγ ha hR in
/-- **The spin reflection conjugates the reflected hopping block**:
`J w(R r, i)ᴴ J = w(r sᵢ, i)` for `J = γ_a`, `R` the reflection in the unit vector `a`. -/
theorem spinMatrix_mul_conjTranspose_bondHopping_mul (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    spinMatrix γ a * (bondHopping γ w ρ (R * r) i)ᴴ * spinMatrix γ a =
      bondHopping γ w ρ (r * (wallReflection i).right) i := by
  have hJ := spinMatrix_mul_self_of_dotProduct hγγ ha
  set d := bondDirection r i
  have hinv : (R • d) - (2 * (a ⬝ᵥ (R • d))) • a = d := by
    rw [hR d, dotProduct_sub, dotProduct_smul, ha, smul_eq_mul]
    module
  rw [conjTranspose_bondHopping_self hγ, bondHopping_eq_spinMatrix, bondHopping_eq_spinMatrix,
    bondDirection_mul, bondDirection_mul_wallReflection_right, spinMatrix_neg,
    Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hJ, spinMatrix_mul_spinMatrix_mul hγγ ha, hinv, sub_neg_eq_add]

theorem wallReflection_right_mul_self (i : Fin (n + 2)) :
    (wallReflection i).right * (wallReflection i).right = 1 := by
  have h := congrArg SemidirectProduct.right (wallReflection_mul_self i)
  rwa [SemidirectProduct.mul_right, SemidirectProduct.one_right] at h

omit [Fintype s] in
/-- **The blocks of the chamber Dirac matrix**: the `(x, y)` block is `M δₓᵧ` minus the hopping
blocks of the bonds from `x` to `y`. -/
theorem submatrix_chamberDirac {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (x y : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p γ w ρ M u).submatrix (Prod.mk x) (Prod.mk y) =
      (if x = y then (M : ℂ) • 1 else 0) - ∑ i, if chamberNeighbor p x i = y then
        (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i else 0 := by
  ext α β
  simp only [submatrix_apply, chamberDirac_apply, Matrix.sub_apply, Matrix.sum_apply,
    Prod.mk.injEq]
  congr 1
  · by_cases hxy : x = y
    · subst hxy
      simp [Matrix.one_apply]
    · simp [hxy]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

include hγ hγγ ha hR in
/-- **Reflection covariance of the chamber Dirac matrix** ([M] Proposition 2.18): for a lattice
reflection whose linear part is the reflection in the unit vector `a`, the blocks of the chamber
Dirac matrix of the reflected link field are `𝒟_{θ* u}(x, y) = J 𝒟_u(θ y, θ x)ᴴ J`, `J = γ_a`. -/
theorem submatrix_chamberDirac_reflectLinkField {X : Type*} [AddCommGroup X] [DecidableEq X]
    {p : (Fin (n + 1) → ℤ) →+ X} (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (hθ : θ.signedPerm = R) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (x y : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p γ w ρ M (reflectLinkField θ u)).submatrix (Prod.mk x) (Prod.mk y) =
      spinMatrix γ a * ((chamberDirac p γ w ρ M u).submatrix (Prod.mk (chamberReflect θ y))
        (Prod.mk (chamberReflect θ x)))ᴴ * spinMatrix γ a := by
  have hJ := spinMatrix_mul_self_of_dotProduct hγγ ha
  have hJH := (spinMatrix_isHermitian hγ a).eq
  rw [submatrix_chamberDirac, submatrix_chamberDirac, conjTranspose_sub, conjTranspose_sum,
    mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · have hinj : chamberReflect θ y = chamberReflect θ x ↔ x = y :=
      ⟨fun h ↦ ((chamberReflect_involutive θ).injective h).symm, fun h ↦ h ▸ rfl⟩
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left (hinj.2 hxy), conjTranspose_smul, conjTranspose_one,
        Matrix.mul_smul, mul_one, Matrix.smul_mul, hJ]
      simp
    · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (hinj.1 h))]
      simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hN : chamberNeighbor p (chamberReflect θ y) i = chamberReflect θ x ↔
        chamberNeighbor p x i = y := by
      rw [← chamberReflect_chamberNeighbor]
      constructor
      · intro h
        rw [← (chamberReflect_involutive θ).injective h, chamberNeighbor_chamberNeighbor]
      · intro h
        rw [← h, chamberNeighbor_chamberNeighbor]
    by_cases hxy : chamberNeighbor p x i = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_left (hN.2 rfl), conjTranspose_smul, Matrix.mul_smul,
        Matrix.smul_mul, bondPhase_chamberReflect, bondPhase_chamberNeighbor, chamberReflect_snd,
        chamberNeighbor_snd, hθ,
        spinMatrix_mul_conjTranspose_bondHopping_mul hγ hγγ ha hR, mul_assoc,
        wallReflection_right_mul_self, mul_one, Circle.coe_inv_eq_conj, Complex.star_def,
        Complex.conj_conj]
    · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (hN.1 h))]
      simp

end Covariance

/-! ### The crossing blocks -/

section Crossing

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  {a : Fin (n + 1) → ℝ} (ha : a ⬝ᵥ a = 1)

include hγγ ha in
/-- **A crossing block from the far end**: if the bond of type `i` at `r` has direction `-ε a`,
the block of the reversed bond, multiplied by `J = γ_a`, is `-ε (wᵢ/2) (1 - ερ J)`. -/
theorem spinMatrix_mul_bondHopping_mul_wallReflection {r : SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} {ε : ℤˣ} (hd : bondDirection r i = -((ε : ℤ) : ℝ) • a)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) :
    spinMatrix γ a * bondHopping γ w ρ (r * (wallReflection i).right) i =
      -(((ε : ℤ) : ℝ) : ℂ) • (((w i / 2 : ℝ) : ℂ) • (1 - ((((ε : ℤ) : ℝ) * ρ : ℝ) : ℂ) •
        spinMatrix γ a)) := by
  have hJ := spinMatrix_mul_self_of_dotProduct hγγ ha
  rw [bondHopping_eq_spinMatrix, bondDirection_mul_wallReflection_right, hd, neg_smul, neg_neg,
    spinMatrix_smul, Matrix.mul_smul, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, hJ]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> module

include hγγ ha in
/-- **A crossing block from the near end**: if the bond of type `i` at `r` has direction `-ε a`,
its block, multiplied by `J = γ_a`, is `ε (wᵢ/2) (1 + ερ J)`. -/
theorem bondHopping_mul_spinMatrix {r : SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} {ε : ℤˣ}
    (hd : bondDirection r i = -((ε : ℤ) : ℝ) • a) (w : Fin (n + 2) → ℝ) (ρ : ℝ) :
    bondHopping γ w ρ r i * spinMatrix γ a =
      (((ε : ℤ) : ℝ) : ℂ) • (((w i / 2 : ℝ) : ℂ) • (1 + ((((ε : ℤ) : ℝ) * ρ : ℝ) : ℂ) •
        spinMatrix γ a)) := by
  have hJ := spinMatrix_mul_self_of_dotProduct hγγ ha
  rw [bondHopping_eq_spinMatrix, hd, neg_smul, spinMatrix_neg, spinMatrix_smul, Matrix.smul_mul,
    sub_mul, Matrix.smul_mul, one_mul, neg_mul, Matrix.smul_mul, hJ]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> module

end Crossing

/-! ### Gram factors of the crossing blocks -/

section Gram

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The **Gram factor** `√(a (1-t)) P⁺ + √(a (1+t)) P⁻`, `P^± = (1 ± J)/2`, of `a (1 - t J)`
(`gramFactor_mul_conjTranspose`). -/
noncomputable def gramFactor (J : Matrix s s ℂ) (a t : ℝ) : Matrix s s ℂ :=
  ((√(a * (1 - t)) : ℝ) : ℂ) • ((2 : ℂ)⁻¹ • (1 + J)) +
    ((√(a * (1 + t)) : ℝ) : ℂ) • ((2 : ℂ)⁻¹ • (1 - J))

omit [Fintype s] in
theorem conjTranspose_gramFactor {J : Matrix s s ℂ} (hJ : J.IsHermitian) (a t : ℝ) :
    (gramFactor J a t)ᴴ = gramFactor J a t := by
  simp [gramFactor, conjTranspose_add, conjTranspose_smul, hJ.eq]

/-- **The positive crossing blocks are Gram matrices**: for a Hermitian involution `J`, `a ≥ 0`
and `|t| ≤ 1`, `a (1 - t J) = G Gᴴ`, `G = gramFactor J a t`. -/
theorem gramFactor_mul_conjTranspose {J : Matrix s s ℂ} (hJ : J.IsHermitian) (hJJ : J * J = 1)
    {a t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1) :
    gramFactor J a t * (gramFactor J a t)ᴴ = (a : ℂ) • (1 - (t : ℂ) • J) := by
  rw [conjTranspose_gramFactor hJ]
  set P : Matrix s s ℂ := (2 : ℂ)⁻¹ • (1 + J)
  set Q : Matrix s s ℂ := (2 : ℂ)⁻¹ • (1 - J)
  have hPP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hJJ]
    module
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hJJ]
    module
  have hPQ : P * Q = 0 := by
    simp only [P, Q, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul, mul_one, hJJ]
    module
  have hQP : Q * P = 0 := by
    simp only [P, Q, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, one_mul, mul_one, hJJ]
    module
  have ht1 : 0 ≤ 1 - t := by linarith [le_abs_self t]
  have ht2 : 0 ≤ 1 + t := by linarith [neg_abs_le t]
  set α : ℂ := ((√(a * (1 - t)) : ℝ) : ℂ)
  set β : ℂ := ((√(a * (1 + t)) : ℝ) : ℂ)
  have h1 : α * α = ((a * (1 - t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg ha ht1)]
  have h2 : β * β = ((a * (1 + t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg ha ht2)]
  calc gramFactor J a t * gramFactor J a t = (α • P + β • Q) * (α • P + β • Q) := rfl
    _ = (α * α) • (P * P) + (α * β) • (P * Q) + (β * α) • (Q * P) + (β * β) • (Q * Q) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm]
        abel
    _ = (α * α) • P + (β * β) • Q := by rw [hPP, hQQ, hPQ, hQP]; simp
    _ = _ := by
        rw [h1, h2]
        simp only [P, Q]
        push_cast
        module

end Gram

end AffineSignedPerm
