/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Reflection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# The chamber determinant at a split mirror

A `ChamberSplit` of the chamber sites over a photon lattice is a lattice reflection `θ` whose
linear part is the orthogonal reflection in an integer normal `m`, with a set `U` of upper chamber
sites such that `θ` exchanges `U` and its complement, and every bond leaving `U` is a crossing
bond `{x, θ x}` perpendicular to the mirror ([M] Lemma 2.5, Lemma 4.3). Its crossing bonds come
with a sign `ε = ±1`: the bond from its upper end has direction `-ε m̂` (`crossSign`); for a slab
`{0 < φ < h}` with normal `m̂` this is `ε = 1` across `Π = {φ = 0}` and `ε = -1` across
`Π' = {φ = h}`.

This file owns the Grassmann reflection-positivity expansion of the chamber determinant with the
crossing bonds at `Π'` reversed (`twist`), the matrix form of the adapted boundary character
`χ(g₀) = -1` of [M] Definition 4.2:

  `det 𝒟 = ∑_t c_t(u) (F_t(A(θ* u)))⋆ F_t(A(u))`,

`A(u)` the upper block of the chamber Dirac matrix, `F_t` the Gaussian moments of the crossing
modes (`ExteriorAlgebra.gaussianMoment`), and `c_t(u)` the products of the crossing phases
([M] Proposition 4.1, (4.3)–(4.5)).

## References

* [M] the QED₃ manuscript, Lemma 2.5, Definition 2.16, Proposition 2.18, Proposition 4.1,
  Definition 4.2, Lemma 4.3, (4.3)–(4.5).
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell Finset

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- **A split of the chamber sites by a mirror** ([M] Lemma 2.5, Lemma 4.3): a reflection of the
photon lattice whose linear part is the orthogonal reflection in an integer normal, and a set of
upper chamber sites exchanged with its complement by the lifted reflection, such that every bond
leaving it is a crossing bond `{x, θ x}` perpendicular to the mirror. -/
structure ChamberSplit (p : (Fin (n + 1) → ℤ) →+ X) where
  /-- The reflection of the photon lattice. -/
  refl : LatticeReflection fun μ ↦ p (Pi.single μ 1)
  /-- An integer normal of the mirror, `m ⬝ᵥ m ∣ 2`. -/
  normal : Fin (n + 1) → ℤ
  normal_dvd : normal ⬝ᵥ normal ∣ 2
  signedPerm_eq : refl.signedPerm = SignedPerm.reflection normal normal_dvd
  /-- The upper chamber sites. -/
  upper : Set (X × SignedPerm (Fin (n + 1)))
  chamberReflect_mem_upper_iff (x : X × SignedPerm (Fin (n + 1))) :
    chamberReflect refl x ∈ upper ↔ x ∉ upper
  chamberNeighbor_eq_chamberReflect {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} :
    x ∈ upper → chamberNeighbor p x i ∉ upper → chamberNeighbor p x i = chamberReflect refl x
  bondDirection_crossing {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} :
    x ∈ upper → chamberNeighbor p x i ∉ upper →
      bondDirection x.2 i = unitNormal normal ∨ bondDirection x.2 i = -unitNormal normal

namespace ChamberSplit

variable {p : (Fin (n + 1) → ℤ) →+ X} (S : ChamberSplit p)

/-- The spin reflection `J = γ_{m̂}` of the mirror. -/
noncomputable def spinRefl {s : Type*} (γ : Fin (n + 1) → Matrix s s ℂ) : Matrix s s ℂ :=
  spinMatrix γ (unitNormal S.normal)

theorem unitNormal_dotProduct_self : unitNormal S.normal ⬝ᵥ unitNormal S.normal = 1 :=
  AffineSignedPerm.unitNormal_dotProduct_self S.normal_dvd

theorem signedPerm_smul (v : Fin (n + 1) → ℝ) :
    S.refl.signedPerm • v =
      v - (2 * (unitNormal S.normal ⬝ᵥ v)) • unitNormal S.normal := by
  rw [S.signedPerm_eq, reflection_smul_eq]

theorem unitNormal_ne_neg : unitNormal S.normal ≠ -unitNormal S.normal := by
  intro h
  have h0 : unitNormal S.normal = 0 := self_eq_neg.mp h
  have h1 := S.unitNormal_dotProduct_self
  rw [h0, zero_dotProduct] at h1
  exact zero_ne_one h1

open Classical in
/-- **The crossing sign**: `-1` if the bond of type `i` at `x` points along the normal `m̂`, `1`
otherwise. For a crossing bond from an upper site it is the `ε` with direction `-ε m̂`
(`bondDirection_eq_neg_crossSign_smul`): `1` for the bonds leaving the slab against the normal,
`-1` for those leaving it along the normal. -/
noncomputable def crossSign (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) : ℤˣ :=
  if bondDirection x.2 i = unitNormal S.normal then -1 else 1

theorem bondDirection_eq_neg_crossSign_smul {x : X × SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} (hx : x ∈ S.upper) (hi : chamberNeighbor p x i ∉ S.upper) :
    bondDirection x.2 i = -(((S.crossSign x i : ℤˣ) : ℤ) : ℝ) • unitNormal S.normal := by
  rcases S.bondDirection_crossing hx hi with h | h
  · rw [crossSign, ite_eq_left h, h]
    simp
  · rw [crossSign, ite_eq_right (by rw [h]; exact S.unitNormal_ne_neg.symm), h]
    simp

open Classical in
/-- **The adapted twist** of the bonds: the crossing sign of the crossing bonds (read at their
upper end), `1` on the bonds inside a half. It reverses exactly the crossing bonds that leave the
upper half along the normal, i.e. across the far mirror `Π'` of the slab. -/
noncomputable def twist (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) : ℤˣ :=
  if x ∈ S.upper ∧ chamberNeighbor p x i ∉ S.upper then S.crossSign x i
  else if x ∉ S.upper ∧ chamberNeighbor p x i ∈ S.upper then
    S.crossSign (chamberNeighbor p x i) i
  else 1

theorem twist_of_mem_of_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ S.upper) (hy : chamberNeighbor p x i ∈ S.upper) : S.twist x i = 1 := by
  simp [twist, hx, hy]

theorem twist_of_not_mem_of_not_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∉ S.upper) (hy : chamberNeighbor p x i ∉ S.upper) : S.twist x i = 1 := by
  simp [twist, hx, hy]

theorem twist_of_mem_of_not_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ S.upper) (hy : chamberNeighbor p x i ∉ S.upper) :
    S.twist x i = S.crossSign x i := by
  simp [twist, hx, hy]

theorem twist_of_not_mem_of_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∉ S.upper) (hy : chamberNeighbor p x i ∈ S.upper) :
    S.twist x i = S.crossSign (chamberNeighbor p x i) i := by
  simp [twist, hx, hy]

theorem chamberReflect_injective : Function.Injective (chamberReflect S.refl) :=
  (chamberReflect_involutive S.refl).injective

/-- A bond from an upper site to a reflected upper site is the crossing bond `{y, θ y}`. -/
theorem chamberNeighbor_eq_chamberReflect_iff {y y' : X × SignedPerm (Fin (n + 1))}
    (hy : y ∈ S.upper) (hy' : y' ∈ S.upper) (i : Fin (n + 2)) :
    chamberNeighbor p y i = chamberReflect S.refl y' ↔
      y = y' ∧ chamberNeighbor p y i ∉ S.upper := by
  constructor
  · intro h
    have hn : chamberNeighbor p y i ∉ S.upper := by
      rw [h]
      exact fun h' ↦ (S.chamberReflect_mem_upper_iff y').1 h' hy'
    exact ⟨S.chamberReflect_injective
      ((S.chamberNeighbor_eq_chamberReflect hy hn).symm.trans h), hn⟩
  · rintro ⟨rfl, hn⟩
    exact S.chamberNeighbor_eq_chamberReflect hy hn

/-! ### The splitting of the spinor components -/

section Det

variable {s : Type*}

/-- The upper chamber sites. -/
abbrev Up : Type _ := {x : X × SignedPerm (Fin (n + 1)) // x ∈ S.upper}

open Classical in
/-- **The splitting of the spinor components** into the reflected upper components (`inl`, the
lower half) and the upper components (`inr`). -/
noncomputable def splitEquiv :
    (X × SignedPerm (Fin (n + 1))) × s ≃ (S.Up × s) ⊕ (S.Up × s) where
  toFun a := if h : a.1 ∈ S.upper then Sum.inr (⟨a.1, h⟩, a.2)
    else Sum.inl (⟨chamberReflect S.refl a.1, (S.chamberReflect_mem_upper_iff a.1).2 h⟩, a.2)
  invFun := Sum.elim (fun b ↦ (chamberReflect S.refl b.1.1, b.2)) fun b ↦ (b.1.1, b.2)
  left_inv a := by
    by_cases h : a.1 ∈ S.upper
    · simp [h]
    · simp [h]
  right_inv b := by
    rcases b with ⟨⟨y, hy⟩, α⟩ | ⟨⟨y, hy⟩, α⟩
    · have h : chamberReflect S.refl y ∉ S.upper :=
        fun h ↦ (S.chamberReflect_mem_upper_iff y).1 h hy
      simp [h]
    · simp [hy]

@[simp]
theorem splitEquiv_symm_inl (b : S.Up × s) :
    (S.splitEquiv (s := s)).symm (Sum.inl b) = (chamberReflect S.refl b.1.1, b.2) :=
  rfl

@[simp]
theorem splitEquiv_symm_inr (b : S.Up × s) :
    (S.splitEquiv (s := s)).symm (Sum.inr b) = (b.1.1, b.2) :=
  rfl

/-! ### The gauge-transformed chamber Dirac matrix -/

variable [DecidableEq X] [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The twisted chamber Dirac matrix**: the chamber Dirac matrix of the link field `v` with each
bond multiplied by its adapted twist (`twist`), i.e. with the bonds crossing the upper mirror of
the slab reversed. -/
noncomputable def twistedDirac (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (M : ℂ) • 1 - ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    (((S.twist x i : ℤˣ) : ℤ) : ℂ) • (bondPhase p v x i : ℂ) • bondHopping γ w ρ x.2 i

theorem submatrix_twistedDirac (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x y : X × SignedPerm (Fin (n + 1))) :
    (S.twistedDirac γ w ρ M v).submatrix (Prod.mk x) (Prod.mk y) =
      (if x = y then (M : ℂ) • 1 else 0) - ∑ i, if chamberNeighbor p x i = y then
        (((S.twist x i : ℤˣ) : ℤ) : ℂ) • (bondPhase p v x i : ℂ) • bondHopping γ w ρ x.2 i
          else 0 := by
  ext α β
  simp only [twistedDirac, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, hoppingMatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  congr 1
  · by_cases hxy : x = y
    · subst hxy
      by_cases hαβ : α = β <;> simp [hαβ]
    · simp [hxy]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-! ### The four blocks -/

/-- Inside a half the twisted matrix is the chamber Dirac matrix. -/
theorem submatrix_twistedDirac_of_mem {x y : X × SignedPerm (Fin (n + 1))}
    (hx : x ∈ S.upper ↔ y ∈ S.upper) (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (S.twistedDirac γ w ρ M v).submatrix (Prod.mk x) (Prod.mk y) =
      (chamberDirac p γ w ρ M v).submatrix (Prod.mk x) (Prod.mk y) := by
  rw [submatrix_twistedDirac, submatrix_chamberDirac]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : chamberNeighbor p x i = y
  · subst hxy
    have ht : S.twist x i = 1 := by
      by_cases h : x ∈ S.upper
      · exact S.twist_of_mem_of_mem h (hx.1 h)
      · exact S.twist_of_not_mem_of_not_mem h (fun h' ↦ h (hx.2 h'))
    simp [ht]
  · simp [hxy]

variable [Fintype X] [Fintype s]

/-- **The adapted boundary twist is a gauge transform**: if a gauge `g` carries the bond phases of
the background `τ` to the twists, the chamber Dirac matrix of `τ v` is conjugate to the twisted
chamber Dirac matrix of `v`. -/
theorem diagonal_mul_chamberDirac_mul_diagonal
    (τ v : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (hg : ∀ x i, ((g x : ℂ))⁻¹ * (bondPhase p τ x i : ℂ) * (g (chamberNeighbor p x i) : ℂ) =
      (((S.twist x i : ℤˣ) : ℤ) : ℂ)) :
    diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ ((g a.1 : ℂ))⁻¹) *
        chamberDirac p γ w ρ M (τ * v) *
          diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1 : ℂ)) =
      S.twistedDirac γ w ρ M v := by
  ext ⟨x, α⟩ ⟨y, β⟩
  have hD := congrFun (congrFun (submatrix_chamberDirac p γ w ρ M (τ * v) x y) α) β
  have hT := congrFun (congrFun (S.submatrix_twistedDirac γ w ρ M v x y) α) β
  simp only [submatrix_apply] at hD hT
  rw [mul_diagonal, diagonal_mul, hD, hT]
  have hgx : ((g x : ℂ))⁻¹ * (g x : ℂ) = 1 := inv_mul_cancel₀ (Circle.coe_ne_zero _)
  simp only [Matrix.sub_apply, Matrix.sum_apply, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← mul_assoc, mul_comm (g x : ℂ), hgx, one_mul]
    · simp [hxy]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxy : chamberNeighbor p x i = y
    · subst hxy
      have hi := hg x i
      simp only [ite_true, Matrix.smul_apply, smul_eq_mul, bondPhase_mul, Circle.coe_mul, ← hi]
      ring
    · simp [hxy]

theorem det_chamberDirac_eq_det_twistedDirac
    (τ v : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (hg : ∀ x i, ((g x : ℂ))⁻¹ * (bondPhase p τ x i : ℂ) * (g (chamberNeighbor p x i) : ℂ) =
      (((S.twist x i : ℤˣ) : ℤ) : ℂ)) :
    (chamberDirac p γ w ρ M (τ * v)).det = (S.twistedDirac γ w ρ M v).det := by
  rw [← S.diagonal_mul_chamberDirac_mul_diagonal γ w ρ M τ v g hg, det_mul, det_mul,
    mul_right_comm, ← det_mul, diagonal_mul_diagonal]
  have h1 : (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ ((g a.1 : ℂ))⁻¹ * (g a.1 : ℂ)) =
      fun _ ↦ 1 := funext fun a ↦ inv_mul_cancel₀ (Circle.coe_ne_zero _)
  rw [h1, diagonal_one, det_one, one_mul]


/-! ### The spin reflection on the upper components -/

open scoped Kronecker

noncomputable instance : Fintype S.Up := by
  classical
  exact Subtype.fintype _

/-- Shortcut instance: the derived one is too large inside sums of products. -/
instance : DecidableEq S.Up := fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The spin reflection acting on every upper site, `1 ⊗ J`. -/
noncomputable def spinReflUp : Matrix (S.Up × s) (S.Up × s) ℂ :=
  (1 : Matrix S.Up S.Up ℂ) ⊗ₖ S.spinRefl γ

omit [DecidableEq s] in
theorem spinReflUp_mul_apply (D : Matrix (S.Up × s) (S.Up × s) ℂ) (a b : S.Up × s) :
    (S.spinReflUp γ * D) a b =
      (S.spinRefl γ * D.submatrix (Prod.mk a.1) (Prod.mk b.1)) a.2 b.2 := by
  simp only [spinReflUp, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, submatrix_apply]
  rw [Finset.sum_eq_single a.1 (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp

omit [DecidableEq s] in
theorem mul_spinReflUp_apply (D : Matrix (S.Up × s) (S.Up × s) ℂ) (a b : S.Up × s) :
    (D * S.spinReflUp γ) a b =
      (D.submatrix (Prod.mk a.1) (Prod.mk b.1) * S.spinRefl γ) a.2 b.2 := by
  simp only [spinReflUp, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, submatrix_apply]
  rw [Finset.sum_eq_single b.1 (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

omit [DecidableEq s] in
theorem spinReflUp_mul_mul_apply (D : Matrix (S.Up × s) (S.Up × s) ℂ) (a b : S.Up × s) :
    (S.spinReflUp γ * D * S.spinReflUp γ) a b =
      (S.spinRefl γ * D.submatrix (Prod.mk a.1) (Prod.mk b.1) * S.spinRefl γ) a.2 b.2 := by
  have h : (S.spinReflUp γ * D).submatrix (Prod.mk a.1) (Prod.mk b.1) =
      S.spinRefl γ * D.submatrix (Prod.mk a.1) (Prod.mk b.1) := by
    ext α β
    simp only [submatrix_apply, spinReflUp_mul_apply]
  rw [mul_spinReflUp_apply, h]

theorem spinReflUp_mul_self (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    S.spinReflUp γ * S.spinReflUp γ = 1 := by
  rw [spinReflUp, ← mul_kronecker_mul, one_mul, spinRefl,
    spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self, one_kronecker_one]

omit [Fintype X] [Fintype s] in
/-- The four blocks of the twisted matrix in the splitting `splitEquiv`. -/
theorem reindex_twistedDirac (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    reindex S.splitEquiv S.splitEquiv (S.twistedDirac γ w ρ M v) =
      fromBlocks
        (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
          (chamberReflect S.refl a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2))
        (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
          (chamberReflect S.refl a.1.1, a.2) (b.1.1, b.2))
        (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
          (a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2))
        (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v (a.1.1, a.2) (b.1.1, b.2)) := by
  ext (a | a) (b | b) <;> rfl

/-- **The upper block** of the chamber Dirac matrix: its entries between upper components. -/
noncomputable def upperBlock (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Matrix (S.Up × s) (S.Up × s) ℂ :=
  of fun a b ↦ chamberDirac p γ w ρ M v (a.1.1, a.2) (b.1.1, b.2)

/-! ### The crossing modes -/

open Classical in
/-- The Gram factor of the `ψ` modes of the bond of type `i` at the upper site `y`: the square
root of `(wᵢ/2)(1 - ε ρ J)` if the bond crosses the mirror, `0` otherwise. -/
noncomputable def gramPsi (y : S.Up) (i : Fin (n + 2)) : Matrix s s ℂ :=
  if chamberNeighbor p y.1 i ∉ S.upper then
    gramFactor (S.spinRefl γ) (w i / 2) ((((S.crossSign y.1 i : ℤˣ) : ℤ) : ℝ) * ρ) else 0

open Classical in
/-- The Gram factor of the `ψ̄` modes: the square root of `(wᵢ/2)(1 + ε ρ J)`. -/
noncomputable def gramPsiBar (y : S.Up) (i : Fin (n + 2)) : Matrix s s ℂ :=
  if chamberNeighbor p y.1 i ∉ S.upper then
    gramFactor (S.spinRefl γ) (w i / 2) (-((((S.crossSign y.1 i : ℤˣ) : ℤ) : ℝ) * ρ)) else 0

/-- The columns of a site-diagonal family of blocks, as vectors on the upper components. -/
def siteColumn (G : S.Up → Fin (n + 2) → Matrix s s ℂ) (m : S.Up × Fin (n + 2) × s) :
    S.Up × s → ℂ :=
  fun b ↦ if b.1 = m.1 then G m.1 m.2.1 b.2 m.2.2 else 0

open Classical in
/-- The phase of the `ψ` modes of a bond: `ū` on a crossing bond, `1` otherwise. -/
noncomputable def coeffPsi (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (m : S.Up × Fin (n + 2) × s) : ℂ :=
  if chamberNeighbor p m.1.1 m.2.1 ∉ S.upper then
    (((bondPhase p v m.1.1 m.2.1)⁻¹ : Circle) : ℂ) else 1

open Classical in
/-- The phase of the `ψ̄` modes of a bond: `u` on a crossing bond, `1` otherwise. -/
noncomputable def coeffPsiBar (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (m : S.Up × Fin (n + 2) × s) : ℂ :=
  if chamberNeighbor p m.1.1 m.2.1 ∉ S.upper then ((bondPhase p v m.1.1 m.2.1 : Circle) : ℂ)
    else 1

omit [DecidableEq s] in
/-- **The Gram sums of the site columns** are site-diagonal: their `(y, y)` block is
`∑ᵢ cᵢ Gᵢ Gᵢᴴ`. -/
theorem sum_smul_vecMulVec_siteColumn_apply (G : S.Up → Fin (n + 2) → Matrix s s ℂ)
    (c : S.Up × Fin (n + 2) × s → ℂ) (a b : S.Up × s) :
    (∑ m, c m • vecMulVec (S.siteColumn G m) (star (S.siteColumn G m))) a b =
      if a.1 = b.1 then ∑ i, (∑ α, c (a.1, i, α) * (G a.1 i a.2 α * star (G a.1 i b.2 α)))
        else 0 := by
  classical
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, siteColumn, Pi.star_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1 (fun y _ hy ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun α _ ↦ by simp [Ne.symm hy]) (by simp)]
  by_cases hab : a.1 = b.1
  · simp [hab]
  · simp only [ite_true, hab, ite_false]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    simp [Ne.symm hab]

/-! ### The Grassmann expansion -/

/-- An enumeration of the upper spinor components. -/
noncomputable def compEquiv : S.Up × s ≃ Fin (Fintype.card (S.Up × s)) :=
  Fintype.equivFin _

/-- An enumeration of the crossing modes: upper site, bond type, spin index. -/
noncomputable def modeEquiv :
    S.Up × Fin (n + 2) × s ≃ Fin (Fintype.card (S.Up × Fin (n + 2) × s)) :=
  Fintype.equivFin _

/-- **The upper block** in the enumeration of the upper components. -/
noncomputable def upperMatrix (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Matrix (Fin (Fintype.card (S.Up × s))) (Fin (Fintype.card (S.Up × s))) ℂ :=
  (S.upperBlock γ w ρ M v).submatrix S.compEquiv.symm S.compEquiv.symm

/-- **The crossing phases** of the `ψ` (`inl`) and `ψ̄` (`inr`) modes. -/
noncomputable def crossCoeff (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (m : Fin (Fintype.card (S.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (S.Up × Fin (n + 2) × s))) : ℂ :=
  Sum.elim (fun j ↦ S.coeffPsi v (S.modeEquiv.symm j))
    (fun j ↦ S.coeffPsiBar v (S.modeEquiv.symm j)) (ofLex m)

/-- **The crossing modes** of a set of modes, in increasing order: `∑ₖ (Gₖ)⋆ ψₖ` for a `ψ` mode,
`∑ₖ Gₖ ψ̄ₖ` for a `ψ̄` mode, `G` the column of the Gram factor of the mode. -/
noncomputable def crossModes
    (t : Finset (Fin (Fintype.card (S.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (S.Up × Fin (n + 2) × s)))) :
    List (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ) :=
  t.sort.map (ExteriorAlgebra.crossMode
    (fun j ↦ S.siteColumn (S.gramPsi γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)
    (fun j ↦ S.siteColumn (S.gramPsiBar γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm))

/-- **The pair moments** `F_t(A(v)) F_{t'}(A(v))⋆` of two sets of crossing modes. -/
noncomputable def pairMoment (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (tt : Finset (Fin (Fintype.card (S.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (S.Up × Fin (n + 2) × s))) ×
      Finset (Fin (Fintype.card (S.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (S.Up × Fin (n + 2) × s)))) : ℂ :=
  ExteriorAlgebra.gaussianMoment (S.upperMatrix γ w ρ M v) (S.crossModes γ w ρ tt.1) *
    star (ExteriorAlgebra.gaussianMoment (S.upperMatrix γ w ρ M v) (S.crossModes γ w ρ tt.2))

omit [Fintype X] [Fintype s] in
/-- **Locality of the upper block**: it depends on the link field only through the phases of the
bonds between upper sites. -/
theorem upperBlock_congr {v v' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (h : ∀ x ∈ S.upper, chamberNeighbor p x (Fin.last (n + 1)) ∈ S.upper →
      bondPhase p v x (Fin.last (n + 1)) = bondPhase p v' x (Fin.last (n + 1))) :
    S.upperBlock γ w ρ M v = S.upperBlock γ w ρ M v' := by
  ext a b
  simp only [upperBlock, of_apply, chamberDirac_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hab : chamberNeighbor p a.1.1 i = b.1.1
  · rw [ite_eq_left hab, ite_eq_left hab]
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      rw [h a.1.1 a.1.2 (hab ▸ b.1.2)]
    · simp [bondPhase, hi]
  · rw [ite_eq_right hab, ite_eq_right hab]

/-! ### The crossing blocks -/

theorem coe_units_mul_self (ε : ℤˣ) : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

variable {γ} (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
include hγγ

omit [Fintype X] in
open Classical in
/-- **The crossing block from the lower half** ([M] Proposition 4.1): `J 𝒟(θ y, y')` vanishes
unless `y' = y`, and then is `∑_{i crossing} ū_i (wᵢ/2) (1 - εᵢ ρ J)`. -/
theorem spinRefl_mul_submatrix_twistedDirac {y y' : X × SignedPerm (Fin (n + 1))}
    (hy : y ∈ S.upper) (hy' : y' ∈ S.upper) (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    S.spinRefl γ * (S.twistedDirac γ w ρ M v).submatrix (Prod.mk (chamberReflect S.refl y))
        (Prod.mk y') =
      if y = y' then ∑ i, if chamberNeighbor p y i ∉ S.upper then
        ((((bondPhase p v y i)⁻¹ : Circle) : ℂ)) • (((w i / 2 : ℝ) : ℂ) •
          (1 - (((((S.crossSign y i : ℤˣ) : ℤ) : ℝ) * ρ : ℝ) : ℂ) • S.spinRefl γ)) else 0
      else 0 := by
  have hθy : chamberReflect S.refl y ∉ S.upper :=
    fun h ↦ (S.chamberReflect_mem_upper_iff y).1 h hy
  have hne : chamberReflect S.refl y ≠ y' := fun h ↦ hθy (h ▸ hy')
  rw [submatrix_twistedDirac, ite_eq_right hne, zero_sub, mul_neg, Finset.mul_sum]
  have hN (i : Fin (n + 2)) :
      chamberNeighbor p (chamberReflect S.refl y) i = y' ↔
        y' = y ∧ chamberNeighbor p y' i ∉ S.upper := by
    rw [← S.chamberNeighbor_eq_chamberReflect_iff hy' hy i]
    constructor <;> intro h <;> rw [← h, chamberNeighbor_chamberNeighbor]
  by_cases hyy : y = y'
  · subst hyy
    rw [ite_eq_left rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : chamberNeighbor p y i ∉ S.upper
    · rw [ite_eq_left ((hN i).2 ⟨rfl, hi⟩), ite_eq_left hi]
      have hc := S.chamberNeighbor_eq_chamberReflect hy hi
      have hyc : chamberNeighbor p (chamberNeighbor p y i) i ∈ S.upper := by
        rwa [chamberNeighbor_chamberNeighbor]
      rw [← hc, S.twist_of_not_mem_of_mem hi hyc, chamberNeighbor_chamberNeighbor,
        bondPhase_chamberNeighbor, chamberNeighbor_snd, spinRefl, Matrix.mul_smul,
        Matrix.mul_smul, spinMatrix_mul_bondHopping_mul_wallReflection hγγ
          S.unitNormal_dotProduct_self (S.bondDirection_eq_neg_crossSign_smul hy hi)]
      set ε := S.crossSign y i
      simp only [smul_smul]
      rw [← neg_smul]
      congr 1
      generalize ((((bondPhase p v y i)⁻¹ : Circle) : ℂ)) = z
      push_cast
      linear_combination z * ((w i : ℂ) / 2) * coe_units_mul_self ε
    · rw [ite_eq_right (fun h ↦ hi ((hN i).1 h).2), ite_eq_right hi, Matrix.mul_zero, neg_zero]
  · rw [ite_eq_right hyy, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hyy ((hN i).1 h).1.symm), Matrix.mul_zero]

omit [Fintype X] in
open Classical in
/-- **The crossing block from the upper half** ([M] Proposition 4.1): `𝒟(y, θ y') J` vanishes
unless `y' = y`, and then is `-∑_{i crossing} u_i (wᵢ/2) (1 + εᵢ ρ J)`. -/
theorem submatrix_twistedDirac_mul_spinRefl {y y' : X × SignedPerm (Fin (n + 1))}
    (hy : y ∈ S.upper) (hy' : y' ∈ S.upper) (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (S.twistedDirac γ w ρ M v).submatrix (Prod.mk y) (Prod.mk (chamberReflect S.refl y')) *
        S.spinRefl γ =
      if y = y' then -∑ i, if chamberNeighbor p y i ∉ S.upper then
        ((bondPhase p v y i : Circle) : ℂ) • (((w i / 2 : ℝ) : ℂ) •
          (1 + (((((S.crossSign y i : ℤˣ) : ℤ) : ℝ) * ρ : ℝ) : ℂ) • S.spinRefl γ)) else 0
      else 0 := by
  have hθy : chamberReflect S.refl y' ∉ S.upper :=
    fun h ↦ (S.chamberReflect_mem_upper_iff y').1 h hy'
  have hne : y ≠ chamberReflect S.refl y' := fun h ↦ hθy (h ▸ hy)
  rw [submatrix_twistedDirac, ite_eq_right hne, zero_sub, neg_mul, Finset.sum_mul]
  by_cases hyy : y = y'
  · subst hyy
    rw [ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : chamberNeighbor p y i ∉ S.upper
    · rw [ite_eq_left ((S.chamberNeighbor_eq_chamberReflect_iff hy hy i).2 ⟨rfl, hi⟩),
        ite_eq_left hi, S.twist_of_mem_of_not_mem hy hi, spinRefl, Matrix.smul_mul,
        Matrix.smul_mul, bondHopping_mul_spinMatrix hγγ S.unitNormal_dotProduct_self
          (S.bondDirection_eq_neg_crossSign_smul hy hi)]
      set ε := S.crossSign y i
      simp only [smul_smul]
      congr 1
      generalize ((bondPhase p v y i : Circle) : ℂ) = z
      push_cast
      linear_combination z * ((w i : ℂ) / 2) * coe_units_mul_self ε
    · rw [ite_eq_right (fun h ↦ hi ((S.chamberNeighbor_eq_chamberReflect_iff hy hy i).1 h).2),
        ite_eq_right hi, Matrix.zero_mul]
  · rw [ite_eq_right hyy, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hyy ((S.chamberNeighbor_eq_chamberReflect_iff hy hy' i).1 h).1),
      Matrix.zero_mul]

/-! ### The reflected block form -/

variable (hγ : ∀ μ, (γ μ).IsHermitian) {ρ} (hρ : |ρ| ≤ 1) {w} (hw : ∀ i, 0 ≤ w i)

omit [DecidableEq X] [Fintype X] in
include hγ hρ hw in
open Classical in
theorem gramPsi_mul_conjTranspose (y : S.Up) (i : Fin (n + 2)) :
    S.gramPsi γ w ρ y i * (S.gramPsi γ w ρ y i)ᴴ =
      if chamberNeighbor p y.1 i ∉ S.upper then ((w i / 2 : ℝ) : ℂ) •
        (1 - (((((S.crossSign y.1 i : ℤˣ) : ℤ) : ℝ) * ρ : ℝ) : ℂ) • S.spinRefl γ) else 0 := by
  by_cases hi : chamberNeighbor p y.1 i ∉ S.upper
  · rw [gramPsi, ite_eq_left hi, ite_eq_left hi]
    refine gramFactor_mul_conjTranspose (spinMatrix_isHermitian hγ _)
      (spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self)
      (by linarith [hw i]) ?_
    rcases Int.units_eq_one_or (S.crossSign y.1 i) with h | h <;> simp [h, hρ]
  · rw [gramPsi, ite_eq_right hi, ite_eq_right hi, Matrix.zero_mul]

omit [DecidableEq X] [Fintype X] in
include hγ hρ hw in
open Classical in
theorem gramPsiBar_mul_conjTranspose (y : S.Up) (i : Fin (n + 2)) :
    S.gramPsiBar γ w ρ y i * (S.gramPsiBar γ w ρ y i)ᴴ =
      if chamberNeighbor p y.1 i ∉ S.upper then ((w i / 2 : ℝ) : ℂ) •
        (1 + (((((S.crossSign y.1 i : ℤˣ) : ℤ) : ℝ) * ρ : ℝ) : ℂ) • S.spinRefl γ) else 0 := by
  by_cases hi : chamberNeighbor p y.1 i ∉ S.upper
  · have ht : |-((((S.crossSign y.1 i : ℤˣ) : ℤ) : ℝ) * ρ)| ≤ 1 := by
      rcases Int.units_eq_one_or (S.crossSign y.1 i) with h | h <;> simp [h, hρ]
    have h := gramFactor_mul_conjTranspose (J := S.spinRefl γ) (spinMatrix_isHermitian hγ _)
      (spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self)
      (by linarith [hw i] : (0 : ℝ) ≤ w i / 2) ht
    rw [gramPsiBar, ite_eq_left hi, ite_eq_left hi, h]
    push_cast
    module
  · rw [gramPsiBar, ite_eq_right hi, ite_eq_right hi, Matrix.zero_mul]

omit [Fintype X] [Fintype s] hγγ in
/-- The upper-upper block of the twisted matrix is the upper block of the chamber Dirac
matrix. -/
theorem of_twistedDirac_upper (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v (a.1.1, a.2) (b.1.1, b.2)) =
      S.upperBlock γ w ρ M v := by
  ext a b
  have h := congrFun (congrFun (S.submatrix_twistedDirac_of_mem γ w ρ M
    (x := a.1.1) (y := b.1.1) (iff_of_true a.1.2 b.1.2) v) a.2) b.2
  simpa only [submatrix_apply, of_apply, upperBlock] using h

include hγ in
/-- **The lower-lower block is the reflected upper block** ([M] Proposition 2.18):
`J 𝒟(θ y, θ y') J = 𝒟_{θ* v}(y', y)ᴴ`. -/
theorem spinReflUp_mul_of_twistedDirac_lower_mul (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    S.spinReflUp γ * (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (chamberReflect S.refl a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2)) *
          S.spinReflUp γ =
      (S.upperBlock γ w ρ M (reflectLinkField S.refl v))ᴴ := by
  ext a b
  rw [spinReflUp_mul_mul_apply]
  have hlow : ∀ y : S.Up, chamberReflect S.refl y.1 ∉ S.upper :=
    fun y h ↦ (S.chamberReflect_mem_upper_iff y.1).1 h y.2
  have hblock : (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (chamberReflect S.refl a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2)).submatrix
          (Prod.mk a.1) (Prod.mk b.1) =
      (chamberDirac p γ w ρ M v).submatrix (Prod.mk (chamberReflect S.refl a.1.1))
        (Prod.mk (chamberReflect S.refl b.1.1)) := by
    rw [← S.submatrix_twistedDirac_of_mem γ w ρ M (iff_of_false (hlow a.1) (hlow b.1)) v]
    rfl
  have hcov := submatrix_chamberDirac_reflectLinkField hγ hγγ S.unitNormal_dotProduct_self
    S.signedPerm_smul S.refl rfl w ρ M v b.1.1 a.1.1
  have hJ : (S.spinRefl γ)ᴴ = S.spinRefl γ := (spinMatrix_isHermitian hγ _).eq
  rw [hblock, conjTranspose_apply]
  have h := congrFun (congrFun hcov b.2) a.2
  simp only [submatrix_apply] at h
  simp only [upperBlock, of_apply]
  rw [h, ← conjTranspose_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [spinRefl] at hJ ⊢
  rw [hJ, mul_assoc]

include hγ hρ hw in
/-- **The lower-upper block** is `-∑ ū G Gᴴ` over the `ψ` crossing modes. -/
theorem spinReflUp_mul_of_twistedDirac_lowerUpper (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    S.spinReflUp γ * (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (chamberReflect S.refl a.1.1, a.2) (b.1.1, b.2)) =
      ∑ m, S.coeffPsi v m • vecMulVec (S.siteColumn (S.gramPsi γ w ρ) m)
        (star (S.siteColumn (S.gramPsi γ w ρ) m)) := by
  classical
  ext a b
  rw [spinReflUp_mul_apply, sum_smul_vecMulVec_siteColumn_apply]
  have hblock : (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (chamberReflect S.refl a.1.1, a.2) (b.1.1, b.2)).submatrix (Prod.mk a.1) (Prod.mk b.1) =
      (S.twistedDirac γ w ρ M v).submatrix (Prod.mk (chamberReflect S.refl a.1.1))
        (Prod.mk b.1.1) := rfl
  rw [hblock, S.spinRefl_mul_submatrix_twistedDirac w ρ M hγγ a.1.2 b.1.2 v]
  by_cases hab : a.1 = b.1
  · rw [ite_eq_left (congrArg Subtype.val hab), ite_eq_left hab, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hG := congrFun (congrFun (S.gramPsi_mul_conjTranspose hγγ hγ hρ hw a.1 i) a.2) b.2
    rw [Matrix.mul_apply] at hG
    simp only [coeffPsi, ← Finset.mul_sum, conjTranspose_apply] at hG ⊢
    rw [hG]
    split_ifs <;> simp
  · rw [ite_eq_right (fun h ↦ hab (Subtype.ext h)), ite_eq_right hab, Matrix.zero_apply]

include hγ hρ hw in
/-- **The upper-lower block** is `∑ u G Gᴴ` over the `ψ̄` crossing modes, with a sign. -/
theorem neg_of_twistedDirac_upperLower_mul (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    -((of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2)) * S.spinReflUp γ) =
      ∑ m, S.coeffPsiBar v m • vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) m)
        (star (S.siteColumn (S.gramPsiBar γ w ρ) m)) := by
  classical
  ext a b
  rw [Matrix.neg_apply, mul_spinReflUp_apply, sum_smul_vecMulVec_siteColumn_apply]
  have hblock : (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
        (a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2)).submatrix (Prod.mk a.1) (Prod.mk b.1) =
      (S.twistedDirac γ w ρ M v).submatrix (Prod.mk a.1.1)
        (Prod.mk (chamberReflect S.refl b.1.1)) := rfl
  rw [hblock, S.submatrix_twistedDirac_mul_spinRefl w ρ M hγγ a.1.2 b.1.2 v]
  by_cases hab : a.1 = b.1
  · rw [ite_eq_left (congrArg Subtype.val hab), ite_eq_left hab, Matrix.neg_apply, neg_neg,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hG := congrFun (congrFun (S.gramPsiBar_mul_conjTranspose hγγ hγ hρ hw a.1 i) a.2)
      b.2
    rw [Matrix.mul_apply] at hG
    simp only [coeffPsiBar, ← Finset.mul_sum, conjTranspose_apply] at hG ⊢
    rw [hG]
    split_ifs <;> simp; ring
  · rw [ite_eq_right (fun h ↦ hab (Subtype.ext h)), ite_eq_right hab, Matrix.zero_apply,
      neg_zero]

include hγ hρ hw in
/-- **The reflected block form of the twisted chamber determinant** ([M] (4.2)–(4.3)): after
splitting the components into reflected and upper ones and conjugating the reflected ones by
`-J`, the twisted chamber Dirac matrix has the blocks
`[[A(θ* v)ᴴ, -∑ ū G Gᴴ], [∑ u G Gᴴ, A(v)]]`, `A` the upper block. -/
theorem det_twistedDirac_eq_det_fromBlocks (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (S.twistedDirac γ w ρ M v).det =
      (fromBlocks (S.upperBlock γ w ρ M (reflectLinkField S.refl v))ᴴ
        (-∑ m, S.coeffPsi v m • vecMulVec (S.siteColumn (S.gramPsi γ w ρ) m)
          (star (S.siteColumn (S.gramPsi γ w ρ) m)))
        (∑ m, S.coeffPsiBar v m • vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) m)
          (star (S.siteColumn (S.gramPsiBar γ w ρ) m)))
        (S.upperBlock γ w ρ M v)).det := by
  rw [← det_reindex_self S.splitEquiv, S.reindex_twistedDirac]
  set Λ : Matrix ((S.Up × s) ⊕ (S.Up × s)) ((S.Up × s) ⊕ (S.Up × s)) ℂ :=
    fromBlocks (-S.spinReflUp γ) 0 0 1 with hΛ
  have hΛΛ : Λ.det * Λ.det = 1 := by
    rw [hΛ, det_fromBlocks_zero₂₁, det_one, mul_one, ← det_mul, neg_mul_neg,
      S.spinReflUp_mul_self γ hγγ, det_one]
  set F := fromBlocks
    (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
      (chamberReflect S.refl a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2))
    (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
      (chamberReflect S.refl a.1.1, a.2) (b.1.1, b.2))
    (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v
      (a.1.1, a.2) (chamberReflect S.refl b.1.1, b.2))
    (of fun a b : S.Up × s ↦ S.twistedDirac γ w ρ M v (a.1.1, a.2) (b.1.1, b.2)) with hF
  have key : Λ * F * Λ = fromBlocks (S.upperBlock γ w ρ M (reflectLinkField S.refl v))ᴴ
      (-∑ m, S.coeffPsi v m • vecMulVec (S.siteColumn (S.gramPsi γ w ρ) m)
        (star (S.siteColumn (S.gramPsi γ w ρ) m)))
      (∑ m, S.coeffPsiBar v m • vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) m)
        (star (S.siteColumn (S.gramPsiBar γ w ρ) m)))
      (S.upperBlock γ w ρ M v) := by
    rw [hΛ, hF, fromBlocks_multiply, fromBlocks_multiply,
      ← S.spinReflUp_mul_of_twistedDirac_lower_mul M hγγ hγ v,
      ← S.spinReflUp_mul_of_twistedDirac_lowerUpper M hγγ hγ hρ hw v,
      ← S.neg_of_twistedDirac_upperLower_mul M hγγ hγ hρ hw v,
      ← S.of_twistedDirac_upper]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc F.det = F.det * (Λ.det * Λ.det) := by rw [hΛΛ, mul_one]
    _ = (Λ * F * Λ).det := by rw [det_mul, det_mul]; ring
    _ = _ := by rw [key]

include hγ hρ hw in
/-- **Grassmann reflection positivity of the twisted chamber determinant** ([M] Proposition 4.1,
(4.3)–(4.5)): `det 𝒟_tw(v) = ∑_t c_t(v) F_t(A(θ* v))⋆ F_t(A(v))`, the sum over the sets `t` of
crossing modes, `c_t` the product of their phases, `A` the upper block and
`F_t(A) = ∫ exp (-ψ̄ A ψ) ζ_t` the Gaussian moment of their ordered product. -/
theorem det_twistedDirac_eq_sum (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (S.twistedDirac γ w ρ M v).det =
      ∑ t, (∏ m ∈ t, S.crossCoeff v m) *
        star (ExteriorAlgebra.gaussianMoment (S.upperMatrix γ w ρ M (reflectLinkField S.refl v))
          (S.crossModes γ w ρ t)) *
        ExteriorAlgebra.gaussianMoment (S.upperMatrix γ w ρ M v) (S.crossModes γ w ρ t) := by
  rw [S.det_twistedDirac_eq_det_fromBlocks M hγγ hγ hρ hw v,
    ← det_reindex_self (Equiv.sumCongr S.compEquiv S.compEquiv)]
  simp only [crossCoeff, crossModes]
  convert ExteriorAlgebra.det_fromBlocks_eq_sum_star_mul (S.upperMatrix γ w ρ M v)
    (S.upperMatrix γ w ρ M (reflectLinkField S.refl v))
    (fun j ↦ S.siteColumn (S.gramPsi γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)
    (fun j ↦ S.coeffPsi v (S.modeEquiv.symm j))
    (fun j ↦ S.siteColumn (S.gramPsiBar γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)
    (fun j ↦ S.coeffPsiBar v (S.modeEquiv.symm j)) using 2
  ext (i | i) (j | j)
  · simp [upperMatrix, conjTranspose_apply]
  · simp only [reindex_apply, submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, Function.comp_apply, Pi.star_apply]
    rw [← (S.modeEquiv).symm.sum_comp]
  · simp only [reindex_apply, submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, fromBlocks_apply₂₁, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, Function.comp_apply, Pi.star_apply]
    rw [← (S.modeEquiv).symm.sum_comp]
  · simp [upperMatrix]

include hγ hρ hw in
/-- **Reflection positivity form of the squared chamber determinant**: with a gauge carrying the
background `τ` to the adapted twist,
`|det 𝒟(τ v)|² = ∑_{t, t'} c_t(v) c_{t'}(v)⋆ P_{t t'}(θ* v)⋆ P_{t t'}(v)`,
`P_{t t'}(v) = F_t(A(v)) F_{t'}(A(v))⋆` the pair moments of the upper block. -/
theorem normSq_det_chamberDirac_eq_sum
    (τ v : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (hg : ∀ x i, ((g x : ℂ))⁻¹ * (bondPhase p τ x i : ℂ) * (g (chamberNeighbor p x i) : ℂ) =
      (((S.twist x i : ℤˣ) : ℤ) : ℂ)) :
    (Complex.normSq (chamberDirac p γ w ρ M (τ * v)).det : ℂ) =
      ∑ tt, ((∏ m ∈ tt.1, S.crossCoeff v m) * star (∏ m ∈ tt.2, S.crossCoeff v m)) *
        star (S.pairMoment γ w ρ M (reflectLinkField S.refl v) tt) *
          S.pairMoment γ w ρ M v tt := by
  rw [Complex.normSq_eq_conj_mul_self, S.det_chamberDirac_eq_det_twistedDirac γ w ρ M τ v g hg,
    S.det_twistedDirac_eq_sum M hγγ hγ hρ hw v, ← Complex.star_def, star_sum, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
  simp only [pairMoment, star_mul, star_star]
  ring

end Det


end ChamberSplit

end AffineSignedPerm
