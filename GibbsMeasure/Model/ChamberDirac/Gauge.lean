/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Reflection

/-!
# Gauge transformations and reflections of the chamber determinant

A gauge transformation `g : X → U(1)` of the photon sites acts on link fields by the link field
`(dg)(x → x + e ν) = g(x)⁻¹ g(x + e ν)` (`gaugeLinkField`); the chamber Dirac matrix of `u · dg` is
conjugate to that of `u` by the diagonal of `g` on the chamber sites, so its determinant is
unchanged (`det_chamberDirac_mul_gaugeLinkField`, [Q] §2.4).

The reflected link field `θ* u` of a lattice reflection is an involution
(`reflectLinkField_reflectLinkField`), and for a reflection whose linear part is the orthogonal
reflection in an integer normal, the determinant of the reflected link field is the conjugate
determinant (`det_chamberDirac_reflectLinkField`, from the covariance
`𝒟_{θ* u}(x, y) = J 𝒟_u(θ y, θ x)ᴴ J` of [M] Proposition 2.18).

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4.
* [M] the QED₃ manuscript, Proposition 2.18.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-! ### Gauge transformations of the photon sites -/

/-- **The link field of a gauge transformation** `g` of the photon sites:
`(dg)(b) = g(x)⁻¹ g(x + e ν)` on the link `b = (x → x + e ν)`. -/
noncomputable def gaugeLinkField (g : X → Circle) : CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun b ↦ (g (linkEquiv.symm b).1)⁻¹ *
    g ((linkEquiv.symm b).1 + p (Pi.single (linkEquiv.symm b).2 1))

@[simp]
theorem gaugeLinkField_linkEquiv (g : X → Circle) (x : X) (ν : Fin (n + 1)) :
    gaugeLinkField p g (linkEquiv (x, ν)) = (g x)⁻¹ * g (x + p (Pi.single ν 1)) := by
  simp only [gaugeLinkField, Equiv.symm_apply_apply]

theorem gaugeLinkField_one : gaugeLinkField (n := n) p (1 : X → Circle) = 1 := by
  funext b
  simp [gaugeLinkField]

theorem gaugeLinkField_mul (g g' : X → Circle) :
    gaugeLinkField (n := n) p (g * g') = gaugeLinkField p g * gaugeLinkField p g' := by
  funext b
  simp only [gaugeLinkField, Pi.mul_apply, mul_inv]
  ac_rfl

/-- **The bond phases of a gauge transformation**: `U_{u · dg}(x, x') = g(π x)⁻¹ U_u(x, x') g(π x')`
([Q] §2.4). -/
theorem bondPhase_mul_gaugeLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (u * gaugeLinkField p g) x i =
      (g x.1)⁻¹ * bondPhase p u x i * g (chamberNeighbor p x i).1 := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [bondPhase_last, bondPhase_last, chamberNeighbor_last_fst]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
    · rw [ite_eq_left h, ite_eq_left h, h]
      simp only [Pi.mul_apply, gaugeLinkField_linkEquiv, Units.val_one, one_smul]
      ac_rfl
    · have h1 : x.2.left (x.2.right 0) ≠ 1 := by rw [h]; decide
      rw [ite_eq_right h1, ite_eq_right h1, h]
      simp only [Pi.mul_apply, gaugeLinkField_linkEquiv, sub_add_cancel, mul_inv, inv_inv,
        Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg]
      ac_rfl
  · simp only [bondPhase, ite_eq_right hi, chamberNeighbor_fst_of_ne p x hi, mul_one,
      inv_mul_cancel]

/-- **The reflected gauge link field** is the link field of the reflected gauge:
`θ* (dg) = d (g ∘ θ)`. -/
theorem reflectLinkField_gaugeLinkField (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (g : X → Circle) :
    reflectLinkField θ (gaugeLinkField p g) = gaugeLinkField p (g ∘ θ.toFun) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv,
    Function.comp_apply, Function.comp_apply]
  have h := θ.map_add_step x ν
  rcases Int.units_eq_one_or (θ.sign ν) with hs | hs
  · rw [hs, ite_eq_right (by decide), sub_zero, h, hs]
    simp
  · rw [hs, ite_eq_left rfl, h, hs]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg,
      sub_add_cancel, _root_.zpow_neg_one, _root_.mul_inv_rev, inv_inv]

variable [DecidableEq X] {s : Type*} [Fintype s] [DecidableEq s]

omit [Fintype s] in
/-- Gauge covariance of the action on fields, including infinite lattices. Each Dirac row has
finite support, so the field needs no support or summability assumption. -/
theorem finsum_chamberDirac_mul_gauge [Finite s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (x : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ y, chamberDirac p γ w ρ M u x y * ((g y.1.1 : ℂ) * f y) =
      (g x.1.1 : ℂ) * ∑ᶠ y, chamberDirac p γ w ρ M (u * gaugeLinkField p g) x y * f y := by
  classical
  let := Fintype.ofFinite s
  rw [finsum_chamberDirac_mul, finsum_chamberDirac_mul, mul_sub,
    Finset.mul_sum]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [bondPhase_mul_gaugeLinkField]
  simp only [Circle.coe_mul, Circle.coe_inv]
  field_simp

variable [Fintype X]

/-- **Gauge invariance of the chamber determinant**: `det 𝒟(u · dg) = det 𝒟(u)`. -/
theorem det_chamberDirac_mul_gaugeLinkField (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) :
    det (chamberDirac p γ w ρ M (u * gaugeLinkField p g)) = det (chamberDirac p γ w ρ M u) :=
  det_chamberDirac_of_bondPhase_eq p γ w ρ M g fun x i ↦ bondPhase_mul_gaugeLinkField p u g x i

/-! ### Reflections -/

omit [DecidableEq X] [Fintype X] in
/-- **The reflected link field is an involution.** -/
theorem reflectLinkField_reflectLinkField (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    reflectLinkField θ (reflectLinkField θ u) = u := by
  funext b
  rw [reflectLinkField, reflectLinkField, ← _root_.zpow_mul, θ.cellMap_cellMap,
    θ.orientation_cellMap, orientation_mul_orientation, zpow_one]

open scoped Kronecker in
/-- The entries of `(1 ⊗ J) A (1 ⊗ J')` are those of `J A_{xy} J'` on the blocks. -/
theorem one_kronecker_mul_mul_one_kronecker_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (J J' : Matrix κ κ ℂ) (A : Matrix (ι × κ) (ι × κ) ℂ) (a b : ι × κ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ J * A * ((1 : Matrix ι ι ℂ) ⊗ₖ J')) a b =
      (J * A.submatrix (Prod.mk a.1) (Prod.mk b.1) * J') a.2 b.2 := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    submatrix_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b.1 (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single a.1 (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]

open scoped Kronecker in
/-- **The determinant of the reflected link field is the conjugate determinant**: for a lattice
reflection whose linear part is the orthogonal reflection in an integer normal `m` and a Hermitian
Clifford family, `det 𝒟(θ* u) = (det 𝒟(u))⋆`, since `𝒟(θ* u) = K (𝒟(u) ∘ θ)ᴴ K` with `K = 1 ⊗ J`
and `K² = 1` ([M] Proposition 2.18). -/
theorem det_chamberDirac_reflectLinkField {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (hθ : θ.signedPerm = SignedPerm.reflection m hm) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (chamberDirac p γ w ρ M (reflectLinkField θ u)) =
      star (det (chamberDirac p γ w ρ M u)) := by
  set J := spinMatrix γ (unitNormal m)
  set K : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ J
  set e : (X × SignedPerm (Fin (n + 1))) × s ≃ (X × SignedPerm (Fin (n + 1))) × s :=
    Equiv.prodCongr (Function.Involutive.toPerm _ (chamberReflect_involutive θ)) (Equiv.refl s)
  have hJ : J * J = 1 := spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self hm)
  have hKK : K * K = 1 := by
    rw [← mul_kronecker_mul, one_mul, hJ, one_kronecker_one]
  have key : chamberDirac p γ w ρ M (reflectLinkField θ u) =
      K * ((chamberDirac p γ w ρ M u).submatrix e e)ᴴ * K := by
    ext a b
    rw [one_kronecker_mul_mul_one_kronecker_apply]
    have h := submatrix_chamberDirac_reflectLinkField hγ hγγ (unitNormal_dotProduct_self hm)
      (reflection_smul_eq hm) θ hθ w ρ M u a.1 b.1
    have h' := congrFun (congrFun h a.2) b.2
    simp only [submatrix_apply] at h'
    rw [h']
    congr 2
  have hdetK : det K * det K = 1 := by rw [← det_mul, hKK, det_one]
  rw [key, det_mul, det_mul, det_conjTranspose, det_submatrix_equiv_self]
  linear_combination (star (det (chamberDirac p γ w ρ M u))) * hdetK

end AffineSignedPerm
