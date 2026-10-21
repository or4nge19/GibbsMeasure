/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Lattice isometries of the chamber determinant

A Clifford family `γ` carries a **spin intertwiner** for every signed permutation `R`: an invertible
`S` and a sign `ε` with `S γ_v S⁻¹ = ε γ_{R v}` (`exists_spinIntertwiner`). The proof builds it as
a product of the unit spin matrices `γ_a` of reflections, `γ_a γ_v γ_a = -γ_{r_a v}`, since the
reflections in `e_i` and `e_i - e_j` generate the signed permutations.

A bijection `φ : X ≃ Y` of photon lattices with `φ (x + p v) = φ x + p' (R v)` lifts to the chamber
sites, `(k, r) ↦ (φ k, R r)` (`chamberMap`), commuting with the bonds of every type
(`chamberNeighbor_chamberMap`). If the bond phases of two link fields correspond under the lift,
the chamber determinants have the same modulus (`normSq_det_chamberDirac_eq_of_bondPhase_eq`): the
chamber Dirac matrix of `Y` is conjugate by `1 ⊗ S` to that of `X` (for `ε = 1`) or to its
adjoint (for `ε = -1`, the bonds reversed), [Q] (2.12), LPM1 §3.1.

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4, (2.12).
* LPM1 (QED₃ infinite-lattice reflection positivity), §3.1.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace AffineSignedPerm

section Spin

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

include hγγ in
/-- **Spin intertwiners**: for every signed permutation `R` there are `S S'` with `S S' = 1` and a
sign `ε` with `S γ_v S' = ε γ_{R v}` for all `v`. -/
theorem exists_spinIntertwiner (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix s s ℂ, S * S' = 1 ∧ ∃ ε : ℤˣ, ∀ v : Fin (n + 1) → ℝ,
      S * spinMatrix γ v * S' = ((ε : ℤ) : ℂ) • spinMatrix γ (R • v) := by
  have hrefl : ∀ (m : Fin (n + 1) → ℤ) (hm : m ⬝ᵥ m ∣ 2), ∃ S S' : Matrix s s ℂ, S * S' = 1 ∧
      ∃ ε : ℤˣ, ∀ v : Fin (n + 1) → ℝ,
        S * spinMatrix γ v * S' = ((ε : ℤ) : ℂ) • spinMatrix γ (SignedPerm.reflection m hm • v) :=
    fun m hm ↦ ⟨spinMatrix γ (unitNormal m), spinMatrix γ (unitNormal m),
      spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self hm), -1, fun v ↦ by
        rw [spinMatrix_mul_spinMatrix_mul hγγ (unitNormal_dotProduct_self hm),
          reflection_smul_eq hm]
        simp⟩
  have hR : R ∈ Subgroup.closure (insert (SemidirectProduct.inl (Pi.mulSingle 0 (-1)))
      (SemidirectProduct.inr '' {σ : Equiv.Perm (Fin (n + 1)) | σ.IsSwap}) :
        Set (SignedPerm (Fin (n + 1)))) := by
    rw [SignedPerm.closure_insert_inl_mulSingle_image_inr Equiv.Perm.closure_isSwap 0]
    exact Subgroup.mem_top R
  induction hR using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨σ, ⟨i, j, hij, rfl⟩, rfl⟩
    · have h1 : Pi.single (0 : Fin (n + 1)) (1 : ℤ) ⬝ᵥ Pi.single 0 1 ∣ 2 := by
        rw [dotProduct_single_one_self]
        exact one_dvd _
      rw [← SignedPerm.reflection_single 0 h1]
      exact hrefl _ h1
    · have h2 : (Pi.single i 1 + Pi.single j (-1) : Fin (n + 1) → ℤ) ⬝ᵥ
          (Pi.single i 1 + Pi.single j (-1)) ∣ 2 := by
        have := dotProduct_single_one_add_single_self hij (-1)
        simp only [Units.val_neg, Units.val_one] at this
        rw [this]
      rw [← SignedPerm.reflection_single_add_single_neg_one hij h2]
      exact hrefl _ h2
  | one => exact ⟨1, 1, mul_one 1, 1, fun v ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S₁, S₁', h₁, ε₁, hε₁⟩ := hx
    obtain ⟨S₂, S₂', h₂, ε₂, hε₂⟩ := hy
    refine ⟨S₁ * S₂, S₂' * S₁', ?_, ε₁ * ε₂, fun v ↦ ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S₂, h₂, Matrix.one_mul, h₁]
    · rw [show S₁ * S₂ * spinMatrix γ v * (S₂' * S₁') =
          S₁ * (S₂ * spinMatrix γ v * S₂') * S₁' by simp only [Matrix.mul_assoc],
        hε₂, Matrix.mul_smul, Matrix.smul_mul, hε₁, smul_smul, ← mul_smul x y v,
        Units.val_mul, Int.cast_mul, mul_comm ((ε₂ : ℤ) : ℂ)]
  | inv x _ hx =>
    obtain ⟨S, S', h, ε, hε⟩ := hx
    have h' : S' * S = 1 := mul_eq_one_comm.1 h
    have hεε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine ⟨S', S, h', ε, fun v ↦ ?_⟩
    have hv := hε (x⁻¹ • v)
    rw [smul_inv_smul] at hv
    calc S' * spinMatrix γ v * S
        = ((ε : ℤ) : ℂ) • (S' * (((ε : ℤ) : ℂ) • spinMatrix γ v) * S) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hεε, one_smul]
      _ = ((ε : ℤ) : ℂ) • ((S' * S) * spinMatrix γ (x⁻¹ • v) * (S' * S)) := by
          rw [← hv]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.one_mul, Matrix.mul_one]

end Spin

section Det

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}

/-- **The chamber lift of a lattice map** `φ` with linear part `R`: `(k, r) ↦ (φ k, R r)`. -/
def chamberMap (φ : X → Y) (R : SignedPerm (Fin (n + 1))) (x : X × SignedPerm (Fin (n + 1))) :
    Y × SignedPerm (Fin (n + 1)) :=
  (φ x.1, R * x.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- **The chamber lift commutes with the bonds** of every type. -/
theorem chamberNeighbor_chamberMap {φ : X → Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v)) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    chamberNeighbor p' (chamberMap φ R x) i = chamberMap φ R (chamberNeighbor p x i) := by
  simp only [chamberNeighbor, chamberAct, chamberMap, hφ, mul_smul, mul_assoc]

/-- The chamber lift of a bijection, as an equivalence. -/
def chamberEquiv (φ : X ≃ Y) (R : SignedPerm (Fin (n + 1))) :
    X × SignedPerm (Fin (n + 1)) ≃ Y × SignedPerm (Fin (n + 1)) where
  toFun := chamberMap φ R
  invFun y := (φ.symm y.1, R⁻¹ * y.2)
  left_inv x := by simp [chamberMap]
  right_inv y := by simp [chamberMap]

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y] in
theorem chamberEquiv_apply (φ : X ≃ Y) (R : SignedPerm (Fin (n + 1)))
    (x : X × SignedPerm (Fin (n + 1))) : chamberEquiv φ R x = chamberMap φ R x := by
  rfl

variable {s : Type*} [DecidableEq s]

/-- **The blocks of the chamber Dirac matrix at lifted sites**: the `(Φ a, Φ b)` block,
`Φ = chamberEquiv φ R`, is `M δ_{ab}` minus the hopping blocks `w(R a.2, i)` of the bonds from `a`
to `b`, with the bond phases of `u`. -/
theorem submatrix_chamberDirac_chamberEquiv (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle} {u' : CubicalCell Y (Fin (n + 1)) 1 → Circle}
    (hu : ∀ x i, bondPhase p' u' (chamberMap φ R x) i = bondPhase p u x i)
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p' γ w ρ M u').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      (if a = b then (M : ℂ) • 1 else 0) - ∑ i, if chamberNeighbor p a i = b then
        (bondPhase p u a i : ℂ) • bondHopping γ w ρ (R * a.2) i else 0 := by
  rw [submatrix_chamberDirac]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hN : chamberNeighbor p' (chamberEquiv φ R a) i = chamberEquiv φ R b ↔
      chamberNeighbor p a i = b := by
    rw [chamberEquiv_apply, chamberNeighbor_chamberMap hφ, ← chamberEquiv_apply,
      (chamberEquiv φ R).injective.eq_iff]
  simp only [hN]
  rw [chamberEquiv_apply, hu]
  rfl

variable [Fintype s]

/-- **Lifted blocks for an even intertwiner**: if `S S' = 1` and `w(R r, i) = S w(r, i) S'`, the
`(Φ a, Φ b)` block of `𝒟_{p'}(u')` is `S 𝒟_p(u)_{(a, b)} S'`. -/
theorem submatrix_chamberDirac_chamberEquiv_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle} {u' : CubicalCell Y (Fin (n + 1)) 1 → Circle}
    (hu : ∀ x i, bondPhase p' u' (chamberMap φ R x) i = bondPhase p u x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p' γ w ρ M u').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      S * (chamberDirac p γ w ρ M u).submatrix (Prod.mk a) (Prod.mk b) * S' := by
  rw [submatrix_chamberDirac_chamberEquiv γ w ρ M hφ hu, submatrix_chamberDirac, Matrix.mul_sub,
    Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS]
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **Lifted blocks for an odd intertwiner**: if `S S' = 1` and `w(R r, i) = S w(r sᵢ, i)ᴴ S'`,
the `(Φ a, Φ b)` block of `𝒟_{p'}(u')` is `S (𝒟_p(u)_{(b, a)})ᴴ S'`. -/
theorem submatrix_chamberDirac_chamberEquiv_eq_mul_conjTranspose_mul
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle} {u' : CubicalCell Y (Fin (n + 1)) 1 → Circle}
    (hu : ∀ x i, bondPhase p' u' (chamberMap φ R x) i = bondPhase p u x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i =
      S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S')
    (a b : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p' γ w ρ M u').submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      S * ((chamberDirac p γ w ρ M u).submatrix (Prod.mk b) (Prod.mk a))ᴴ * S' := by
  rw [submatrix_chamberDirac_chamberEquiv γ w ρ M hφ hu, submatrix_chamberDirac,
    conjTranspose_sub, conjTranspose_sum, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left hab.symm, conjTranspose_smul, conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS, Complex.star_def,
        Complex.conj_ofReal]
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), conjTranspose_zero, Matrix.mul_zero,
        Matrix.zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : chamberNeighbor p a i = b
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (chamberNeighbor_chamberNeighbor p a i),
        conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, bondPhase_chamberNeighbor,
        chamberNeighbor_snd, ← hB, Circle.coe_inv_eq_conj, Complex.star_def, Complex.conj_conj]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (by rw [← h', chamberNeighbor_chamberNeighbor])),
        conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]

variable [Fintype X] [Fintype Y]

/-- **Lattice isometries preserve the modulus of the chamber determinant**: if `φ : X ≃ Y` has
linear part `R` and the bond phases of `u'` at the lifted sites are those of `u`, then
`|det 𝒟_{p'}(u')|² = |det 𝒟_p(u)|²`, for every Hermitian Clifford family. -/
theorem normSq_det_chamberDirac_eq_of_bondPhase_eq {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (φ : X ≃ Y) (R : SignedPerm (Fin (n + 1)))
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle} {u' : CubicalCell Y (Fin (n + 1)) 1 → Circle}
    (hu : ∀ x i, bondPhase p' u' (chamberMap φ R x) i = bondPhase p u x i) :
    Complex.normSq (det (chamberDirac p' γ w ρ M u')) =
      Complex.normSq (det (chamberDirac p γ w ρ M u)) := by
  obtain ⟨S, S', hSS', ε, hε⟩ := exists_spinIntertwiner hγγ R
  have hSB : ∀ r i, S * bondHopping γ w ρ r i * S' = ((w i / 2 : ℝ) : ℂ) •
      ((ρ : ℂ) • 1 - ((ε : ℤ) : ℂ) • spinMatrix γ (bondDirection (R * r) i)) := fun r i ↦ by
    rw [bondHopping_eq_spinMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS', hε,
      bondDirection_mul]
  set K : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S
  set K' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'
  set e := (chamberEquiv φ R).prodCongr (Equiv.refl s)
  have hdetK : det K * det K' = 1 := by
    rw [← det_mul, ← mul_kronecker_mul, Matrix.one_mul, hSS', one_kronecker_one, det_one]
  rw [← det_submatrix_equiv_self e]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S' :=
      fun r i ↦ by
        rw [hSB, bondHopping_eq_spinMatrix]
        simp
    have key : (chamberDirac p' γ w ρ M u').submatrix e e =
        K * chamberDirac p γ w ρ M u * K' := by
      ext a b
      rw [one_kronecker_mul_mul_one_kronecker_apply,
        ← submatrix_chamberDirac_chamberEquiv_eq_mul_mul M hφ hu hSS' hB]
      rfl
    rw [key, det_mul, det_mul]
    congr 1
    linear_combination det (chamberDirac p γ w ρ M u) * hdetK
  · have hB : ∀ r i, bondHopping γ w ρ (R * r) i =
        S * (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ * S' := fun r i ↦ by
      rw [conjTranspose_bondHopping_self hγ, hSB, bondHopping_eq_spinMatrix,
        bondDirection_mul R r i, bondDirection_mul R (r * (wallReflection i).right) i,
        bondDirection_mul_wallReflection_right r i, smul_neg, spinMatrix_neg]
      simp
    have key : (chamberDirac p' γ w ρ M u').submatrix e e =
        K * (chamberDirac p γ w ρ M u)ᴴ * K' := by
      ext a b
      rw [one_kronecker_mul_mul_one_kronecker_apply, ← conjTranspose_submatrix,
        ← submatrix_chamberDirac_chamberEquiv_eq_mul_conjTranspose_mul M hφ hu hSS' hB]
      rfl
    have hdet : det (K * (chamberDirac p γ w ρ M u)ᴴ * K') =
        star (det (chamberDirac p γ w ρ M u)) := by
      rw [det_mul, det_mul, det_conjTranspose]
      linear_combination star (det (chamberDirac p γ w ρ M u)) * hdetK
    rw [key, hdet, Complex.star_def, Complex.normSq_conj]

end Det

end AffineSignedPerm
