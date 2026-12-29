/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Model.ChamberDirac.ComplexLinkField

/-!
# Gauge covariance and locality of the blocked chamber operator

Two structural facts about the blocked chamber operator `F(u, Π₁, Π_L)` of FBM1 (§3.2–3.3), used
to build the local inverses of the parametrix.

**Gauge covariance.** For a gauge transformation `g : X → U(1)` of the photon sites and the
site-diagonal unitary `G = diag(g ∘ π)`, the link field `u · dg` and the block phases `φ · g`
give the conjugate operator,

  `F(u · dg, Π₁(φ₁ g), Π_L(φ_L g)) = G* F(u, Π₁(φ₁), Π_L(φ_L)) G`

(`blockedChamberDirac_mul_gaugeLinkField`), from the covariance of the chamber Dirac matrix
(`chamberDirac_eq_diagonal_mul_mul_diagonal`), of the block means (`blockMean_mul_comp_fst`),
and of the penalty pieces (`penaltyPiece_conj`). Conjugation by a diagonal unitary preserves the
entrywise norms (`norm_conj_diagonal_apply`), hence every weighted row norm
(`weightedRowNorm_conj_diagonal`), and commutes with inversion (`inv_conj_diagonal`).

**Locality.** The row of `F` at a chamber spinor `a` over the photon site `x` reads the link field
only on the links based at `x` and at `x - e_μ` (`bondPhase_congr`), and the phases only on the
unit block and the `L`-block of `x` (`blockMean_row_congr`, `penaltyPiece_row_congr`): two
operators whose data agree there have the same row (`blockedChamberDirac_row_congr`).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.2–3.3 (the gauge reduction of the
  local inverses).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Conjugation by a diagonal unitary -/

section Diagonal

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem conj_diagonal_apply (d : m → ℂ) (A : Matrix m m ℂ) (a b : m) :
    ((diagonal d)ᴴ * A * diagonal d) a b = starRingEnd ℂ (d a) * A a b * d b := by
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  rfl

theorem norm_conj_diagonal_apply {d : m → ℂ} (hd : ∀ a, ‖d a‖ = 1) (A : Matrix m m ℂ)
    (a b : m) : ‖((diagonal d)ᴴ * A * diagonal d) a b‖ = ‖A a b‖ := by
  rw [conj_diagonal_apply, norm_mul, norm_mul, Complex.norm_conj, hd, hd, one_mul, mul_one]

/-- **Conjugation by a diagonal unitary preserves every weighted row norm.** -/
theorem weightedRowNorm_conj_diagonal {d : m → ℂ} (hd : ∀ a, ‖d a‖ = 1) (ω : m → m → ℝ≥0)
    (A : Matrix m m ℂ) :
    weightedRowNorm ω ((diagonal d)ᴴ * A * diagonal d) = weightedRowNorm ω A := by
  simp only [weightedRowNorm]
  congr 1
  funext a
  refine sum_congr rfl fun b _ ↦ ?_
  congr 1
  exact NNReal.eq (norm_conj_diagonal_apply hd A a b)

variable {V s : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] (φ : V → Circle)

theorem conjTranspose_diagonal_mul_diagonal :
    (diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ * (diagonal fun a : V × s ↦ (φ a.1 : ℂ)) = 1 :=
  mul_eq_one_comm.1 (diagonal_mul_conjTranspose_diagonal φ)

/-- **Conjugation by the diagonal of phases commutes with inversion.** -/
theorem inv_conj_diagonal (A : Matrix (V × s) (V × s) ℂ) :
    ((diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ * A * diagonal fun a : V × s ↦ (φ a.1 : ℂ))⁻¹ =
      (diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ * A⁻¹ * diagonal fun a : V × s ↦ (φ a.1 : ℂ) := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_eq_left_inv (conjTranspose_diagonal_mul_diagonal φ),
    inv_eq_left_inv (diagonal_mul_conjTranspose_diagonal φ), Matrix.mul_assoc]

theorem isUnit_conj_diagonal_iff (A : Matrix (V × s) (V × s) ℂ) :
    IsUnit ((diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ * A * diagonal fun a : V × s ↦ (φ a.1 : ℂ)) ↔
      IsUnit A := by
  have hU : IsUnit (diagonal fun a : V × s ↦ (φ a.1 : ℂ)) :=
    (isUnit_iff_isUnit_det _).2
      (isUnit_det_of_right_inverse (diagonal_mul_conjTranspose_diagonal φ))
  have hUs : IsUnit (diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ :=
    (isUnit_iff_isUnit_det _).2
      (isUnit_det_of_right_inverse (conjTranspose_diagonal_mul_diagonal φ))
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hUs, h⟩, hU⟩⟩

end Diagonal

/-! ### Gauge covariance -/

section Covariance

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]

omit [AddCommGroup X] in
/-- **Gauge covariance of the block means with complex phases**: `Π(φ · g) = G* Π(φ) G`,
`G = diag(g ∘ π)` for `g ∈ U(1)` (`U(1)` phases: `blockMean_mul_comp_fst`). -/
theorem blockMeanUnits_mul_comp_fst {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : X → Circle) :
    blockMeanUnits (s := s) β (fun v ↦ φ v * Circle.toUnits (g v.1)) =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        blockMeanUnits β φ *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
  ext a b
  rw [conj_diagonal_apply, blockMeanUnits_apply, blockMeanUnits_apply]
  split_ifs
  · simp only [_root_.mul_inv_rev, Units.val_mul, coe_toUnits_inv, coe_toUnits]
    ring
  · simp

omit [AddCommGroup X] in
/-- **Gauge covariance of the block means**: `Π(φ · g) = G* Π(φ) G`, `G = diag(g ∘ π)` (the
`U(1)` case of `blockMeanUnits_mul_comp_fst`). -/
theorem blockMean_mul_comp_fst {B : Type*} [DecidableEq B] (β : X × SignedPerm (Fin (n + 1)) → B)
    (φ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle) :
    blockMean (s := s) β (fun v ↦ φ v * g v.1) =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ * blockMean β φ *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) :=
  calc blockMean (s := s) β (fun v ↦ φ v * g v.1)
      = blockMeanUnits β (fun v ↦ Circle.toUnits (φ v) * Circle.toUnits (g v.1)) := by
        simp only [blockMean, map_mul]
    _ = _ := blockMeanUnits_mul_comp_fst β _ g

omit [AddCommGroup X] in
/-- The spin involution `1 ⊗ Γ` commutes with the site-diagonal unitaries. -/
theorem conj_diagonal_one_kronecker (g : X → Circle) (Γ : Matrix s s ℂ) :
    (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
        (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ)) = 1 ⊗ₖ Γ := by
  ext a b
  rw [conj_diagonal_apply]
  change starRingEnd ℂ (g a.1.1 : ℂ) * ((1 : Matrix (X × SignedPerm (Fin (n + 1)))
    (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) (a.1, a.2) (b.1, b.2) * (g b.1.1 : ℂ) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
        (a.1, a.2) (b.1, b.2)
  rw [kronecker_apply, Matrix.one_apply]
  split_ifs with h
  · rw [h, one_mul, mul_comm, ← mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, one_mul]
  · simp

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- **Covariance of the penalty pieces** under a unitary `U`: conjugating `S, P₁, P_L` conjugates
each piece. -/
theorem penaltyPiece_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (S P₁ P_L : Matrix ι ι ℂ) (a : Bool × Bool) :
    penaltyPiece (Uᴴ * S * U) (Uᴴ * P₁ * U) (Uᴴ * P_L * U) a =
      Uᴴ * penaltyPiece S P₁ P_L a * U := by
  have h1 : (1 : Matrix ι ι ℂ) = Uᴴ * 1 * U := by rw [Matrix.mul_one, hU']
  have hE : (1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • (Uᴴ * S * U)) =
      Uᴴ * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * U := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc Uᴴ S U]
  have hP : (if a.2 then Uᴴ * P_L * U else Uᴴ * P₁ * U - Uᴴ * P_L * U) =
      Uᴴ * (if a.2 then P_L else P₁ - P_L) * U := by
    split_ifs
    · rfl
    · rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [penaltyPiece, penaltyPiece, hE, hP]
  calc Uᴴ * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * U *
        (Uᴴ * (if a.2 then P_L else P₁ - P_L) * U) =
      Uᴴ * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * (U * Uᴴ) *
        (if a.2 then P_L else P₁ - P_L) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Gauge covariance of the blocked chamber operator** (FBM1 §3.3, the reduction of the local
inverses to small connections): the link field `u · dg` with block phases `φ · g` gives the
operator conjugated by the site-diagonal unitary `diag(g ∘ π)`. -/
theorem blockedChamberDirac_mul_gaugeLinkField {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : X × SignedPerm (Fin (n + 1)) → B) (β₁ : X × SignedPerm (Fin (n + 1)) → B₁)
    (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle) (Γ : Matrix s s ℂ)
    (φ₁ φL : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    blockedChamberDirac γ w ρ p M (u * gaugeLinkField p g) (1 ⊗ₖ Γ)
        (blockMean β₁ fun v ↦ φ₁ v * g v.1) (blockMean β fun v ↦ φL v * g v.1) c =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean β₁ φ₁) (blockMean β φL) c *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
  have hU := diagonal_mul_conjTranspose_diagonal (s := s) fun v : X × SignedPerm (Fin (n + 1)) ↦
    g v.1
  have hU' := conjTranspose_diagonal_mul_diagonal (s := s) fun v : X × SignedPerm (Fin (n + 1)) ↦
    g v.1
  have hD : chamberDirac p γ w ρ M (u * gaugeLinkField p g) =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        chamberDirac p γ w ρ M u *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
    have hstar : (star fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ)) =
        fun a ↦ (((g a.1.1)⁻¹ : Circle) : ℂ) := by
      funext a
      rw [Pi.star_apply, RCLike.star_def, Circle.coe_inv_eq_conj]
    rw [chamberDirac_eq_diagonal_mul_mul_diagonal p γ w ρ M g
      fun x i ↦ bondPhase_mul_gaugeLinkField p u g x i, diagonal_conjTranspose, hstar]
  rw [blockedChamberDirac, blockedChamberDirac, hD, blockMean_mul_comp_fst,
    blockMean_mul_comp_fst]
  conv_lhs => rw [← conj_diagonal_one_kronecker g Γ]
  simp_rw [penaltyPiece_conj hU hU']
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Covariance

/-! ### Locality of the rows -/

section Locality

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X]
  (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s]

omit [DecidableEq X] in
/-- **The bond phases at `x` read the link field on the links based at `x` and `x - e_μ`.** -/
theorem bondPhase_congr {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (x : X × SignedPerm (Fin (n + 1)))
    (h : ∀ μ, u (linkEquiv (x.1, μ)) = u' (linkEquiv (x.1, μ)) ∧
      u (linkEquiv (x.1 - p (Pi.single μ 1), μ)) = u' (linkEquiv (x.1 - p (Pi.single μ 1), μ)))
    (i : Fin (n + 2)) : bondPhase p u x i = bondPhase p u' x i := by
  unfold bondPhase
  split_ifs
  · exact (h _).1
  · rw [(h _).2]
  · rfl

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The rows of the chamber Dirac matrix are local**: equal bond phases at `a.1` give equal
rows (the `U(1)` case of `chamberDiracC_row_congr`). -/
theorem chamberDirac_row_congr {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (a : (X × SignedPerm (Fin (n + 1))) × s) (h : ∀ i, bondPhase p u a.1 i = bondPhase p u' a.1 i)
    (b : (X × SignedPerm (Fin (n + 1))) × s) :
    chamberDirac p γ w ρ M u a b = chamberDirac p γ w ρ M u' a b := by
  rw [← chamberDiracC_coe, ← chamberDiracC_coe]
  exact chamberDiracC_row_congr p γ w ρ M a (fun i ↦ by rw [bondPhaseC_coe, bondPhaseC_coe, h i]) b

omit [AddCommGroup X] [DecidableEq X] in
/-- **The rows of a block mean with complex phases are local**: phases agreeing on the block of
`a.1` give equal rows (`U(1)` phases: `blockMean_row_congr`). -/
theorem blockMeanUnits_row_congr {V B : Type*} [Fintype V] [DecidableEq B] (β : V → B)
    {φ φ' : V → ℂˣ} (a : V × s) (h : ∀ v, β v = β a.1 → φ v = φ' v) (b : V × s) :
    blockMeanUnits (s := s) β φ a b = blockMeanUnits β φ' a b := by
  rw [blockMeanUnits_apply, blockMeanUnits_apply]
  split_ifs with hab
  · rw [h a.1 rfl, h b.1 hab.1.symm]
  · rfl

omit [AddCommGroup X] [DecidableEq X] in
/-- **The rows of a block mean are local**: phases agreeing on the block of `a.1` give equal
rows (the `U(1)` case of `blockMeanUnits_row_congr`). -/
theorem blockMean_row_congr {V B : Type*} [Fintype V] [DecidableEq B] (β : V → B)
    {φ φ' : V → Circle} (a : V × s) (h : ∀ v, β v = β a.1 → φ v = φ' v) (b : V × s) :
    blockMean (s := s) β φ a b = blockMean β φ' a b :=
  blockMeanUnits_row_congr (φ := fun v ↦ Circle.toUnits (φ v))
    (φ' := fun v ↦ Circle.toUnits (φ' v)) β a (fun v hv ↦ congrArg Circle.toUnits (h v hv)) b

omit [AddCommGroup X] [DecidableEq X] in
/-- **The rows of a penalty piece with the spin involution `1 ⊗ Γ` are local**: if the rows of
`P₁, P_L` and `P₁', P_L'` agree at every spinor over the chamber site of `a`, so do the rows of
the pieces at `a`. -/
theorem penaltyPiece_row_congr {V : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    (Γ : Matrix s s ℂ) {P₁ P_L P₁' P_L' : Matrix (V × s) (V × s) ℂ} (a : V × s)
    (h₁ : ∀ σ b, P₁ (a.1, σ) b = P₁' (a.1, σ) b) (hL : ∀ σ b, P_L (a.1, σ) b = P_L' (a.1, σ) b)
    (k : Bool × Bool) (b : V × s) :
    penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) P₁ P_L k a b =
      penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) P₁' P_L' k a b := by
  rw [penaltyPiece, penaltyPiece, Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.1 = a.1
  · congr 1
    obtain ⟨e1, e2⟩ := e
    simp only at he
    subst he
    split_ifs
    · exact hL _ _
    · rw [Matrix.sub_apply, Matrix.sub_apply, h₁, hL]
  · have h0 : ((1 / 2 : ℂ) • (1 + (if k.1 then (1 : ℂ) else -1) •
        ((1 : Matrix V V ℂ) ⊗ₖ Γ))) a e = 0 := by
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      change (1 / 2 : ℂ) • ((1 : Matrix (V × s) (V × s) ℂ) (a.1, a.2) (e.1, e.2) +
        (if k.1 then (1 : ℂ) else -1) • ((1 : Matrix V V ℂ) ⊗ₖ Γ) (a.1, a.2) (e.1, e.2)) = 0
      rw [kronecker_apply, one_apply_ne (Ne.symm he), one_apply_ne fun h ↦ he
        (Prod.ext_iff.1 h).1.symm]
      simp
    rw [h0, zero_mul, zero_mul]

/-- **The rows of the blocked chamber operator are local**: they read the link field on the links
at `a.1` (`bondPhase_congr`) and the means on the rows over the chamber site of `a`. -/
theorem blockedChamberDirac_row_congr [Fintype X] [Fintype s]
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (Γ : Matrix s s ℂ)
    {P₁ P_L P₁' P_L' : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ} (c : Bool × Bool → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) (hu : ∀ i, bondPhase p u a.1 i = bondPhase p u' a.1 i)
    (h₁ : ∀ σ b, P₁ (a.1, σ) b = P₁' (a.1, σ) b) (hL : ∀ σ b, P_L (a.1, σ) b = P_L' (a.1, σ) b)
    (b : (X × SignedPerm (Fin (n + 1))) × s) :
    blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) P₁ P_L c a b =
      blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ) P₁' P_L' c a b := by
  rw [blockedChamberDirac, blockedChamberDirac, Matrix.add_apply, Matrix.add_apply,
    chamberDirac_row_congr p γ w ρ M a hu b, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, penaltyPiece_row_congr Γ a h₁ hL k b]

end Locality

end AffineSignedPerm
