/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.ChamberDirac.DeterminantSymmetry
public import GibbsMeasure.Model.ChamberDirac.ComplexGauge
public import GibbsMeasure.Model.ChamberDirac.SymmetrizedDeterminant

/-!
# Gauge invariance of the local determinant terms

FBM1, proof of Proposition 6.1: "Gauge transformations conjugate each product under the trace
and hence leave it unchanged." A real gauge transformation `h : X → U(1)` of the data — the
complex link field `z ↦ z · dh` and the averaging phases `ψ ↦ ψ h` — conjugates the blocked
operator and its polymer propagators by the site diagonal `D = diag(h)`, its local operators
`F_y(A^W)` on the auxiliary tori by the folded diagonal `diag(h ∘ chartSite ∘ chartFold)` (the
fold of `A + dλ` is `A^W + dλ^W`), and multiplies the block average by `D` on the right and its
reverse by `D⁻¹` on the left; the local determinant terms are therefore unchanged.

## Main results

* `Parametrix.walkProd_conj`, `Matrix.polymerKernel_conj`: conjugating the pieces of a walk
  expansion by an invertible `U` conjugates the walk products and the polymer kernels.
* `localDeterminant_conj`: the local determinant term is unchanged by `𝒬 ↦ 𝒬 U`, `𝒬♯ ↦ U' 𝒬♯`,
  `G ↦ U' G U` (`U U' = 1`); `localDeterminant_conj_conj`: also under a simultaneous
  conjugation of the coarse data by `W` (FBM1's step covariance, for a lattice transformation
  acting by `U` on the fine and by `W` on the coarse lattice with spin matrix commuting with `γ₅`.
  The lattice symmetries `blockSymm` permute the cutoffs and the walk cubes
  (`LatticeGauge.cosCubePartition_blockSymm_smul`,
  `LatticeGauge.blockSymm_smul_mem_cubeNeighbours_iff`);
  their action on the chamber operator, the means and the fold chart is owed, lgt
  `docs/ym/Divergences.md` row 455 (ii)).
* `chamberDiracC_mul_gaugeLinkField`, `blockedChamberDiracC_mul_gaugeLinkField`: the complex
  chamber Dirac matrix and the complex blocked operator of `z · dh` are conjugated by
  `D = diag(h)`.
* `localBlockedChamberDirac_gauge`, `blockPullback_conj_gaugeDiag`,
  `chartBlockedChamberDiracC_gauge`, `perturbedLocalOperator_gauge`,
  `chartInverse_perturbedLocalOperator_gauge`, `perturbedPolymerKernel_gauge`,
  `blockedPropagatorC_gauge`: the local operators and the polymer propagators are gauge
  covariant. On the auxiliary torus of a corner (FBM1 §3.3) the gauge acts by the folded gauge
  `h ∘ chartSite ∘ chartFold`, and the chart intertwines `diag(h)` with its diagonal, the fold
  being the identity on the chamber (`cornerChart_conj_gaugeDiag`,
  `PEquiv.toMatrix_mul_conj_diagonal_mul_toMatrix_symm`).
* `localDeterminant_blockedPropagatorC_gauge` (**gauge invariance of `Ẽ`**): the local determinant
  term of the complex blocked operator is invariant under a real gauge transformation of its fine
  data; `symmetrizedTerm_add_of_invariant`: hence so is `E^d` along a real gauge direction.

The coarse part of a gauge transformation (the coarse phases of `𝒬` and `P_L`) acts by a coarse
diagonal conjugation, covered by `localDeterminant_conj_conj`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, proof of Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix Parametrix LatticeGauge CubicalCell
open scoped Kronecker

/-! ### Conjugation of walk expansions -/

namespace Parametrix

variable {ι X : Type*} [Fintype X] [DecidableEq X]

/-- **Conjugated pieces give conjugated walk products**: for `U U' = 1`. -/
theorem walkProd_conj {U U' : Matrix X X ℂ} (hU : U * U' = 1) (T : ι → Matrix X X ℂ) :
    ∀ {n : ℕ} (P : ι → Matrix X X ℂ) (ω : Fin (n + 1) → ι),
      walkProd (fun k ↦ U' * P k * U) (fun k ↦ U' * T k * U) ω = U' * walkProd P T ω * U
  | 0, P, ω => by simp only [walkProd_zero]
  | n + 1, P, ω => by
    rw [← Fin.cons_self_tail ω, walkProd_cons, walkProd_cons, walkProd_conj hU T T (Fin.tail ω)]
    calc U' * P (ω 0) * U * (U' * walkProd T T (Fin.tail ω) * U)
        = U' * P (ω 0) * (U * U') * walkProd T T (Fin.tail ω) * U := by
          simp only [Matrix.mul_assoc]
      _ = U' * (P (ω 0) * walkProd T T (Fin.tail ω)) * U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

end Parametrix

namespace Matrix

variable {ι κ X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- Conjugation by an invertible matrix, as a continuous linear equivalence. -/
def conjEquiv {U U' : Matrix X X ℂ} (hU : U * U' = 1) (hU' : U' * U = 1) :
    Matrix X X ℂ ≃L[ℂ] Matrix X X ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ U' * A * U
      invFun := fun A ↦ U * A * U'
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
      left_inv := fun A ↦ by
        simp only [← Matrix.mul_assoc]
        rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
      right_inv := fun A ↦ by
        simp only [← Matrix.mul_assoc]
        rw [hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one] }

theorem conjEquiv_apply {U U' : Matrix X X ℂ} (hU : U * U' = 1) (hU' : U' * U = 1)
    (A : Matrix X X ℂ) : conjEquiv hU hU' A = U' * A * U :=
  rfl

omit [Fintype ι] in
/-- **Conjugated pieces give conjugated polymer kernels**: for an invertible `U`. -/
theorem polymerKernel_conj {U U' : Matrix X X ℂ} (hU : U * U' = 1) (hU' : U' * U = 1)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (P T : ι → Matrix X X ℂ) (Z : Finset κ) :
    polymerKernel supp 1 (fun k ↦ U' * P k * U) (fun k ↦ U' * T k * U) Z =
      U' * polymerKernel supp 1 P T Z * U := by
  rw [← conjEquiv_apply hU hU', polymerKernel, polymerKernel, polymerPart, polymerPart,
    ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun ω ↦ ?_
  split_ifs
  · rw [Matrix.one_mul, Matrix.one_mul, conjEquiv_apply, walkProd_conj hU]
  · rw [map_zero]

end Matrix

namespace AffineSignedPerm

/-- **The local determinant term is gauge invariant**: replacing `𝒬` by `𝒬 U`, `𝒬♯` by
`U' 𝒬♯` and the family `G` by `U' G U` (`U U' = 1`) leaves it unchanged. -/
theorem localDeterminant_conj {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (S P : Matrix ι ι ℂ) (b c ab2 : ℝ) (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ)
    (G : ℝ → Matrix V V ℂ) {U U' : Matrix V V ℂ} (hU : U * U' = 1) :
    localDeterminant S P b c ab2 (Q * U) (U' * Q') (fun y ↦ U' * G y * U) =
      localDeterminant S P b c ab2 Q Q' G := by
  have h : ∀ y, coarsePenaltyInverse S P b c y * (Q * U) * (U' * G y * U) * (U' * Q') *
      coarsePenaltyInverse S P b c y =
      coarsePenaltyInverse S P b c y * Q * G y * Q' * coarsePenaltyInverse S P b c y := fun y ↦ by
    calc coarsePenaltyInverse S P b c y * (Q * U) * (U' * G y * U) * (U' * Q') *
          coarsePenaltyInverse S P b c y =
        coarsePenaltyInverse S P b c y * Q * (U * U') * G y * (U * U') * Q' *
          coarsePenaltyInverse S P b c y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
  simp only [localDeterminant, h]

/-- **The local determinant integrand is invariant under a simultaneous conjugation** of the fine
data by `U` (`U U' = 1`) and of the coarse data by `W` (`W W' = 1 = W' W`), pointwise in `y`:
`Tr [S' 𝓑'_y 𝒬' G' 𝒬♯' 𝓑'_y] = Tr [S 𝓑_y 𝒬 G 𝒬♯ 𝓑_y]` for `S' = W S W'`, `P' = W P W'`,
`𝒬' = W 𝒬 U`, `𝒬♯' = U' 𝒬♯ W'`, `G' = U' G U` (the integrand form of
`localDeterminant_conj_conj`). -/
theorem trace_localDeterminant_integrand_conj_conj {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (S P : Matrix ι ι ℂ) (b c y : ℝ) (Q : Matrix ι V ℂ)
    (Q' : Matrix V ι ℂ) (G : Matrix V V ℂ) {U U' : Matrix V V ℂ} (hU : U * U' = 1)
    {W W' : Matrix ι ι ℂ} (hW : W * W' = 1) (hW' : W' * W = 1) :
    (W * S * W' * (coarsePenaltyInverse (W * S * W') (W * P * W') b c y * (W * Q * U) *
      (U' * G * U) * (U' * Q' * W') *
        coarsePenaltyInverse (W * S * W') (W * P * W') b c y)).trace =
      (S * (coarsePenaltyInverse S P b c y * Q * G * Q' *
        coarsePenaltyInverse S P b c y)).trace := by
  have hB : coarsePenaltyInverse (W * S * W') (W * P * W') b c y =
      W * coarsePenaltyInverse S P b c y * W' := by
    have h1 : (1 : Matrix ι ι ℂ) = W * 1 * W' := by rw [Matrix.mul_one, hW]
    simp only [coarsePenaltyInverse]
    conv_lhs => rw [h1]
    simp only [penaltyPiece_conj_of_mul_eq_one hW hW', Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have h : W * S * W' * (coarsePenaltyInverse (W * S * W') (W * P * W') b c y *
      (W * Q * U) * (U' * G * U) * (U' * Q' * W') *
        coarsePenaltyInverse (W * S * W') (W * P * W') b c y) =
      W * (S * (coarsePenaltyInverse S P b c y * Q * G * Q' * coarsePenaltyInverse S P b c y)) *
        W' := by
    rw [hB]
    calc W * S * W' * (W * coarsePenaltyInverse S P b c y * W' * (W * Q * U) * (U' * G * U) *
          (U' * Q' * W') * (W * coarsePenaltyInverse S P b c y * W'))
        = W * S * (W' * W) * coarsePenaltyInverse S P b c y * (W' * W) * Q * (U * U') * G *
          (U * U') * Q' * (W' * W) * coarsePenaltyInverse S P b c y * W' := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hW', hU]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h, trace_mul_cycle, hW', Matrix.one_mul]

/-- **The local determinant term is invariant under a simultaneous conjugation** of the fine data
by `U` (`U U' = 1`) and of the coarse data by `W` (`W W' = 1 = W' W`): the involution and the
coarse projection become `W S W'`, `W P W'`, the block maps `W 𝒬 U`, `U' 𝒬♯ W'`, and the family
`U' G U` (FBM1's step covariance: a lattice transformation with spin matrix commuting with `γ₅`,
acting on the fine and the coarse lattice). -/
theorem localDeterminant_conj_conj {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (S P : Matrix ι ι ℂ) (b c ab2 : ℝ) (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ)
    (G : ℝ → Matrix V V ℂ) {U U' : Matrix V V ℂ} (hU : U * U' = 1) {W W' : Matrix ι ι ℂ}
    (hW : W * W' = 1) (hW' : W' * W = 1) :
    localDeterminant (W * S * W') (W * P * W') b c ab2 (W * Q * U) (U' * Q' * W')
        (fun y ↦ U' * G y * U) =
      localDeterminant S P b c ab2 Q Q' G := by
  have htr := fun y ↦ trace_localDeterminant_integrand_conj_conj S P b c y Q Q' (G y) hU hW hW'
  simp only [localDeterminant, htr]

/-! ### Gauge covariance of the complex blocked operator -/

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (h : X → Circle)

/-- The site-diagonal unitary `diag(h ∘ π)` of a gauge transformation. -/
abbrev gaugeDiag : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
    ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal fun a ↦ (h a.1.1 : ℂ)

omit [AddCommGroup X] in
theorem gaugeDiag_mul_conjTranspose :
    gaugeDiag (n := n) (s := s) h * (gaugeDiag (n := n) (s := s) h)ᴴ = 1 :=
  diagonal_mul_conjTranspose_diagonal (s := s) fun v : X × SignedPerm (Fin (n + 1)) ↦ h v.1

omit [AddCommGroup X] in
theorem conjTranspose_mul_gaugeDiag :
    (gaugeDiag (n := n) (s := s) h)ᴴ * gaugeDiag (n := n) (s := s) h = 1 :=
  conjTranspose_diagonal_mul_diagonal (s := s) fun v : X × SignedPerm (Fin (n + 1)) ↦ h v.1

/-- **Gauge covariance of the complex chamber Dirac matrix**: the link field `z · dh` gives the
matrix conjugated by `diag(h)`. -/
theorem chamberDiracC_mul_gaugeLinkField (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    chamberDiracC p γ w ρ M (z * fun b ↦ (gaugeLinkField p h b : ℂ)) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * chamberDiracC p γ w ρ M z *
        gaugeDiag (n := n) (s := s) h := by
  rw [chamberDiracC_eq_diagonal_mul_mul_diagonal p γ w ρ M (fun x ↦ Circle.toUnits (h x))
    fun x i ↦ bondPhaseC_mul_gaugeLinkField p z h x i, diagonal_conjTranspose]
  have hd : (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (((Circle.toUnits (h a.1.1))⁻¹ : ℂˣ) : ℂ)) = star fun a ↦ (h a.1.1 : ℂ) := by
    funext a
    rw [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, Pi.star_apply,
      RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [hd]
  rfl

/-- **Gauge covariance of the complex blocked operator**: the link field `z · dh` with the
conjugated means gives the blocked operator conjugated by `diag(h)`. -/
theorem blockedChamberDiracC_mul_gaugeLinkField (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (Γ : Matrix s s ℂ)
    (P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    blockedChamberDiracC γ w ρ p M (z * fun b ↦ (gaugeLinkField p h b : ℂ)) (1 ⊗ₖ Γ)
        ((gaugeDiag (n := n) (s := s) h)ᴴ * P₁ * gaugeDiag (n := n) (s := s) h)
        ((gaugeDiag (n := n) (s := s) h)ᴴ * P_L * gaugeDiag (n := n) (s := s) h) c =
      (gaugeDiag (n := n) (s := s) h)ᴴ * blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c *
        gaugeDiag (n := n) (s := s) h := by
  rw [blockedChamberDiracC, blockedChamberDiracC, chamberDiracC_mul_gaugeLinkField]
  conv_lhs => rw [← conj_diagonal_one_kronecker h Γ]
  simp_rw [penaltyPiece_conj (gaugeDiag_mul_conjTranspose h) (conjTranspose_mul_gaugeDiag h)]
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [AddCommGroup X] in
/-- **Restriction to rows commutes with the site-diagonal conjugation.** -/
theorem rowRestrict_conj_gaugeDiag (S : Finset ((X × SignedPerm (Fin (n + 1))) × s))
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    rowRestrict S ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * rowRestrict S A * gaugeDiag (n := n) (s := s) h := by
  ext a b
  rw [rowRestrict_apply, conj_diagonal_apply, conj_diagonal_apply, rowRestrict_apply]
  split_ifs <;> simp

omit [AddCommGroup X] in
theorem localOfRef_conj_gaugeDiag (S : Finset ((X × SignedPerm (Fin (n + 1))) × s))
    (A R : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    localOfRef S ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h)
        ((gaugeDiag (n := n) (s := s) h)ᴴ * R * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * localOfRef S A R * gaugeDiag (n := n) (s := s) h := by
  rw [localOfRef, localOfRef, ← Matrix.sub_mul, ← Matrix.mul_sub, rowRestrict_conj_gaugeDiag,
    Matrix.mul_add, Matrix.add_mul]

omit [AddCommGroup X] in
/-- **The block pullback of a gauge conjugation** is the conjugation of the block pullback by the
pulled-back gauge `h ∘ e`. -/
theorem blockPullback_conj_gaugeDiag {Y B : Type*} [DecidableEq Y] [Fintype Y] [DecidableEq B]
    (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    blockPullback e β ((gaugeDiag (n := n) (s := s) h)ᴴ * P * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) (h ∘ e))ᴴ * blockPullback e β P *
        gaugeDiag (n := n) (s := s) (h ∘ e) := by
  ext i j
  rw [conj_diagonal_apply, blockPullback_apply, blockPullback_apply, conj_diagonal_apply]
  split_ifs <;> simp [chartIndex]

/-- **The localized data of a gauge transform** are the gauge transforms of the localized data. -/
theorem localBlockedChamberDirac_gauge {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : X × SignedPerm (Fin (n + 1)) → B) (β₁ : X × SignedPerm (Fin (n + 1)) → B₁)
    (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g₀ : X → Circle) (Γ : Matrix s s ℂ) (φ₁' φ₁ φL : X × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    localBlockedChamberDirac p γ w ρ β β₁ M W (u * gaugeLinkField p h) (g₀ * h) Γ
        (fun v ↦ φ₁' v * h v.1) φ₁ (fun v ↦ φL v * h v.1) c =
      (gaugeDiag (n := n) (s := s) h)ᴴ * localBlockedChamberDirac p γ w ρ β β₁ M W u g₀ Γ φ₁' φ₁
        φL c * gaugeDiag (n := n) (s := s) h := by
  have hu : localLinkField p W (u * gaugeLinkField p h) (g₀ * h) =
      localLinkField p W u g₀ * gaugeLinkField p h := by
    funext b
    simp only [localLinkField, Pi.mul_apply, gaugeLinkField_mul]
    split_ifs <;> rfl
  rw [localBlockedChamberDirac, localBlockedChamberDirac, hu, localPhase_mul_gauge,
    localPhase_mul_gauge]
  exact blockedChamberDirac_mul_gaugeLinkField p γ w ρ _ _ M _ h Γ _ _ c

end Gauge

/-! ### Gauge covariance of the walk expansion and gauge invariance of `Ẽ` -/

section GaugeWalk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ)
  (c : Bool × Bool → ℂ) (h : (Fin (n + 1) → ZMod N) → Circle)

/-- **The local operator of a corner is gauge covariant** (FBM1 §3.3: the fold of `A + dλ` is
`A^W + dλ^W`): a real gauge transformation `h` of the complex link field and of the means
conjugates `F_y(A^W)` by the folded gauge `h ∘ chartSite ∘ chartFold` of the auxiliary torus. -/
theorem chartBlockedChamberDiracC_gauge (k : Fin (n + 1) → ZMod K)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k
        (z * fun l ↦ (gaugeLinkField (ZMod.torusCast N) h l : ℂ)) Γ
        ((gaugeDiag (n := n) (s := s) h)ᴴ * P₁ * gaugeDiag (n := n) (s := s) h)
        ((gaugeDiag (n := n) (s := s) h)ᴴ * P_L * gaugeDiag (n := n) (s := s) h) c =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ *
        chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) := by
  rw [chartBlockedChamberDiracC, chartBlockedChamberDiracC, blockPullback_conj_gaugeDiag,
    blockPullback_conj_gaugeDiag, ← blockedChamberDiracC_mul_gaugeLinkField,
    chartFoldLinkField_mul, ← coe_chartFoldLinkField, chartFoldLinkField_gaugeLinkField]
  rfl

omit [NeZero N] in
/-- **The chart intertwines the gauge diagonals**: on the chamber the fold is the identity, so
the folded gauge is `h` along the chart (any side `a`: the blocked charts at `L ℓ₁`, the
level-zero charts at `ℓ`). -/
theorem comp_chartFold_eq_of_cornerChart_eq_some {a : ℕ} [NeZero a] (k : Fin (n + 1) → ZMod K)
    {x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    {b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : cornerChart a J sc k x = some b) :
    (h ∘ (chartSite (ZMod.torusCast N) a J sc k ∘ chartFold a J)) x.1.1 =
      h b.1.1 := by
  obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
  simp only [Function.comp_apply, chartFold_of_mem hxW, chartIndex]

/-- **The transport of a gauge conjugation along the chart.** -/
theorem cornerChart_conj_gaugeDiag {a : ℕ} [NeZero a] (k : Fin (n + 1) → ZMod K)
    (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (cornerChart (s := s) (N := N) a J sc k).toMatrix *
        ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h) *
        (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) a J sc k ∘ chartFold a J)))ᴴ *
        ((cornerChart (s := s) (N := N) a J sc k).toMatrix * A *
          (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix) *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) a J sc k ∘ chartFold a J)) :=
  PEquiv.toMatrix_mul_conj_diagonal_mul_toMatrix_symm _ (fun x b hx ↦ by
    simp only [comp_chartFold_eq_of_cornerChart_eq_some _ sc h k hx]) A

/-- **The compression of a gauge conjugation along the chart.** -/
theorem cornerChart_symm_conj_gaugeDiag {a : ℕ} [NeZero a] (k : Fin (n + 1) → ZMod K)
    (A : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix *
        ((gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) a J sc k ∘ chartFold a J)))ᴴ * A *
          gaugeDiag (n := n) (s := s)
            (h ∘ (chartSite (ZMod.torusCast N) a J sc k ∘ chartFold a J))) *
        (cornerChart (s := s) (N := N) a J sc k).toMatrix =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        ((cornerChart (s := s) (N := N) a J sc k).symm.toMatrix * A *
          (cornerChart (s := s) (N := N) a J sc k).toMatrix) *
        gaugeDiag (n := n) (s := s) h :=
  PEquiv.toMatrix_symm_mul_conj_diagonal_mul_toMatrix _ (fun x b hx ↦ by
    simp only [comp_chartFold_eq_of_cornerChart_eq_some _ sc h k hx]) A

theorem cutoffMatrix_conj_gaugeDiag (k : Fin (n + 1) → ZMod K) :
    (gaugeDiag (n := n) (s := s) h)ᴴ * cutoffMatrix (s := s) (N := N) sc k *
      gaugeDiag (n := n) (s := s) h = cutoffMatrix sc k := by
  have hc : cutoffMatrix (s := s) (N := N) sc k * gaugeDiag (n := n) (s := s) h =
      gaugeDiag (n := n) (s := s) h * cutoffMatrix sc k := by
    simp only [cutoffMatrix, gaugeDiag, diagonal_mul_diagonal, mul_comm]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, conjTranspose_mul_gaugeDiag, Matrix.one_mul]

theorem ringInverse_conj_gaugeDiag
    (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    Ring.inverse ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * Ring.inverse A * gaugeDiag (n := n) (s := s) h := by
  simp only [← nonsing_inv_eq_ringInverse]
  exact inv_conj_diagonal (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ h v.1) A

variable (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
  (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (R R' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **The local operators of a perturbation are gauge covariant**: if the auxiliary operators are
conjugated by the folded gauge of `h` (`chartBlockedChamberDiracC_gauge`), the gauge transform of
`F'` conjugates the local operator of the corner `k` by it. -/
theorem perturbedLocalOperator_gauge (k : Fin (n + 1) → ZMod K)
    (hR : R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedLocalOperator L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) k =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ *
        perturbedLocalOperator L ℓ₁ J sc R F' k *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) := by
  rw [perturbedLocalOperator, perturbedLocalOperator, hR, cornerChart_conj_gaugeDiag,
    localOfRef_conj_gaugeDiag]

/-- **The local inverses of a perturbation are gauge covariant.** -/
theorem chartInverse_perturbedLocalOperator_gauge (k : Fin (n + 1) → ZMod K)
    (hR : R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc R'
          ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) k) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * chartInverse
          (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc R F' k) *
        gaugeDiag (n := n) (s := s) h := by
  rw [perturbedLocalOperator_gauge L ℓ₁ _ sc h F' R R' k hR]
  unfold chartInverse
  rw [ringInverse_conj_gaugeDiag, cornerChart_symm_conj_gaugeDiag]

omit [NeZero N] [Fintype s] in
theorem conj_mul_conj {m : Type*} [Fintype m] [DecidableEq m] {U U' : Matrix m m ℂ}
    (hU : U * U' = 1) (A B : Matrix m m ℂ) : (U' * A * U) * (U' * B * U) = U' * (A * B) * U := by
  calc (U' * A * U) * (U' * B * U) = U' * A * (U * U') * B * U := by
        simp only [Matrix.mul_assoc]
    _ = U' * (A * B) * U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **The polymer propagators of a perturbation are gauge covariant.** -/
theorem perturbedPolymerKernel_gauge [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (hR : ∀ k, R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedPolymerKernel L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) X' Z =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedPolymerKernel L ℓ₁ J sc R F' X' Z *
        gaugeDiag (n := n) (s := s) h := by
  have h1 := gaugeDiag_mul_conjTranspose (n := n) (s := s) h
  have hP : perturbedParametrixPiece L ℓ₁ J sc R'
      ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) =
      fun k ↦ (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedParametrixPiece L ℓ₁ J sc R F' k *
        gaugeDiag (n := n) (s := s) h := by
    funext k
    rw [perturbedParametrixPiece, perturbedParametrixPiece,
      chartInverse_perturbedLocalOperator_gauge L ℓ₁ _ sc h F' R R' k (hR k)]
    conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
    rw [conj_mul_conj h1, conj_mul_conj h1]
  have hT : perturbedParametrixDefect L ℓ₁ J sc R'
      ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) =
      fun k ↦ (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedParametrixDefect L ℓ₁ J sc R F' k *
        gaugeDiag (n := n) (s := s) h := by
    funext k
    rw [perturbedParametrixDefect, perturbedParametrixDefect,
      chartInverse_perturbedLocalOperator_gauge L ℓ₁ _ sc h F' R R' k (hR k)]
    conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
    rw [Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1]
  rw [perturbedPolymerKernel, perturbedPolymerKernel, hP, hT]
  exact polymerKernel_conj (gaugeDiag_mul_conjTranspose h) (conjTranspose_mul_gaugeDiag h) _ _ _ Z

end GaugeWalk

/-! ### Gauge invariance of the local determinant terms -/

section GaugeDet

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {B₁ : Type*} [DecidableEq B₁] [Fintype B₁] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (J sc : ℕ)
  (Γ : Matrix s s ℂ) (h : (Fin (n + 1) → ZMod N) → Circle) (a b bL : ℝ)
  (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
  (P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')

omit [DecidableEq B₁] in
/-- **The polymer propagators of the complex blocked operator are gauge covariant**: a real gauge
transformation `h` of the link field and of the block maps (`𝒬 ↦ 𝒬 D`, `𝒬♯ ↦ D* 𝒬♯`,
`D = diag(h)`) conjugates the propagators by `D`; the local operators `F_y(A^W)` are conjugated by
the folded gauge (`chartBlockedChamberDiracC_gauge`). -/
theorem blockedPropagatorC_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (y : ℝ) :
    blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (Q * gaugeDiag (n := n) (s := s) h) ((gaugeDiag (n := n) (s := s) h)ᴴ * Q') P X' Z y =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q Q' P X' Z y *
        gaugeDiag (n := n) (s := s) h := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have h₁ : (gaugeDiag (n := n) (s := s) h)ᴴ * Q' * (Q * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * (Q' * Q) * gaugeDiag (n := n) (s := s) h := by
    simp only [Matrix.mul_assoc]
  have hL : (gaugeDiag (n := n) (s := s) h)ᴴ * Q' * P * (Q * gaugeDiag (n := n) (s := s) h) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * (Q' * P * Q) * gaugeDiag (n := n) (s := s) h := by
    simp only [Matrix.mul_assoc]
  rw [blockedPropagatorC, blockedPropagatorC, h₁, hL, blockedChamberDiracC_mul_gaugeLinkField]
  exact perturbedPolymerKernel_gauge L ℓ₁ _ sc h _ _ _ X' Z fun k ↦
    chartBlockedChamberDiracC_gauge γ w ρ L ℓ₁ M _ sc Γ _ h k z _ _

/-- **FBM1 Proposition 6.1, gauge invariance of `Ẽ`**: the local determinant term of the complex
blocked operator is invariant under a real gauge transformation of its fine data. -/
theorem localDeterminant_blockedPropagatorC_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (c₀ ab2 : ℝ) :
    localDeterminant Su P b c₀ ab2 (Q * gaugeDiag (n := n) (s := s) h)
        ((gaugeDiag (n := n) (s := s) h)ᴴ * Q')
        (blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL (z * fun l ↦ (gaugeLinkField p h l : ℂ))
          (Q * gaugeDiag (n := n) (s := s) h) ((gaugeDiag (n := n) (s := s) h)ᴴ * Q') P X' Z) =
      localDeterminant Su P b c₀ ab2 Q Q'
        (blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q Q' P X' Z) := by
  have hG : (blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL
      (z * fun l ↦ (gaugeLinkField p h l : ℂ)) (Q * gaugeDiag (n := n) (s := s) h)
      ((gaugeDiag (n := n) (s := s) h)ᴴ * Q') P X' Z) = fun y ↦
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q Q' P X' Z y *
        gaugeDiag (n := n) (s := s) h :=
    funext fun y ↦ blockedPropagatorC_gauge γ w ρ p L ℓ₁ M sc Γ h a b bL z Q Q' P X' Z hp y
  rw [hG]
  exact localDeterminant_conj Su P b c₀ ab2 Q Q' _ (gaugeDiag_mul_conjTranspose h)

end GaugeDet

/-! ### Invariance of the symmetrized terms -/

/-- **`E^d` inherits the invariance of `Ẽ`**: if `Ẽ(A + G) = Ẽ(A) = Ẽ(A - G)` for every `A`,
for a real shift `G` (`Ḡ = G`, e.g. a real gauge transformation `G = dλ`), then
`E^d(A + G) = E^d(A)`. -/
theorem symmetrizedTerm_add_of_invariant {E : Type*} {e : (E → ℂ) → ℂ} {G : E → ℂ}
    (hG : star G = G) (he : ∀ A, e (A + G) = e A) (he' : ∀ A, e (A - G) = e A) (A : E → ℂ) :
    symmetrizedTerm e (A + G) = symmetrizedTerm e A := by
  have h1 : -(A + G) = -A - G := by abel
  have h2 : star (A + G) = star A + G := by rw [star_add, hG]
  have h3 : -(star A + G) = -star A - G := by abel
  rw [symmetrizedTerm, symmetrizedTerm, h1, h2, h3, he, he', he, he']

end AffineSignedPerm

end
