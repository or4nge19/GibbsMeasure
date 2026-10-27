/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLevelZero
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.RowPerturbation
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The level-zero polymer propagators at nonzero connection

FBM1 §4.1 and §6 at the first level `k = 0`: the polymer propagators `S_{0,y}(Z, A)` of the
level-zero operator `F_y(A) = D_A + b_L Π_L + i y γ₅` at a nonzero connection, with FBM1's
kernel bound `C (1 + |y|)⁻¹ r^{-#Z}`, and the level-zero local determinant terms built from them.

## Main results

* `levelZeroDiracAt`: the level-zero operator at a `U(1)` link field `u` (`levelZeroDirac` is its
  zero-field case, `levelZeroDiracAt_one`), and its gauge covariance
  `levelZeroDiracAt_mul_gaugeLinkField`.
* `coe_weightedRowNorm_levelZeroDiracAt_sub_le`: data within `δ` of the zero field change the
  operator by at most `e^α δ |s| c_w + b_L K 2δ` in the weighted row norm.
* `exists_weightedRowNorm_levelZeroDirac_inv_le`: FBM1 (level-zero-kernel) in the weighted row norm
  of rate `a_z/2`: `‖F_y(0)⁻¹‖_w ≤ G₀ (1 + |y|)⁻¹`, uniformly in the torus
  (`exists_norm_levelZeroDirac_inv_apply_le`, `LatticeGauge.sum_exp_neg_mul_torusDist_le`).
* `levelZeroReference`, `levelZeroLocalOperator`, `levelZeroPiece`, `levelZeroDefect`,
  `levelZeroPolymerKernel`: the references `R_k = diag(g_k)* F_y(0) diag(g_k)` (the zero-field
  operator gauge transformed by the local gauge of the corner `k`), the local operators
  `R_k + 1_{supp h_k} (F_y(A) - R_k)` (`Matrix.localOfRef`), and the pieces, defects and polymer
  propagators `S_{0,y}(Z, A)` of the walk expansion.
* `exists_levelZeroPolymerKernel_spec`: for data within `δ` of a pure gauge `g_k` on the enlarged
  cube of every corner (`C_V δ G₀ ≤ 1/2`) and cubes of side `s` with
  `2^(n+3) r^{K_c} C_C G₀ ≤ s`: `F_y(A)` is invertible, the walk series converge absolutely,
  `N(S_{0,y}(Z)) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}`, and `∑_Z S_{0,y}(Z) = F_y(A)⁻¹`, for
  every `y` (`Matrix.polymerKernel_of_rowRestrict`). The rows of `F_y(A)` under the cutoff `h_k`
  agree with those of the operator of the localized data (`chamberDirac_row_congr`,
  `blockMean_row_congr`), which is the gauge transform of a level-zero operator within
  `C_V δ` of the zero field (`levelZeroDiracAt_mul_gaugeLinkField`,
  `coe_weightedRowNorm_levelZeroDiracAt_sub_le`); the commutators `⁅h_k, F_y(A)⁆` do not see
  `i y γ₅` and are at most `C_C / s`.
* `measurable_levelZeroPiece`, `measurable_levelZeroDefect`,
  `mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero`: measurability in `y` and row
  locality.
* `exists_levelZero_localDeterminantZero`: FBM1 Proposition 6.1 at `k = 0` and nonzero
  connection: `exp (∑_Z Ẽ₀(Z)) = det F₀` on four-component spinors with `det γ₅ = 1`, and
  `|Ẽ₀(Z)| ≤ (R + g) #rows(Z) 2^(n+3) r^{K_c} G₀ r^{-#Z} log 2` for entry bounds `R` of
  `F₀ = D_A + b_L Π_L` and `g` of `γ₅` (`exp_sum_localDeterminantZero_eq_det`,
  `norm_localDeterminantZero_le`).

The block phases are abstract `U(1)`-valued functions, as in `Model/ChamberDirac/BlockedParametrix`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1 (level-zero-kernel), §4.1, §6.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The level-zero operator at a connection -/

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The level-zero operator at a connection** (FBM1 (blocked-zero-operator), `k = 0`):
`F_y(A) = D_A + b_L Π_L + i y γ₅`, `D_A` the chamber Dirac matrix of the link field `u`. -/
def levelZeroDiracAt (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDirac p γ w ρ M u + (bL : ℂ) • P + ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ)

omit [Fintype s] in
/-- At the zero field the level-zero operator is `levelZeroDirac`. -/
theorem levelZeroDiracAt_one (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    levelZeroDiracAt p γ w ρ M (fun _ ↦ 1) Γ P bL y = levelZeroDirac p γ w ρ M Γ P bL y :=
  rfl

/-- **Gauge covariance of the level-zero operator**: the link field `u · dg` with block phases
`φ · g` gives the operator conjugated by the site-diagonal unitary `diag(g ∘ π)`. -/
theorem levelZeroDiracAt_mul_gaugeLinkField {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (Γ : Matrix s s ℂ) (φ : X × SignedPerm (Fin (n + 1)) → Circle) (bL y : ℝ) :
    levelZeroDiracAt p γ w ρ M (u * gaugeLinkField p g) Γ (blockMean β fun v ↦ φ v * g v.1)
        bL y =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        levelZeroDiracAt p γ w ρ M u Γ (blockMean β φ) bL y *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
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
  rw [levelZeroDiracAt, levelZeroDiracAt, hD, blockMean_mul_comp_fst]
  conv_lhs => rw [← conj_diagonal_one_kronecker g Γ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

end Operator

section Torus

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The level-zero operator near the zero field**: if `|u - 1| ≤ δ`, `|φ - 1| ≤ δ` and the
weight is at most `K` on the `L`-blocks, the level-zero operator differs from its zero-field value
by at most `e^α δ |s| c_w + b_L K 2δ` in the weighted row norm. -/
theorem coe_weightedRowNorm_levelZeroDiracAt_sub_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) (Γ : Matrix s s ℂ) {bL : ℝ} (hbL : 0 ≤ bL) (y : ℝ)
    {u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ b, ‖(u b : ℂ) - 1‖ ≤ δ) (hφ : ∀ v, ‖(φ v : ℂ) - 1‖ ≤ δ) {K : ℝ} (hK : 0 ≤ K)
    (hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φ) bL y -
          levelZeroDirac p γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y) : ℝ) ≤
      Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (K * (2 * δ)) := by
  have heq : levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φ) bL y -
      levelZeroDirac p γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y =
      (chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) +
        (bL : ℂ) • (blockMean (s := s) (fun v ↦ β v.1) φ - blockMean (fun v ↦ β v.1) 1) := by
    rw [← levelZeroDiracAt_one, levelZeroDiracAt, levelZeroDiracAt, smul_sub]
    abel
  rw [heq]
  refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
  push_cast
  refine add_le_add (weightedRowNorm_chamberDirac_sub_le hp hγ hγγ w ρ M hα hu) ?_
  rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Complex.norm_real,
    Real.norm_of_nonneg hbL]
  have hφ' : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      ‖(φ v : ℂ) - ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v : ℂ)‖ ≤
        δ := fun v ↦ by
    rw [Pi.one_apply, Circle.coe_one]
    exact hφ v
  have hb := coe_weightedRowNorm_blockMean_sub_le (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 φ hδ hφ'
    (expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1)) hK hωK
  exact mul_le_mul_of_nonneg_left hb hbL

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (level-zero-kernel) in a weighted row norm**: with the weight of rate `a_z / 2`, the
zero-field level-zero inverse has `‖F_y(0)⁻¹‖_w ≤ G₀ (1 + |y|)⁻¹`, uniformly in the torus, the
mass `μ ≥ 0` and `y`: the kernel bound `C₀₀ (1 + |y|)⁻¹ e^{-a_z d}` summed against `e^{(a_z/2) d}`
(`LatticeGauge.sum_exp_neg_mul_torusDist_le`). -/
theorem exists_weightedRowNorm_levelZeroDirac_inv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (hanti : ∀ μ, Γ * γ μ * Γ = -γ μ) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL)
    {B : Type*} [DecidableEq B] :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y) ∧
        (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) (Ring.inverse (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i)
              Γ (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
                bL y)) : ℝ) ≤ G₀ * (1 + |y|)⁻¹ := by
  obtain ⟨C₀₀, hC₀₀, az, haz, h⟩ := exists_norm_levelZeroDirac_inv_apply_le γ w ρ hγ hγγ hρ hw0
    hΓ hΓΓ hanti ℓ hbL (B := B)
  set κ : ℝ := Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s *
    (2 / (1 - Real.exp (-(az / 2)))) ^ (n + 1) with hκdef
  have hκ0 : 0 ≤ κ := by
    have : Real.exp (-(az / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(az / 2)) := by linarith
    positivity
  refine ⟨C₀₀ * κ, mul_nonneg hC₀₀ hκ0, az / 2, by positivity, fun N _ p hp β hβ m hm y ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h N p hp β hβ m hm y
  refine ⟨hU, ?_⟩
  have hy0 : 0 ≤ C₀₀ * (1 + |y|)⁻¹ := by positivity
  rw [← nonsing_inv_eq_ringInverse]
  have hb := weightedRowNorm_expWeight_le_of_norm_apply_le
    (d := fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) (a := az) (b := az / 2) (c := (C₀₀ * (1 + |y|)⁻¹).toNNReal)
    (κ := κ.toNNReal) (fun x x' ↦ by
      rw [Real.coe_toNNReal _ hy0]
      exact hK x x') fun x ↦ by
      rw [Real.coe_toNNReal _ hκ0, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsum := sum_exp_neg_mul_torusDist_le (ι := Fin (n + 1)) x.1.1
        (δ := az / 2) (by positivity)
      rw [Fintype.card_fin] at hsum
      calc ∑ z, ∑ π : SignedPerm (Fin (n + 1)), ∑ σ : s,
            Real.exp (-((az - az / 2) * torusDist x.1.1 (z, π).1))
          = Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s *
              ∑ z, Real.exp (-(az / 2 * torusDist x.1.1 z)) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, Finset.mul_sum]
            refine sum_congr rfl fun z _ ↦ ?_
            ring_nf
        _ ≤ κ := by
            rw [hκdef]
            exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine (NNReal.coe_le_coe.2 hb).trans (le_of_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hκ0]
  ring

end Torus

/-! ### The level-zero walk expansion -/

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle)

/-- **The reference of the corner `k`**: the zero-field level-zero operator gauge transformed by
the local gauge `g_k`. -/
def levelZeroReference (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (g k a.1.1 : ℂ))ᴴ *
    levelZeroDirac p γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y *
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (g k a.1.1 : ℂ)

/-- **The level-zero local operator of the corner `k`**: the rows of `F_y(A)` on the support of
the cutoff `h_k`, those of the reference elsewhere (`Matrix.localOfRef`). -/
def levelZeroLocalOperator (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRef ({a | cosCubePartition sc k a.1.1 ≠ 0} : Finset _)
    (levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φL) bL y)
    (levelZeroReference γ w ρ p β M Γ bL g y k)

/-- **The level-zero local piece** `h_k F_k⁻¹ h_k`. -/
def levelZeroPiece (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * Ring.inverse (levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL g y k) *
    cutoffMatrix sc k

/-- **The level-zero defect** `⁅h_k, F_y(A)⁆ F_k⁻¹ h_k`. -/
def levelZeroDefect (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ⁅cutoffMatrix (s := s) (N := N) sc k,
      levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φL) bL y⁆ *
    Ring.inverse (levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL g y k) * cutoffMatrix sc k

/-- **FBM1's level-zero polymer propagator** `S_{0,y}(Z, A)`: the walks of the level-zero
parametrix whose support `X'_{ω₀} ∪ walkSupport X' ω` is `Z`. -/
def levelZeroPolymerKernel [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (levelZeroPiece γ w ρ p β M Γ bL sc u φL g y)
    (levelZeroDefect γ w ρ p β M Γ bL sc u φL g y) Z

end Walk

section WalkSpec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's level-zero polymer propagators at nonzero connection** (FBM1 §4.1 and
(level-zero-kernel), `k = 0`). There are constants `G₀`, `α > 0`, `C_V`, `C_C` such that, on the
torus with `L`-blocks of side `ℓ` cut into cubes of side `s ≥ 4 (n + 1) ℓ` with
`2^(n+3) r^{K_c} C_C G₀ ≤ s`, for data within `δ` of a pure gauge `g_k` on the enlarged cube of
every corner with `C_V δ G₀ ≤ 1/2`, and every `y`: the level-zero operator
`F_y(A) = D_A + b_L Π_L + i y γ₅` is invertible, the walk series of its polymer propagators
converge absolutely, the propagators have `N(S_{0,y}(Z)) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}`
(FBM1's `C_w (1 + y)⁻¹` decay), and they add up to `F_y(A)⁻¹`. The norm is the row norm weighted
by `e^{α d}`. -/
theorem exists_levelZeroPolymerKernel_spec (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (hanti : ∀ μ, Γ * γ μ * Γ = -γ μ) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL)
    {B : Type*} [DecidableEq B] :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * ℓ) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 → ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ y : ℝ,
      IsUnit (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMean (fun v ↦ β v.1) φL) bL y) ∧
      (∀ Z : Finset κ', Summable fun ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        if X' (ω'.2 0) ∪ walkSupport X' ω'.2 = Z then
          (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
            walkProd (levelZeroPiece γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g y)
              (levelZeroDefect γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g y) ω'.2
        else 0) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (levelZeroPolymerKernel γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g X' Z y) : ℝ) ≤
        2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∑ Z : Finset κ', levelZeroPolymerKernel γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g X'
          Z y =
        Ring.inverse (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMean (fun v ↦ β v.1) φL) bL y) := by
  obtain ⟨G₀, hG₀, α, hα, hinv⟩ := exists_weightedRowNorm_levelZeroDirac_inv_le γ w ρ hγ hγγ hρ
    hw0 hΓ hΓΓ hanti ℓ hbL (B := B)
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set CV : ℝ := Real.exp α * (Fintype.card s * cw) + bL * (K₀ * 2) with hCVdef
  set CC : ℝ := Real.pi * (Real.exp α * (Fintype.card s * cw) + bL * (((n + 1) * ℓ) * K₀))
    with hCCdef
  refine ⟨G₀, hG₀, α, hα, CV, by positivity, CC, by positivity, fun N _ p hp β hβ m hm sc K _
    hNK hK hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hsmall y ↦ ?_⟩
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hα0 : 0 ≤ α := hα.le
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hα0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)
  have hsc0 : 0 < sc := by
    have : 1 ≤ (n + 1) * ℓ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (NeZero.ne ℓ))
    omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  set R : ℝ := ((n : ℝ) + 1) * ℓ with hRdef
  have hR4 : 4 * R ≤ sc := by
    rw [hRdef]
    exact_mod_cast hsc
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    nlinarith
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMean (fun v ↦ β v.1) φL) bL y with hFdef
  set Rk := fun k : Fin (n + 1) → ZMod K ↦ levelZeroReference γ w ρ p β Mm Γ bL g y k
    with hRkdef
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ f k a ≠ 0
    with hSkdef
  -- the references
  obtain ⟨hU0, hN0⟩ := hinv N p hp β hβ m hm y
  have hG0 : 0 ≤ G₀ * (1 + |y|)⁻¹ := by positivity
  have hRU : ∀ k, IsUnit (Rk k) := fun k ↦
    (isUnit_conj_diagonal_iff (fun x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      g k x.1) _).2 hU0
  have hRG : ∀ k, weightedRowNorm ω (Ring.inverse (Rk k)) ≤ (G₀ * (1 + |y|)⁻¹).toNNReal :=
    fun k ↦ by
      simp only [hRkdef, levelZeroReference]
      rw [← nonsing_inv_eq_ringInverse,
        inv_conj_diagonal (fun x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ g k x.1),
        weightedRowNorm_conj_diagonal (fun a ↦ Circle.norm_coe _), nonsing_inv_eq_ringInverse]
      exact (Real.le_toNNReal_iff_coe_le hG0).2 hN0
  -- the weight on the blocks
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  -- the rows of `F` agree with those of the localized operator under the cutoff
  have hrow : ∀ k a b, f k a ≠ 0 → F a b = levelZeroDiracAt p γ w ρ Mm
      (localLinkField p (nbhdCube sc k) u (g k)) Γ
      (blockMean (fun v ↦ β v.1) (localPhase (nbhdCube sc k) φL 1 (g k))) bL y a b := by
    intro k a b ha
    have hWx : nbhdCube sc k a.1.1 := lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
      (by rw [torusDist_self]; linarith)
    have hWe : ∀ μ, nbhdCube sc k (a.1.1 - p (Pi.single μ 1)) := fun μ ↦
      lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4 (by
        rw [hp, torusDist_comm]
        have h1 := torusDist_add_single_le (a.1.1 - Pi.single μ 1) μ
        rw [sub_add_cancel] at h1
        linarith)
    have hWβ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → nbhdCube sc k v.1 := fun v hv ↦
      lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
        (torusDist_le_of_block_eq hp hβ hv.symm)
    have hu1 : ∀ μ, u (linkEquiv (a.1.1, μ)) =
        localLinkField p (nbhdCube sc k) u (g k) (linkEquiv (a.1.1, μ)) := fun μ ↦ by
      simp only [localLinkField, Equiv.symm_apply_apply, hWx, ↓reduceIte]
    have hu2 : ∀ μ, u (linkEquiv (a.1.1 - p (Pi.single μ 1), μ)) =
        localLinkField p (nbhdCube sc k) u (g k) (linkEquiv (a.1.1 - p (Pi.single μ 1), μ)) :=
      fun μ ↦ by simp only [localLinkField, Equiv.symm_apply_apply, hWe μ, ↓reduceIte]
    have hφ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → φL v = localPhase (nbhdCube sc k) φL 1 (g k) v := fun v hv ↦ by
      simp [localPhase, hWβ v hv]
    simp only [hFdef, levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply]
    rw [chamberDirac_row_congr p γ w ρ Mm a (fun i ↦ bondPhase_congr p a.1
      (fun μ ↦ ⟨hu1 μ, hu2 μ⟩) i) b, blockMean_row_congr (fun v ↦ β v.1) a hφ b]
  -- the row-restricted perturbations
  have hV : ∀ k, weightedRowNorm ω (rowRestrict (Sk k) (F - Rk k)) ≤ (CV * δ).toNNReal := by
    intro k
    set W := nbhdCube (N := N) sc k with hWdef
    set v' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle := fun b ↦
      if W (linkEquiv.symm b).1 then u b * (gaugeLinkField p (g k) b)⁻¹ else 1 with hv'def
    set ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle := fun x ↦
      if W x.1 then φL x * (g k x.1)⁻¹ else 1 with hψdef
    have hLk : levelZeroDiracAt p γ w ρ Mm (localLinkField p W u (g k)) Γ
        (blockMean (fun v ↦ β v.1) (localPhase W φL 1 (g k))) bL y =
        (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (g k a.1.1 : ℂ))ᴴ *
          levelZeroDiracAt p γ w ρ Mm v' Γ (blockMean (fun v ↦ β v.1) ψ) bL y *
          diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g k a.1.1 : ℂ) := by
      rw [localLinkField_eq_mul, localPhase_eq_mul, ← levelZeroDiracAt_mul_gaugeLinkField]
      rfl
    have hv' : ∀ e, ‖(v' e : ℂ) - 1‖ ≤ δ := fun e ↦ by
      rw [hv'def]
      beta_reduce
      split_ifs with he
      · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
        have h := hu k (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
      · simpa using hδ
    have hψ : ∀ x, ‖(ψ x : ℂ) - 1‖ ≤ δ := fun x ↦ by
      rw [hψdef]
      beta_reduce
      split_ifs with hx
      · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
        exact hφL k x hx
      · simpa using hδ
    have hclose := coe_weightedRowNorm_levelZeroDiracAt_sub_le hp hγ hγγ w ρ Mm hα0 β Γ hbL.le y
      hδ hv' hψ hK₀0 hωK
    have hre : rowRestrict (Sk k) (F - Rk k) = rowRestrict (Sk k)
        (levelZeroDiracAt p γ w ρ Mm (localLinkField p W u (g k)) Γ
          (blockMean (fun v ↦ β v.1) (localPhase W φL 1 (g k))) bL y - Rk k) := by
      ext a b
      simp only [rowRestrict_apply, hSkdef, mem_filter, mem_univ, true_and, Matrix.sub_apply]
      split_ifs with ha
      · rw [hrow k a b ha]
      · rfl
    rw [hre, Real.le_toNNReal_iff_coe_le (by positivity)]
    refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun a b ↦ by
      simp only [rowRestrict_apply]
      split_ifs
      · exact le_rfl
      · simp)) ?_
    rw [hLk, hRkdef]
    simp only [levelZeroReference]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, weightedRowNorm_conj_diagonal
      (fun a ↦ Circle.norm_coe _)]
    refine hclose.trans (le_of_eq ?_)
    rw [hCVdef]
    ring
  have hvG : (CV * δ).toNNReal * (G₀ * (1 + |y|)⁻¹).toNNReal ≤ 1 / 2 := by
    rw [← Real.toNNReal_mul (by positivity), ← Real.toNNReal_one, ← Real.toNNReal_ofNat 2,
      ← Real.toNNReal_div zero_le_one]
    refine Real.toNNReal_le_toNNReal ?_
    have hy1 : (1 + |y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg y])
    calc CV * δ * (G₀ * (1 + |y|)⁻¹) ≤ CV * δ * (G₀ * 1) := by
          gcongr
      _ = CV * δ * G₀ := by ring
      _ ≤ 1 / 2 := hsmall
  -- the commutators
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal := by
    intro k
    have hf₁ : ∀ x y : Fin (n + 1) → ZMod N, torusDist x y ≤ 1 →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤ Real.pi / sc := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        calc Real.pi / sc * torusDist x y ≤ Real.pi / sc * 1 :=
              mul_le_mul_of_nonneg_left hxy (by positivity)
          _ = _ := mul_one _)
    have hcom : cutoffDiagonal (f k) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) =
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * cutoffDiagonal (f k) := by
      ext a b
      simp only [cutoffDiagonal, diagonal_mul, mul_diagonal, hfdef]
      rw [show ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) a b =
          (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) a.1 b.1 * Γ a.2 b.2 from
          kronecker_apply _ _ a.1 a.2 b.1 b.2]
      by_cases hab : a.1 = b.1
      · rw [hab]
        ring
      · rw [one_apply_ne hab]
        ring
    have hsplit : ⁅cutoffDiagonal (f k), F⁆ = ⁅cutoffDiagonal (f k), chamberDirac p γ w ρ Mm u⁆ +
        (bL : ℂ) • ⁅cutoffDiagonal (f k), blockMean (s := s) (fun v ↦ β v.1) φL⁆ := by
      simp only [hFdef, levelZeroDiracAt, Ring.lie_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hcom, smul_sub]
      abel
    rw [hsplit, Real.le_toNNReal_iff_coe_le (by positivity)]
    refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
    push_cast
    have h1 := coe_weightedRowNorm_lie_diagonal_chamberDirac_le hp hγ hγγ w ρ Mm hα0 u
      (cosCubePartition sc k) (by positivity) hf₁
    have h2 : (weightedRowNorm ω ⁅cutoffDiagonal (f k), blockMean (s := s) (fun v ↦ β v.1) φL⁆ :
        ℝ) ≤ Real.pi / sc * R * K₀ := by
      have hlie := weightedRowNorm_lie_diagonal_le (w := ω)
        (d := fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (f k a : ℂ))
        (A := blockMean (s := s) (fun v ↦ β v.1) φL) (ε := (Real.pi / sc * R).toNNReal)
        (fun i x ↦ mul_comm _ _) fun i j hij ↦ by
          have hβij : β i.1.1 = β j.1.1 := by
            rw [blockMean_apply] at hij
            by_contra hne
            exact hij (ite_eq_right fun h ↦ hne h.1)
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_cosCubePartition_sub_le sc k _ _).trans ?_
          rw [← torusDist_eq_sum_circleDist]
          exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ hβij) (by positivity)
      have hP := coe_weightedRowNorm_blockMean_le (s := s) (fun v ↦ β v.1) φL ω hK₀0
        fun a a' h ↦ hωK a a' h
      refine (NNReal.coe_le_coe.2 hlie).trans ?_
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      exact mul_le_mul_of_nonneg_left hP (by positivity)
    have h2' : (weightedRowNorm ω ((bL : ℂ) • ⁅cutoffDiagonal (f k),
        blockMean (s := s) (fun v ↦ β v.1) φL⁆) : ℝ) ≤ bL * (Real.pi / sc * R * K₀) := by
      rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg hbL.le]
      exact mul_le_mul_of_nonneg_left h2 hbL.le
    calc _ ≤ Real.exp α * (Real.pi / sc) * (Fintype.card s * cw) +
          bL * (Real.pi / sc * R * K₀) := add_le_add h1 h2'
      _ = CC / sc := by
          rw [hCCdef, hRdef]
          field_simp
  -- the range of `F`
  have hsupp : ∀ a e, F a e ≠ 0 → torusDist a.1.1 e.1.1 ≤ R := by
    intro a e hae
    by_contra hfar
    push Not at hfar
    apply hae
    have hD : chamberDirac p γ w ρ Mm u a e = 0 := by
      by_contra hD
      rw [chamberDirac_apply] at hD
      by_cases hae' : a = e
      · rw [hae', torusDist_self] at hfar
        linarith
      rw [ite_eq_right hae', zero_sub] at hD
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 hD)
      have hnb : chamberNeighbor p a.1 i = e.1 := by
        by_contra hne
        exact hi (ite_eq_right hne)
      have h1 : torusDist a.1.1 e.1.1 ≤ 1 := by
        rw [← hnb]
        by_cases hil : i = Fin.last (n + 1)
        · rw [hil]
          exact torusDist_chamberNeighbor_last_le hp a.1
        · rw [chamberNeighbor_fst_of_ne p a.1 hil, torusDist_self]
          exact zero_le_one
      linarith
    have hP : blockMean (s := s) (fun v ↦ β v.1) φL a e = 0 := by
      rw [blockMean_apply]
      refine ite_eq_right fun h ↦ ?_
      have := torusDist_le_of_block_eq hp hβ h.1
      linarith
    have hS : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) a e = 0 := by
      change (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) a.1 e.1 * Γ a.2 e.2 = 0
      have hne : a.1 ≠ e.1 := fun h ↦ by
        rw [h, torusDist_self] at hfar
        linarith
      rw [one_apply_ne hne, zero_mul]
    simp only [hFdef, levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply, hD, hP, hS,
      smul_zero, add_zero]
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        torusDist a.1.1 y ≤ R → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    rw [torusDist_eq_sum_circleDist] at hy
    exact (single_le_sum (f := fun ν ↦ (circleDist (a.1.1 ν - y ν) : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ μ)).trans hy
  have hNP : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [torusDist_self]; linarith)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F a e = 0
    · simp [hae]
    · have h1 : f k a = 0 := hS0 k hk a.1.1 (by rw [torusDist_self]; linarith)
      have h2 : f k e = 0 := hS0 k hk e.1.1 (hsupp a e hae)
      simp [h1, h2]
  have hsuppω : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : (1 : ℝ≥0) ≤ r.toNNReal := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr
  have hr0 : 0 ≤ r := by linarith
  have hy1 : (1 + |y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg y])
  have hrq' : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc).toNNReal *
      (2 * (G₀ * (1 + |y|)⁻¹).toNNReal))) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hG0]
    have hCC0 : 0 ≤ CC := by positivity
    calc r ^ Kc * (2 ^ (n + 1) * (CC / sc * (2 * (G₀ * (1 + |y|)⁻¹))))
        ≤ r ^ Kc * (2 ^ (n + 1) * (CC / sc * (2 * (G₀ * 1)))) := by gcongr
      _ = (2 ^ (n + 3) * r ^ Kc * CC * G₀) / sc / 2 := by field_simp; ring
      _ ≤ sc / sc / 2 := by gcongr
      _ = 1 / 2 := by rw [div_self hscR.ne']
  have hSk : ∀ k a, f k a ≠ 0 → a ∈ Sk k := fun k a ha ↦ by simp [hSkdef, ha]
  obtain ⟨hU, hsumm, hbound, hsum⟩ := polymerKernel_of_rowRestrict hω0 hωm hωd f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F Rk hRU hRG Sk hSk hV hvG hc
    hNP hNT (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
  refine ⟨hU, hsumm, fun Z ↦ ?_, hsum⟩
  refine (NNReal.coe_le_coe.2 (hbound Z)).trans (le_of_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ hG0]
  ring

end WalkSpec

/-! ### Measurability and locality in the resolvent parameter -/

section MeasurableZero

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle)

omit [Fintype s] [NeZero N] in
theorem continuous_levelZeroDiracAt
    (P : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    Continuous fun y ↦ levelZeroDiracAt p γ w ρ M u Γ P bL y := by
  unfold levelZeroDiracAt
  exact continuous_const.add
    ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)

theorem continuous_levelZeroLocalOperator (k : Fin (n + 1) → ZMod K) :
    Continuous fun y ↦ levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL g y k := by
  have hR : Continuous fun y ↦ levelZeroReference γ w ρ p β M Γ bL g y k := by
    unfold levelZeroReference
    exact (continuous_const.mul (continuous_levelZeroDiracAt γ w ρ p M Γ bL (fun _ ↦ 1) _)).mul
      continuous_const
  unfold levelZeroLocalOperator localOfRef
  simp only [rowRestrict_eq_diagonal_mul]
  exact hR.add (continuous_const.mul
    ((continuous_levelZeroDiracAt γ w ρ p M Γ bL u _).sub hR))

theorem measurable_levelZeroPiece (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ levelZeroPiece γ w ρ p β M Γ bL sc u φL g y k := by
  unfold levelZeroPiece
  exact (measurable_const.matrix_mul (continuous_levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL g
    k).measurable.matrix_ringInverse).matrix_mul measurable_const

theorem measurable_levelZeroDefect (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ levelZeroDefect γ w ρ p β M Γ bL sc u φL g y k := by
  unfold levelZeroDefect
  have hF := continuous_levelZeroDiracAt γ w ρ p M Γ bL u (blockMean (fun v ↦ β v.1) φL)
  have hlie : Continuous fun y ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
      levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φL) bL y⁆ := by
    simp only [Ring.lie_def]
    exact (continuous_const.mul hF).sub (hF.mul continuous_const)
  exact (hlie.measurable.matrix_mul (continuous_levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL
    g k).measurable.matrix_ringInverse).matrix_mul measurable_const

/-- **The level-zero propagators live on their rows**: a nonzero entry of `S_{0,y}(Z)` lies in a
row of `blockedRowSupport sc X' Z`. -/
theorem mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero [NeZero K]
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (y : ℝ) {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : levelZeroPolymerKernel γ w ρ p β M Γ bL sc u φL g X' Z y i j ≠ 0) :
    i ∈ blockedRowSupport (s := s) sc X' Z := by
  obtain ⟨k, hk, hc⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (sc := sc) (G := fun k ↦ Ring.inverse
      (levelZeroLocalOperator γ w ρ p β M Γ bL sc u φL g y k))
    (A := levelZeroDiracAt p γ w ρ M u Γ (blockMean (fun v ↦ β v.1) φL) bL y) X' Z h).1
  classical
  simp only [blockedRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk, hc⟩

end MeasurableZero

/-! ### The level-zero local determinant -/

section DeterminantZero

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 6.1 at the first level, at nonzero connection**: with the level-zero
polymer propagators `S_{0,y}(Z, A)` of `exists_levelZeroPolymerKernel_spec` (same constants and
hypotheses) and `F₀ = D_A + b_L Π_L`,

* on four-component spinors with `det γ₅ = 1`, `exp (∑_Z Ẽ₀(Z)) = det F₀`
  (determinant-integral-level-zero, `exp_sum_localDeterminantZero_eq_det`);
* for entry bounds `R` of `F₀` and `g` of `γ₅`, `|Ẽ₀(Z)| ≤ (R + g) T_Z log 2` with
  `T_Z = #rows(Z) · 2^(n+3) r^{K_c} G₀ r^{-#Z}` (local-determinant-bound, `k = 0`,
  `norm_localDeterminantZero_le`),

`rows(Z)` the chamber indices under the cutoffs of the corners of `Z` (`blockedRowSupport`). -/
theorem exists_levelZero_localDeterminantZero (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (hanti : ∀ μ, Γ * γ μ * Γ = -γ μ) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL)
    {B : Type*} [DecidableEq B] :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * ℓ) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 → ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * G₀ ≤ 1 / 2 →
      (Fintype.card s = 4 → Γ.det = 1 →
        Complex.exp (∑ Z : Finset κ', localDeterminantZero
          (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
            (bL : ℂ) • blockMean (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g X' Z)) =
        (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
          (bL : ℂ) • blockMean (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL).det) ∧
      ∀ R g' : ℝ, 0 ≤ R → 0 ≤ g' →
      (∀ i j, ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
        (bL : ℂ) • blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) i j‖ ≤ R) →
      (∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤ g') →
      ∀ Z : Finset κ', ‖localDeterminantZero
          (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
            (bL : ℂ) • blockMean (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL g X' Z)‖ ≤
        (R + g') * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2 := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, hspec⟩ := exists_levelZeroPolymerKernel_spec γ w ρ hγ
    hγγ hρ hw0 hΓ hΓΓ hanti ℓ hbL (B := B)
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun N _ p hp β hβ m hm sc K _ hNK hK hsc κ' _ _ X'
    Kc hX' r hr hM u φL g δ hδ hu hφL hsmall ↦ ?_⟩
  have hy := hspec N p hp β hβ m hm sc K hNK hK hsc κ' X' Kc hX' r hr hM u φL g δ hδ hu hφL
    hsmall
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F₀ := chamberDirac p γ w ρ Mm u + (bL : ℂ) • blockMean (s := s) (fun v ↦ β v.1) φL
    with hF₀def
  set S := ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) with hSdef
  have hFy : ∀ y : ℝ, F₀ + ((y : ℂ) * Complex.I) • S =
      levelZeroDiracAt p γ w ρ Mm u Γ (blockMean (fun v ↦ β v.1) φL) bL y := fun y ↦ rfl
  set G := fun Z y ↦ levelZeroPolymerKernel γ w ρ p β Mm Γ bL sc u φL g X' Z y with hGdef
  have hGm : ∀ Z, Measurable (G Z) := fun Z ↦
    measurable_polymerKernel _ 1 (measurable_levelZeroPiece γ w ρ p β Mm Γ bL sc u φL g)
      (measurable_levelZeroDefect γ w ρ p β Mm Γ bL sc u φL g) Z fun y ↦ (hy y).2.1 Z
  have hα0 : 0 ≤ α := hα.le
  have hw1 : ∀ i j, 1 ≤ expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) i j := fun i j ↦
    one_le_expWeight hα0 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  set T : Finset κ' → ℝ := fun Z ↦ #(blockedRowSupport (s := s) (N := N) sc X' Z) *
    (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z) with hTdef
  have hT : ∀ Z, ∀ y : ℝ, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z * (1 + y)⁻¹ := fun Z y hy0 ↦ by
    refine (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _ fun i j h ↦
      mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero γ w ρ p β Mm Γ bL sc u φL g
        X' Z y h).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hy y).2.2.1 Z) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [abs_of_pos hy0, hTdef]
    ring
  have hU : ∀ y : ℝ, 0 ≤ y → (F₀ + ((y : ℂ) * Complex.I) • S).det ≠ 0 := fun y _ ↦ by
    rw [hFy]
    exact ((isUnit_iff_isUnit_det _).1 (hy y).1).ne_zero
  have hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ (Finset.univ : Finset (Finset κ')), G Z y =
      (F₀ + ((y : ℂ) * Complex.I) • S)⁻¹ := fun y _ ↦ by
    rw [hFy, nonsing_inv_eq_ringInverse]
    exact (hy y).2.2.2
  refine ⟨fun hs hΓdet ↦ ?_, fun R g' hR hg' hF hS Z ↦ ?_⟩
  · have hFR : ∀ i j, ‖F₀ i j‖ ≤ ∑ i, ∑ j, ‖F₀ i j‖ := fun i j ↦
      (Finset.single_le_sum (f := fun j ↦ ‖F₀ i j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖F₀ i j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    have hSg : ∀ i j, ‖S i j‖ ≤ ∑ i, ∑ j, ‖S i j‖ := fun i j ↦
      (Finset.single_le_sum (f := fun j ↦ ‖S i j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖S i j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    exact exp_sum_localDeterminantZero_eq_det hs hΓΓ hΓdet hU
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hFR hSg
      Finset.univ hsum (fun Z _ ↦ hGm Z) T (fun Z _ ↦ hT Z)
  · exact norm_localDeterminantZero_le hR hg' hF hS (hGm Z) (hT Z)

end DeterminantZero

end AffineSignedPerm
