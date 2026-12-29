/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroFamilies
public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceTranspose

/-!
# Transposes of the level-zero polymer propagators and the left walk sum

FBM1 §4.3 at `k = 0` (QED3.tex 31a47c5 l.7608–7614, l.7764–7767): transposition carries the
level-zero operator `F_y(A) = D_z + b_L Π_L + i y γ₅` of the spin matrices `γ_μ`, `Γ` and the
complex data `z`, `φ_L` to the one of `-γ_μᵀ`, `Γᵀ` at the inverted data `z⁻¹`, `φ_L⁻¹`
(`transpose_chamberDiracC`, `transpose_blockMeanUnits`), and exchanges the right local operators,
pieces, defects and polymer propagators with the left ones of the transposed data. The left walk
sum is therefore the transpose of a right walk sum, and FBM1's level-zero spec at the transposed
data (`exists_levelZeroPolymerKernel_spec`) gives `∑_Z S'_{0,y}(Z, A) = F_y(A)⁻¹`, hence
`Γ_0(1) = F_0⁻¹` ("at `s = 1` these are the exact operators", l.7767) with no premise on the left
walks.

* `transpose_levelZeroDiracAt`, `transpose_levelZeroReference`, `transpose_levelZeroLocalOperator`,
  `transpose_levelZeroPiece`, `transpose_levelZeroDefect`, `transpose_levelZeroPolymerKernel`.
* `levelZeroPolymerKernelLeft_eq_transpose`: `S'_{0,y}(Z; γ, Γ, z, φ_L) =
  S_{0,y}(Z; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)ᵀ`.
* `levelZeroData_inv`: the inverted data `z⁻¹`, `φ_L⁻¹`, `g_k⁻¹` satisfy the near-gauge
  hypotheses of `exists_levelZeroPolymerKernel_spec` when `z`, `φ_L`, `g_k` do.
* `exists_sum_levelZeroPolymerKernelLeft_eq`: the left walk sum is `F_y(A)⁻¹` at the hypotheses of
  `exists_levelZeroPolymerKernel_spec`, with the bound `‖z⁻¹(x, x^{(last)})‖ ≤ c` on the reversed
  bonds as well (the transposed data reverse the bonds; at `U(1)` link fields the two bounds
  agree).
* `exists_levelZeroCovariance_one_eq_inv`: `Γ_0(1) = F_0(A)⁻¹` at those hypotheses
  (`levelZeroCovariance_one_eq_inv` with both walk sums).

## References

* QED3.tex (31a47c5), FBM1 §4.1–4.3 (l.7536–7614) and eq:local-level-zero-families (l.7757–7767).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (q : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [Fintype X] [Fintype s] in
/-- **The transpose of the level-zero operator**: `F_y(γ, Γ; z, P)ᵀ = F_y(-γᵀ, Γᵀ; z⁻¹, Pᵀ)`
(`transpose_chamberDiracC`; `b_L` and `y` real scalars). -/
theorem transpose_levelZeroDiracAt (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    (levelZeroDiracAt q γ w ρ M z Γ P bL y)ᵀ =
      levelZeroDiracAt q (fun μ ↦ -(γ μ)ᵀ) w ρ M z⁻¹ Γᵀ Pᵀ bL y := by
  rw [levelZeroDiracAt, levelZeroDiracAt, transpose_add, transpose_add, transpose_smul,
    transpose_smul, transpose_chamberDiracC, transpose_one_kronecker]

end Operator

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [NeZero N] [Fintype s] in
/-- **The transpose of the reference of a corner** is the reference of the transposed data. -/
theorem transpose_levelZeroReference (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k)ᵀ =
      levelZeroReference (fun μ ↦ -(γ μ)ᵀ) w ρ ℓ M Γᵀ bL J sc u⁻¹ (fun v ↦ (φL v)⁻¹) y k := by
  rw [levelZeroReference, levelZeroReference, transpose_levelZeroDiracAt, transpose_blockMeanUnits,
    chartFoldLinkField_inv]

/-- **The transpose of the right local operator is the left local operator of the transposed
data** (`transpose_localOfRef`; the corner chart is a partial bijection). -/
theorem transpose_levelZeroLocalOperator (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL y k)ᵀ =
      levelZeroLocalOperatorLeft (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL J sc u⁻¹
        (fun v ↦ (φL v)⁻¹) y k := by
  have h₁ : ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix : Matrix _ _ ℂ)ᵀ =
      (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix :=
    (PEquiv.toMatrix_symm _).symm
  have h₂ : ((cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix : Matrix _ _ ℂ)ᵀ =
      (cornerChart (s := s) (N := N) ℓ J sc k).toMatrix := by
    rw [PEquiv.toMatrix_symm, transpose_transpose]
  rw [levelZeroLocalOperator, levelZeroLocalOperatorLeft, transpose_localOfRef, transpose_mul,
    transpose_mul, h₁, h₂, ← Matrix.mul_assoc, transpose_levelZeroDiracAt, transpose_blockMeanUnits,
    transpose_levelZeroReference]

/-- **The transpose of a right piece is the left piece of the transposed data.** -/
theorem transpose_levelZeroPiece (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k)ᵀ =
      levelZeroPieceLeft (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) y k := by
  rw [levelZeroPiece, levelZeroPieceLeft, transpose_mul, transpose_mul, transpose_cutoffMatrix,
    transpose_chartInverse, transpose_levelZeroLocalOperator, Matrix.mul_assoc]

/-- **The transpose of a right defect is the left defect of the transposed data**:
`(⁅h, F⁆ S_k h)ᵀ = h S_{L,k} ⁅Fᵀ, h⁆`. -/
theorem transpose_levelZeroDefect (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k)ᵀ =
      levelZeroDefectLeft (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) y k := by
  rw [levelZeroDefect, levelZeroDefectLeft, transpose_mul, transpose_mul, transpose_cutoffMatrix,
    transpose_chartInverse, transpose_levelZeroLocalOperator, transpose_lie_cutoffMatrix,
    transpose_levelZeroDiracAt, transpose_blockMeanUnits, Matrix.mul_assoc]

/-- **The transpose of the right polymer propagator is the left one of the transposed data**:
`S_{0,y}(Z; γ, Γ, z, φ_L)ᵀ = S'_{0,y}(Z; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)`. -/
theorem transpose_levelZeroPolymerKernel [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y)ᵀ =
      levelZeroPolymerKernelLeft (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹)
        X' Z y := by
  rw [levelZeroPolymerKernel, levelZeroPolymerKernelLeft, transpose_polymerKernel_one]
  simp only [transpose_levelZeroPiece, transpose_levelZeroDefect]

/-- **The left polymer propagator is the transpose of a right one**:
`S'_{0,y}(Z; γ, Γ, z, φ_L) = S_{0,y}(Z; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)ᵀ`. -/
theorem levelZeroPolymerKernelLeft_eq_transpose [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z y =
      (levelZeroPolymerKernel (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) X' Z
        y)ᵀ := by
  rw [transpose_levelZeroPolymerKernel]
  simp only [transpose_neg, transpose_transpose, neg_neg, inv_inv]

end Walk

section DataInv

variable {n N K : ℕ} (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  (β : (Fin (n + 1) → ZMod N) → B) (sc : ℕ)

/-- **The level-zero data of the inverted link field and phases** (the hypotheses of
`exists_levelZeroPolymerKernel_spec` at the transposed data): if the link field `z` and its
inverse are within `δ` of the pure gauge of `g_k` on the enlarged cube of every corner `k`, the
block ratios `φ_L(v)⁻¹ φ_L(v')` there are within `2 δ` of `g_k(v)⁻¹ g_k(v')` and all block ratios
have modulus at most `c`, then the same holds for `z⁻¹`, `φ_L⁻¹` and `g_k⁻¹` (the block ratios of
`φ_L⁻¹` are those of `φ_L` with the two sites exchanged). -/
theorem levelZeroData_inv {u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle} {δ c : ℝ}
    (hu : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ)
    (hcφ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) :
    (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u⁻¹ (linkEquiv (x, μ)) - gaugeLinkField p (fun x ↦ (g k x)⁻¹) (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u⁻¹ (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField p (fun x ↦ (g k x)⁻¹) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) ∧
    (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖((((φL v)⁻¹)⁻¹ : ℂˣ) : ℂ) * (((φL v')⁻¹ : ℂˣ) : ℂ) -
          starRingEnd ℂ (((g k v.1)⁻¹ : Circle) : ℂ) * (((g k v'.1)⁻¹ : Circle) : ℂ)‖ ≤ 2 * δ) ∧
    ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖((((φL v)⁻¹)⁻¹ : ℂˣ) : ℂ) * (((φL v')⁻¹ : ℂˣ) : ℂ)‖ ≤ c := by
  have hg : ∀ (k : Fin (n + 1) → ZMod K) (b : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1),
      gaugeLinkField p (fun x ↦ (g k x)⁻¹) b = (gaugeLinkField p (g k) b)⁻¹ := fun k b ↦ by
    simp only [gaugeLinkField, inv_inv, _root_.mul_inv_rev]
    exact mul_comm _ _
  have hu' : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u⁻¹ (linkEquiv (x, μ)) - gaugeLinkField p (fun x ↦ (g k x)⁻¹) (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u⁻¹ (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField p (fun x ↦ (g k x)⁻¹) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ :=
    fun k x μ hx ↦ by
      refine ⟨?_, ?_⟩
      · simpa only [Pi.inv_apply, hg, Circle.coe_inv] using (hu k x μ hx).2
      · simpa only [Pi.inv_apply, hg, Circle.coe_inv, inv_inv] using (hu k x μ hx).1
  have hφL' : ∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖((((φL v)⁻¹)⁻¹ : ℂˣ) : ℂ) * (((φL v')⁻¹ : ℂˣ) : ℂ) -
          starRingEnd ℂ (((g k v.1)⁻¹ : Circle) : ℂ) * (((g k v'.1)⁻¹ : Circle) : ℂ)‖ ≤ 2 * δ :=
    fun k v v' hvv hv hv' ↦ by
      have h := hφL k v' v hvv.symm hv' hv
      simp only [inv_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
      rw [mul_comm ((φL v : ℂˣ) : ℂ), mul_comm ((g k v.1 : Circle) : ℂ)]
      exact h
  have hcφ' : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖((((φL v)⁻¹)⁻¹ : ℂˣ) : ℂ) * (((φL v')⁻¹ : ℂˣ) : ℂ)‖ ≤ c := fun v v' hvv ↦ by
    have h := hcφ v' v hvv.symm
    rw [inv_inv, mul_comm]
    exact h
  exact ⟨hu', hφL', hcφ'⟩

end DataInv

section WalkSpec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The level-zero left walk sum is the inverse** (the left half of FBM1 §4.3 at `k = 0`,
"at `s = 1` these are the exact operators", QED3.tex 31a47c5 l.7767, for the left walks): at the
constants of `exists_levelZeroPolymerKernel_spec` at the transposed spin matrices `-γ_μᵀ` and at
its hypotheses, with the bound on the external bond phases also for the reversed bonds
(`‖z⁻¹(x, x^{(last)})‖ ≤ c`; at `U(1)` link fields it is the printed one), the left polymer
propagators `S'_{0,y}(Z, A)` add up to `F_y(A)⁻¹`: `S'_{0,y}(Z; γ, Γ, z, φ_L) =
S_{0,y}(Z; -γᵀ, Γᵀ, z⁻¹, φ_L⁻¹)ᵀ` (`levelZeroPolymerKernelLeft_eq_transpose`), the transposed data
satisfy the hypotheses of the right spec (`-γᵀ` Hermitian Clifford, `Γᵀ` a Hermitian involution
anticommuting with them, `z⁻¹` within `δ` of the pure gauge `g⁻¹`, the block ratios of `φ_L⁻¹`
those of `φ_L` with the sites exchanged), and `F_y(-γᵀ, Γᵀ; z⁻¹, Π(φ_L⁻¹))ᵀ = F_y(A)`
(`transpose_levelZeroDiracAt`, `transpose_blockMeanUnits`). -/
theorem exists_sum_levelZeroPolymerKernelLeft_eq (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ x, ‖bondPhaseC p u⁻¹ x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ y : ℝ,
      ∑ Z : Finset κ', levelZeroPolymerKernelLeft γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL
          X' Z y =
        Ring.inverse (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMeanUnits (fun v ↦ β v.1) φL) bL y) := by
  have hγ' : ∀ μ, (-(γ μ)ᵀ).IsHermitian := fun μ ↦ (hγ μ).transpose.neg
  have hγγ' : ∀ μ ν, -(γ μ)ᵀ * -(γ ν)ᵀ + -(γ ν)ᵀ * -(γ μ)ᵀ = if μ = ν then 2 else 0 := by
    intro μ ν
    rw [neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul, ← transpose_add, hγγ ν μ]
    by_cases h : μ = ν
    · subst h
      simp
    · simp [h, Ne.symm h]
  obtain ⟨G₀, hG₀, _, _, CV, hCV, CC, hCC, H⟩ := exists_levelZeroPolymerKernel_spec
    (fun μ ↦ -(γ μ)ᵀ) w ρ hn hγ' hγγ' hρ hw0 ℓ hbL hc
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβT m hm sc K _
    hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL _ hcu' hcφ hsmall y ↦ ?_⟩
  obtain ⟨hu', hφL', hcφ'⟩ := levelZeroData_inv p β sc hu hφL hcφ
  have key := (H Γᵀ hΓ.transpose (by rw [← transpose_mul, hΓΓ, transpose_one])
    (fun μ ↦ by
      rw [mul_neg, neg_mul, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hanti μ,
        transpose_neg]) N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM
    u⁻¹ (fun v ↦ (φL v)⁻¹) (fun k x ↦ (g k x)⁻¹) δ hδ hu' hφL' hcu' hcφ' hsmall y).2.2.2.1
  calc ∑ Z : Finset κ', levelZeroPolymerKernelLeft γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL
        X' Z y
      = (∑ Z : Finset κ', levelZeroPolymerKernel (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ
          (m + ρ / 2 * ∑ i, w i) Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) X' Z y)ᵀ := by
        rw [transpose_sum]
        exact sum_congr rfl fun Z _ ↦ levelZeroPolymerKernelLeft_eq_transpose γ w ρ p β ℓ _ Γ bL
          sc u φL X' Z y
    _ = (Ring.inverse (levelZeroDiracAt p (fun μ ↦ -(γ μ)ᵀ) w ρ (m + ρ / 2 * ∑ i, w i) u⁻¹ Γᵀ
          (blockMeanUnits (fun v ↦ β v.1) fun v ↦ (φL v)⁻¹) bL y))ᵀ := by rw [key]
    _ = _ := by
        rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, transpose_nonsing_inv,
          transpose_levelZeroDiracAt, transpose_blockMeanUnits]
        simp only [transpose_neg, transpose_transpose, neg_neg, inv_inv]

/-- **`Γ_0(1) = F_0(A)⁻¹`** (QED3.tex 31a47c5 eq:local-level-zero-families, l.7764–7767: "at
`s = 1` these are the exact operators", at `k = 0`): at the constants of the right and the left
level-zero specs (the larger of the two) and their hypotheses, the symmetrized level-zero
covariance at `s = 1` is the inverse of the level-zero operator `F_0(A) = D_z + b_L Π_L`
(`levelZeroCovariance_one_eq_inv` with the right walk sum of `exists_levelZeroPolymerKernel_spec`
and the left one of `exists_sum_levelZeroPolymerKernelLeft_eq`, at `y = 0`). The external bond
phases are bounded on both orientations (the left walks read the reversed bonds). -/
theorem exists_levelZeroCovariance_one_eq_inv (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ x, ‖bondPhaseC p u⁻¹ x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' 1 =
        (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)⁻¹ := by
  obtain ⟨G₁, hG₁, _, _, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_levelZeroPolymerKernel_spec γ w ρ hn hγ hγγ hρ hw0 ℓ hbL hc
  obtain ⟨G₂, hG₂, CV₂, _, CC₂, _, H₂⟩ :=
    exists_sum_levelZeroPolymerKernelLeft_eq γ w ρ hn hγ hγγ hρ hw0 ℓ hbL hc
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβT m hm sc K _ hNK hdvd hodd hN3
    hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcu' hcφ hsmall ↦ ?_⟩
  have h2r : 0 ≤ (2 : ℝ) ^ (n + 3) * r ^ Kc :=
    mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (zero_le_one.trans hr) _)
  have hM₁ : (2 : ℝ) ^ (n + 3) * r ^ Kc * CC₁ * G₁ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left CC₁ CC₂) h2r) (le_max_left G₁ G₂) hG₁
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hM
  have hM₂ : (2 : ℝ) ^ (n + 3) * r ^ Kc * CC₂ * G₂ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right CC₁ CC₂) h2r) (le_max_right G₁ G₂) hG₂
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hM
  have hs₁ : CV₁ * δ * G₁ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left CV₁ CV₂) hδ) (le_max_left G₁ G₂) hG₁
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hs₂ : CV₂ * δ * G₂ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right CV₁ CV₂) hδ) (le_max_right G₁ G₂) hG₂
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hR := (H₁ Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM₁
    u φL g δ hδ hu hφL hcu hcφ hs₁ 0).2.2.2.1
  have hL := H₂ Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM₂
    u φL g δ hδ hu hφL hcu hcu' hcφ hs₂ 0
  rw [← nonsing_inv_eq_ringInverse] at hR hL
  exact levelZeroCovariance_one_eq_inv γ w ρ p β ℓ _ Γ bL sc u φL X' hR hL

end WalkSpec

end AffineSignedPerm
