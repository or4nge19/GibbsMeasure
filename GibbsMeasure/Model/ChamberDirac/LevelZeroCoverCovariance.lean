/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroCoverDeterminant
public import GibbsMeasure.Model.ChamberDirac.LevelZeroTranspose

/-!
# The rows of the level-zero covariance along the cover

An ingredient at level zero of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison: the
supported-row lemma identifies the rows of `Γ_k` used by the fields (l.13258–13266); at `k = 0`
the diagonal multiplier vanishes outside `U_i` and its composition with `Γ_0` keeps the chamber
measure (l.13271–13274); the polymer kernels are identical finite formulas on the lift
(l.13212–13215). For a covering polymer `X ⊆ ℤ^(n+1)` of cubes of side `sc`, of spread at most
`K_i - 2` on two tori of sides `sc K_i`, the right, left and symmetrized level-zero polymer
propagators `S_{0,y}(Z)` of every covering subpolymer `Z ⊆ X`, and the covariance
`Γ_0(t) = ∑_Z t^Z S^{sy}_{0,0}(Z)` at parameters vanishing off the reductions of `X` and agreeing
along the lift, restrict to the covering spinors of `X` equally on the two tori, whenever the link
fields and the block phases agree along the charts of the cubes of `X` (in particular for the
link fields `e^{i q C_i}` and the phases `e^{i q τ C_i}` of connections agreeing on the cube
neighbourhood of `X`). No injectivity of the reductions on that neighbourhood is assumed, and the
seam of the antiperiodic character is not part of the connections compared here.

* `submatrix_levelZeroPolymerKernel_coverSpinor_eq_of_cubeChart`: the right kernels of a
  subpolymer (`submatrix_levelZeroPolymerKernel_eq_of_chart` with the corners of `Z` and the
  covering spinors of `X`).
* `submatrix_levelZeroPolymerKernelLeft_coverSpinor_eq_of_cubeChart`: the left kernels, by
  transposition (`levelZeroPolymerKernelLeft_eq_transpose`) at the inverted data.
* `submatrix_levelZeroPolymerKernelSym_coverSpinor_eq_of_cubeChart`: their mean.
* `injOn_image_torusCast_powerset`: reductions of the subpolymers of `X` are distinct;
  a weakened sum at parameters vanishing off `S` runs over subsets of `S` by `Finset.sum_subset`.
* `submatrix_levelZeroCovariance_coverSpinor_eq_of_cubeChart`: the covariance.
* **`submatrix_levelZeroCovariance_coverSpinor_eq_of_cover`**: the covariance at FBM1's data, for
  connections agreeing on the cube neighbourhood of `X`;
  `levelZeroCoverCovariance_frame_witness`: its geometric hypotheses at two tori of `4` and
  `12` cubes of side `25`, blocks of side `5`, in dimension three.

Said first: the antiperiodic seam of the chamber step is not a part of the connections compared
here; it enters as a sign gauge of the covering spinors and is not treated in this file.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix

namespace AffineSignedPerm

section Kernels

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The right level-zero polymer propagators of a covering subpolymer restrict equally to the
covering spinors** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13212–13215 and
l.13258–13266 at zero): for a covering polymer `X` of spread at most `K_i - 2`, aligned blocks of
odd-quotient side `ℓ ∣ sc` with `4 ℓ < sc` and `3 sc + ℓ ≤ sc K_i`, link fields `u_i` and block
phases `φ_i` agreeing along the charts of every cube of `X`, and a covering subpolymer `Z ⊆ X`, the
kernels `S_{0,y}(pr_i Z)` at every `y` restricted to the covering spinors of `X` agree
(`submatrix_levelZeroPolymerKernel_eq_of_chart` with the corner bijection of `Z` and the covering
spinors of `X`: the cutoffs of the corners of `pr_i Z` live over `X`). -/
theorem submatrix_levelZeroPolymerKernel_coverSpinor_eq_of_cubeChart {ℓ sc K₁ K₂ : ℕ} [NeZero ℓ]
    [NeZero sc] [NeZero K₁] [NeZero K₂] (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hsc : 4 * ℓ < sc)
    (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂) {B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ)
    {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {φ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₁ c) z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₂ c) z, μ)))
    (hφ : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₁ c) z,
          σ) =
        φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₂ c) z,
          σ)) :
    (levelZeroPolymerKernel γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc u₁ φ₁
        cubeNeighbours (Z.image (ZMod.torusCast K₁)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (levelZeroPolymerKernel γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc u₂ φ₂
        cubeNeighbours (Z.image (ZMod.torusCast K₂)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hs : 0 < sc := NeZero.pos sc
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hwin := window_of_four_mul_lt hdvd hodd hsc
  have hk : ∀ {K K' : ℕ} (k : Fin (n + 1) → ZMod K) (k' : Fin (n + 1) → ZMod K')
      (ν : Fin (n + 1)), sc * (k ν).val % ℓ = sc * (k' ν).val % ℓ := fun k k' ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (hdvd.mul_right _), Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)]
  have hZ₁ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₁ :=
    fun c hc c' hc' ν ↦ hX₁ c (hZX hc) c' (hZX hc') ν
  have hZ₂ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₂ :=
    fun c hc c' hc' ν ↦ hX₂ c (hZX hc) c' (hZX hc') ν
  have hval : ∀ {y : Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))},
      y ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2) →
        ∀ ν, (y ν).val < chartWidth ℓ (3 * (sc / ℓ) / 2) :=
    fun hy ν ↦ ((Finset.mem_filter.1 hy).2 ν).1
  have hu' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ Z.image (ZMod.torusCast K₁)},
      ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ μ,
        u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, μ)) =
          u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
            (coverCornerEquiv hZ₁ hZ₂ k).1 z, μ)) := fun k z hz μ ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hu _ (hZX hm) z hz μ
    rw [hkk] at h
    exact h
  have hφ' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ Z.image (ZMod.torusCast K₁)},
      ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ σ,
        φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, σ) =
          φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
            (coverCornerEquiv hZ₁ hZ₂ k).1 z, σ) := fun k z hz σ ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hφ _ (hZX hm) z hz σ
    rw [hkk] at h
    exact h
  exact submatrix_levelZeroPolymerKernel_eq_of_chart γ w ρ rfl rfl hs hE₁ hE₂ hwin M Γ bL y
    (fun b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M
      u₁ Γ NeZero.one_le (fun x ↦ hβ₁.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x)
      φ₁ bL y h)
    (fun b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M
      u₂ Γ NeZero.one_le (fun x ↦ hβ₂.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x)
      φ₂ bL y h)
    (coverCornerEquiv hZ₁ hZ₂) (injOn_coverCubeMap hZ₂) (image_coverCubeMap hZ₁)
    (cubeNeighbours_coverCornerEquiv hZ₁ hZ₂) (fun k ν ↦ hk _ _ ν) (coverSpinor_injective hs hX₁)
    (coverSpinor_injective hs hX₂)
    (fun k t x hx ↦ by
      obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
      have h := coverSpinor_eq_chartIndex_iff_of_mem hs hdvd hJ.1 hJ.2 hX₁ hX₂ (hZX hm) t x
        (hval hx)
      rw [hkk] at h
      exact h)
    (fun k z hz ↦ mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX₁
      (k.2.trans (Finset.image_subset_image hZX)) hz) hu' hφ'
    (fun k x x' hx hx' ↦ levelZeroDiracAt_apply_chartIndex_eq_of_chart γ w ρ M Γ bL y hβ₁ hβ₂
      hE₁ hE₂ (hk _ _) (hu' k) (hφ' k) hx hx')

/-- **The left level-zero polymer propagators of a covering subpolymer restrict equally to the
covering spinors**: the left kernel is the transpose of the right kernel at the data
`(-γᵀ, Γᵀ, u⁻¹, φ⁻¹)` (`levelZeroPolymerKernelLeft_eq_transpose`), which agree along the charts
when `u_i`, `φ_i` do (`submatrix_levelZeroPolymerKernel_coverSpinor_eq_of_cubeChart`). -/
theorem submatrix_levelZeroPolymerKernelLeft_coverSpinor_eq_of_cubeChart {ℓ sc K₁ K₂ : ℕ}
    [NeZero ℓ] [NeZero sc] [NeZero K₁] [NeZero K₂] (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    (hsc : 4 * ℓ < sc) (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂)
    {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ)
    {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {φ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₁ c) z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₂ c) z, μ)))
    (hφ : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₁ c) z,
          σ) =
        φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₂ c) z,
          σ)) :
    (levelZeroPolymerKernelLeft γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc u₁ φ₁
        cubeNeighbours (Z.image (ZMod.torusCast K₁)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (levelZeroPolymerKernelLeft γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc u₂ φ₂
        cubeNeighbours (Z.image (ZMod.torusCast K₂)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  rw [levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose,
    ← transpose_submatrix, ← transpose_submatrix]
  exact congrArg transpose (submatrix_levelZeroPolymerKernel_coverSpinor_eq_of_cubeChart
    (fun μ ↦ -(γ μ)ᵀ) w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ M Γᵀ bL y hZX hX₁ hX₂
    (u₁ := u₁⁻¹) (u₂ := u₂⁻¹) (φ₁ := fun v ↦ (φ₁ v)⁻¹) (φ₂ := fun v ↦ (φ₂ v)⁻¹)
    (fun c hc z hz μ ↦ by simp only [Pi.inv_apply, hu c hc z hz μ])
    (fun c hc z hz σ ↦ by simp only [hφ c hc z hz σ]))

/-- **The symmetrized level-zero polymer propagators of a covering subpolymer restrict equally to
the covering spinors** (`S^{sy}_{0,y} = (S_{0,y} + S'_{0,y}) / 2`, FBM1's `S^{sy}` at `k = 0`). -/
theorem submatrix_levelZeroPolymerKernelSym_coverSpinor_eq_of_cubeChart {ℓ sc K₁ K₂ : ℕ}
    [NeZero ℓ] [NeZero sc] [NeZero K₁] [NeZero K₂] (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    (hsc : 4 * ℓ < sc) (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂)
    {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ)
    {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {φ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₁ c) z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₂ c) z, μ)))
    (hφ : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₁ c) z,
          σ) =
        φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₂ c) z,
          σ)) :
    (levelZeroPolymerKernelSym γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc u₁ φ₁
        cubeNeighbours (Z.image (ZMod.torusCast K₁)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (levelZeroPolymerKernelSym γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc u₂ φ₂
        cubeNeighbours (Z.image (ZMod.torusCast K₂)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym]
  exact congrArg₂ (fun A B ↦ (1 / 2 : ℂ) • (A + B))
    (submatrix_levelZeroPolymerKernel_coverSpinor_eq_of_cubeChart γ w ρ hdvd hodd hsc hN3₁ hN3₂
      hβ₁ hβ₂ M Γ bL y hZX hX₁ hX₂ hu hφ)
    (submatrix_levelZeroPolymerKernelLeft_coverSpinor_eq_of_cubeChart γ w ρ hdvd hodd hsc hN3₁
      hN3₂ hβ₁ hβ₂ M Γ bL y hZX hX₁ hX₂ hu hφ)

end Kernels

section Covariance

/-- The reductions of the subpolymers of a covering polymer of spread at most `K - 2` are
distinct (`eq_of_torusCast_eq`). -/
theorem injOn_image_torusCast_powerset {n K : ℕ} [NeZero K] {X : Finset (Fin (n + 1) → ℤ)}
    (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) :
    Set.InjOn (fun Z : Finset (Fin (n + 1) → ℤ) ↦ Z.image (ZMod.torusCast K))
      (X.powerset : Set (Finset (Fin (n + 1) → ℤ))) := by
  intro Z hZ Z' hZ' h
  have hinj : Set.InjOn (ZMod.torusCast K) (X : Set (Fin (n + 1) → ℤ)) :=
    fun c hc c' hc' hcc ↦ eq_of_torusCast_eq hX hc hc' hcc
  have hZX : (Z : Set (Fin (n + 1) → ℤ)) ⊆ X :=
    Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_coe.1 hZ))
  have hZX' : (Z' : Set (Fin (n + 1) → ℤ)) ⊆ X :=
    Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_coe.1 hZ'))
  have h' : ZMod.torusCast K '' (Z : Set (Fin (n + 1) → ℤ)) = ZMod.torusCast K '' Z' := by
    rw [← Finset.coe_image, ← Finset.coe_image]
    exact congrArg _ h
  exact Finset.coe_inj.1 ((hinj.image_eq_image_iff hZX hZX').1 h')

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The level-zero covariance restricts equally to the covering spinors** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13258–13266 and l.13271–13274 at zero, at the parameters of
the vertices): for parameters `t_i` vanishing off the reduction of the covering polymer `X` and
agreeing along the lift, the covariances `Γ_0(t_i) = ∑_Z t_i^Z S^{sy}_{0,0}(Z)` restricted to the
covering spinors of `X` agree: both sums run over the reductions of the subpolymers of `X`
(`Finset.sum_subset`, `Finset.powerset_image`), which the reductions
biject (`injOn_image_torusCast_powerset`), with equal weights and equal restricted kernels
(`submatrix_levelZeroPolymerKernelSym_coverSpinor_eq_of_cubeChart`). -/
theorem submatrix_levelZeroCovariance_coverSpinor_eq_of_cubeChart {ℓ sc K₁ K₂ : ℕ} [NeZero ℓ]
    [NeZero sc] [NeZero K₁] [NeZero K₂] (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hsc : 4 * ℓ < sc)
    (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂) {B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {φ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₁ c) z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc
          (ZMod.torusCast K₂ c) z, μ)))
    (hφ : ∀ c ∈ X, ∀ z ∈ chartWindow (sc * K₁) ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₁ c) z,
          σ) =
        φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ (3 * (sc / ℓ) / 2) sc (ZMod.torusCast K₂ c) z,
          σ))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ X.image (ZMod.torusCast K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ X.image (ZMod.torusCast K₂) → t₂ a = 0)
    (ht : ∀ c ∈ X, t₁ (ZMod.torusCast K₁ c) = t₂ (ZMod.torusCast K₂ c)) :
    (levelZeroCovariance γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc u₁ φ₁
        cubeNeighbours t₁).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (levelZeroCovariance γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc u₂ φ₂
        cubeNeighbours t₂).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hsum (K : ℕ) [NeZero K] (g : Finset (Fin (n + 1) → ZMod K) → ℂ)
      {t : (Fin (n + 1) → ZMod K) → ℂ} {S : Finset (Fin (n + 1) → ZMod K)}
      (ht : ∀ a, a ∉ S → t a = 0) :
      ∑ Z, (∏ c ∈ Z, t c) * g Z = ∑ Z ∈ S.powerset, (∏ c ∈ Z, t c) * g Z := by
    classical
    refine (Finset.sum_subset (Finset.subset_univ _) fun Z _ hZ ↦ ?_).symm
    rw [Finset.mem_powerset, Finset.not_subset] at hZ
    obtain ⟨c, hcZ, hcS⟩ := hZ
    rw [Finset.prod_eq_zero hcZ (ht c hcS), zero_mul]
  have hc₁ : Set.InjOn (ZMod.torusCast K₁) (X : Set (Fin (n + 1) → ℤ)) :=
    fun c hc c' hc' h ↦ eq_of_torusCast_eq hX₁ hc hc' h
  have hc₂ : Set.InjOn (ZMod.torusCast K₂) (X : Set (Fin (n + 1) → ℤ)) :=
    fun c hc c' hc' h ↦ eq_of_torusCast_eq hX₂ hc hc' h
  ext a b
  simp only [submatrix_apply, levelZeroCovariance, weakenedSum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [hsum K₁ _ ht₁,
    hsum K₂ _ ht₂, Finset.powerset_image,
    Finset.powerset_image, Finset.sum_image (injOn_image_torusCast_powerset hX₁),
    Finset.sum_image (injOn_image_torusCast_powerset hX₂)]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  have hZX := Finset.mem_powerset.1 hZ
  have hZ₁ : Set.InjOn (ZMod.torusCast K₁) (Z : Set (Fin (n + 1) → ℤ)) :=
    hc₁.mono (Finset.coe_subset.2 hZX)
  have hZ₂ : Set.InjOn (ZMod.torusCast K₂) (Z : Set (Fin (n + 1) → ℤ)) :=
    hc₂.mono (Finset.coe_subset.2 hZX)
  rw [Finset.prod_image hZ₁, Finset.prod_image hZ₂,
    Finset.prod_congr rfl fun c hc ↦ ht c (hZX hc)]
  exact congrArg (_ * ·) (congrFun (congrFun
    (submatrix_levelZeroPolymerKernelSym_coverSpinor_eq_of_cubeChart γ w ρ hdvd hodd hsc hN3₁
      hN3₂ hβ₁ hβ₂ M Γ bL 0 hZX hX₁ hX₂ hu hφ) a) b)

/-- **The rows of the level-zero covariance along the cover** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13258–13266 and l.13271–13274 at zero, for seam-free data):
on two tori of sides `sc K_i` with aligned blocks of odd side `ℓ ∣ sc`,
`sc / ℓ` odd, `4 ℓ < sc` and `3 sc + ℓ ≤ sc K_i`, for a covering polymer `X` of spread at most
`K_i - 2`, two complex connections `C_i` agreeing on the links based in the cube neighbourhood of
`X` (the sites `z` with `|⌊z_μ / sc⌋ - c_μ| ≤ 1` for some `c ∈ X`), and parameters `t_i` vanishing
off the reductions of `X` and agreeing along the lift, the covariances `Γ_0(t_i)` at FBM1's data
(the link fields `e^{i q C_i}`, the phases `e^{i q τ C_i}` of the `ℓ`-blocks of the canonical
lift) restricted to the covering spinors of `X` agree
(`submatrix_levelZeroCovariance_coverSpinor_eq_of_cubeChart`; along the cube charts by
`apply_linkEquiv_chartSite_eq_of_cover`, `expPhaseC_nestedPhaseMap_chartSite_eq_of_cover`). -/
theorem submatrix_levelZeroCovariance_coverSpinor_eq_of_cover {ℓ sc K₁ K₂ : ℕ} [NeZero ℓ]
    [NeZero sc] [NeZero K₁] [NeZero K₂] (hL : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    (hsc : 4 * ℓ < sc) (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂)
    {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL q : ℝ)
    {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (sc * K₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (sc * K₂) z, μ)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ X.image (ZMod.torusCast K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ X.image (ZMod.torusCast K₂) → t₂ a = 0)
    (ht : ∀ c ∈ X, t₁ (ZMod.torusCast K₁ c) = t₂ (ZMod.torusCast K₂ c)) :
    (levelZeroCovariance γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc (expLinkC q C₁)
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₁)) ℓ 1 ZMod.torusLift) C₁)
        cubeNeighbours t₁).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (levelZeroCovariance γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc (expLinkC q C₂)
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₂)) ℓ 1 ZMod.torusLift) C₂)
        cubeNeighbours t₂).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hs : 0 < sc := NeZero.pos sc
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hval : ∀ {N : ℕ} {y : Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))},
      y ∈ chartWindow N ℓ (3 * (sc / ℓ) / 2) → ∀ ν, (y ν).val < chartWidth ℓ (3 * (sc / ℓ) / 2) :=
    fun hy ν ↦ ((Finset.mem_filter.1 hy).2 ν).1
  exact submatrix_levelZeroCovariance_coverSpinor_eq_of_cubeChart γ w ρ hdvd hodd hsc hN3₁ hN3₂
    hβ₁ hβ₂ M Γ bL hX₁ hX₂
    (fun c hc z hz μ ↦ apply_linkEquiv_chartSite_eq_of_cover (C₁ := expLinkC q C₁)
      (C₂ := expLinkC q C₂) hs hdvd hJ.1 hJ.2
      (fun z' hz' μ' ↦ by simp only [expLinkC, hC z' hz' μ']) hc (hval hz) μ)
    (fun c hc z hz σ ↦ expPhaseC_nestedPhaseMap_chartSite_eq_of_cover hs hL hdvd hJ.1 hJ.2 q hC
      hc (hval hz) σ) ht₁ ht₂ ht

/-- The geometric frame of the comparison is inhabited in dimension three, on tori of `4` and
`12` cubes of side `25` with aligned blocks of side `5` and covering polymer `{0}`. This is a
witness of the hypotheses, without elaborating the numerical covariance matrices. -/
theorem levelZeroCoverCovariance_frame_witness :
    Odd 5 ∧ 5 ∣ 25 ∧ Odd (25 / 5) ∧ 4 * 5 < 25 ∧
      3 * 25 + 5 ≤ 25 * 4 ∧ 3 * 25 + 5 ≤ 25 * 12 ∧
      IsTorusBlocks 5 (fun y : Fin 3 → ZMod (25 * 4) ↦ fun ν ↦ (y ν).val / 5) ∧
      IsTorusBlocks 5 (fun y : Fin 3 → ZMod (25 * 12) ↦ fun ν ↦ (y ν).val / 5) ∧
      (∀ c ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ c' ∈ ({0} : Finset (Fin 3 → ℤ)),
        ∀ ν, |c ν - c' ν| + 2 ≤ (4 : ℤ)) ∧
      (∀ c ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ c' ∈ ({0} : Finset (Fin 3 → ℤ)),
        ∀ ν, |c ν - c' ν| + 2 ≤ (12 : ℤ)) := by
  exact ⟨⟨2, rfl⟩, ⟨5, rfl⟩, ⟨2, rfl⟩, by norm_num, by norm_num, by norm_num,
    isTorusBlocks_val_div ⟨20, rfl⟩, isTorusBlocks_val_div ⟨60, rfl⟩, by simp, by simp⟩

end Covariance

end AffineSignedPerm
