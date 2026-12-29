/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TorusHodge
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TransverseDeterminant
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The transverse cochains are the orthogonal complement of the closed ones

On a finite lattice `X`, with coefficients in a field `K`, the adjoint coboundary
`d* = codiff e k` is the transpose of `d = coboundary e k` for the counting pairing
`∑ c, u c * v c` (`CubicalCochain.sum_coboundary_mul`). Hence its range is the annihilator of
the kernel of `d`: a `k`-cochain is coexact exactly when it is orthogonal to every closed
`k`-cochain (`CubicalCochain.mem_range_codiff_iff`,
`CubicalCochain.range_codiff_eq_orthogonal_cocycles`, for the bilinear form `dotProductBilin`).
Over an ordered field the pairing is anisotropic, so `C^k = ker d ⊕ range d*`
(`CubicalCochain.isCompl_cocycles_range_codiff`).

On the cubical torus `∏ᵢ ℤ/nᵢ` the closed cochains are the exact plus the harmonic (constant)
ones (`CubicalCochain.cocycles_eq_coboundaries_sup_harmonic`), so the transverse cochains are
`V_t = (V_g + V_h)^⊥`: a cochain is coexact exactly when it is orthogonal to every exact cochain
and to every cochain that depends only on the directions of the cell
(`CubicalCochain.mem_range_codiff_pi_single_iff`), and over an ordered field
`C^k = V_g ⊕ V_h ⊕ V_t`
(`CubicalCochain.disjoint_coboundaries_harmonic`,
`CubicalCochain.isCompl_coboundaries_sup_harmonic_range_codiff`).

The transverse Gaussian `CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two` describes
`V_t` as `d* C²`; `CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal` and
`CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two_pi_single` take instead an isometry
onto `(ker d)^⊥`, respectively onto `(V_g + V_h)^⊥`.

## Searches

Mathlib `d13f23b7` has `LinearMap.range_dualMap_eq_dualAnnihilator_ker` (any field) and, on inner
product spaces, `LinearMap.orthogonal_ker` (`A.kerᗮ = A.adjoint.range`), but no statement for the
counting pairing `dotProductBilin` on a function space (`rg "orthogonal" LinearAlgebra/Matrix`:
Hadamard matrices only). `CubicalCochain.mem_range_codiff_iff` transports the first along
`dotProductEquiv`.
-/

@[expose] public section

open Finset CubicalCell
open scoped Real

namespace CubicalCochain

variable {X ι K : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] [Field K]
  {e : ι → X} {k : ℕ}

/-- **`range d* = (ker d)^⊥`**: a `k`-cochain is coexact exactly when it is orthogonal to every
closed `k`-cochain for the counting pairing. -/
theorem mem_range_codiff_iff {v : CubicalCell X ι k → K} :
    v ∈ LinearMap.range (codiffₗ K e k) ↔ ∀ u ∈ cocycles K e k, ∑ c, u c * v c = 0 := by
  classical
  set Φ₀ := dotProductEquiv K (CubicalCell X ι k)
  set Φ₁ := dotProductEquiv K (CubicalCell X ι (k + 1))
  have hΦ : ∀ w, (coboundaryₗ K e k).dualMap (Φ₁ w) = Φ₀ (codiffₗ K e k w) := fun w ↦
    LinearMap.ext fun u ↦ by
      rw [LinearMap.dualMap_apply, dotProductEquiv_apply_apply, dotProductEquiv_apply_apply]
      exact (sum_codiff_mul w u).symm
  have hrange : v ∈ LinearMap.range (codiffₗ K e k) ↔
      Φ₀ v ∈ LinearMap.range (coboundaryₗ K e k).dualMap := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Φ₁ w, hΦ w⟩
    · rintro ⟨φ, hφ⟩
      refine ⟨Φ₁.symm φ, Φ₀.injective ?_⟩
      rw [← hΦ, LinearEquiv.apply_symm_apply, hφ]
  rw [hrange, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun u _ ↦ ?_
  rw [dotProductEquiv_apply_apply, dotProduct_comm]
  rfl

/-- The coexact cochains in the form of the `hf` hypothesis of
`integral_exp_neg_sum_coboundary_sq_div_two`. -/
theorem exists_eq_codiff_iff {v : CubicalCell X ι k → K} :
    (∃ w, v = codiff (R := K) e k w) ↔ ∀ u ∈ cocycles K e k, ∑ c, u c * v c = 0 := by
  rw [← mem_range_codiff_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- **`range d* = (ker d)^⊥`** for the bilinear form `dotProductBilin` of the counting
pairing. -/
theorem range_codiff_eq_orthogonal_cocycles :
    LinearMap.range (codiffₗ K e k) =
      LinearMap.BilinForm.orthogonal (dotProductBilin K K) (cocycles K e k) := by
  ext v
  rw [mem_range_codiff_iff, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

omit [Fintype X] in
/-- **`C^k = ker d ⊕ range d*`** over an ordered field. -/
theorem isCompl_cocycles_range_codiff [Finite X] [LinearOrder K] [IsStrictOrderedRing K] :
    IsCompl (cocycles K e k) (LinearMap.range (codiffₗ K e k)) := by
  have := Fintype.ofFinite X
  rw [range_codiff_eq_orthogonal_cocycles]
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h ↦ ?_).2 ?_
  · rw [dotProductBilin_apply_apply] at h ⊢
    rwa [dotProduct_comm]
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    have h := hv' v hv
    rw [dotProductBilin_apply_apply] at h
    exact dotProduct_self_eq_zero.1 h

/-! ### The torus -/

section Torus

variable {n : ι → ℕ} [∀ i, NeZero (n i)]

variable [CharZero K] in
/-- **`V_t = (V_g + V_h)^⊥`** on the torus `∏ᵢ ℤ/nᵢ`: the coexact cochains are the orthogonal
complement of the exact plus the harmonic ones. -/
theorem range_codiff_eq_orthogonal_coboundaries_sup_harmonic :
    LinearMap.range (codiffₗ K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k) =
      LinearMap.BilinForm.orthogonal (dotProductBilin K K)
        (coboundaries K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k ⊔
          LinearMap.range (LinearMap.funLeft K K (CubicalCell.dirs (X := ∀ i, ZMod (n i))
            (ι := ι) (k := k)))) := by
  rw [range_codiff_eq_orthogonal_cocycles, cocycles_eq_coboundaries_sup_harmonic]

variable [CharZero K] in
/-- **The transverse cochains of the torus `∏ᵢ ℤ/nᵢ`**: a cochain is coexact exactly when it is
orthogonal to every exact cochain and to every cochain `c ↦ a c.dirs` that depends only on the
directions of the cell. -/
theorem mem_range_codiff_pi_single_iff {v : CubicalCell (∀ i, ZMod (n i)) ι k → K} :
    v ∈ LinearMap.range (codiffₗ K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k) ↔
      (∀ u ∈ coboundaries K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k,
        ∑ c, u c * v c = 0) ∧ ∀ a : Set.powersetCard ι k → K, ∑ c, a c.dirs * v c = 0 := by
  rw [mem_range_codiff_iff, cocycles_eq_coboundaries_sup_harmonic]
  constructor
  · intro h
    exact ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun a ↦ h _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ a))⟩
  · rintro ⟨hg, hh⟩ u hu
    obtain ⟨y, hy, z, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    simp only [Pi.add_apply, add_mul, sum_add_distrib, LinearMap.funLeft_apply, hg y hy, hh a,
      add_zero]

/-- **`C^k = V_g ⊕ V_h ⊕ V_t`** on the torus `∏ᵢ ℤ/nᵢ` over an ordered field: the transverse
cochains complement the exact plus the harmonic ones (which are independent,
`disjoint_coboundaries_harmonic`). -/
theorem isCompl_coboundaries_sup_harmonic_range_codiff [LinearOrder K] [IsStrictOrderedRing K] :
    IsCompl
      (coboundaries K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k ⊔
        LinearMap.range (LinearMap.funLeft K K (CubicalCell.dirs (X := ∀ i, ZMod (n i))
          (ι := ι) (k := k))))
      (LinearMap.range (codiffₗ K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k)) := by
  rw [← cocycles_eq_coboundaries_sup_harmonic]
  exact isCompl_cocycles_range_codiff

end Torus

/-! ### The transverse Gaussian with the orthogonal description of `V_t` -/

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The transverse Gaussian, `V_t = (ker d)^⊥`**: `integral_exp_neg_sum_coboundary_sq_div_two`
for a linear isometry `f` onto the `1`-cochains orthogonal to every closed one. -/
theorem integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal [Nonempty ι]
    (he : AddSubgroup.closure (Set.range e) = ⊤)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell X ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ e 1, ∑ c, u c * x.ofLp c = 0) :
    ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) e 1 (f y).ofLp p ^ 2) / 2) =
      √((2 * π) ^ ((Fintype.card ι - 1) * (Fintype.card X - 1)) /
        scalarReducedDet e ^ (Fintype.card ι - 1)) :=
  integral_exp_neg_sum_coboundary_sq_div_two he f fun x ↦ (hf x).trans exists_eq_codiff_iff.symm

variable {n : ι → ℕ} [∀ i, NeZero (n i)]

/-- **The transverse Gaussian of the torus `∏ᵢ ℤ/nᵢ`, `V_t = (V_g + V_h)^⊥`**: for a linear
isometry `f` onto the `1`-cochains orthogonal to every exact cochain `d χ` and to every cochain
`c ↦ a c.dirs` that depends only on the direction of the link,
`∫_F exp (-‖d (f y)‖² / 2) dy = √((2π)^{(d-1)(N-1)} / (det′Δ₀)^{d-1})`, `N = ∏ᵢ nᵢ`. -/
theorem integral_exp_neg_sum_coboundary_sq_div_two_pi_single [Nonempty ι]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔
      (∀ χ, ∑ c, coboundaryₗ ℝ (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ c * x.ofLp c
        = 0) ∧
        ∀ a : Set.powersetCard ι 1 → ℝ, ∑ c, a c.dirs * x.ofLp c = 0) :
    ∫ y, Real.exp (-(∑ p,
        coboundaryₗ ℝ (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) =
      √((2 * π) ^ ((Fintype.card ι - 1) * (∏ i, n i - 1)) /
        scalarReducedDet (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) ^ (Fintype.card ι - 1)) := by
  have hcard : Fintype.card (∀ i, ZMod (n i)) = ∏ i, n i := by
    rw [Fintype.card_pi]
    exact prod_congr rfl fun i _ ↦ ZMod.card (n i)
  rw [← hcard]
  refine integral_exp_neg_sum_coboundary_sq_div_two
    (closure_range_single_one fun _ ↦ ZMod.intCast_surjective) f fun x ↦ ?_
  rw [hf, exists_eq_codiff_iff, ← mem_range_codiff_iff, mem_range_codiff_pi_single_iff,
    coboundaries_succ]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end Gaussian

end CubicalCochain
