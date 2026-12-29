/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisTwistHolder
public import GibbsMeasure.Model.AbelianGauge.CubicIsometry
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport

/-!
# The elongated torus `C(a, 4a, c)` as a rectangular cubic torus

The straightening of `D(a, 2a, c)` along `x₁`
(`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`) ends on the quotient presentation
`C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame ![a, 4a, c]`, in the background of its three coordinate
seams. The chessboard estimates in the coordinate directions live on the rectangular torus
`∏ᵢ ℤ/mᵢ`, `m = ![a, 4a, c]`, in the antiperiodic background `cubicBackground m 1`. This file
identifies the two.

* `ker_cubicProjHom_elongated`: the period lattice of `∏ᵢ ℤ/mᵢ` is the frame lattice of
  `C(a, 4a, c)`.
* `pullbackLinkField_cubicQuotientIsometry_elongated`: the quotient presentation
  `cubicQuotientIsometry` pulls the antiperiodic background back to the product of the coordinate
  seams (`axisCoordSeam`).
* `chamberFunctional_elongated_eq_cubic`: `Z_C[Ψ]` in the seam background is the chamber
  functional of `∏ᵢ ℤ/mᵢ` in the antiperiodic background of the transported insertion.
* `frameGamma_zero`: in the frame of `e₁` the spin matrix `γ'_0` is the diagonal sign matrix
  `diag(1, -1, -1, 1)`, the frame of the coordinate chessboard estimates.
* `ExteriorAlgebra.map_pairMap_diagonal_eq_self_of_mem_supportAlg`: a seam gauge equal to `1` at
  the fields of an insertion leaves it unchanged.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm LatticeGauge

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {m : ℕ}

/-- The coordinate seam on the link `v → v + e_ν`: `-1` exactly for `ν = μ` and
`v_μ ≡ -1 mod m`. -/
theorem axisCoordSeam_linkEquiv_mk (μ : Fin d) (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (v : Fin d → ℤ)
    (ν : Fin d) :
    axisCoordSeam μ hΓ (linkEquiv ((v : (Fin d → ℤ) ⧸ Γ), ν)) =
      if ν = μ ∧ (m : ℤ) ∣ v μ + 1 then -1 else 1 := by
  rw [axisCoordSeam_linkEquiv, axisCoord_mk]
  exact if_congr (and_congr_right' (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,
    Int.cast_one, add_eq_zero_iff_eq_neg])) rfl rfl

end LatticeGauge

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A diagonal gauge equal to `1` on `A` fixes the subalgebra of `A`**: the substitution
`ψ_k ↦ g_k ψ_k`, `ψ̄_k ↦ g_k ψ̄_k` is the identity on the Grassmann elements whose fields have
labels in `A` (a seam gauge acting away from the fields of an insertion). -/
theorem map_pairMap_diagonal_eq_self_of_mem_supportAlg {A : Set κ} {g : κ → R}
    (hg : ∀ k ∈ A, g k = 1) {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R A) :
    map (pairMap (Matrix.diagonal g) (Matrix.diagonal g)) x = x :=
  map_eq_self_of_mem_supportAlg _ (fun _ hv ↦ apply_eq_self_of_mem_supportSpan _
    (fun q hq ↦ by rw [pairMap_diagonal_single, hg _ hq, one_smul]) hv) hx

end ExteriorAlgebra

namespace CubicalCochain

variable {n : ℕ}

/-- The linear part of the quotient presentation of the rectangular cubic torus is the
identity. -/
theorem signedPerm_cubicQuotientIsometry (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ) :
    (cubicQuotientIsometry N hΓ).signedPerm = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext j
    rfl
  · rfl

variable (a c : ℕ)

/-- **The period lattice of `∏ᵢ ℤ/mᵢ`, `m = ![a, 4a, c]`, is that of `C(a, 4a, c)`.** -/
theorem ker_cubicProjHom_elongated :
    (cubicProjHom ![a, 4 * a, c]).ker = frameLattice coordFrame ![(a : ℤ), 4 * a, c] := by
  rw [ker_cubicProjHom]
  congr 1
  funext i
  fin_cases i <;> simp

end CubicalCochain

namespace AbelianGauge

open Matrix in
/-- **The spin matrix of `e₁` in the frame of `e₁` is diagonal**:
`γ'_0 = diag(σ₃, -σ₃) = diag(1, -1, -1, 1)` (the frame hypothesis of the coordinate chessboard
estimates, `AbelianGauge.norm_cellFieldFunctional_pow_le_prod_layerMove`). -/
theorem frameGamma_zero :
    frameGamma 0 = diagonal fun σ ↦ ((Sum.elim ![1, -1] ![-1, 1] σ : ℝ) : ℂ) := by
  change fromBlocks (pauliFrame 0) 0 0 (-pauliFrame 0) = _
  rw [pauliFrame_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli]

/-- The diagonal of `γ'_0` is a sign. -/
theorem sum_elim_frameSign_eq_one_or (σ : Fin 2 ⊕ Fin 2) :
    Sum.elim ![(1 : ℝ), -1] ![-1, 1] σ = 1 ∨ Sum.elim ![(1 : ℝ), -1] ![-1, 1] σ = -1 := by
  rcases σ with i | i <;> fin_cases i <;> simp

variable (a c : ℕ)

/-- **The antiperiodic background of `∏ᵢ ℤ/mᵢ`, `m = ![a, 4a, c]`, read in the quotient
presentation of `C(a, 4a, c)`** is the product of its three coordinate seams. -/
theorem pullbackLinkField_cubicQuotientIsometry_elongated :
    pullbackLinkField (cubicQuotientIsometry ![a, 4 * a, c] (ker_cubicProjHom_elongated a c))
        (cubicBackground ![a, 4 * a, c] 1) =
      axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
        axisCoordSeam 0 (coordTorus_dvd_zero a c) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    rw [pullbackLinkField_cubicQuotientIsometry_cubicBackground, Pi.mul_apply, Pi.mul_apply,
      axisCoordSeam_linkEquiv_mk, axisCoordSeam_linkEquiv_mk, axisCoordSeam_linkEquiv_mk,
      Pi.one_apply, zpow_one]
    have h4 : ((2 * (2 * a) : ℕ) : ℤ) = 4 * a := by push_cast; ring
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, zero_ne_one, false_and,
        ↓reduceIte, Fin.reduceEq, mul_one, true_and, one_mul]
      exact if_congr Iff.rfl rfl rfl
    · simp [h4]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, Fin.reduceEq, false_and,
        ↓reduceIte, true_and, mul_one, one_mul]
      exact if_congr Iff.rfl rfl rfl

variable [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [∀ i, NeZero (![a, 4 * a, c] i)] {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
    SignedPerm (Fin 3)) × s)]
  [LinearOrder (((∀ i, ZMod (![a, 4 * a, c] i)) × SignedPerm (Fin 3)) × s)]

/-- **The chamber functional of `C(a, 4a, c)` is that of `∏ᵢ ℤ/mᵢ`, `m = ![a, 4a, c]`**: in the
background of the three coordinate seams, `Z_C[Ψ]` is the chamber functional of the rectangular
torus in the antiperiodic background of the insertion transported along the quotient presentation
`cubicQuotientIsometry` (`chamberFunctional_pullbackConfig` with the spin intertwiner `1`). -/
theorem chamberFunctional_elongated_eq_cubic (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    (Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w
        ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r Ψ =
      chamberFunctional (cubicProjHom ![a, 4 * a, c]) γ w ρ M (cubicBackground ![a, 4 * a, c] 1) r
        fun u ↦ ExteriorAlgebra.map (isometrySubst
          (cubicQuotientIsometry ![a, 4 * a, c] (ker_cubicProjHom_elongated a c)) 1 1)
          (Ψ (pullbackConfig (cubicQuotientIsometry ![a, 4 * a, c]
            (ker_cubicProjHom_elongated a c)) r 1 u)) := by
  rw [← pullbackLinkField_cubicQuotientIsometry_elongated]
  exact chamberFunctional_pullbackConfig _ w ρ M _ hr (mul_one 1) (fun v ↦ by
    rw [Matrix.one_mul, Matrix.mul_one, signedPerm_cubicQuotientIsometry, one_smul]) Ψ

end AbelianGauge
