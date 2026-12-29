/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleSmallCell
public import GibbsMeasure.Model.AbelianGauge.CoordinateChessboard
public import GibbsMeasure.Model.AbelianGauge.AxisDualHolder

/-!
# The coordinate chessboard estimate at width one

At width one the full admissible class consists of constant scalars. The source fold
of a scalar is a power of its norm, so the coordinate estimate reduces to the
partition-function comparison between `D(a, 2a, c)` and `C(a, 4a, c)`.

[QED3] `QED3.tex` at `31a47c5`, L2073–2077, states (verbatim):
```tex
For coordinate cells of width $h$, $a,c\in2h\Z$, $a,c\ge4$, one has
\begin{equation}\label{eq:slab-chessboard-coordinate}
 \left|Z_{D(a,2a,c)}\left[\prod_\kappa G_\kappa\right]\right|
                \le\prod_\kappa\|G_\kappa\|_{C(a,4a,c)}.
\end{equation}
```
This file proves its `h = 1` instance for the carrier's unsigned `quotRead` evaluations on the
backgrounds `diagTorusBackground` and `cubicBackground`; the statement at the source's objects (any
covering presentation, the source's copies, every width `h ≥ 1`, every doubled offset) is
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold` (`AxisSiteChessboard`).
-/

@[expose] public section

open Module MeasureTheory CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

open Matrix AffineSignedPerm LatticeGauge
open scoped ComplexOrder

/-- The coordinate chessboard inequality at source width one, every admissible offset,
and the full admissible class. The exponent is the reciprocal of the number of cells.
The general-width link-wall estimate is not claimed here. -/
theorem norm_chamberFunctional_diagTorus_width_one_le_prod_chamberFold
    {a c : ℕ} [NeZero a] [NeZero c] (ha : 4 ≤ a) (hc : 4 ≤ c)
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧
      axisNormal ⬝ᵥ v = 0)
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [∀ i, NeZero (![a, 4 * a, c] i)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((∀ i, ZMod (![a, 4 * a, c] i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {N : Fin 3 → ℕ}
    (hSides : ∀ μ, ![a, 4 * a, c] μ = 2 * N μ + 2) (O : Fin 3 → ℤ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O 2 fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a (2 * a) c 1 1 1) r
      (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
            ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (cubicProjHom ![a, 4 * a, c])
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (cubicBackground ![a, 4 * a, c] 1) r (fun u ↦
          (chamberFold
            (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
            (fun μ ↦ by rw [hSides μ]; omega) O (fun _ ↦ 1) κ
            (fun u ↦ ⟨quotRead (cubicProjHom ![a, 4 * a, c]) r (F κ) u,
              quotRead_mem_even (hF κ) _ _⟩ :
                ConfigEven (Fin 2 ⊕ Fin 2) (cubicProjHom ![a, 4 * a, c]) r) u :
            ExteriorAlgebra ℂ _)) ^ (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ)) := by
  have hr : 0 < r := Fact.out
  have hscalar (κ : ∀ μ, Fin (2 * N μ + 2)) : ∃ z : ℂ, z • 1 = F κ := by
    apply Submodule.mem_span_singleton.1
    rw [← admissible_realCell_coordFrame_eq_span_one (s := Fin 2 ⊕ Fin 2) ⊥ O
      (fun μ ↦ ((κ μ : ℕ) : ℤ)) (by norm_num : (2 : ℤ) ≤ 2)]
    exact hF κ
  choose z hz using hscalar
  let pD := QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
  let pC := QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])
  let p := cubicProjHom ![a, 4 * a, c]
  let γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)
  let τD := diagTorusBackground a (2 * a) c 1 1 1
  let τC := axisCoordSeam 1 (coordTorus_dvd_one a c) *
    axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c)
  let A := ∫ u : Configuration (fun μ ↦ pD (Pi.single μ 1)) r 1,
    photonFermionWeight pD pauli w ρ M τD u
  let B := ∫ u : Configuration (fun μ ↦ pC (Pi.single μ 1)) r 1,
    photonFermionWeight pC pauli w ρ M τC u
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ photonFermionWeight_nonneg _ _ _ _ _ _ _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ photonFermionWeight_nonneg _ _ _ _ _ _ _
  have hAB : A ≤ B := integral_photonFermionWeight_diagTorus_axis_le hSec r w ρ M ha hr hw hρ
  have hD1 : chamberFunctional pD γ w ρ M τD r (fun _ ↦ 1) = (A : ℂ) := by
    have h := chamberFunctional_algebraMap_fromBlocks pD w ρ M τD r
      isHermitian_pauli (fun _ ↦ 1)
    simpa only [γ, A, B, Pi.one_apply, map_one, mul_one, integral_complex_ofReal] using h
  have hC1 : chamberFunctional p γ w ρ M (cubicBackground ![a, 4 * a, c] 1) r (fun _ ↦ 1) =
      (B : ℂ) := by
    have h := chamberFunctional_algebraMap_fromBlocks pC w ρ M τC r
      isHermitian_pauli (fun _ ↦ 1)
    have hq := chamberFunctional_elongated_eq_cubic a c γ w ρ M hr
      (fun _ ↦ (1 : ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸
        frameLattice coordFrame ![(a : ℤ), 4 * a, c]) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)))
    simp only [map_one] at hq
    rw [← hq]
    simpa only [γ, A, B, Pi.one_apply, map_one, mul_one, integral_complex_ofReal] using h
  have hFD (κ : ∀ μ, Fin (2 * N μ + 2)) :
      (fun u ↦ ⟨quotRead pD r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) pD r) = algebraMap ℂ _ (z κ) := by
    funext u
    apply Subtype.ext
    change quotRead _ r (F κ) u = algebraMap ℂ _ (z κ)
    rw [← hz κ, map_smul, quotRead_one]
    simp only [Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have hFC (κ : ∀ μ, Fin (2 * N μ + 2)) :
      (fun u ↦ ⟨quotRead p r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) p r) = algebraMap ℂ _ (z κ) := by
    funext u
    apply Subtype.ext
    change quotRead _ r (F κ) u = algebraMap ℂ _ (z κ)
    rw [← hz κ, map_smul, quotRead_one]
    simp only [Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  let K := ∏ μ, (2 * N μ + 2)
  have hK : Fintype.card (∀ μ, Fin (2 * N μ + 2)) = K := by
    simp only [Fintype.card_pi, Fintype.card_fin, K]
  have hK0 : 0 < K := by
    have hc0 : 0 < c := lt_of_lt_of_le (by decide : 0 < 4) hc
    change 0 < ∏ μ, (2 * N μ + 2)
    rw [Fin.prod_univ_three, ← hSides 2]
    exact Nat.mul_pos (by positivity) hc0
  have hfold (κ : ∀ μ, Fin (2 * N μ + 2)) :
      chamberFunctional p γ w ρ M (cubicBackground ![a, 4 * a, c] 1) r (fun u ↦
        (chamberFold (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
          (fun μ ↦ by rw [hSides μ]; omega) O (fun _ ↦ 1) κ
          (fun u ↦ ⟨quotRead p r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
            ConfigEven (Fin 2 ⊕ Fin 2) p r) u : ExteriorAlgebra ℂ _)) =
        (‖z κ‖ : ℂ) ^ K * B := by
    rw [hFC, chamberFold_algebraMap]
    have he : (fun u ↦ ((algebraMap ℂ (ConfigEven (Fin 2 ⊕ Fin 2) p r))
        ((‖z κ‖ : ℂ) ^ K) u : ExteriorAlgebra ℂ _)) =
        (‖z κ‖ : ℂ) ^ K • (fun _ ↦ (1 :
          ExteriorAlgebra ℂ (CubicGen ![a, 4 * a, c] (Fin 2 ⊕ Fin 2) → ℂ))) := by
      funext u
      simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply,
        Subalgebra.coe_smul, Subalgebra.coe_one]
    rw [he, chamberFunctional_smul, hC1]
  have hleft : chamberFunctional pD γ w ρ M τD r (fun u ↦
      ((∏ κ, ⟨quotRead pD r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      (∏ κ, z κ) * A := by
    have hp : (∏ κ, (fun u ↦ ⟨quotRead pD r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) pD r)) = algebraMap ℂ _ (∏ κ, z κ) := by
      simp_rw [hFD]
      rw [map_prod]
    have hi : (fun u ↦ ((∏ κ, ⟨quotRead pD r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
        (∏ κ, z κ) • (fun _ ↦ (1 :
          ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            (c : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) := by
      funext u
      have h := congrArg (fun G : ConfigEven (Fin 2 ⊕ Fin 2) pD r ↦
        (G u).val) hp
      simpa only [Finset.prod_apply, Algebra.algebraMap_eq_smul_one, Pi.smul_apply,
        Pi.one_apply, Subalgebra.coe_smul, Subalgebra.coe_one] using h
    rw [hi, chamberFunctional_smul, hD1]
  dsimp only [p, pD, γ, τD, K] at hfold hleft
  rw [hleft]
  simp_rw [hfold]
  apply ofReal_norm_le_prod_cpow_of_pow_le_prod hK hK0
  · intro κ
    exact mul_nonneg (pow_nonneg (Complex.zero_le_real.2 (norm_nonneg _)) _)
      (Complex.zero_le_real.2 hB)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
      abs_of_nonneg hB, norm_pow, abs_norm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hK,
      Finset.prod_pow, ← norm_prod, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB K) (by positivity)

end AbelianGauge
