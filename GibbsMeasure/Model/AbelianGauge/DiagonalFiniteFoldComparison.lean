/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalFiniteFold
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Tilted

/-!
# prop:slab-finite-fold at the diagonal tori

QED3.tex 31a47c5 §subsec:slab-finite-fold, prop:slab-finite-fold (:2632–2638) at
`D_n = D(n/2, n, n)`, with the proof as printed (:2640–2679): Jensen on the cubic law, the
diagonal chessboard inequality (`integral_photonFermionWeight_exp_le_torusFold`), convexity of the
tilted logarithm on `D_n` with its wall-group invariance
(`measurePreserving_torusAct_chamberLaw_diagTorus`), and the normalisation
`log Z_{D_n}[1] - log Z_{C(n)}[1] ≤ n³ Δ(n)` (`cubicPressure_untwisting_chain`).

* `AbelianGauge.integral_le_integral_tilted_diagTorus_add_pressure`: for every `t > 0`,
  `μ_{C(n)}(O) ≤ μ_{D_n}^t(O) + |Q| Δ(n) / t`, `|Q| = h³/2`, `Δ(n) = f(n/2, 2n, n) - f(n, n, n)`.
* `AbelianGauge.diag_finite_fold`: the same along the divisible sides, in the form of the
  hypothesis `hfold` of `exists_mem_reflectionPositiveLaws_integral_le_of_fold`;
* `AbelianGauge.exists_mem_reflectionPositiveLaws_integral_le_of_refl`: the REDUCTION of lgt's
  `hdom` to the coordinate link reflection invariance `hrefl` alone, for the cubic chamber laws;
* `AbelianGauge.diagFiniteFoldWitness`: the hypothesis on the cubic laws is satisfiable.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace AbelianGauge

open LatticeGauge

open Matrix (fromBlocks pauli)

open Classical in
/-- **[QED3, prop:slab-finite-fold] at `D_n`** (QED3.tex 31a47c5:2632–2638, as printed, proof
:2640–2679): `n = 2m ≥ 8`, the diagonal cells `A = (0, 0, -1)` of width `h` with `m = (k + 1) h`
(`4h ∣ n` up to the parity of `n/(2h)`: any `h ∣ m`), a real trigonometric polynomial `O` with
exponents in the base cell, and every `t > 0`:

  `μ_{C(n)}(O) ≤ μ_{D_n}^t(O) + |Q| Δ(n) / t`,

`μ_{C(n)}` the cubic chamber law (`chamberExtensionLaw`), `μ_{D_n}^t` the periodic extension of the
tilted curvature law of `D_n` (the folded array `O_n^fold = torusFold O`, eq:slab-tilted-law),
`|Q| = h³/2` and `Δ(n) = f(n/2, 2n, n) - f(n, n, n)` (eq:slab-pressure-error). The parameters are
`r > 0`, `w > 0`, `|ρ| < 1`, `M` real. -/
theorem integral_le_integral_tilted_diagTorus_add_pressure {m h k : ℕ} [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)])]
    (hh : 0 < h) (hm : m = (k + 1) * h) (hm4 : 4 ≤ m) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) {t : ℝ} (ht : 0 < t) :
    ∫ F, O F ∂(chamberExtensionLaw w ρ M r m) ≤
      ∫ F, O F ∂((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map
          (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
        (periodicExtension (QuotientAddGroup.mk (s := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) 2)) +
      (h : ℝ) ^ 3 / 2 * (cubicPressure pauli w ρ M r ![2 * m / 2, 2 * (2 * m), 2 * m] -
        cubicPressure pauli w ρ M r ![2 * m, 2 * m, 2 * m]) / t := by
  have _ : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hfinC : Finite ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) := by
    rw [← ker_cubicProjHom_const]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) := Fintype.ofFinite _
  have _ : ∀ i, NeZero ((![m, 4 * m, 2 * m] : Fin 3 → ℕ) i) := fun i ↦
    ⟨by have := NeZero.ne m; fin_cases i <;> simp <;> omega⟩
  have hfinE : Finite ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(m : ℤ), 4 * m, ((2 * m : ℕ) : ℤ)]) := by
    rw [← ker_cubicProjHom_elongated]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(m : ℤ), 4 * m, ((2 * m : ℕ) : ℤ)]) := Fintype.ofFinite _
  -- the cubic law, its invariance under the copies, and its integrals
  have hCprob := isProbabilityMeasure_chamberExtensionLaw (N := m) (M := M) hr hw' hρ2
  have hDlaw := isProbabilityMeasure_chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground m (2 * m) (2 * m) 1 1 1)
    hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hDprob : IsProbabilityMeasure ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map (fieldStrength _ r 1))).map
      (periodicExtension (QuotientAddGroup.mk (s := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) 2)) :=
    inferInstance
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have hObd : ∀ F, |O F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ := fun F ↦ by
    have h' := (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).norm_coe_le_norm F
    rwa [hO, Complex.norm_real, Real.norm_eq_abs] at h'
  have hτ : ∀ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)),
      MeasurePreserving (fieldPull (R := ℝ)
        (diagCellCopyAff h false false 0 0 fun μ ↦ ((κ μ : ℕ) : ℤ)) 2)
        (chamberExtensionLaw w ρ M r m) (chamberExtensionLaw w ρ M r m) := fun κ ↦
    measurePreserving_pullback_chamberExtensionLaw hr _ _ _
  have hg : ∀ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)],
      MeasurePreserving (foldMap 2 q) ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
        ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map (fieldStrength _ r 1))).map
        (periodicExtension QuotientAddGroup.mk 2))
      ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
        ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map (fieldStrength _ r 1))).map
        (periodicExtension QuotientAddGroup.mk 2)) := fun q ↦
    measurePreserving_foldMap 2 q (measurePreserving_torusAct_chamberLaw_diagTorus
      Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul w ρ M hr q)
  have hZC := integral_photonFermionWeight_pos (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
    pauli w ρ M (axisCoordSeam 0 (cubicTorus_dvd (2 * m) 0) *
      axisCoordSeam 1 (cubicTorus_dvd (2 * m) 1) * axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))
    hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hZD := integral_photonFermionWeight_pos (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
    (diagTorusBackground m (2 * m) (2 * m) 1 1 1) hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  -- the number of copies on both sides
  have hcard : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) : ℝ) /
      (Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)]) : ℝ) = 1 := by
    have hp : ∀ i, (![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
        2 * (h : ℤ) * (((fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1) i : ℕ) : ℤ) := by
      intro i
      subst hm
      fin_cases i <;> simp <;> ring
    have hW := nat_card_torusWallGroup_diagTorus (A := ![0, 0, -1]) (by simp) (by simp)
      (w := (h : ℤ)) (by exact_mod_cast hh) (a := (m : ℤ)) (b := ((2 * m : ℕ) : ℤ))
      (c' := ((2 * m : ℕ) : ℤ)) (c := fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1)
      (fun i ↦ Nat.succ_pos _) hp
    rw [Nat.card_eq_fintype_card] at hW
    rw [hW, div_eq_one_iff_eq (by positivity), Fintype.card_pi]
    simp only [Fintype.card_fin]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  -- the chessboard comparison of the normalized exponentials
  have hG1 : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ Real.exp (t *
      ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)),
        O (fieldPull (diagCellCopyAff h false false 0 0 fun μ ↦ ((κ μ : ℕ) : ℤ)) 2 x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun κ _ ↦ hOc.comp (continuous_fieldPull _ 2)))).measurable
  have hG2 : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ Real.exp (t *
      ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)], O (foldMap 2 q x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun q _ ↦ hOc.comp (continuous_foldMap 2 q)))).measurable
  have hS := integral_photonFermionWeight_exp_le_torusFold (H := h) hh hm hm4 hr
    (fun i ↦ (hw i).le) hρ.le M cO hO hsupp t
  have hchess : ∫ x, Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)),
        O (fieldPull (diagCellCopyAff h false false 0 0 fun μ ↦ ((κ μ : ℕ) : ℤ)) 2 x))
        ∂(chamberExtensionLaw w ρ M r m) ≤
      ((∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground m (2 * m) (2 * m) 1 1 1) c) /
        ∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))
          (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd (2 * m) 0) *
            axisCoordSeam 1 (cubicTorus_dvd (2 * m) 1) *
              axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2)) c) *
        (∫ x, Real.exp (t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)], O (foldMap 2 q x))
          ∂((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
            ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
              (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map (fieldStrength _ r 1))).map
            (periodicExtension QuotientAddGroup.mk 2))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) : ℝ) /
          (Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)]) : ℝ)) := by
    rw [hcard, Real.rpow_one, ← map_periodicExtension_chamberLaw_axisCoordSeams_eq m hr w ρ M,
      integral_map_periodicExtension_chamberLaw _ _ w ρ M _ hG1]
    erw [integral_map_periodicExtension_chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 1 1) hG2]
    have hD : ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ)
        ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
        Real.exp (t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)], O (foldMap 2 q
            (periodicExtension (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c)))) =
        Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c)) :=
      fun c ↦ congrArg (fun x ↦ Real.exp (t * x)) (sum_foldMap_periodicExtension 2 O _)
    simp only [hD]
    have h1 := hZC.ne'
    have h2 := hZD.ne'
    refine (mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hZC.le)).trans (le_of_eq ?_)
    field_simp
  -- Jensen, the chessboard and the convexity of the tilted logarithm
  have hJ := integral_le_integral_tilted_add_log_div hOc.measurable hObd hτ hg
    (sum_foldMap_foldMap 2 O) ht (div_pos hZD hZC) hchess
  have hgm : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)], O (foldMap 2 q x) :=
    (continuous_const.mul (continuous_finsetSum _
      fun q _ ↦ hOc.comp (continuous_foldMap 2 q))).measurable
  have htilt : ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map (fieldStrength _ r 1))).map
      (periodicExtension QuotientAddGroup.mk 2)).tilted (fun x ↦
        t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (m : ℤ), 2 * ((2 * m : ℕ) : ℤ), ((2 * m : ℕ) : ℤ)], O (foldMap 2 q x)) =
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground m (2 * m) (2 * m) 1 1 1) r).map
          (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
        (periodicExtension QuotientAddGroup.mk 2) := by
    rw [← map_tilted_comp (measurable_periodicExtension _ 2) hgm]
    congr 2
    funext u
    simp only [Function.comp_apply]
    exact congrArg (t * ·) (sum_foldMap_periodicExtension 2 O u)
  rw [htilt] at hJ
  -- the normalisation `log Z_D[1] - log Z_C[1] ≤ n³ Δ(n)`
  have hchain := cubicPressure_untwisting_chain (n := 2 * m) (k := m) rfl (by omega) r w ρ M hr
    hw hρ
  dsimp only at hchain
  have hlog := hchain.2.2.2.2.2.2.2 2 0
  simp only [Matrix.cons_val] at hlog
  rw [← Real.log_div hZD.ne' hZC.ne'] at hlog
  have hcardι : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) : ℝ) =
      16 * ((k : ℝ) + 1) ^ 3 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Fin.prod_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hm' : ((2 * m : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) * h := by
    rw [hm]
    push_cast
    ring
  have hfin : Real.log ((∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ)
          ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (m : ℤ)
        ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground m (2 * m) (2 * m) 1 1 1) c) /
        ∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))
          (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd (2 * m) 0) *
            axisCoordSeam 1 (cubicTorus_dvd (2 * m) 1) *
              axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2)) c) /
        (t * (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) : ℝ)) ≤
      (h : ℝ) ^ 3 / 2 * (cubicPressure pauli w ρ M r ![2 * m / 2, 2 * (2 * m), 2 * m] -
        cubicPressure pauli w ρ M r ![2 * m, 2 * m, 2 * m]) / t := by
    rw [hcardι, div_le_div_iff₀ (by positivity) ht]
    rw [hm'] at hlog
    calc _ ≤ (2 * ((k : ℝ) + 1) * h) ^ 3 *
          (cubicPressure pauli w ρ M r ![2 * m / 2, 2 * (2 * m), 2 * m] -
            cubicPressure pauli w ρ M r ![2 * m, 2 * m, 2 * m]) * t :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlog) ht.le
      _ = _ := by ring
  exact hJ.trans (add_le_add (le_refl _) hfin)

open Classical in
/-- **[QED3, prop:slab-finite-fold] at `D_i`, in the form of the hypothesis `hfold` of
`exists_mem_reflectionPositiveLaws_integral_le_of_fold`** (QED3.tex 31a47c5:2632–2638, every
`t > 0`, along the divisible sides `nᵢ → ∞`, `8 ∣ nᵢ` eventually): for the cubic chamber laws
`μC i = μ_{C(nᵢ)}` (eventually `chamberExtensionLaw w ρ M r (nᵢ/2)`), every real trigonometric
polynomial `O` in the base cell of the cells `A = (0, 0, -1)` of a width `h > 0` with `4h ∣ nᵢ`
eventually, `ε_i = |Q| Δ(nᵢ) → 0` (`|Q| = h³/2`, `tendsto_cubicPressure_untwisting`), and for every
`t > 0` and every family `μD` equal eventually to the extended tilted laws `μ_{D_i}^t`,
eventually `μC_i(O) ≤ μD_i(O) + ε_i / t` (`integral_le_integral_tilted_diagTorus_add_pressure`;
`nᵢ = 4hj`, `nᵢ/2 = 2j · h`). The hypotheses `Even h`, the cube and `8 r_O + 8 < h` of `hfold` are
not needed. -/
theorem diag_finite_fold {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμC : ∀ᶠ i in Filter.atTop, ∃ (_ : NeZero (n i / 2)),
      (μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        chamberExtensionLaw w ρ M r (n i / 2)) :
    ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ t : ℝ, 0 < t →
        ∀ μD : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          (μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
        ∀ᶠ i in Filter.atTop, ∫ F, O F ∂(μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ∫ F, O F ∂(μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) + ε i / t := by
  intro h cO O rO yO hh _ h4 hO hsupp _ _
  refine ⟨fun i ↦ (h : ℝ) ^ 3 / 2 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
    cubicPressure pauli w ρ M r ![n i, n i, n i]), ?_, fun t ht μD hμD ↦ ?_⟩
  · have h2 : Filter.Tendsto (fun m : ℕ ↦ m / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
    have hΔ : Filter.Tendsto (fun i ↦ cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
        cubicPressure pauli w ρ M r ![n i, n i, n i]) Filter.atTop (nhds 0) := by
      refine ((tendsto_cubicPressure_untwisting r w ρ M hr hw hρ).comp (h2.comp hn)).congr' ?_
      filter_upwards [h8] with i hi
      have e : 2 * (n i / 2) = n i := by omega
      simp only [Function.comp_apply, e]
    simpa using hΔ.const_mul ((h : ℝ) ^ 3 / 2)
  filter_upwards [hμD, hμC, h8, h4, hn.eventually_ge_atTop 8] with i hDi hCi h8i h4i hni
  obtain ⟨iQ, iW, hDeq⟩ := hDi
  obtain ⟨j, hj⟩ := h4i
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hj; omega
  have e1 : n i / 2 = 2 * j * h := by
    rw [hj, show 4 * h * j = 2 * (2 * j * h) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hm : n i / 2 = (2 * j - 1 + 1) * h := by rw [e1, Nat.sub_add_cancel (by omega)]
  obtain ⟨_, hCi⟩ := hCi
  have key := integral_le_integral_tilted_diagTorus_add_pressure (k := 2 * j - 1) hh hm
    (by omega) hw hρ M hr cO hO hsupp ht
  rw [hCi, hDeq]
  refine key.trans_eq ?_
  have e2 : 2 * (n i / 2) = n i := by omega
  congr 1
  rw [e2]

open Classical in
/-- **Reduction of [QED3, eq:diag-dominating-state] (lgt's `hdom`) to the coordinate link
reflection invariance of the comparison states alone** (QED3.tex 31a47c5:4119–4164 at `c₀ = 0`;
a reduction, NOT the source statement: the owed source step eq:diag-character-reflection
(:4074–4111) is the hypothesis `hrefl`): along divisible sides, for a weak limit `ν` of the cubic
chamber laws `μ_{C(nᵢ)}` (eventually `chamberExtensionLaw w ρ M r (nᵢ/2)`) invariant under the
lattice translations, every real trigonometric polynomial `O` has a law
`ν₀ ∈ reflectionPositiveLaws (1/2) θ P` with `ν(O) ≤ ν₀(O)`. The finite fold inequality
`hfold` of `exists_mem_reflectionPositiveLaws_integral_le_of_fold` is discharged by
`diag_finite_fold` (prop:slab-finite-fold at `D_i`). -/
theorem exists_mem_reflectionPositiveLaws_integral_le_of_refl {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμC : ∀ᶠ i in Filter.atTop, ∃ (_ : NeZero (n i / 2)),
      (μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        chamberExtensionLaw w ρ M r (n i / 2))
    {ν : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν : Filter.Tendsto μC Filter.atTop (nhds ν))
    (hνtr : ∀ v : Fin 3 → ℤ, MeasurePreserving (translateField v 2)
      (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν)
    (hrefl : ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (nhds 0) →
      ∀ μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted
                    fun F ↦ t k * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      ∀ ν₀, IsIteratedLimit Filter.atTop μ ν₀ → ∀ (j : Fin 3) (a : ℤ), Odd a →
        MeasurePreserving (coordinateField j a 2)
          (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν₀) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
        ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
  exact exists_mem_reflectionPositiveLaws_integral_le_of_fold hn h8 h𝒟 hw hρ M hr hν hνtr
    (diag_finite_fold hn h8 hw hρ M hr hμC) hrefl

/-- **The hypothesis `hμC` of `diag_finite_fold` and
`exists_mem_reflectionPositiveLaws_integral_le_of_refl` is satisfiable** by the cubic chamber laws
themselves, at the sides `nᵢ = 2^{i+6}` of `comparisonStateWitness` (`w = 1`, `ρ = ½`, `r = 2π`,
any `M`). -/
theorem diagFiniteFoldWitness (M : ℝ) :
    ∃ μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      ∀ᶠ i in Filter.atTop, ∃ (_ : NeZero (2 ^ (i + 6) / 2)),
        (μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          chamberExtensionLaw (fun _ ↦ (1 : ℝ)) (1 / 2) M (2 * Real.pi) (2 ^ (i + 6) / 2) := by
  have hne : ∀ i : ℕ, NeZero (2 ^ (i + 6) / 2) := fun i ↦ ⟨by
    have h64 : 64 ≤ 2 ^ (i + 6) := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (i + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩
  refine ⟨fun i ↦ haveI := hne i
    ⟨chamberExtensionLaw (fun _ ↦ (1 : ℝ)) (1 / 2) M (2 * Real.pi) (2 ^ (i + 6) / 2),
      isProbabilityMeasure_chamberExtensionLaw (by positivity) (fun _ ↦ one_ne_zero)
        (by norm_num)⟩, Filter.Eventually.of_forall fun i ↦ ⟨hne i, rfl⟩⟩

end AbelianGauge
