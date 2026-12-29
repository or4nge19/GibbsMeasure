/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroTranspose

/-!
# The weakened level-zero polymer propagators on the parameter polydisc

FBM1 prop:weakened-polymer-propagators (QED3.tex 31a47c5 l.7470–7614) at the first level `k = 0`:
the bound eq:weakened-propagator-bound of the weakened families `S_y^#(s, A) = ∑_Z s^Z S_y^#(Z, A)`
on the polydisc `|s_□| ≤ M^{α₀}`, for the right walks, the left walks (the left parametrix,
l.7498–7505) and their average. It is the input of `|Γ_0|_{1,∞} ≤ C_w c_γ` in eq:rgnl-W-bound
(l.11812–11813: "by kernel summation, using `1/48` at level zero"), `Γ_0 = S_0^{sy}`
(eq:local-level-zero-families, l.7764).

* `Matrix.weightedRowNorm_colRestrict_le_rowRestrict`: a column restriction is dominated by the
  row restriction to the rows that meet its columns.
* `levelZeroReference_col_eq`, `weightedRowNorm_colRestrict_cornerChart_levelZero_sub_le`,
  `weightedRowNorm_levelZeroLocalOperatorLeft_sub_le`: the column forms (left parametrix) of
  `levelZeroReference_row_eq`, `weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le` and
  `weightedRowNorm_levelZeroLocalOperator_sub_le`.
* `weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le_of_mem`: the rows of `F_y(A)` near the
  cutoff are within `C_V δ` of the gauge transformed zero-field operator (any row set whose
  `ℓ`-neighbourhoods lie in the enlarged cube).
* `exists_weightedRowNorm_weakenedSum_levelZeroPolymerKernelSym_le`: the right, left and
  symmetrized weakened families have `N(·) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹` for `|s_□| ≤ r`
  (the printed `32 a' M^{27 α₀} w_0(y)`).
* `exists_sum_norm_levelZeroCovariance_apply_le`: the rows of `Γ_0(s, A)` on the polydisc are at
  most `2^(n+3) r^{K_c} G₀` (the `k = 0` bound `|Γ_0|_{1,∞} ≤ C_w c_γ` of eq:rgnl-W-bound).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3 (left parametrix) and §4.1
  (prop:weakened-polymer-propagators), QED3.tex 31a47c5 l.7470–7614.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

/-- **A column restriction is dominated by a row restriction** when every entry of `M` in the
columns of `S` lies in a row of `S'`: `‖M 1_S‖_w ≤ ‖1_{S'} M‖_w`. -/
theorem Matrix.weightedRowNorm_colRestrict_le_rowRestrict {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [SeminormedAddCommGroup R] {w : m → n → ℝ≥0} {S : Finset n}
    {S' : Finset m} (M : Matrix m n R) (h : ∀ i j, j ∈ S → M i j ≠ 0 → i ∈ S') :
    weightedRowNorm w (colRestrict S M) ≤ weightedRowNorm w (rowRestrict S' M) :=
  weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun i j ↦ by
    rw [colRestrict_apply, rowRestrict_apply]
    by_cases hj : j ∈ S
    · by_cases h0 : M i j = 0
      · simp [h0]
      · simp [hj, h i j hj h0]
    · simp [hj]

namespace AffineSignedPerm

/-! ### The columns of the reference along the chart -/

section ChartCols

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {ℓ J sc : ℕ} [NeZero ℓ]
  {k : Fin (n + 1) → ZMod K}

/-- **The columns at the interior of the chamber are columns of `F_y(A)` along the chart** (the
column form of `levelZeroReference_row_eq`, for the left parametrix of FBM1 §3.3 at `k = 0`): at a
spinor over a site of the chamber whose neighbours lie in the chamber, the column of the reference
is the column of the level-zero operator of the torus along the chart. Proof: transpose
`levelZeroReference_row_eq` at the transposed data `-γ_μᵀ`, `Γᵀ`, `z⁻¹`, `φ_L⁻¹`
(`transpose_levelZeroReference`, `transpose_levelZeroDiracAt`, `transpose_blockMeanUnits`). -/
theorem levelZeroReference_col_eq {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) (hE : 2 * (ℓ * (J + 1)) ≤ N)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    {j : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s}
    (hint : ∀ ν, 1 ≤ (j.1.1 ν).val ∧ (j.1.1 ν).val + 1 < chartWidth ℓ J)
    (x : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k x j =
      ((cornerChart ℓ J sc k).toMatrix *
        levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y :
          Matrix _ _ ℂ) x (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) j) := by
  have h := levelZeroReference_row_eq (k := k) (sc := sc) (fun μ ↦ -(γ μ)ᵀ) w ρ hβ M Γᵀ bL hE
    u⁻¹ (fun v ↦ (φL v)⁻¹) y hint x
  rw [← transpose_levelZeroReference, transpose_apply, ← transpose_blockMeanUnits,
    ← transpose_levelZeroDiracAt, PEquiv.toMatrix_symm, ← transpose_mul, transpose_apply] at h
  exact h

/-- **The perturbation transported to the columns of the cutoff** (the column form of
`weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le`, for the left parametrix): on the
columns of the cutoff the reference at data `(u, φ_L)` has the columns of `D = F_y(u, φ_L)` along
the chart (`levelZeroReference_col_eq`), and short distances to those columns do not grow along
it, so for `F` of sup range `ℓ` the columns of the cutoff of `F^♯ - R_k` are bounded by those of
`F - D`. -/
theorem weightedRowNorm_colRestrict_cornerChart_levelZero_sub_le {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (hNK : sc * K = N) (hE : 2 * (ℓ * (J + 1)) ≤ N)
    (hNR : 3 * sc + 4 * ℓ + 4 * (ℓ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (ℓ * J)) {α : ℝ} (hα : 0 ≤ α)
    (F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hsupp : ∀ a e, F a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ) (k : Fin (n + 1) → ZMod K) :
    weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (colRestrict (chartRows s N ℓ J sc k)
        ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix * F *
          (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix -
            levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k)) ≤
      weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
        (colRestrict ({a | cosCubePartition sc k a.1.1 ≠ 0} : Finset _) (F -
          levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL
            y)) := by
  set D := levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y
    with hDdef
  set S := ({a | cosCubePartition sc k a.1.1 ≠ 0} :
    Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)) with hSdef
  set π := cornerChart (s := s) (N := N) ℓ J sc k with hπdef
  have hN : chartWidth ℓ J ≤ N := by have := chartWidth_add_eq ℓ J; omega
  have hβ' := fun x ↦ hβ.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single N) x
  have hDsupp : ∀ a b, D a b ≠ 0 → ZMod.torusSupDist a.1.1 b.1.1 ≤ ℓ := fun a b h ↦
    torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ M u Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ' φL bL y h
  set A := D + colRestrict S (F - D) with hAdef
  have hAF : colRestrict (chartRows s N ℓ J sc k) (π.toMatrix * F * π.symm.toMatrix -
      levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k) = colRestrict (chartRows s N ℓ J sc k)
        (π.toMatrix * A * π.symm.toMatrix - levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k) := by
    ext x z
    rw [colRestrict_apply, colRestrict_apply]
    split_ifs with hz
    · have hza : π z = some (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z) :=
        chartPEquiv_apply_of_mem (mem_chartRows.1 hz).1
      have hzS : chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z ∈ S :=
        Finset.mem_filter.2 ⟨mem_univ _, (mem_chartRows.1 hz).2⟩
      rw [Matrix.sub_apply, Matrix.sub_apply,
        PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right π F x hza,
        PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right π A x hza, Matrix.mul_apply,
        Matrix.mul_apply]
      have hFA : ∀ c, F c (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z) =
          A c (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z) := fun c ↦ by
        rw [hAdef, Matrix.add_apply, colRestrict_apply,
          ite_eq_left_of_eq_true _ _ (eq_true hzS), Matrix.sub_apply, add_sub_cancel]
      simp only [hFA]
    · rfl
  rw [hAF, show colRestrict S (F - D) = A - D from (add_sub_cancel_left _ _).symm]
  refine weightedRowNorm_colRestrict_transport_sub_le π A D _
    (fun z hz ↦ ⟨chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z,
      chartPEquiv_apply_of_mem (mem_chartRows.1 hz).1, fun x ↦ ?_⟩)
    fun x z hz a b hxa hzb hne ↦ ?_
  · rw [mem_chartRows] at hz
    exact levelZeroReference_col_eq γ w ρ hβ M Γ bL hE u φL y
      (interior_of_deep (R := 0) (k := k) (by omega)
        (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hz.1 hz.2)) x
  rw [mem_chartRows] at hz
  obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hxa
  obtain ⟨hzW, rfl⟩ := chartPEquiv_eq_some_iff.1 hzb
  have hrange : ZMod.torusSupDist (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z).1.1
      (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x).1.1 ≤ ℓ := by
    rw [ZMod.torusSupDist_comm]
    by_cases hF0 : F (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x)
        (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z) = 0
    · refine hDsupp _ _ fun h0 ↦ hne ?_
      rw [hAdef, Matrix.sub_apply, Matrix.add_apply, colRestrict_apply, Matrix.sub_apply, hF0, h0]
      simp
    · exact hsupp _ _ hF0
  rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp, torusDist_comm x.1.1,
    torusDist_comm (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x).1.1]
  exact mul_le_mul_of_nonneg_left (torusDist_le_torusDist_chartSite (ZMod.torusCast_single N)
    (R := ℓ) hwin hN (by omega) (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hz.1 hz.2) hxW
    hrange) hα

/-- **The left local operator is near the reference of a pure gauge** (the perturbation bound of
the level-zero left parametrix, FBM1 §3.3 and §4.1 at `k = 0`, QED3.tex 31a47c5 l.7498–7505; the
column form of `weightedRowNorm_levelZeroLocalOperator_sub_le`): if the columns of `F_y(A)` under
the cutoff are within `v` of those of `diag(g)* F_y(0) diag(g)` and the data are within `δ` of the
pure gauge `g` on the enlarged cube, with `e^α δ |s| c_w + b_L e^{α (n + 1) ℓ} 2δ ≤ v`, then the
left local operator `R_k + (F^♯ - R_k) 1_{S_k}` is within `2 v` of the reference of the pure gauge
(a column split adds the two row sums, `Matrix.weightedRowNorm_localOfRefCol_sub_le`). -/
theorem weightedRowNorm_levelZeroLocalOperatorLeft_sub_le {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (M : ℝ) (Γ : Matrix s s ℂ)
    {bL : ℝ} (hbL : 0 ≤ bL) (y : ℝ) (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hJ₁ : ℓ * J ≤ sc + ℓ * (sc / 2 / ℓ)) (hJ₂ : ℓ * (sc / 2 / ℓ) + ℓ * (J + 1) ≤ 2 * sc)
    (hE : 2 * (ℓ * (J + 1)) ≤ N) (hNR : 3 * sc + 4 * ℓ + 4 * (ℓ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (ℓ * J))
    {α : ℝ} (hα : 0 ≤ α) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g v.1) * g v'.1‖ ≤ 2 * δ) {v : ℝ≥0}
    (hcol : weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (colRestrict (univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          cosCubePartition sc k a.1.1 ≠ 0)
        (levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y -
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g a.1.1 : ℂ))) ≤ v)
    (hv : Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
      bL * (Real.exp (α * ((n + 1) * ℓ)) * (2 * δ)) ≤ v) :
    weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (levelZeroLocalOperatorLeft γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc u φL y k -
        levelZeroReference γ w ρ ℓ M Γ bL J sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ))
          (fun v ↦ Circle.toUnits (g v.1)) y k) ≤ v + v := by
  have hℓ0 : 0 < ℓ := NeZero.pos ℓ
  have hβ' := fun x ↦ hβ.exists_photonCube hℓ0 (ZMod.torusCast_single N) x
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide J dvd_rfl : ℓ ∣ chartSide ℓ J)
  have hβa' := fun x ↦ hβa.exists_photonCube hℓ0 (ZMod.torusCast_single (chartSide ℓ J)) x
  refine weightedRowNorm_localOfRefCol_sub_le ?_ ?_
  · have hD : levelZeroDiracAt (ZMod.torusCast N) γ w ρ M
        (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) Γ
        (blockMeanUnits (fun v ↦ β v.1) fun v ↦ Circle.toUnits (g v.1)) bL y =
        (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g a.1.1 : ℂ) := by
      have h := levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast N) γ w ρ M
        (fun v ↦ β v.1) (fun _ ↦ 1) g Γ 1 bL y
      rw [levelZeroDiracAt_one, ← blockMean_one] at h
      rw [← h]
      congr 2
      · funext b
        simp
      · funext v
        simp
    have hF : ∀ a e, levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ
        (blockMeanUnits (fun v ↦ β v.1) φL) bL y a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ :=
      fun a e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ M u Γ
        (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ' φL bL y h
    refine (weightedRowNorm_colRestrict_cornerChart_levelZero_sub_le γ w ρ hβ M Γ bL
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) (fun v ↦ Circle.toUnits (g v.1)) y
      hNK hE hNR hwin hα _ hF k).trans ?_
    rw [hD]
    exact hcol
  · have hω'K : ∀ a a' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s,
        (fun ν ↦ (a.1.1 ν).val / ℓ) = (fun ν ↦ (a'.1.1 ν).val / ℓ) → (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ Real.exp (α * ((n + 1) * ℓ)) := fun a a' h ↦ by
      rw [coe_expWeight, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (torusDist_le_of_block_eq (ZMod.torusCast_single _) hβa' h) hα
    rw [← NNReal.coe_le_coe]
    exact (weightedRowNorm_levelZeroReference_sub_le γ w ρ hβ hγ hγγ M Γ hbL y hNK hdvd hJ₁ hJ₂ hE
      hα
      (Real.exp_pos _).le hω'K hδ u φL g hu hφL).trans hv

end ChartCols

section WalkSpec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The rows of `F_y(A)` near the cutoff are near the gauge transformed zero-field operator**
(the form of `weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le` for any set `S` of rows whose
`ℓ`-neighbourhoods lie in the enlarged cube of the corner `k`; the column-restricted perturbation
of the left parametrix reads the rows within `ℓ` of the cutoff, `FBM1` §3.3 left parametrix at
`k = 0`): the rows in `S` of `F_y(A) - diag(g_k)* F_y(0) diag(g_k)` are at most `C_V δ`. -/
theorem weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le_of_mem {N K : ℕ} [NeZero N]
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (Mm : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (ℓ : ℕ) [NeZero ℓ] {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβT : IsTorusBlocks ℓ β) (Γ : Matrix s s ℂ) {bL : ℝ}
    (hbL : 0 < bL) (y : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    {sc : ℕ}
    (hu : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField (ZMod.torusCast N) (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField (ZMod.torusCast N) (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ)
    (k : Fin (n + 1) → ZMod K)
    (S : Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
    (hS : ∀ a ∈ S, ∀ x, ZMod.torusSupDist a.1.1 x ≤ ℓ → x ∈ cubeSites sc K (cubeNeighbours k)) :
    weightedRowNorm (expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (rowRestrict S
        (levelZeroDiracAt (ZMod.torusCast N) γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y -
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g k a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g k a.1.1 : ℂ))) ≤
      ((Real.exp α * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (Real.exp (α * ((n + 1) * ℓ)) * 2)) * δ).toNNReal := by
  classical
  set p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N) := ZMod.torusCast N with hpdef
  have hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1 := ZMod.torusCast_single N
  have hβ := fun x ↦ hβT.exists_photonCube (NeZero.pos ℓ) hp x
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  set CV : ℝ := Real.exp α * (Fintype.card s * cw) + bL * (K₀ * 2) with hCVdef
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y with hFdef
  set Dk := (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (g k a.1.1 : ℂ))ᴴ *
    levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ) with hDkdef
  -- the data relative to the pure gauge, localized to the enlarged cube
  set v' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ := fun b ↦
    if (linkEquiv.symm b).1 ∈ cubeSites sc K (cubeNeighbours k) then
      u b * ((gaugeLinkField p (g k) b : Circle) : ℂ)⁻¹ else 1 with hv'def
  set ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ := fun v ↦
    if ∀ v'' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v''.1 = β v.1 →
      v''.1 ∈ cubeSites sc K (cubeNeighbours k) then
      φL v * (Circle.toUnits (g k v.1))⁻¹ else 1 with hψdef
  -- the rows of `F` agree with those of the localized data under the cutoff
  have hrow : ∀ a b, a ∈ S → F a b = levelZeroDiracAt p γ w ρ Mm
      (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y a b := by
    intro a b ha
    have hWx : a.1.1 ∈ cubeSites sc K (cubeNeighbours k) :=
      hS a ha _ (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
    have hWe : ∀ μ, (a.1.1 - p (Pi.single μ 1)) ∈ cubeSites sc K (cubeNeighbours k) := fun μ ↦
      hS a ha _ (by
        rw [hp]
        exact (torusSupDist_sub_single_le a.1.1 μ).trans
          (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)))
    have hWβ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → v.1 ∈ cubeSites sc K (cubeNeighbours k) := fun v hv ↦
      hS a ha _
        (ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp hβ hv.symm ν).le)
    have hlink : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) =
        (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) (linkEquiv (x, μ)) := fun x μ hx ↦ by
      simp only [hv'def, Pi.mul_apply, Equiv.symm_apply_apply, hx, ↓reduceIte,
        inv_mul_cancel_right₀ (Circle.coe_ne_zero _)]
    have hph : ∀ i, bondPhaseC p u a.1 i =
        bondPhaseC p (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) a.1 i := fun i ↦ by
      unfold bondPhaseC
      split_ifs
      · exact hlink _ _ hWx
      · rw [hlink _ _ (hWe _)]
      · rfl
    have hφ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → φL v = ψ v * Circle.toUnits (g k v.1) := fun v hv ↦ by
      have hin : ∀ v'' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v''.1 = β v.1 →
          v''.1 ∈ cubeSites sc K (cubeNeighbours k) := fun v'' hv'' ↦ hWβ v'' (hv''.trans hv)
      simp only [hψdef, ite_eq_left_of_eq_true _ _ (eq_true hin), inv_mul_cancel_right]
    simp only [hFdef, levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply]
    rw [chamberDiracC_row_congr p γ w ρ Mm a hph b,
      blockMeanUnits_row_congr (fun v ↦ β v.1) a hφ b]
  change weightedRowNorm ω (rowRestrict S (F - Dk)) ≤ (CV * δ).toNNReal
  have hLk : levelZeroDiracAt p γ w ρ Mm (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y =
      (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ))ᴴ *
        levelZeroDiracAt p γ w ρ Mm v' Γ (blockMeanUnits (fun v ↦ β v.1) ψ) bL y *
        diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (g k a.1.1 : ℂ) :=
    levelZeroDiracAt_mul_gaugeLinkField p γ w ρ Mm (fun v ↦ β v.1) v' (g k) Γ ψ bL y
  have hv' : ∀ e, ‖v' e - 1‖ ≤ δ ∧ ‖(v' e)⁻¹ - 1‖ ≤ δ := fun e ↦ by
    simp only [hv'def]
    split_ifs with he
    · have h := hu k (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
      exact ⟨(norm_mul_inv_coe_sub_one _ _).trans_le h.1,
        (norm_inv_mul_inv_coe_sub_one _ _).trans_le h.2⟩
    · simpa using hδ
  have hψ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v' - 1‖ ≤ 2 * δ := fun v v'' hvv ↦ by
    by_cases hin : ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β w'.1 = β v.1 →
        w'.1 ∈ cubeSites sc K (cubeNeighbours k)
    · have hin' : ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β w'.1 = β v''.1 →
          w'.1 ∈ cubeSites sc K (cubeNeighbours k) := fun w' h ↦ hin w' (h.trans hvv.symm)
      simp only [hψdef, ite_eq_left_of_eq_true _ _ (eq_true hin),
        ite_eq_left_of_eq_true _ _ (eq_true hin')]
      rw [norm_inv_mul_sub_one_of_mul_toUnits_inv]
      exact hφL k v v'' hvv (hin v rfl) (hin v'' hvv.symm)
    · have hin' : ¬ ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
          β w'.1 = β v''.1 → w'.1 ∈ cubeSites sc K (cubeNeighbours k) :=
        fun h ↦ hin fun w' hw' ↦ h w' (hw'.trans hvv)
      simp only [hψdef, ite_eq_right_of_eq_false _ _ (eq_false hin),
        ite_eq_right_of_eq_false _ _ (eq_false hin'), inv_one, Units.val_one, mul_one, sub_self,
        norm_zero]
      positivity
  have hclose := coe_weightedRowNorm_levelZeroDiracAt_sub_le hp hγ hγγ w ρ Mm hα0 β Γ hbL.le y
    hδ hv' hψ hK₀0 hωK
  have hre : rowRestrict S (F - Dk) = rowRestrict S
      (levelZeroDiracAt p γ w ρ Mm (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
        (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y - Dk) := by
    ext a b
    simp only [rowRestrict_apply, Matrix.sub_apply]
    split_ifs with ha
    · rw [hrow a b ha]
    · rfl
  rw [hre, Real.le_toNNReal_iff_coe_le (by positivity)]
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun a b ↦ by
    simp only [rowRestrict_apply]
    split_ifs
    · exact le_rfl
    · simp)) ?_
  rw [hLk]
  simp only [hDkdef]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, weightedRowNorm_conj_diagonal
    (fun a ↦ Circle.norm_coe _)]
  refine hclose.trans (le_of_eq ?_)
  rw [hCVdef]
  ring

/-- **FBM1 (weakened-propagator-bound) at `k = 0`** (QED3.tex 31a47c5
prop:weakened-polymer-propagators, eq:weakened-propagator-bound l.7527–7528, for the three
families `#` of eq:weakened-walk-definitions l.7506–7512: right `S_y(s, A)`, left `S'_y(s, A)` and
their average `S_y^{sy}(s, A)`; proof l.7546–7549 and l.7554–7555): at the constants `G₀`, `α`,
`C_V`, `C_C` and under the hypotheses of `exists_levelZeroPolymerKernel_spec` (with this `C_V`),
for every parameter `t` in the polydisc `|t_□| ≤ r` and every `y`, the weakened sums
`∑_Z t^Z S^#_{0,y}(Z)` of the level-zero right, left and symmetrized polymer propagators have
`N(·) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹` in the row norm weighted by `e^{α d}`: the printed
`32 a' M^{27 α₀} w_0(y)` at `n = 2`, `r = M^{α₀}`, `K_c = 27`, `a' = G₀`. Proof as printed: a
walk of length `j` carries `|t^{X_ω}| ≤ r^{K_c (j + 1)}`
(`Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`,
`Matrix.weightedRowNorm_weakenedSum_polymerKernelLeft_le`), and the defect majorants of the right
and of the left level-zero parametrix are at most `1 / (2 r^{K_c})` under
`2^(n+3) r^{K_c} C_C G₀ ≤ s_c` (eq:weakened-walk-contraction, l.7516–7520). The left local
operators `R_k + (F^♯ - R_k) 1_{S_k}` are within `2 C_V' δ` of the references of the pure gauges
(`weightedRowNorm_levelZeroLocalOperatorLeft_sub_le`), `C_V' = C_V / 2` the constant of the right
ones, whence `C_V δ G₀ ≤ 1/2` here. -/
theorem exists_weightedRowNorm_weakenedSum_levelZeroPolymerKernelSym_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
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
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ y : ℝ, ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) →
      (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (fun Z ↦ levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL
            sc u φL X' Z y) t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ ∧
      (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (fun Z ↦ levelZeroPolymerKernelLeft γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL
            sc u φL X' Z y) t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ ∧
      (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (fun Z ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL
            sc u φL X' Z y) t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ := by
  obtain ⟨G₀, hG₀, α, hα, hinv⟩ := exists_weightedRowNorm_levelZeroDirac_inv_le.{_, 0} γ w ρ hγ hγγ
    hρ hw0 ℓ hbL
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set CVr : ℝ := Real.exp α * (Fintype.card s * cw) + bL * (K₀ * 2) with hCVrdef
  set CV : ℝ := 2 * CVr with hCVdef
  set CC : ℝ := Real.pi * (Real.exp α * c * (Fintype.card s * cw) +
    bL * (c * (((n + 1) * ℓ) * K₀))) with hCCdef
  refine ⟨G₀, hG₀, α, hα, CV, by positivity, CC, by positivity, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp
    β hβT m hm sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcφ
    hsmall y t ht ↦ ?_⟩
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  set p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N) := ZMod.torusCast N with hpdef
  have hℓ0 : 0 < ℓ := NeZero.pos ℓ
  have hβ := fun x ↦ hβT.exists_photonCube hℓ0 hp x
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
  have hsc0 : 0 < sc := by omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  have hR4 : 4 * (ℓ : ℝ) ≤ sc := by exact_mod_cast hsc.le
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y with hFdef
  set Dk := fun k : Fin (n + 1) → ZMod K ↦
    (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (g k a.1.1 : ℂ))ᴴ *
    levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ) with hDkdef
  set π := fun k : Fin (n + 1) → ZMod K ↦
    cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k with hπdef
  set Sa := fun k : Fin (n + 1) → ZMod K ↦ chartRows s N ℓ (3 * (sc / ℓ) / 2) sc k with hSadef
  set ω' := expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k :=
    expWeight_le_mul hα0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ f k a ≠ 0
    with hSkdef
  -- the references on the auxiliary tori
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide (3 * (sc / ℓ) / 2) dvd_rfl : ℓ ∣ chartSide ℓ (3 * (sc / ℓ) / 2))
  obtain ⟨hU0, hN0⟩ := hinv Γ hΓ hΓΓ hanti (chartSide ℓ (3 * (sc / ℓ) / 2)) (ZMod.torusCast _)
    (ZMod.torusCast_single _) (fun y ν ↦ (y ν).val / ℓ)
    (fun x ↦ hβa.exists_photonCube hℓ0 (ZMod.torusCast_single _) x) m hm y
  have hG0 : 0 ≤ G₀ * (1 + |y|)⁻¹ := by positivity
  have hBU : ∀ k, IsUnit (levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
        (fun v ↦ Circle.toUnits (g k v.1)) y k) := fun k ↦ by
    rw [levelZeroReference_gaugeLinkField]
    exact (isUnit_conj_diagonal_iff (fun x : (Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
      SignedPerm (Fin (n + 1)) ↦ g k (chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k
          (chartFold ℓ (3 * (sc / ℓ) / 2) x.1)))
        _).2 hU0
  have hBG : ∀ k, weightedRowNorm ω' (Ring.inverse
      (levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
        (fun v ↦ Circle.toUnits (g k v.1)) y k)) ≤
        (G₀ * (1 + |y|)⁻¹).toNNReal := fun k ↦ by
      rw [levelZeroReference_gaugeLinkField, ← nonsing_inv_eq_ringInverse,
        inv_conj_diagonal (fun x : (Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
          SignedPerm (Fin (n + 1)) ↦
            g k (chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k
                (chartFold ℓ (3 * (sc / ℓ) / 2) x.1))),
        weightedRowNorm_conj_diagonal (fun a ↦ Circle.norm_coe _), nonsing_inv_eq_ringInverse]
      exact (Real.le_toNNReal_iff_coe_le hG0).2 hN0
  -- the weight on the blocks
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  -- the row-restricted perturbations
  have hVD : ∀ k, weightedRowNorm ω (rowRestrict (Sk k) (F - Dk k)) ≤ (CVr * δ).toNNReal :=
    weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le γ w ρ hγ hγγ Mm hα0 ℓ hβT Γ hbL y u φL g
      hδ hsc0 hNK hsc hu hφL
  have hvG4 : (CVr * δ).toNNReal * (G₀ * (1 + |y|)⁻¹).toNNReal ≤ 1 / 4 := by
    rw [← Real.toNNReal_mul (by positivity), ← Real.toNNReal_one, ← Real.toNNReal_ofNat 4,
      ← Real.toNNReal_div zero_le_one]
    refine Real.toNNReal_le_toNNReal ?_
    have hy1 : (1 + |y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg y])
    have h0 : 0 ≤ CVr * δ * G₀ := by positivity
    have h2 : CV * δ * G₀ = 2 * (CVr * δ * G₀) := by rw [hCVdef]; ring
    calc CVr * δ * (G₀ * (1 + |y|)⁻¹) ≤ CVr * δ * (G₀ * 1) := by
          gcongr
      _ = CVr * δ * G₀ := by ring
      _ ≤ 1 / 4 := by linarith
  have hvG : (CVr * δ).toNNReal * (G₀ * (1 + |y|)⁻¹).toNNReal ≤ 1 / 2 :=
    hvG4.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  -- the commutators
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal := fun k ↦
    weightedRowNorm_lie_cutoffDiagonal_levelZeroDiracAt_le γ w ρ hp hγ hγγ Mm hα0 ℓ hβT Γ hbL y
      u φL hcu hcφ hsc0 k
  -- the range of `F`
  have hsupp : ∀ a e, F a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ := fun a e hae ↦
    torusSupDist_le_of_levelZeroDiracAt_ne_zero hp γ w ρ Mm u Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ φL bL y hae
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        ZMod.torusSupDist a.1.1 y ≤ ℓ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNP : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F a e = 0
    · simp [hae]
    · have h1 : f k a = 0 := hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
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
  -- the charts
  have hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ Sa k, π k x = some a := fun k a ha ↦
    exists_mem_chartRows_cornerChart_eq_some hNK
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
      (R := 0) (window_three_mul_div_two hdvd hodd (R := 0)
        (by have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega)) ha
  have hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y :=
    fun k x y a b hx hy ↦ expWeight_le_of_cornerChart hα0 hx hy
  -- the local operators are within `C_V δ` of the references of the pure gauges
  have hV : ∀ k, weightedRowNorm ω'
      (levelZeroLocalOperator γ w ρ p β ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k -
        levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
            (fun v ↦ Circle.toUnits (g k v.1)) y k) ≤
        (CVr * δ).toNNReal := fun k ↦
    weightedRowNorm_levelZeroLocalOperator_sub_le γ w ρ hβT hγ hγγ Mm Γ hbL.le y hNK hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
      (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega)
      (by
        have := window_three_mul_div_two hdvd hodd (R := 0)
          (by have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega)
        omega) hα0 u φL (g k) hδ
      (hu k) (hφL k) (hVD k)
      (le_of_eq_of_le (by rw [hCVrdef, hK₀def, hcwdef]; ring) (Real.le_coe_toNNReal _))
  obtain ⟨-, -, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F π hπ
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) Sa hS
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
        (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
      (fun v ↦ Circle.toUnits (g k v.1)) y k) hBU hBG hV hvG hc hNP hNT
  -- the left parametrix: the columns of `F` under the cutoffs
  have hDsupp : ∀ k a e, Dk k a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ := fun k a e h ↦ by
    refine torusSupDist_le_of_levelZeroDiracAt_ne_zero hp γ w ρ Mm (fun _ ↦ 1) Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ 1 bL y ?_
    rw [levelZeroDiracAt_one, ← blockMean_one]
    intro h0
    have h0' : levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y a e =
        0 := h0
    refine h ?_
    simp only [hDkdef, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      h0', mul_zero, zero_mul]
  have hcol : ∀ k, weightedRowNorm ω (colRestrict (Sk k) (F - Dk k)) ≤ (CVr * δ).toNNReal := by
    intro k
    refine (Matrix.weightedRowNorm_colRestrict_le_rowRestrict (S' := univ.filter fun a :
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          ∃ x, cosCubePartition sc k x ≠ 0 ∧ ZMod.torusSupDist a.1.1 x ≤ ℓ) _
      fun a e he hne ↦ ?_).trans ?_
    · refine Finset.mem_filter.2 ⟨mem_univ _, e.1.1, (Finset.mem_filter.1 he).2, ?_⟩
      by_cases hF0 : F a e = 0
      · refine hDsupp k a e fun h0 ↦ hne ?_
        rw [Matrix.sub_apply, hF0, h0, sub_zero]
      · exact hsupp a e hF0
    · refine weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le_of_mem γ w ρ hγ hγγ Mm hα0 ℓ hβT
        Γ hbL y u φL g hδ hu hφL k _ fun a ha x hx ↦ ?_
      obtain ⟨x₀, hx₀, hax₀⟩ := (Finset.mem_filter.1 ha).2
      have h1 := ZMod.torusSupDist_triangle x₀ a.1.1 x
      have h2 := ZMod.torusSupDist_comm x₀ a.1.1
      exact mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0 hx₀ (R := 2 * ℓ) (by omega)
        (by omega)
  have hVL : ∀ k, weightedRowNorm ω'
      (levelZeroLocalOperatorLeft γ w ρ p β ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k -
        levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
            (fun v ↦ Circle.toUnits (g k v.1)) y k) ≤
        (CVr * δ).toNNReal + (CVr * δ).toNNReal := fun k ↦
    weightedRowNorm_levelZeroLocalOperatorLeft_sub_le γ w ρ hβT hγ hγγ Mm Γ hbL.le y hNK hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
      (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega)
      (by
        have := window_three_mul_div_two hdvd hodd (R := 0)
          (by have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega)
        omega) hα0 u φL (g k) hδ
      (hu k) (hφL k) (hcol k)
      (le_of_eq_of_le (by rw [hCVrdef, hK₀def, hcwdef]; ring) (Real.le_coe_toNNReal _))
  have hcL : ∀ k, weightedRowNorm ω ⁅F, cutoffDiagonal (f k)⁆ ≤ (CC / sc).toNNReal := fun k ↦ by
    have e : ⁅F, cutoffDiagonal (f k)⁆ = -⁅cutoffDiagonal (f k), F⁆ := by
      rw [Ring.lie_def, Ring.lie_def, neg_sub]
    rw [e, weightedRowNorm_neg]
    exact hc k
  have hvGL : ((CVr * δ).toNNReal + (CVr * δ).toNNReal) * (G₀ * (1 + |y|)⁻¹).toNNReal ≤
      1 / 2 := by
    rw [add_mul]
    calc _ ≤ (1 / 4 : ℝ≥0) + 1 / 4 := add_le_add hvG4 hvG4
      _ = 1 / 2 := by rw [← NNReal.coe_inj]; push_cast; norm_num
  obtain ⟨-, -, hPmL, hTmL⟩ := parametrixLeft_of_localOfRefCol_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F π hπ
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) Sa hS
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
        (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
      (fun v ↦ Circle.toUnits (g k v.1)) y k) hBU hBG hVL hvGL hcL hNP
  -- the weakened sums (FBM1 (weakened-propagator-bound))
  have hpq : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc).toNNReal *
      (2 * (G₀ * (1 + |y|)⁻¹).toNNReal))) < 1 := hrq'.trans_lt (by norm_num)
  have hs : ∀ a, ‖t a‖₊ ≤ r.toNNReal := fun a ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hr0]
    exact ht a
  have hP1 : weightedRowNorm ω (∑ k : Fin (n + 1) → ZMod K, ((1 : Matrix (((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
        levelZeroPiece γ w ρ p β ℓ Mm Γ bL sc u φL y k).map (‖·‖)) ≤
      (2 ^ (n + 1) : ℕ) * (2 * (G₀ * (1 + |y|)⁻¹).toNNReal) := by
    simp only [Matrix.one_mul]
    exact hPm
  have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω0 hωm hsuppω 1 _ _ hP1 hTm hr' hpq hs
  have hNL := weightedRowNorm_weakenedSum_polymerKernelLeft_le hω0 hωm hsuppω _ _ hPmL hTmL hr'
    hpq hs
  have hweak : ∀ X : ℝ≥0, X ≤ r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) *
      (2 * (G₀ * (1 + |y|)⁻¹).toNNReal)) / (1 - r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) *
        ((CC / sc).toNNReal * (2 * (G₀ * (1 + |y|)⁻¹).toNNReal)))) →
      (X : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ := fun X hX ↦ by
    have hden : (1 : ℝ) / 2 ≤ ((1 - r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc).toNNReal *
        (2 * (G₀ * (1 + |y|)⁻¹).toNNReal))) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq'
      push_cast at this ⊢
      linarith
    refine (NNReal.coe_le_coe.2 hX).trans ?_
    rw [NNReal.coe_div, div_le_iff₀ (by linarith)]
    have hnum : ((r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * (2 * (G₀ * (1 + |y|)⁻¹).toNNReal)) :
        ℝ≥0) : ℝ) = 2 ^ (n + 2) * r ^ Kc * (G₀ * (1 + |y|)⁻¹) := by
      push_cast
      rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ hG0]
      ring
    rw [hnum]
    calc (2 : ℝ) ^ (n + 2) * r ^ Kc * (G₀ * (1 + |y|)⁻¹) =
          2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hR : (weightedRowNorm ω (weakenedSum (fun Z ↦ levelZeroPolymerKernel γ w ρ p β ℓ Mm Γ bL sc
      u φL X' Z y) t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ := hweak _ hN
  have hL : (weightedRowNorm ω (weakenedSum (fun Z ↦ levelZeroPolymerKernelLeft γ w ρ p β ℓ Mm Γ bL
      sc u φL X' Z y) t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ := hweak _ hNL
  refine ⟨hR, hL, ?_⟩
  have hsym : weakenedSum (fun Z ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ Mm Γ bL sc u φL X' Z y) t =
      (1 / 2 : ℂ) • (weakenedSum (fun Z ↦ levelZeroPolymerKernel γ w ρ p β ℓ Mm Γ bL sc u φL X' Z
        y) t + weakenedSum (fun Z ↦ levelZeroPolymerKernelLeft γ w ρ p β ℓ Mm Γ bL sc u φL X' Z
          y) t) := by
    rw [show (fun Z ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ Mm Γ bL sc u φL X' Z y) = fun Z ↦
      (1 / 2 : ℂ) • (levelZeroPolymerKernel γ w ρ p β ℓ Mm Γ bL sc u φL X' Z y +
        levelZeroPolymerKernelLeft γ w ρ p β ℓ Mm Γ bL sc u φL X' Z y) from rfl,
      weakenedSum_smul, weakenedSum_add]
  rw [hsym]
  refine (NNReal.coe_le_coe.2 ((weightedRowNorm_smul_le _ _ _).trans
    (mul_le_mul_of_nonneg_left weightedRowNorm_add_le zero_le))).trans ?_
  push_cast
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith

/-- **The rows of the level-zero covariance on the parameter polydisc** (the bound
`|Γ_0|_{1,∞} ≤ C_w c_γ` in the proof of eq:rgnl-W-bound at `k = 0`, QED3.tex 31a47c5
l.11812–11813: "by kernel summation, using `1/48` at level zero"; prop:coarse-local-family-bounds,
l.7849–7851: "at level zero the normalized kernel of `Γ_0(s, A)` is bounded by
`32 a' M^{27 α₀} e^{-γ d(c, c')}`"): at the constants and under the hypotheses of
`exists_weightedRowNorm_weakenedSum_levelZeroPolymerKernelSym_le`, for every parameter `t` with
`|t_□| ≤ r`, every row of `Γ_0(t) = S_0^{sy}(t)` (`levelZeroCovariance`, the matrix on the
chamber spinors, where the point evaluation normalisation `48` cancels the chamber measure `1/48`)
has `∑_{x'} |Γ_0(t)(x, x')| ≤ 2^(n+3) r^{K_c} G₀`. The identification with the printed
constants: `C_w c_γ` is `2^(n+3) r^{K_c} G₀` (`32 a' M^{27 α₀}` at `n = 2`, `r = M^{α₀}`,
`K_c = 27`, `a' = G₀`); the kernel summation `c_γ` is contained in the `e^{α d}`-weighted row norm,
whose weights are at least one. -/
theorem exists_sum_norm_levelZeroCovariance_apply_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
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
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x,
        ∑ x', ‖levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' t x x'‖ ≤
          2 ^ (n + 3) * r ^ Kc * G₀ := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, H⟩ :=
    exists_weightedRowNorm_weakenedSum_levelZeroPolymerKernelSym_le γ w ρ hn hγ hγγ hρ hw0 ℓ hbL hc
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβT m hm sc K _
    hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcφ hsmall t ht x ↦ ?_⟩
  have h := (H Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u
    φL g δ hδ hu hφL hcu hcφ hsmall 0 t ht).2.2
  rw [abs_zero, add_zero, inv_one, mul_one] at h
  set A := weakenedSum (fun Z ↦ levelZeroPolymerKernelSym γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL
    sc u φL X' Z 0) t with hA
  set ω := expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    torusDist x.1.1 x'.1.1) with hωdef
  have hrow : ∑ x', (ω x x' : ℝ) * ‖A x x'‖ ≤ (weightedRowNorm ω A : ℝ) := by
    have h' := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := ω) (A := A) x)
    push_cast at h'
    exact h'
  have hw1 : ∀ x', 1 ≤ (ω x x' : ℝ) := fun x' ↦ by
    have hd : 0 ≤ torusDist x.1.1 x'.1.1 := by unfold torusDist; positivity
    exact_mod_cast one_le_expWeight hα.le hd
  calc ∑ x', ‖levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' t x x'‖
      = ∑ x', ‖A x x'‖ := rfl
    _ ≤ ∑ x', (ω x x' : ℝ) * ‖A x x'‖ :=
        sum_le_sum fun x' _ ↦ le_mul_of_one_le_left (norm_nonneg _) (hw1 x')
    _ ≤ _ := hrow.trans h

end WalkSpec

end AffineSignedPerm
