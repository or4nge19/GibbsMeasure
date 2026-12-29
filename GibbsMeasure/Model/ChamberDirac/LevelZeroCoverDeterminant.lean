/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroVolumeData
public import GibbsMeasure.Model.ChamberDirac.CoverChart
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourComparison

/-!
# The level-zero local determinant of a covering polymer does not depend on the volume

The level-zero determinant entry of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (at zero
the full chamber operator `F_0` with its `L`-block penalty is an identical finite formula on the
lift, l.13212–13215; the traces `Tr[F_0 S_{0,y}(X,B)]` and `Tr[γ_5 S_{0,y}(X,B)]` use only `X`,
l.13233–13243). For a covering polymer `X ⊆ ℤ^(n+1)` of cubes of side `sc`, of spread at most
`K_i - 2` on two tori of sides `sc K_i`, the level-zero local determinant terms `Ẽ₀(pr_i X, C_i)` at
FBM1's data (the link fields `e^{i q C}`, the phases `e^{i q τ C}` of the `ℓ`-blocks, aligned
blocks of side `ℓ`) agree whenever the two connections agree on the links based in the cube
neighbourhood of `X` (the sites over the cubes within one of `X`). No injectivity of the
reductions on that neighbourhood is assumed.

* `coverSpinor_eq_chartIndex_iff_of_mem`: the chart compatibility of the covering spinors at the
  chart of any cube of `X` (`coverSpinor_eq_chartIndex_iff_coverCornerEquiv` is the case of the
  corners).
* `exists_chartIndex_eq_of_torusSupDist_le`: a covering spinor and every chamber spinor within `R`
  of it lie over the window of the chart of its cube, once `⌊sc/2⌋ + R ≤ a J`.
* `submatrix_coverSpinor_eq_of_chartIndex`: two matrices of sup range `R` whose entries agree
  along the charts of the cubes of `X` have equal restrictions to the covering spinors;
  `submatrix_one_kronecker_coverSpinor`: so do the two matrices `1 ⊗ Γ` (injectivity).
* `apply_linkEquiv_chartSite_eq_of_cover`, `expPhaseC_nestedPhaseMap_torusCast_eq`,
  `expPhaseC_nestedPhaseMap_chartSite_eq_of_cover`: along the chart of a cube of `X` both chart
  sites are reductions of one covering site of the cube neighbourhood
  (`chartSite_eq_torusCast_of_cast`), and so is its `ℓ`-block; the link fields and the phases of
  the two tori agree there (`complexExtend_nestedContourSumₗ_eq_of_eq_on_block`).
* `localDeterminantZero_levelZero_eq_of_cubeChart`: the comparison for link fields and phases
  agreeing along the charts of the cubes of `X`
  (`localDeterminantZero_levelZeroPolymerKernel_eq_of_chart` at the covering pair of
  `Model/ChamberDirac/CoverChart`; `F_0` is the level-zero operator at `y = 0`).
* **`localDeterminantZero_levelZero_eq_of_cover`**: the comparison at FBM1's data, for
  connections agreeing on the cube neighbourhood.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell
open scoped Kronecker

namespace AffineSignedPerm

section Geometry

variable {n : ℕ}

/-- A site at offset `e`, `-s ≤ e < 2 s`, from the corner `s c` of a cube lies in a cube within
one of `c`. -/
theorem abs_ediv_sub_le_one_of_mem_Ico {sc : ℕ} (hs : 0 < sc) (c e : ℤ) (h₁ : -(sc : ℤ) ≤ e)
    (h₂ : e < 2 * sc) : |((sc : ℤ) * c + e) / sc - c| ≤ 1 := by
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  rw [show (sc : ℤ) * c + e = e + sc * c by ring, Int.add_mul_ediv_left _ _ hsc.ne',
    add_sub_cancel_right]
  have h3 : -1 ≤ e / sc := Int.le_ediv_of_mul_le hsc (by linarith)
  have h4 : e / sc < 2 := Int.ediv_lt_of_lt_mul hsc (by linarith)
  exact abs_le.2 ⟨h3, by omega⟩

/-- **A chart site of a cube is the reduction of a covering site in a neighbouring cube**: at a
site `y` of the window of the chart of the cube `c` (blocks of side `a ∣ sc`), the covering site
`sc c + ⌊sc/2⌋ + d(y)` lies in a cube within one of `c` (`chartOffset_mem_Ico_of_dvd`). -/
theorem abs_chartSite_ediv_sub_le_one {J sc K a : ℕ} (hs : 0 < sc) (ha : a ∣ sc)
    (hJ₁ : a * J ≤ sc + a * (sc / 2 / a)) (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    (c : Fin (n + 1) → ℤ) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) (μ : Fin (n + 1)) :
    |((sc : ℤ) * c μ + ((sc / 2 : ℕ) : ℤ) + chartOffset a J sc (ZMod.torusCast K c) y μ) / sc -
      c μ| ≤ 1 := by
  have hw := chartOffset_mem_Ico_of_dvd (k := ZMod.torusCast K c) ha hJ₁ hJ₂ hy μ
  rw [add_assoc]
  exact abs_ediv_sub_le_one_of_mem_Ico hs (c μ) _ hw.1 hw.2

/-- **Sites of one `a`-block lie in one cube of side `sc`** when `a ∣ sc`. -/
theorem ediv_eq_of_blockIndex_eq {a sc : ℕ} (ha : a ∣ sc) {z z' : Fin (n + 1) → ℤ}
    (h : blockIndex a z' = blockIndex a z) (μ : Fin (n + 1)) :
    z' μ / (sc : ℤ) = z μ / (sc : ℤ) := by
  obtain ⟨d, rfl⟩ := ha
  have hμ : z' μ / (a : ℤ) = z μ / (a : ℤ) := congrFun h μ
  rw [Nat.cast_mul, ← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg a),
    ← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg a), hμ]

end Geometry

section CoverRows

variable {n : ℕ} {s : Type*} {X : Finset (Fin (n + 1) → ℤ)}

/-- **The chart compatibility of the covering pair at any cube of `X`**: for a covering polymer
of spread at most `K_i - 2` and blocks of side `a ∣ sc`, a covering spinor lies over a window
spinor of the chart of the cube `c ∈ X` on the first torus iff it lies over that of `c` on the
second (`coverSpinor_eq_chartIndex_iff`, `chartOffset_eq_of_dvd`). -/
theorem coverSpinor_eq_chartIndex_iff_of_mem {J sc K₁ K₂ a : ℕ} [NeZero K₁] [NeZero K₂]
    (hs : 0 < sc) (ha : a ∣ sc)
    (hJ₁ : a * J ≤ sc + a * (sc / 2 / a)) (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) {c : Fin (n + 1) → ℤ} (hc : c ∈ X)
    (t : CoverSpinor X sc s)
    (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
    (hx : ∀ ν, (x.1.1 ν).val < chartWidth a J) :
    coverSpinor sc K₁ t =
        chartIndex (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c)) x ↔
      coverSpinor sc K₂ t =
        chartIndex (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c)) x := by
  have hw := chartOffset_mem_Ico_of_dvd (k := ZMod.torusCast K₁ c) ha hJ₁ hJ₂ hx
  have hoff : chartOffset a J sc (ZMod.torusCast K₂ c) x.1.1 =
      chartOffset a J sc (ZMod.torusCast K₁ c) x.1.1 := chartOffset_eq_of_dvd ha _ _ _
  rw [coverSpinor_eq_chartIndex_iff hs hX₁ hc t x hw,
    coverSpinor_eq_chartIndex_iff hs hX₂ hc t x (by rw [hoff]; exact hw), hoff]

/-- **A covering spinor and its neighbours lie over the window of its cube's chart**: if
`⌊sc/2⌋ + R ≤ a J`, every chamber spinor `b` within sup distance `R` of the projection of a
covering spinor `t` is the chart image of a spinor of the window of the chart of the cube of `t`
(`exists_chartSite_eq_of_le`; the site of `t` is within `⌊sc/2⌋` of the centre of its cube). -/
theorem exists_chartIndex_eq_of_torusSupDist_le {J sc K a R : ℕ} [NeZero K] [NeZero a]
    (hs : 0 < sc) (hR : sc / 2 + R ≤ a * J) (hN : chartWidth a J ≤ sc * K)
    (t : CoverSpinor X sc s)
    (b : ((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s)
    (hb : ZMod.torusSupDist (coverSpinor sc K t).1.1 b.1.1 ≤ R) :
    ∃ x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s,
      x.1.1 ∈ chartWindow (sc * K) a J ∧
        b = chartIndex (chartSite (ZMod.torusCast (sc * K)) a J sc (ZMod.torusCast K t.1.1)) x := by
  have : NeZero sc := ⟨hs.ne'⟩
  have hx : ∀ ν, circleDist (b.1.1 ν - (cubeCorner sc (sc * K) (ZMod.torusCast K t.1.1 ν) +
      ((sc / 2 : ℕ) : ZMod (sc * K)))) ≤ a * J := fun ν ↦ by
    have h1 : circleDist (b.1.1 ν - (coverSpinor sc K t).1.1 ν) ≤ R :=
      (ZMod.natAbs_valMinAbs_le_torusSupDist b.1.1 _ ν).trans
        ((ZMod.torusSupDist_comm _ _).trans_le hb)
    have he : (coverSpinor sc K t).1.1 ν - (cubeCorner sc (sc * K) (ZMod.torusCast K t.1.1 ν) +
        ((sc / 2 : ℕ) : ZMod (sc * K))) =
          ((((t.2.1 ν : ℕ) : ℤ) - ((sc / 2 : ℕ) : ℤ) : ℤ) : ZMod (sc * K)) := by
      rw [cubeCorner_torusCast]
      simp only [coverSpinor, coverSpinorSite, ZMod.torusCast_apply, Int.cast_add, Int.cast_mul,
        Int.cast_sub, Int.cast_natCast]
      ring
    have h2 : circleDist ((coverSpinor sc K t).1.1 ν - (cubeCorner sc (sc * K)
        (ZMod.torusCast K t.1.1 ν) + ((sc / 2 : ℕ) : ZMod (sc * K)))) ≤ sc / 2 := by
      rw [he]
      refine (ZMod.natAbs_valMinAbs_intCast_le _).trans ?_
      have := (t.2.1 ν).2
      omega
    exact (circleDist_sub_le (b.1.1 ν) ((coverSpinor sc K t).1.1 ν) _).trans (by omega)
  obtain ⟨y, hy, hyb, -⟩ := exists_chartSite_eq_of_le (ZMod.torusCast_single (sc * K)) hN b.1.1 hx
  exact ⟨((y, b.1.2), b.2), hy, by simp only [chartIndex, hyb, Prod.mk.eta]⟩

/-- **Matrices of finite range with equal rows along the cube charts restrict equally to the
covering spinors**: let `W_i` be matrices on the chamber spinors of the tori of sides `sc K_i`
whose nonzero entries join spinors within sup distance `R`, `⌊sc/2⌋ + R ≤ a J`, and whose entries
between the chart images of two window spinors of the chart of every cube of `X` agree. Then the
restrictions of `W₁`, `W₂` to the covering spinors agree: a nonzero entry at two covering spinors
lies over the window of the chart of the cube of the first
(`exists_chartIndex_eq_of_torusSupDist_le`), and the chart compatibility moves both spinors to
the other torus (`coverSpinor_eq_chartIndex_iff_of_mem`). -/
theorem submatrix_coverSpinor_eq_of_chartIndex {J sc K₁ K₂ a R : ℕ} [NeZero K₁] [NeZero K₂]
    [NeZero a] (hs : 0 < sc) (ha : a ∣ sc) (hJ₁ : a * J ≤ sc + a * (sc / 2 / a))
    (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc) (hR : sc / 2 + R ≤ a * J)
    (hE₁ : 2 * (a * (J + 1)) ≤ sc * K₁) (hE₂ : 2 * (a * (J + 1)) ≤ sc * K₂)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {W₁ : Matrix (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {W₂ : Matrix (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hW₁ : ∀ b e, W₁ b e ≠ 0 → ZMod.torusSupDist b.1.1 e.1.1 ≤ R)
    (hW₂ : ∀ b e, W₂ b e ≠ 0 → ZMod.torusSupDist b.1.1 e.1.1 ≤ R)
    (hrow : ∀ c ∈ X,
      ∀ x x' : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s,
      x.1.1 ∈ chartWindow (sc * K₁) a J → x'.1.1 ∈ chartWindow (sc * K₁) a J →
      W₁ (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c)) x') =
        W₂ (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c)) x')) :
    W₁.submatrix (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      W₂.submatrix (coverSpinor (X := X) (s := s) sc K₂)
        (coverSpinor (X := X) (s := s) sc K₂) := by
  have hw₁ : chartWidth a J ≤ sc * K₁ := by have := chartWidth_add_eq a J; omega
  have hw₂ : chartWidth a J ≤ sc * K₂ := by have := chartWidth_add_eq a J; omega
  have hval : ∀ {N : ℕ} {y : Fin (n + 1) → ZMod (chartSide a J)}, y ∈ chartWindow N a J →
      ∀ ν, (y ν).val < chartWidth a J := fun hy ν ↦ ((Finset.mem_filter.1 hy).2 ν).1
  ext t t'
  rw [submatrix_apply, submatrix_apply]
  have hcomp := fun (u : CoverSpinor X sc s)
      (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (hx : x.1.1 ∈ chartWindow (sc * K₁) a J) ↦
    coverSpinor_eq_chartIndex_iff_of_mem hs ha hJ₁ hJ₂ hX₁ hX₂ t.1.2 u x (hval hx)
  by_cases h₁ : W₁ (coverSpinor sc K₁ t) (coverSpinor sc K₁ t') = 0
  · by_cases h₂ : W₂ (coverSpinor sc K₂ t) (coverSpinor sc K₂ t') = 0
    · rw [h₁, h₂]
    · obtain ⟨x, hx, hxt⟩ := exists_chartIndex_eq_of_torusSupDist_le (a := a) (J := J) hs hR
        hw₂ t (coverSpinor sc K₂ t) (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
      obtain ⟨x', hx', hxt'⟩ := exists_chartIndex_eq_of_torusSupDist_le (a := a) (J := J) hs hR
        hw₂ t (coverSpinor sc K₂ t') (hW₂ _ _ h₂)
      have hx₁ := (mem_chartWindow_iff_of_le hE₁ hE₂ _).2 hx
      have hx₁' := (mem_chartWindow_iff_of_le hE₁ hE₂ _).2 hx'
      rw [(hcomp t x hx₁).2 hxt, (hcomp t' x' hx₁').2 hxt', hxt, hxt']
      exact hrow _ t.1.2 x x' hx₁ hx₁'
  · obtain ⟨x, hx, hxt⟩ := exists_chartIndex_eq_of_torusSupDist_le (a := a) (J := J) hs hR hw₁
      t (coverSpinor sc K₁ t) (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
    obtain ⟨x', hx', hxt'⟩ := exists_chartIndex_eq_of_torusSupDist_le (a := a) (J := J) hs hR
      hw₁ t (coverSpinor sc K₁ t') (hW₁ _ _ h₁)
    rw [(hcomp t x hx).1 hxt, (hcomp t' x' hx').1 hxt', hxt, hxt']
    exact hrow _ t.1.2 x x' hx hx'

/-- **`1 ⊗ Γ` restricts equally to the covering spinors**: its site part is the identity, and two
covering spinors lie over one chamber site of the first torus iff they do on the second
(`coverSpinor_injective`). -/
theorem submatrix_one_kronecker_coverSpinor {sc K₁ K₂ : ℕ} [NeZero K₁]
    [NeZero K₂] (hs : 0 < sc) (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (Γ : Matrix s s ℂ) :
    (1 ⊗ₖ Γ : Matrix (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) ℂ).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (1 ⊗ₖ Γ : Matrix (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) ℂ).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have key : ∀ {K : ℕ} [NeZero K], (∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) →
      ∀ t t' : CoverSpinor X sc s, (coverSpinor sc K t).1 = (coverSpinor sc K t').1 ↔
        t = (t'.1, t'.2.1, t'.2.2.1, t.2.2.2) := @fun K _ hX t t' ↦ by
    rw [← (coverSpinor_injective hs hX).eq_iff]
    exact ⟨fun h ↦ Prod.ext h rfl, fun h ↦ show (coverSpinor sc K t).1 =
      (coverSpinor sc K (t'.1, t'.2.1, t'.2.2.1, t.2.2.2)).1 from congrArg Prod.fst h⟩
  ext t t'
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  exact congrArg₂ (· * ·) (if_congr ((key hX₁ t t').trans (key hX₂ t t').symm) rfl rfl) rfl

end CoverRows

section Data

variable {n : ℕ} {X : Finset (Fin (n + 1) → ℤ)}

/-- **The link fields along the chart of a cube of `X`**: if two link fields agree on the links
based in the cube neighbourhood of `X`, they agree on the links at the chart sites of the window
of the chart of any cube `c ∈ X` on the two tori: both sites are the reductions of the covering
site `sc c + ⌊sc/2⌋ + d(y)` (`chartSite_eq_torusCast_of_cast`, `chartOffset_eq_of_dvd`), which lies
in a cube within one of `c` (`abs_chartSite_ediv_sub_le_one`). -/
theorem apply_linkEquiv_chartSite_eq_of_cover {T : Type*} {J sc K₁ K₂ a : ℕ} [NeZero K₁]
    [NeZero K₂] (hs : 0 < sc) (ha : a ∣ sc) (hJ₁ : a * J ≤ sc + a * (sc / 2 / a))
    (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → T}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → T}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (sc * K₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (sc * K₂) z, μ)))
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) (μ : Fin (n + 1)) :
    C₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c) y, μ)) =
      C₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c) y, μ)) := by
  rw [chartSite_eq_torusCast_of_cast, chartSite_eq_torusCast_of_cast,
    chartOffset_eq_of_dvd ha (ZMod.torusCast K₂ c) (ZMod.torusCast K₁ c) y]
  exact hC _ ⟨c, hc, abs_chartSite_ediv_sub_le_one hs ha hJ₁ hJ₂ c hy⟩ μ

/-- **The phases of a reduced site**: on two tori of sides divisible by the odd block side `a`,
FBM1's phases `e^{i q τ C}` (`nestedPhaseMap` at depth `1` and the canonical lift) of the
reductions of one integer site `z₀` agree when the two connections agree on the links based in
the `a`-block of `z₀`: the canonical lift and `z₀` give the same functional
(`nestedContourSumₗ_torusLift_torusCast`), which reads only that block
(`complexExtend_nestedContourSumₗ_eq_of_eq_on_block`). -/
theorem expPhaseC_nestedPhaseMap_torusCast_eq {a N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hodd : Odd a) (ha₁ : a ∣ N₁) (ha₂ : a ∣ N₂) (q : ℝ)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ} (z₀ : Fin (n + 1) → ℤ)
    (hC : ∀ z : Fin (n + 1) → ℤ, blockIndex a z = blockIndex a z₀ → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast N₁ z, μ)) = C₂ (linkEquiv (ZMod.torusCast N₂ z, μ)))
    (σ : SignedPerm (Fin (n + 1))) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) a 1 ZMod.torusLift) C₁
        (ZMod.torusCast N₁ z₀, σ) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) a 1 ZMod.torusLift) C₂
        (ZMod.torusCast N₂ z₀, σ) := by
  refine Units.ext ?_
  rw [coe_expPhaseC, coe_expPhaseC, nestedPhaseMap_apply, nestedPhaseMap_apply]
  try dsimp only
  rw [nestedContourSumₗ_torusLift_torusCast (N := N₁) hodd.pos 1 (by rwa [pow_one]),
    nestedContourSumₗ_torusLift_torusCast (N := N₂) hodd.pos 1 (by rwa [pow_one]),
    complexExtend_nestedContourSumₗ_eq_of_eq_on_block (ZMod.torusCast N₁) (ZMod.torusCast N₂) hodd
      1 z₀ (latticeLinkField C₁) (latticeLinkField C₂)
      fun z μ hz ↦ hC z (by rwa [pow_one] at hz) μ]

/-- **The phases along the chart of a cube of `X`**: under the hypotheses of
`apply_linkEquiv_chartSite_eq_of_cover`, for an odd block side `a`, FBM1's phases agree at the
chart sites of the window of the chart of any cube `c ∈ X`: the covering site and its `a`-block lie
in a cube within one of `c` (`ediv_eq_of_blockIndex_eq`). -/
theorem expPhaseC_nestedPhaseMap_chartSite_eq_of_cover {J sc K₁ K₂ a : ℕ} [NeZero K₁]
    [NeZero K₂] (hs : 0 < sc) (hodd : Odd a) (ha : a ∣ sc) (hJ₁ : a * J ≤ sc + a * (sc / 2 / a))
    (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc) (q : ℝ)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (sc * K₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (sc * K₂) z, μ)))
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) (σ : SignedPerm (Fin (n + 1))) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₁)) a 1 ZMod.torusLift) C₁
        (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c) y, σ) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₂)) a 1 ZMod.torusLift) C₂
        (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c) y, σ) := by
  have : NeZero sc := ⟨hs.ne'⟩
  rw [chartSite_eq_torusCast_of_cast, chartSite_eq_torusCast_of_cast,
    chartOffset_eq_of_dvd ha (ZMod.torusCast K₂ c) (ZMod.torusCast K₁ c) y]
  exact expPhaseC_nestedPhaseMap_torusCast_eq hodd (ha.mul_right K₁) (ha.mul_right K₂) q _
    (fun z hz μ ↦ hC z ⟨c, hc, fun ν ↦ by
      rw [ediv_eq_of_blockIndex_eq ha hz ν]
      exact abs_chartSite_ediv_sub_le_one hs ha hJ₁ hJ₂ c hy ν⟩ μ) σ

end Data

section Determinant

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The level-zero local determinant terms of a covering polymer agree along the cube charts**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13212–13215 and l.13233–13243 at zero):
for a covering polymer `X` of cubes of side `sc` with spread at most `K_i - 2`, aligned blocks of
odd-quotient side `ℓ ∣ sc` with `4 ℓ < sc` and `3 sc + ℓ ≤ sc K_i`, if the link fields `u_i` and
the block phases `φ_i` agree along the charts of every cube of `X`, the terms
`localDeterminantZero F₀ (1 ⊗ Γ) S_{0,·}(pr_i X)` with `F₀ = D_u + b_L Π_L(φ)` agree. The corner
data are those of the covering pair (`coverCornerEquiv`, `coverSpinor`); the restrictions of `F₀`
(the level-zero operator at `y = 0`) to the covering spinors agree by
`submatrix_coverSpinor_eq_of_chartIndex`, those of `1 ⊗ Γ` by
`submatrix_one_kronecker_coverSpinor`; then
`localDeterminantZero_levelZeroPolymerKernel_eq_of_chart`. -/
theorem localDeterminantZero_levelZero_eq_of_cubeChart {ℓ sc K₁ K₂ : ℕ} [NeZero ℓ] [NeZero sc]
    [NeZero K₁] [NeZero K₂] (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hsc : 4 * ℓ < sc)
    (hN3₁ : 3 * sc + ℓ ≤ sc * K₁) (hN3₂ : 3 * sc + ℓ ≤ sc * K₂) {B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    {X : Finset (Fin (n + 1) → ℤ)} (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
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
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast (sc * K₁)) γ w ρ M u₁ +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β₁ v.1) φ₁)
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast (sc * K₁)) β₁ ℓ M Γ bL sc u₁ φ₁
          cubeNeighbours (X.image (ZMod.torusCast K₁))) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast (sc * K₂)) γ w ρ M u₂ +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β₂ v.1) φ₂)
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast (sc * K₂)) β₂ ℓ M Γ bL sc u₂ φ₂
          cubeNeighbours (X.image (ZMod.torusCast K₂))) := by
  have hs : 0 < sc := NeZero.pos sc
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hwin := window_of_four_mul_lt hdvd hodd hsc
  set J := 3 * (sc / ℓ) / 2
  have hR : sc / 2 + ℓ ≤ ℓ * J := by omega
  have hk : ∀ {K K' : ℕ} (k : Fin (n + 1) → ZMod K) (k' : Fin (n + 1) → ZMod K')
      (ν : Fin (n + 1)), sc * (k ν).val % ℓ = sc * (k' ν).val % ℓ := fun k k' ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (hdvd.mul_right _), Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)]
  have hu' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)},
      ∀ z ∈ chartWindow (sc * K₁) ℓ J, ∀ μ,
        u₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) ℓ J sc k.1 z, μ)) =
          u₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) ℓ J sc
            (coverCornerEquiv hX₁ hX₂ k).1 z, μ)) := fun k z hz μ ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hu _ hm z hz μ
    rw [hkk] at h
    exact h
  have hφ' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)},
      ∀ z ∈ chartWindow (sc * K₁) ℓ J, ∀ σ,
        φ₁ (chartSite (ZMod.torusCast (sc * K₁)) ℓ J sc k.1 z, σ) =
          φ₂ (chartSite (ZMod.torusCast (sc * K₂)) ℓ J sc (coverCornerEquiv hX₁ hX₂ k).1 z, σ) :=
    fun k z hz σ ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hφ _ hm z hz σ
    rw [hkk] at h
    exact h
  have hF0 := submatrix_coverSpinor_eq_of_chartIndex (X := X) (s := s) hs hdvd hJ.1 hJ.2 hR hE₁
    hE₂ hX₁ hX₂
    (W₁ := levelZeroDiracAt (ZMod.torusCast (sc * K₁)) γ w ρ M u₁ Γ
      (blockMeanUnits (fun v ↦ β₁ v.1) φ₁) bL 0)
    (W₂ := levelZeroDiracAt (ZMod.torusCast (sc * K₂)) γ w ρ M u₂ Γ
      (blockMeanUnits (fun v ↦ β₂ v.1) φ₂) bL 0)
    (fun b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M u₁ Γ
      NeZero.one_le (fun x ↦ hβ₁.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x) φ₁
      bL 0 h)
    (fun b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M u₂ Γ
      NeZero.one_le (fun x ↦ hβ₂.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x) φ₂
      bL 0 h)
    (fun c hc x x' hx hx' ↦ levelZeroDiracAt_apply_chartIndex_eq_of_chart γ w ρ M Γ bL 0 hβ₁ hβ₂
      hE₁ hE₂ (hk _ _) (hu c hc) (hφ c hc) hx hx')
  simp only [levelZeroDiracAt, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at hF0
  exact localDeterminantZero_levelZeroPolymerKernel_eq_of_chart γ w ρ rfl rfl hs hE₁ hE₂ hwin M Γ
    bL
    (fun y _ b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M
      u₁ Γ NeZero.one_le (fun x ↦ hβ₁.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x)
      φ₁ bL y h)
    (fun y _ b e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single _) γ w ρ M
      u₂ Γ NeZero.one_le (fun x ↦ hβ₂.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single _) x)
      φ₂ bL y h)
    (coverCornerEquiv hX₁ hX₂) (injOn_coverCubeMap hX₂) (image_coverCubeMap hX₁)
    (cubeNeighbours_coverCornerEquiv hX₁ hX₂) (fun k ν ↦ hk _ _ ν) (coverSpinor_injective hs hX₁)
    (coverSpinor_injective hs hX₂)
    (fun k t x hx ↦ coverSpinor_eq_chartIndex_iff_coverCornerEquiv hs hdvd hJ.1 hJ.2 hX₁ hX₂ k t x
      hx)
    (fun k z hz ↦ mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX₁ k.2 hz)
    (fun k z hz ↦ mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX₂ k.2 hz) hu' hφ'
    (fun y _ k x x' hx hx' ↦ levelZeroDiracAt_apply_chartIndex_eq_of_chart γ w ρ M Γ bL y hβ₁ hβ₂
      hE₁ hE₂ (hk _ _) (hu' k) (hφ' k) hx hx') hF0
    (submatrix_one_kronecker_coverSpinor hs hX₁ hX₂ Γ)

/-- **The level-zero local determinant of a covering polymer does not depend on the volume**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13212–13215, l.13233–13243 at zero): on
two tori of sides `N_i = sc K_i` with aligned blocks of odd side `ℓ ∣ sc`, `sc / ℓ` odd,
`4 ℓ < sc` and `3 sc + ℓ ≤ N_i`, for a covering polymer `X` of spread at most `K_i - 2` and two
complex connections `C_i` agreeing on the links based in the cube neighbourhood of `X` (the sites
`z` with `|⌊z_μ / sc⌋ - c_μ| ≤ 1` for some `c ∈ X`), the level-zero terms at FBM1's data, the link
fields `e^{i q C_i}` and the phases `e^{i q τ C_i}` of the `ℓ`-blocks of the canonical lift, agree
(`localDeterminantZero_levelZero_eq_of_cubeChart`; along the cube charts by
`apply_linkEquiv_chartSite_eq_of_cover`, `expPhaseC_nestedPhaseMap_chartSite_eq_of_cover`). -/
theorem localDeterminantZero_levelZero_eq_of_cover {ℓ sc N₁ N₂ K₁ K₂ : ℕ} [NeZero ℓ]
    [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁) (hNK₂ : sc * K₂ = N₂)
    (hL : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hsc : 4 * ℓ < sc)
    (hN3₁ : 3 * sc + ℓ ≤ N₁) (hN3₂ : 3 * sc + ℓ ≤ N₂) {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ β₁) (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL q : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast N₁ z, μ)) = C₂ (linkEquiv (ZMod.torusCast N₂ z, μ))) :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N₁) γ w ρ M (expLinkC q C₁) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) C₁))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N₁) β₁ ℓ M Γ bL sc (expLinkC q C₁)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) C₁)
          cubeNeighbours (X.image (ZMod.torusCast K₁))) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N₂) γ w ρ M (expLinkC q C₂) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β₂ v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) C₂))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N₂) β₂ ℓ M Γ bL sc (expLinkC q C₂)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) C₂)
          cubeNeighbours (X.image (ZMod.torusCast K₂))) := by
  subst hNK₁ hNK₂
  have : NeZero sc := ⟨by omega⟩
  have hs : 0 < sc := NeZero.pos sc
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hval : ∀ {N : ℕ} {y : Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))},
      y ∈ chartWindow N ℓ (3 * (sc / ℓ) / 2) → ∀ ν, (y ν).val < chartWidth ℓ (3 * (sc / ℓ) / 2) :=
    fun hy ν ↦ ((Finset.mem_filter.1 hy).2 ν).1
  exact localDeterminantZero_levelZero_eq_of_cubeChart γ w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ M Γ
    bL hX₁ hX₂
    (fun c hc z hz μ ↦ apply_linkEquiv_chartSite_eq_of_cover (C₁ := expLinkC q C₁)
      (C₂ := expLinkC q C₂) hs hdvd hJ.1 hJ.2
      (fun z' hz' μ' ↦ by simp only [expLinkC, hC z' hz' μ']) hc (hval hz) μ)
    (fun c hc z hz σ ↦ expPhaseC_nestedPhaseMap_chartSite_eq_of_cover hs hL hdvd hJ.1 hJ.2 q hC
      hc (hval hz) σ)

end Determinant

end AffineSignedPerm
