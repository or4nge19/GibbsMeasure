/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedChart

/-!
# The local inverses of the blocked chamber operator (FBM1 §3.3)

FBM1 §3.3 defines the local inverse of a cube as `S_□(A) = res F_y(A^W)⁻¹ ext`: the enlarged cube
`W_□` is the positive chamber of one periodic torus whose side does not depend on the volume, the
connection is pulled back to that torus by the fold onto the chamber (`A^W`), and the inverse of the
blocked operator of that torus is restricted back. Here the cubes have side `s`, the corners are
`s k`, the blocks are aligned of sides `ℓ₁` and `L ℓ₁` (`IsTorusBlocks`), and the auxiliary torus
is `(ℤ/2w)^(n+1)`, `w = chartWidth (L ℓ₁) s`, with the chart and the fold of
`Model/ChamberDirac/TorusChart`. The local operator reads the data of `F` only over the chamber,
and no reference data enter it. The chamber is FBM1's window `J = ⌊3 (s / (L ℓ₁)) / 2⌋` of width
`3 s` (`chartWidth_three_mul_div_two`), and the margins are taken at the sup range `L ℓ₁` of `F`
(`torusSupDist_le_of_blockedChamberDirac_ne_zero`): FBM1's `M > 4 L` is `4 L ℓ₁ < s`.

## Main results

* `chartBlockedChamberDirac`: the blocked operator of the auxiliary torus of a corner, at the link
  field and the phases of `F` pulled back by the fold (`chartFoldLinkField`).
* `cornerChart`, `blockedLocalInverse`: the chart on the chamber spinors and the local inverse
  `res F_aux⁻¹ ext` (`Matrix.chartInverse`).
* `exists_cornerChart_row_eq`: every row of `F` under the cutoff `h_k` is, along the chart, a row
  of the auxiliary operator (the step of FBM1 (local-right-identity)).
* `isUnit_and_weightedRowNorm_inv_chartBlockedChamberDirac_le`: if the links and phases of `F` are
  within `δ`, `δφ` of a pure gauge `g` on the enlarged cube, so are the pulled-back data of the
  pure gauge
  `g ∘ chartSite ∘ chartFold` on the whole auxiliary torus (`chartData_near_gauge`), and the
  auxiliary operator is invertible with the bound of FBM1 Proposition 3.2 (FBM1
  (local-inverse-bounds)). The gauge `g` enters only this hypothesis.
* `chartBlockedChamberDirac_eq_blockPullback`: the auxiliary operator is the blocked operator of
  the folded data, its means the block pullbacks (`blockPullback`) of the means of `F` along
  `chartSite ∘ chartFold` over the aligned blocks of side `L ℓ₁`; on those blocks the fold is
  injective (`eq_of_chartFold_eq`), respects the aligned sub-blocks (`chart_block_iff_chartFold`)
  and does not shrink distances (`torusDist_le_torusDist_chartSite_chartFold`).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3,
  (local-small-gauge)–(local-left-identity).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The auxiliary torus of a corner -/

section Aux

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The local operator of a corner on the auxiliary torus** (FBM1 §3.3, `F_y(A^W)`, here on the
torus of side `2 w`, not `6M`: `TorusChart` module docstring): the blocked chamber operator of
`(ℤ/2w)^(n+1)` with its aligned blocks of sides `ℓ₁` and `L ℓ₁`, at the link field and the phases
of `F` pulled back by the fold `chartSite ∘ chartFold` (`chartFoldLinkField`). -/
def chartBlockedChamberDirac (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (J sc : ℕ)
    (k : Fin (n + 1) → ZMod K) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (Γ : Matrix s s ℂ) (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedChamberDirac γ w ρ (ZMod.torusCast (chartSide (L * ℓ₁) J)) M
    (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁)
      (fun v ↦ φ₁' (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1), v.2)))
    (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁))
      (fun v ↦ φL (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1), v.2)))
    c

/-- **The chart of a corner on the chamber spinors**, for blocks of side `a`. -/
def cornerChart (a : ℕ) [NeZero a] (J sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ≃.
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :=
  chartPEquiv (chartSite (ZMod.torusCast N) a J sc k) (chartWindow N a J)
    (injOn_chartSite (ZMod.torusCast_single N))

variable (s) in
/-- **The rows of the cutoff on the auxiliary torus**: the chamber spinors whose image lies in the
support of `h_k`. -/
def chartRows (N a : ℕ) [NeZero a] (J sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    Finset (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) :=
  {x | x.1.1 ∈ chartWindow N a J ∧
    cosCubePartition sc k (chartSite (ZMod.torusCast N) a J sc k x.1.1) ≠ 0}

omit [NeZero N] [DecidableEq s] in
theorem mem_chartRows {a : ℕ} [NeZero a] {J sc : ℕ} {k : Fin (n + 1) → ZMod K}
    {x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s} :
    x ∈ chartRows s N a J sc k ↔ x.1.1 ∈ chartWindow N a J ∧
      cosCubePartition sc k (chartSite (ZMod.torusCast N) a J sc k x.1.1) ≠ 0 := by
  simp [chartRows]

/-- On the chamber, the distance to the centre `s k + ⌊s/2⌋` of the cube is the offset, once the
chamber embeds, `2 a (J + 1) ≤ N`. -/
theorem circleDist_chartSite_sub_cubeCorner_add {a J sc : ℕ} [NeZero a] {k : Fin (n + 1) → ZMod K}
    (hE : 2 * (a * (J + 1)) ≤ N) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J) (ν : Fin (n + 1)) :
    circleDist (chartSite (ZMod.torusCast N) a J sc k y ν -
      (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) =
      (chartOffset a J sc k y ν).natAbs := by
  have h1 := abs_lt.1 (abs_chartOffset_lt_of_mem (s := sc) (k := k) hy ν)
  have h2 : 2 * ((a : ℤ) * (J + 1)) ≤ N := by exact_mod_cast hE
  rw [chartSite_apply (ZMod.torusCast_single N), add_sub_cancel_left, circleDist,
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> linarith⟩]

/-- **The sites under the cutoff are deep in the chamber.** -/
theorem deep_of_cosCubePartition_ne_zero {a J sc : ℕ} [NeZero a] {k : Fin (n + 1) → ZMod K}
    (hs : 0 < sc) (hE : 2 * (a * (J + 1)) ≤ N) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J)
    (h : cosCubePartition sc k (chartSite (ZMod.torusCast N) a J sc k y) ≠ 0) :
    ∀ ν, 4 * |chartOffset a J sc k y ν| < 3 * sc := fun ν ↦ by
  have h1 := lt_of_cosCubePartition_ne_zero sc hs k h ν
  rw [circleDist_chartSite_sub_cubeCorner_add hE hy] at h1
  have h2 : (4 * (chartOffset a J sc k y ν).natAbs : ℝ) < 3 * sc := by linarith
  rw [← Int.natCast_natAbs]
  exact_mod_cast h2

/-- **The local inverse of a corner** (FBM1 §3.3, `S_□(A) = res F_y(A^W)⁻¹ ext`): the inverse of
`chartBlockedChamberDirac` restricted to the chamber along the chart of FBM1's window
`J = ⌊3 (s / (L ℓ₁)) / 2⌋` (`chartWidth_three_mul_div_two`) and extended by zero. -/
def blockedLocalInverse (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (k : Fin (n + 1) → ZMod K) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (Γ : Matrix s s ℂ) (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chartInverse (cornerChart (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k)
    (chartBlockedChamberDirac γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c)

end Aux

/-! ### The rows of the local operator under the cutoff -/

section Rows

theorem isTorusBlocks_val_div {ι : Type*} {M b : ℕ} (hb : b ∣ M) :
    IsTorusBlocks b (fun y : ι → ZMod M ↦ fun ν ↦ (y ν).val / b) :=
  ⟨hb, fun _ _ ↦ funext_iff⟩

theorem card_filter_fst_eq_mul {A C : Type*} [Fintype A] [Fintype C] (P : A → Prop)
    [DecidablePred P] : #({v : A × C | P v.1} : Finset (A × C)) = #({a | P a} : Finset A) *
      Fintype.card C := by
  rw [← card_univ (α := C), ← card_product, ← filter_product_left, univ_product_univ]

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  {k : Fin (n + 1) → ZMod K}

/-- **Blocks along the chart**: on the chamber, the aligned blocks of side `b ∣ a` of the
auxiliary torus correspond to those of `(ℤ/N)^(n+1)`. -/
theorem chart_block_iff {a : ℕ} [NeZero a] {b : ℕ} {B : Type*} {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks b β) (hb : 0 < b) (hba : b ∣ a) (hE : 2 * (a * (J + 1)) ≤ N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J)
    (hy' : y' ∈ chartWindow N a J) :
    (fun ν ↦ (y ν).val / b) = (fun ν ↦ (y' ν).val / b) ↔
      β (chartSite (ZMod.torusCast N) a J sc k y) =
        β (chartSite (ZMod.torusCast N) a J sc k y') := by
  rw [hβ.2, funext_iff, val_chartSite_div_eq_iff (ZMod.torusCast_single N) hb hba hβ.1]
  intro ν
  have hwN : chartWidth a J + a ≤ N := (chartWidth_add_eq a J).trans_le hE
  rw [mem_chartWindow_iff (by omega)] at hy hy'
  have e1 := val_eq_chartOffset_add (s := sc) (k := k) y ν
  have e2 := val_eq_chartOffset_add (s := sc) (k := k) y' ν
  have h1 : ((y ν).val : ℤ) < chartWidth a J := by exact_mod_cast hy ν
  have h2 : ((y' ν).val : ℤ) < chartWidth a J := by exact_mod_cast hy' ν
  have hw : ((chartWidth a J + a : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hwN
  have h4 : (b : ℤ) ≤ a := by exact_mod_cast Nat.le_of_dvd (NeZero.pos a) hba
  push_cast at hw
  have hd : chartOffset a J sc k y ν - chartOffset a J sc k y' ν =
      ((y ν).val : ℤ) - (y' ν).val := by
    linarith
  rw [hd]
  have h0 := Nat.cast_nonneg (α := ℤ) (y ν).val
  have h0' := Nat.cast_nonneg (α := ℤ) (y' ν).val
  have habs : |((y ν).val : ℤ) - (y' ν).val| < chartWidth a J :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- The aligned blocks of the auxiliary torus have as many chamber sites as those of the torus. -/
theorem card_chart_block {a : ℕ} [NeZero a] {b : ℕ} {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β) (hb : 0 < b) (hba : b ∣ a)
    (y : Fin (n + 1) → ZMod (chartSide a J)) (x : Fin (n + 1) → ZMod N) :
    #({v | (fun ν ↦ (v.1 ν).val / b) = (fun ν ↦ (y ν).val / b)} :
      Finset ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))) =
      #({v | β v.1 = β x} : Finset ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))) := by
  rw [card_filter_fst_eq_mul (fun y' : Fin (n + 1) → ZMod (chartSide a J) ↦
      (fun ν ↦ (y' ν).val / b) = (fun ν ↦ (y ν).val / b)),
    card_filter_fst_eq_mul (fun x' ↦ β x' = β x), hβ.card_filter hb (ZMod.torusCast_single N) x]
  congr 1
  exact (isTorusBlocks_val_div (dvd_chartSide J hba)).card_filter hb
    (ZMod.torusCast_single _) y

/-- **The rows of the block means with complex phases transport along the corner chart** at a
site of the chamber, for the phases pulled back by the fold (`U(1)` phases:
`blockMean_cornerChart_row_eq`). -/
theorem blockMeanUnits_cornerChart_row_eq {a : ℕ} [NeZero a] {b : ℕ} {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β) (hb : 0 < b) (hba : b ∣ a)
    (hE : 2 * (a * (J + 1)) ≤ N)
    (φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hyW : y ∈ chartWindow N a J)
    (σ : SignedPerm (Fin (n + 1))) (α : s)
    (j : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) :
    blockMeanUnits (s := s) (fun v : (Fin (n + 1) → ZMod (chartSide a J)) ×
        SignedPerm (Fin (n + 1)) ↦ fun ν ↦ (v.1 ν).val / b)
        (fun v ↦ φ (chartSite (ZMod.torusCast N) a J sc k (chartFold a J v.1), v.2))
        ((y, σ), α) j =
      (blockMeanUnits (s := s) (fun v ↦ β v.1) φ * (cornerChart a J sc k).symm.toMatrix :
        Matrix _ _ ℂ) ((chartSite (ZMod.torusCast N) a J sc k y, σ), α) j :=
  blockMeanUnits_row_eq_mul_toMatrix_symm β (fun y' ν ↦ (y' ν).val / b) φ _
    (i := ((y, σ), α)) hyW (fun _ hy' ↦ chart_block_iff hβ hb hba hE hyW hy')
    (fun _ h ↦ mem_chartWindow_of_val_div_eq hba hβ.1 hyW fun ν ↦ (congrFun h ν).symm)
    (card_chart_block hβ hb hba y _) (fun v hv ↦ by rw [chartFold_of_mem hv]) j

/-- **The rows of the block means transport along the chart** at a site of the chamber, for the
phases pulled back by the fold (the `U(1)` case of `blockMeanUnits_cornerChart_row_eq`). -/
theorem blockMean_cornerChart_row_eq {a : ℕ} [NeZero a] {b : ℕ} {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β) (hb : 0 < b) (hba : b ∣ a)
    (hE : 2 * (a * (J + 1)) ≤ N)
    (φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hyW : y ∈ chartWindow N a J)
    (σ : SignedPerm (Fin (n + 1))) (α : s)
    (j : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) :
    blockMean (s := s) (fun v : (Fin (n + 1) → ZMod (chartSide a J)) ×
        SignedPerm (Fin (n + 1)) ↦ fun ν ↦ (v.1 ν).val / b)
        (fun v ↦ φ (chartSite (ZMod.torusCast N) a J sc k (chartFold a J v.1), v.2))
        ((y, σ), α) j =
      (blockMean (s := s) (fun v ↦ β v.1) φ * (cornerChart a J sc k).symm.toMatrix :
        Matrix _ _ ℂ) ((chartSite (ZMod.torusCast N) a J sc k y, σ), α) j :=
  blockMeanUnits_cornerChart_row_eq hβ hb hba hE (fun v ↦ Circle.toUnits (φ v)) hyW σ α j

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [NeZero N] in
/-- **The sites under the cutoff come from deep sites of the chamber.** -/
theorem exists_chartSite_eq_of_cosCubePartition_ne_zero {a : ℕ} [NeZero a] (hNK : sc * K = N)
    (hE : 2 * (a * (J + 1)) ≤ N) {R : ℕ} (hwin : 3 * sc + 4 * R + 3 ≤ 4 * (a * J))
    {x : Fin (n + 1) → ZMod N} (hx : cosCubePartition sc k x ≠ 0) :
    ∃ y ∈ chartWindow N a J, chartSite (ZMod.torusCast N) a J sc k y = x ∧
      ∀ ν, 4 * |chartOffset a J sc k y ν| < 3 * sc := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ by
    have : 0 < 2 * (a * (J + 1)) := by have := NeZero.pos a; positivity
    rw [h, zero_mul] at hNK; omega
  have hdist : ∀ ν,
      4 * circleDist (x ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < 3 * sc :=
    fun ν ↦ by
      have := lt_of_cosCubePartition_ne_zero sc hsc k hx ν
      have h' : (4 * circleDist (x ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) : ℝ) <
          3 * sc := by
        linarith
      exact_mod_cast h'
  obtain ⟨y, hyW, hey, hoff⟩ := exists_chartSite_eq_of_le (a := a) (J := J) (s := sc) (k := k)
    (ZMod.torusCast_single N) (by have := chartWidth_add_eq a J; omega) x
    fun ν ↦ by have := hdist ν; have := hwin; generalize a * J = X at *; omega
  refine ⟨y, hyW, hey, fun ν ↦ ?_⟩
  have h := hdist ν
  rw [circleDist] at h
  rw [hoff ν, ← Int.natCast_natAbs]
  exact_mod_cast h

omit [NeZero N] in
/-- **The cutoff is covered by the rows of the chart.** -/
theorem exists_mem_chartRows_cornerChart_eq_some {a : ℕ} [NeZero a] (hNK : sc * K = N)
    (hE : 2 * (a * (J + 1)) ≤ N) {R : ℕ} (hwin : 3 * sc + 4 * R + 3 ≤ 4 * (a * J))
    {i : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hi : cosCubePartition sc k i.1.1 ≠ 0) :
    ∃ x ∈ chartRows s N a J sc k, cornerChart a J sc k x = some i := by
  obtain ⟨y, hyW, hey, -⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero (a := a) hNK hE
    hwin hi
  refine ⟨((y, i.1.2), i.2), mem_chartRows.2 ⟨hyW, by simpa only [hey] using hi⟩,
    chartPEquiv_eq_some_iff.2 ⟨hyW, by simp only [chartIndex, hey, Prod.mk.eta]⟩⟩

/-- **The chart does not increase the weights.** -/
theorem expWeight_le_of_cornerChart {a : ℕ} [NeZero a] {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    {x y : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : cornerChart a J sc k x = some i) (hy : cornerChart a J sc k y = some j) :
    expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) i j ≤
      expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod (chartSide a J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) x y := by
  obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
  obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
  rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (torusDist_chartSite_le (ZMod.torusCast_single N) hxW hyW) hϑ

omit [NeZero N] in
/-- **The neighbours of an interior site of the chamber** lie in the chamber, and the chart maps
them to the neighbours of its image. -/
theorem chamberNeighbor_chartSite_of_interior {a : ℕ} [NeZero a] (hN : chartWidth a J ≤ N)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hint : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) (σ : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    (chamberNeighbor (ZMod.torusCast _) (y, σ) t).1 ∈ chartWindow N a J ∧
      chartSite (ZMod.torusCast N) a J sc k (chamberNeighbor (ZMod.torusCast _) (y, σ) t).1 =
        (chamberNeighbor (ZMod.torusCast N) (chartSite (ZMod.torusCast N) a J sc k y, σ) t).1 := by
  have hsingle : ∀ (μ : Fin (n + 1)) (z : ℤ), |z| ≤ 1 → ∀ ν, |(z • Pi.single μ 1 :
      Fin (n + 1) → ℤ) ν| ≤ 1 := fun μ z hz ν ↦ by
    by_cases h : ν = μ
    · subst h; simpa using hz
    · simp [h]
  by_cases ht : t = Fin.last (n + 1)
  · subst ht
    have hz : |((σ.left (σ.right 0) : ℤˣ) : ℤ)| ≤ 1 := by
      rcases Int.units_eq_one_or (σ.left (σ.right 0)) with h | h <;> simp [h]
    rw [chamberNeighbor_last_fst, chamberNeighbor_last_fst, ← map_zsmul, ← map_zsmul]
    exact ⟨add_torusCast_mem_chartWindow hN hint (hsingle _ _ hz),
      chartSite_add_torusCast _ hint (hsingle _ _ hz)⟩
  · rw [chamberNeighbor_fst_of_ne _ _ ht, chamberNeighbor_fst_of_ne _ _ ht]
    exact ⟨(mem_chartWindow_iff hN y).2 fun ν ↦ by have := (hint ν).2; omega, rfl⟩

omit [NeZero N] in
/-- **The bond phases of the folded link field at an interior site of the chamber** are those of
the link field at its image under the chart. -/
theorem bondPhase_chartFoldLinkField_of_interior {a : ℕ} [NeZero a] (hN : chartWidth a J ≤ N)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hint : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) (σ : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    bondPhase (ZMod.torusCast _) (chartFoldLinkField (ZMod.torusCast N) a J sc k u) (y, σ) t =
      bondPhase (ZMod.torusCast N) u (chartSite (ZMod.torusCast N) a J sc k y, σ) t := by
  have hsingle : ∀ (μ : Fin (n + 1)) (z : ℤ), |z| ≤ 1 → ∀ ν, |(z • Pi.single μ 1 :
      Fin (n + 1) → ℤ) ν| ≤ 1 := fun μ z hz ν ↦ by
    by_cases h : ν = μ
    · subst h; simpa using hz
    · simp [h]
  have hsub : ∀ μ, y - ZMod.torusCast _ (Pi.single μ 1) =
      y + ZMod.torusCast _ ((-1 : ℤ) • Pi.single μ 1) := fun μ ↦ by
    rw [map_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have hsubN : ∀ μ, chartSite (ZMod.torusCast N) a J sc k y -
      ZMod.torusCast N (Pi.single μ 1) = chartSite (ZMod.torusCast N) a J sc k y +
        ZMod.torusCast N ((-1 : ℤ) • Pi.single μ 1) := fun μ ↦ by
    rw [map_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have hm1 : |(-1 : ℤ)| ≤ 1 := by norm_num
  have hlt : ∀ ν, (y ν).val < chartWidth a J := fun ν ↦ by have := (hint ν).2; omega
  unfold bondPhase
  split_ifs
  · exact chartFoldLinkField_linkEquiv_of_lt _ _ hlt (hint _).2
  · set v : Fin (n + 1) → ℤ := (-1 : ℤ) • Pi.single (σ.right 0) 1 with hvdef
    have hv1 := hsingle (σ.right 0) _ hm1
    have hW' := add_torusCast_mem_chartWindow hN hint hv1
    rw [mem_chartWindow_iff hN] at hW'
    have hw : (chartWidth a J : ℤ) ≤ chartSide a J := by
      rw [chartSide_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) (chartWidth a J)]
    have e := val_add_torusCast (M := chartSide a J) (y := y) (v := v) (fun ν ↦
      ⟨(add_le_and_lt_of_interior hint hv1 ν).1,
        (add_le_and_lt_of_interior hint hv1 ν).2.trans_le hw⟩) (σ.right 0)
    have hval : ((y + ZMod.torusCast (chartSide a J) v) (σ.right 0)).val + 1 <
        chartWidth a J := by
      have h2 : ((y (σ.right 0)).val : ℤ) + 1 < chartWidth a J := by
        exact_mod_cast (hint (σ.right 0)).2
      have h3 : v (σ.right 0) = -1 := by simp [hvdef]
      have : (((y + ZMod.torusCast (chartSide a J) v) (σ.right 0)).val : ℤ) + 1 <
          chartWidth a J := by rw [e, h3]; linarith
      exact_mod_cast this
    rw [hsub, chartFoldLinkField_linkEquiv_of_lt _ _ hW' hval, chartSite_add_torusCast _ hint hv1,
      ← hsubN]
  · rfl

/-- **The rows at the interior of the chamber are rows of the local operator along the chart**
(FBM1 (local-right-identity), the step "the rows at an interior site use only its internal
neighbours, its external neighbour and its `L`-block; these lie in `W_□`"): at a spinor over a site
of the chamber whose neighbours lie in the chamber, the row of `chartBlockedChamberDirac` is the
row of `F` restricted along the chart. The chamber is a union of aligned blocks, so the blocks of
the site lie in it, where the fold is the identity. -/
theorem chartBlockedChamberDirac_row_eq {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) J)
    (j : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x j =
      (blockedChamberDirac γ w ρ (ZMod.torusCast N) M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
        (blockMean (fun v ↦ β v.1) φL) c * (cornerChart (L * ℓ₁) J sc k).symm.toMatrix :
          Matrix _ _ ℂ) (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) j := by
  obtain ⟨⟨y, σ⟩, α⟩ := x
  dsimp only at hint
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hN : chartWidth (L * ℓ₁) J ≤ N := by
    have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hyW : y ∈ chartWindow N (L * ℓ₁) J :=
    (mem_chartWindow_iff hN y).2 fun ν ↦ by have := (hint ν).2; omega
  rw [chartBlockedChamberDirac]
  refine blockedChamberDirac_row_eq_mul_toMatrix_symm (ZMod.torusCast N) (ZMod.torusCast _) γ w ρ
    M u _ Γ c hyW (fun t ↦ chamberNeighbor_chartSite_of_interior hN hint σ t)
    (fun t ↦ bondPhase_chartFoldLinkField_of_interior hN u hint σ t) (fun α j ↦ ?_)
    (fun α j ↦ ?_) j
  · exact blockMean_cornerChart_row_eq hβ₁ hℓ (dvd_mul_left ℓ₁ L) hE φ₁' hyW _ α j
  · exact blockMean_cornerChart_row_eq hβ hLℓ dvd_rfl hE φL hyW _ α j

/-- **The rows under the cutoff are rows of the local operator along the chart**: every spinor
under the cutoff `h_k` is the image of a spinor of the auxiliary torus whose row of
`chartBlockedChamberDirac` is the row of `F` restricted along the chart
(`chartBlockedChamberDirac_row_eq`). -/
theorem exists_cornerChart_row_eq (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ : IsTorusBlocks (L * ℓ₁) β)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ) (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    {R : ℕ} (hwin : 3 * sc + 4 * R + 3 ≤ 4 * (L * ℓ₁ * J))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (ha : cosCubePartition sc k a.1.1 ≠ 0) :
    ∃ x, cornerChart (L * ℓ₁) J sc k x = some a ∧ ∀ y,
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x y =
        (blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
          (blockMean (fun v ↦ β v.1) φL) c * (cornerChart (L * ℓ₁) J sc k).symm.toMatrix :
            Matrix _ _ ℂ) a y := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  obtain ⟨y, hyW, hey, hdeep⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
    (a := L * ℓ₁) hNK hE hwin ha
  have hai : chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) ((y, a.1.2), a.2) = a := by
    simp only [chartIndex, hey, Prod.mk.eta]
  refine ⟨((y, a.1.2), a.2), chartPEquiv_eq_some_iff.2 ⟨hyW, hai⟩, fun j ↦ ?_⟩
  conv_rhs => rw [← hai]
  exact chartBlockedChamberDirac_row_eq γ w ρ hβ hβ₁ M hE u Γ φ₁' φL c
    (x := ((y, a.1.2), a.2)) (interior_of_deep (k := k) hwin hdeep) j

omit [NeZero N] in
/-- **The local operator of a corner has sup range `L ℓ₁`** on the auxiliary torus. -/
theorem torusSupDist_le_of_chartBlockedChamberDirac_ne_zero (M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (h : chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x y ≠ 0) :
    ZMod.torusSupDist x.1.1 y.1.1 ≤ L * ℓ₁ := by
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide J dvd_rfl : L * ℓ₁ ∣ chartSide (L * ℓ₁) J)
  have hβ₁a := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide J (dvd_mul_left ℓ₁ L) : ℓ₁ ∣ chartSide (L * ℓ₁) J)
  exact torusSupDist_le_of_blockedChamberDirac_ne_zero (ZMod.torusCast_single _) γ w ρ M _
    (β := fun y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J) ↦ fun ν ↦ (y ν).val / (L * ℓ₁))
    (β₁ := fun y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J) ↦ fun ν ↦ (y ν).val / ℓ₁)
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    (fun x ↦ hβa.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne _)) (ZMod.torusCast_single _) x)
    (fun _ _ h' ↦ hβa.nest hβ₁a h') Γ _ _ c h

/-- **The columns under the cutoff are columns of the local operator along the chart** (FBM1
(local-left-identity)): under the window condition at the sup range `L ℓ₁` of `F` (FBM1's
`M > 4 L`, `window_of_four_mul_lt`), every spinor under the cutoff `h_k` is the image of a spinor of
the auxiliary torus whose column of `chartBlockedChamberDirac` is the column of `F` along the
chart: the nonzero entries of the column join sites within sup distance `L ℓ₁`
(`torusSupDist_le_torusSupDist_chartSite`, `abs_chartOffset_sub_le_of_torusSupDist_le`), which lie
in the interior of the chamber, where the rows transport (`chartBlockedChamberDirac_row_eq`). -/
theorem exists_cornerChart_col_eq (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ : IsTorusBlocks (L * ℓ₁) β)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ) (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hb : cosCubePartition sc k b.1.1 ≠ 0) :
    ∃ y, cornerChart (L * ℓ₁) J sc k y = some b ∧ ∀ x,
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x y =
        ((cornerChart (L * ℓ₁) J sc k).toMatrix * blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c :
            Matrix _ _ ℂ) x b := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  obtain ⟨y, hyW, hey, hdeep⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
    (a := L * ℓ₁) hNK hE hwin hb
  have hbi : chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) ((y, b.1.2), b.2) = b := by
    simp only [chartIndex, hey, Prod.mk.eta]
  refine ⟨((y, b.1.2), b.2), chartPEquiv_eq_some_iff.2 ⟨hyW, hbi⟩, fun x ↦ ?_⟩
  have hmargin : ∀ ν, |chartOffset (L * ℓ₁) J sc k y ν| + ((L * ℓ₁ : ℕ) : ℤ) ≤
      ((L * ℓ₁ * J : ℕ) : ℤ) := fun ν ↦ by
    have := abs_chartOffset_add_le_of_deep hwin hdeep ν
    linarith
  -- the sites near `y` lie in the interior of the chamber
  have hnear : ZMod.torusSupDist x.1.1 y ≤ L * ℓ₁ →
      ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) J := fun hd ↦ by
    have hoff := abs_chartOffset_sub_le_of_torusSupDist_le (s := sc) (k := k) hmargin hd
    refine interior_of_abs_chartOffset_add_le (s := sc) (k := k) fun ν ↦ ?_
    have h1 := hoff ν
    have h2 := abs_chartOffset_add_le_of_deep hwin hdeep ν
    have h3 := abs_sub_abs_le_abs_sub (chartOffset (L * ℓ₁) J sc k x.1.1 ν)
      (chartOffset (L * ℓ₁) J sc k y ν)
    have hd' : (ZMod.torusSupDist x.1.1 y : ℤ) ≤ ((L * ℓ₁ : ℕ) : ℤ) := by exact_mod_cast hd
    linarith
  have hA : chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x ((y, b.1.2), b.2) ≠ 0 →
      ZMod.torusSupDist x.1.1 y ≤ L * ℓ₁ := fun h ↦
    torusSupDist_le_of_chartBlockedChamberDirac_ne_zero γ w ρ M u Γ φ₁' φL c h
  rw [toMatrix_mul_apply]
  by_cases hxW : x.1.1 ∈ chartWindow N (L * ℓ₁) J
  · rw [cornerChart, chartPEquiv_apply_of_mem hxW]
    dsimp only
    by_cases h0 : chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c x ((y, b.1.2), b.2) =
        0 ∧ blockedChamberDirac γ w ρ (ZMod.torusCast N) M u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) b = 0
    · rw [h0.1, h0.2]
    have hd : ZMod.torusSupDist x.1.1 y ≤ L * ℓ₁ := by
      rcases not_and_or.1 h0 with h | h
      · exact hA h
      · have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
        have h1 := torusSupDist_le_of_blockedChamberDirac_ne_zero (ZMod.torusCast_single N) γ w ρ M
          u
          (Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
          (fun x ↦ hβ.exists_photonCube hLℓ (ZMod.torusCast_single N) x)
          (fun _ _ h' ↦ hβ.nest hβ₁ h') Γ φ₁' φL c h
        rw [← hey] at h1
        simp only [chartIndex] at h1
        rw [ZMod.torusSupDist_comm]
        refine (torusSupDist_le_torusSupDist_chartSite (ZMod.torusCast_single N)
          (R := L * ℓ₁) (by omega) hN
          (by have := Nat.mul_le_mul_left (L * ℓ₁) (Nat.le_add_right J 1); omega) hdeep hxW
          ?_).trans ?_
        · rw [ZMod.torusSupDist_comm]; exact h1
        · rw [ZMod.torusSupDist_comm]; exact h1
    rw [chartBlockedChamberDirac_row_eq γ w ρ hβ hβ₁ M hE u Γ φ₁' φL c (hnear hd),
      cornerChart, mul_toMatrix_symm_chartPEquiv_apply]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hyW), hbi]
  · rw [show cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x = none from
      Option.eq_none_iff_forall_ne_some.2 fun a h ↦ hxW (chartPEquiv_eq_some_iff.1 h).1]
    dsimp only
    by_contra h
    exact hxW ((mem_chartWindow_iff hN _).2 fun ν ↦ by
      have := (hnear (hA h) ν).2; omega)

end Rows

/-! ### Volume independence -/

section Volume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

theorem chartOffset_eq_of_mod_eq {a : ℕ} {K₁ K₂ : ℕ} {k₁ : Fin (n + 1) → ZMod K₁}
    {k₂ : Fin (n + 1) → ZMod K₂} (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a) :
    chartOffset a J sc k₁ = chartOffset a J sc k₂ := by
  funext y ν
  have h : (sc * (k₁ ν).val + sc / 2) % a = (sc * (k₂ ν).val + sc / 2) % a := by
    rw [Nat.add_mod, hk ν, ← Nat.add_mod]
  simp only [chartOffset, h]

/-- **The cutoff along the chart is a function of the offsets.** -/
theorem cosCubePartition_chartSite {N K a : ℕ} [NeZero N] [NeZero a]
    {k : Fin (n + 1) → ZMod K} (hE : 2 * (a * (J + 1)) ≤ N)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J) :
    cosCubePartition sc k (chartSite (ZMod.torusCast N) a J sc k y) =
      ∏ ν, cosCutoff (((chartOffset a J sc k y ν).natAbs : ℝ) / sc) := by
  unfold cosCubePartition
  exact Finset.prod_congr rfl fun ν _ ↦ by
    rw [circleDist_chartSite_sub_cubeCorner_add hE hy ν]

/-- The chamber does not depend on the volume once it embeds, `2 a (J + 1) ≤ N`. -/
theorem mem_chartWindow_iff_of_le {N₁ N₂ a : ℕ} [NeZero a] (h₁ : 2 * (a * (J + 1)) ≤ N₁)
    (h₂ : 2 * (a * (J + 1)) ≤ N₂) (y : Fin (n + 1) → ZMod (chartSide a J)) :
    y ∈ chartWindow N₁ a J ↔ y ∈ chartWindow N₂ a J := by
  have := chartWidth_add_eq a J
  rw [mem_chartWindow_iff (by omega), mem_chartWindow_iff (by omega)]

variable (s) in
omit [DecidableEq s] in
/-- **The rows of the cutoff on the auxiliary torus do not depend on the volume** once
`2 a (J + 1) ≤ N₁, N₂`, for corners of one residue mod `a`. -/
theorem chartRows_eq_of_mod_eq {a N₁ N₂ K₁ K₂ : ℕ} [NeZero a] [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂} (h₁ : 2 * (a * (J + 1)) ≤ N₁)
    (h₂ : 2 * (a * (J + 1)) ≤ N₂) (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a) :
    chartRows s N₁ a J sc k₁ = chartRows s N₂ a J sc k₂ := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW := mem_chartWindow_iff_of_le (n := n) h₁ h₂
  ext x
  rw [mem_chartRows, mem_chartRows]
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨(hW _).1 hx, ?_⟩
    rwa [cosCubePartition_chartSite h₂ ((hW _).1 hx), ← hoff,
      ← cosCubePartition_chartSite h₁ hx]
  · rintro ⟨hx, hc⟩
    refine ⟨(hW _).2 hx, ?_⟩
    rwa [cosCubePartition_chartSite h₁ ((hW _).2 hx), hoff,
      ← cosCubePartition_chartSite h₂ hx]

/-- **The local operator of a corner depends only on the data along its chart**
(FBM1 §3.3: "`S_□` reads `A` only in `W_□`"): two tori, the first with `2 a (J + 1) ≤ N₁`, whose
data agree
along the charts of two corners on the chamber (the link field on the links based there and the
phases) have the same operator on the auxiliary torus. -/
theorem chartBlockedChamberDirac_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (M : ℝ) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → Circle}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → Circle}
    {φ₁ φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → Circle}
    {φ₂ φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, μ)))
    (hφ : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ σ,
      φ₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, σ) =
        φ₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, σ))
    (hφL : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, σ)) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k₁ u₁ Γ φ₁ φL₁ c =
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k₂ u₂ Γ φ₂ φL₂ c := by
  have hN : chartWidth (L * ℓ₁) J ≤ N₁ := by
    have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hF : ∀ y, chartFold (L * ℓ₁) J y ∈ chartWindow (n := n) N₁ (L * ℓ₁) J :=
    fun y ↦ chartFold_mem_chartWindow hN y
  rw [chartBlockedChamberDirac, chartBlockedChamberDirac,
    chartFoldLinkField_congr fun y μ ↦ hu _ (hF y) μ]
  congr 2
  · funext v; exact hφ _ (hF v.1) v.2
  · funext v; exact hφL _ (hF v.1) v.2

/-- **The local inverses do not depend on the volume** (the property CV1 Proposition 5.2 needs):
under the hypotheses of `chartBlockedChamberDirac_eq_of_chart`, the entries of the local inverses
at two chamber spinors over the chamber agree along the two charts of their window
`J = ⌊3 (s / (L ℓ₁)) / 2⌋`. -/
theorem blockedLocalInverse_apply_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁)
    (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂) (M : ℝ) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → Circle}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → Circle}
    {φ₁ φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → Circle}
    {φ₂ φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, μ)))
    (hφ : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ σ,
      φ₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, σ) =
        φ₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, σ))
    (hφL : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, σ))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    blockedLocalInverse γ w ρ L ℓ₁ M sc k₁ u₁ Γ φ₁ φL₁ c
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
      blockedLocalInverse γ w ρ L ℓ₁ M sc k₂ u₂ Γ φ₂ φL₂ c
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := by
  subst hJw
  have hW := mem_chartWindow_iff_of_le (n := n) h₁ h₂
  rw [blockedLocalInverse, blockedLocalInverse, cornerChart, cornerChart,
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem hx)
      (chartPEquiv_apply_of_mem hy),
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem ((hW _).1 hx))
      (chartPEquiv_apply_of_mem ((hW _).1 hy)),
    chartBlockedChamberDirac_eq_of_chart γ w ρ h₁ M Γ c hu hφ hφL]

end Volume

/-! ### The folded chart on aligned blocks -/

section Fold

variable {n N K : ℕ} [NeZero N] {J sc : ℕ} {k : Fin (n + 1) → ZMod K}

/-- **Within one aligned block of side `a`, the fold respects the aligned blocks of side
`b ∣ a`**: both sites lie on one side of the planes of the fold. -/
theorem val_chartFold_div_eq_iff {a b : ℕ} [NeZero a] (hb : 0 < b) (hba : b ∣ a)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} {ν : Fin (n + 1)}
    (h : (y ν).val / a = (y' ν).val / a) :
    (chartFold a J y ν).val / b = (chartFold a J y' ν).val / b ↔
      (y ν).val / b = (y' ν).val / b := by
  obtain ⟨c, hc⟩ := dvd_chartWidth J hba
  obtain ⟨c', hc'⟩ := dvd_chartWidth J (dvd_refl a)
  have key : (y ν).val < chartWidth a J ↔ (y' ν).val < chartWidth a J := by
    rw [hc', mul_comm, ← Nat.div_lt_iff_lt_mul (NeZero.pos a),
      ← Nat.div_lt_iff_lt_mul (NeZero.pos a), h]
  have hHb : chartWidth a J / b = c := by rw [hc, Nat.mul_div_cancel_left _ hb]
  have h1 : (y ν).val / b < 2 * c := by
    rw [Nat.div_lt_iff_lt_mul hb]
    have : (y ν).val < 2 * chartWidth a J := (y ν).val_lt
    rw [hc] at this
    linarith
  have h2 : (y' ν).val / b < 2 * c := by
    rw [Nat.div_lt_iff_lt_mul hb]
    have : (y' ν).val < 2 * chartWidth a J := (y' ν).val_lt
    rw [hc] at this
    linarith
  simp only [chartFold, ZMod.val_reflectFold_div (chartSide_eq a J) hb (dvd_chartWidth J hba),
    key, hHb]
  split_ifs <;> omega

/-- **The fold is injective on the aligned blocks of side `a`.** -/
theorem eq_of_chartFold_eq {a : ℕ} [NeZero a] {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (h : ∀ ν, (y ν).val / a = (y' ν).val / a) (he : chartFold a J y = chartFold a J y') :
    y = y' := by
  funext ν
  have := (val_chartFold_div_eq_iff (b := 1) one_pos (one_dvd a) (h ν)).1 (by rw [he])
  simp only [Nat.div_one] at this
  exact ZMod.val_injective _ this

/-- **Blocks along the folded chart**: within one aligned block of side `a` of the auxiliary
torus, the aligned blocks of side `b ∣ a` correspond to those of `(ℤ/N)^(n+1)` under
`chartSite ∘ chartFold`. -/
theorem chart_block_iff_chartFold {a : ℕ} [NeZero a] {b : ℕ} {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β) (hb : 0 < b) (hba : b ∣ a)
    (hE : 2 * (a * (J + 1)) ≤ N) {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (h : ∀ ν, (y ν).val / a = (y' ν).val / a) :
    (fun ν ↦ (y ν).val / b) = (fun ν ↦ (y' ν).val / b) ↔
      β (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y)) =
        β (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y')) := by
  have hN : chartWidth a J ≤ N := by have := chartWidth_add_eq a J; omega
  rw [← chart_block_iff hβ hb hba hE (chartFold_mem_chartWindow hN y)
    (chartFold_mem_chartWindow hN y'), funext_iff, funext_iff]
  exact forall_congr' fun ν ↦ (val_chartFold_div_eq_iff hb hba (h ν)).symm

/-- **The folded chart does not shrink distances within an aligned block of side `a`.** -/
theorem torusDist_le_torusDist_chartSite_chartFold {a : ℕ} [NeZero a] (hE : 2 * (a * (J + 1)) ≤ N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (h : ∀ ν, (y ν).val / a = (y' ν).val / a) :
    torusDist y y' ≤ torusDist (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y))
      (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y')) := by
  refine sum_le_sum fun ν _ ↦ ?_
  rw [chartSite_apply (ZMod.torusCast_single N), chartSite_apply (ZMod.torusCast_single N),
    add_sub_add_left_eq_sub, ← Int.cast_sub]
  have hoff : chartOffset a J sc k (chartFold a J y) ν - chartOffset a J sc k (chartFold a J y') ν =
      ((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val := by
    simp only [chartOffset]
    ring
  rw [hoff]
  obtain ⟨c', hc'⟩ := dvd_chartWidth J (dvd_refl a)
  have key : (y ν).val < chartWidth a J ↔ (y' ν).val < chartWidth a J := by
    rw [hc', mul_comm, ← Nat.div_lt_iff_lt_mul (NeZero.pos a),
      ← Nat.div_lt_iff_lt_mul (NeZero.pos a), h]
  have hv : (y ν).val < 2 * chartWidth a J := (y ν).val_lt
  have hv' : (y' ν).val < 2 * chartWidth a J := (y' ν).val_lt
  have hd := Nat.div_add_mod (y ν).val a
  have hd' := Nat.div_add_mod (y' ν).val a
  have hm := Nat.mod_lt (y ν).val (NeZero.pos a)
  have hm' := Nat.mod_lt (y' ν).val (NeZero.pos a)
  rw [h ν] at hd
  have hfold : |((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val| =
      |((y ν).val : ℤ) - (y' ν).val| ∧
        |((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val| < a := by
    simp only [chartFold, ZMod.val_reflectFold (chartSide_eq a J), key]
    split_ifs with hlt
    · constructor
      · rfl
      · rw [abs_lt]; constructor <;> omega
    · have h3 : ¬ (y ν).val < chartWidth a J := fun h' ↦ hlt (key.1 h')
      constructor
      · rw [abs_eq_abs]; right; omega
      · rw [abs_lt]; constructor <;> omega
  have h2 : (2 * a : ℤ) ≤ N := by
    have := Nat.le_mul_of_pos_right a (by omega : 0 < J + 1)
    exact_mod_cast (by omega : 2 * a ≤ N)
  have heq : ((((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val : ℤ) :
      ZMod N).valMinAbs = ((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have := abs_lt.1 hfold.2
    constructor <;> linarith
  rw [heq]
  have hnat : (((chartFold a J y ν).val : ℤ) - (chartFold a J y' ν).val).natAbs =
      (((y ν).val : ℤ) - (y' ν).val).natAbs := by
    rw [← Int.natAbs_abs, hfold.1, Int.natAbs_abs]
  rw [hnat]
  have hle : (y ν - y' ν).valMinAbs.natAbs ≤ (((y ν).val : ℤ) - (y' ν).val).natAbs :=
    ZMod.natAbs_min_of_le_div_two _ _ _ (by rw [ZMod.coe_valMinAbs]; push_cast; simp)
      (ZMod.natAbs_valMinAbs_le _)
  exact_mod_cast hle

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype s] in
/-- **The block pullback of an aligned block mean along the folded chart** is the block mean of
the auxiliary torus at the pulled back phases. -/
theorem blockPullback_chartFold_blockMean {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {b : ℕ}
    {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β)
    (hb : 0 < b) (hbL : b ∣ L * ℓ₁) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) :
    blockPullback (s := s) (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
        (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMean (fun v ↦ β v.1) φ) =
      blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / b)
        (fun v ↦ φ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
          v.2)) :=
  blockPullback_blockMean (β₁ := fun y ν ↦ (y ν).val / b)
    (fun y y' h ↦ funext fun ν ↦ by
      obtain ⟨c, hc⟩ := hbL
      have e : ∀ x : ℕ, x / (L * ℓ₁) = x / b / c := fun x ↦ by rw [Nat.div_div_eq_div_mul, hc]
      rw [e, e, congrFun h ν])
    (fun y y' h ↦ chart_block_iff_chartFold hβ hb hbL hE fun ν ↦ congrFun h ν)
    (fun y ↦ card_chart_block hβ hb hbL y _) φ

/-- **The local operator of a corner is the blocked operator of the folded data** (FBM1 §3.3,
`F_y(A^W)`): on the auxiliary torus its means are the block pullbacks of the means of `F` along
`chartSite ∘ chartFold`, over the aligned blocks of side `L ℓ₁`. -/
theorem chartBlockedChamberDirac_eq_blockPullback {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ : IsTorusBlocks (L * ℓ₁) β)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c =
      blockedChamberDirac γ w ρ (ZMod.torusCast (chartSide (L * ℓ₁) J)) M
        (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u) (1 ⊗ₖ Γ)
        (blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
          (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMean (fun v ↦ β₁ v.1) φ₁'))
        (blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
          (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMean (fun v ↦ β v.1) φL)) c := by
  rw [blockPullback_chartFold_blockMean hβ₁ (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))
      (dvd_mul_left ℓ₁ L) hE,
    blockPullback_chartFold_blockMean hβ (Nat.pos_of_ne_zero (NeZero.ne _)) (dvd_refl _) hE]
  rfl

end Fold

/-! ### The bounds of the local inverses -/

section Bounds

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  {k : Fin (n + 1) → ZMod K} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The chamber of an aligned window lies over the neighbouring cubes**: for blocks of side
`a ∣ s` on the torus of side `N = s K`, the `2 J + 1` blocks around the centre block
`s k + a ⌊⌊s/2⌋/a⌋` lie in `[s k - s, s k + 2 s)` once `a J ≤ s + a ⌊⌊s/2⌋/a⌋` and
`a ⌊⌊s/2⌋/a⌋ + a (J + 1) ≤ 2 s` (FBM1's window: `chartBounds_three_mul_div_two`). -/
theorem chartSite_mem_cubeSites_of_dvd {a : ℕ} [NeZero a] (hNK : sc * K = N) (hdvd : a ∣ sc)
    (h1 : a * J ≤ sc + a * (sc / 2 / a)) (h2 : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, (y ν).val < chartWidth a J) :
    chartSite (ZMod.torusCast N) a J sc k y ∈ cubeSites sc K (cubeNeighbours k) := by
  refine mem_cubeSites_cubeNeighbours_of_le_of_lt hNK
    (t := fun ν ↦ ((sc * (k ν).val + sc / 2 : ℕ) : ℤ) + chartOffset a J sc k y ν)
    (fun ν ↦ by rw [chartSite, apply_eq_intCast_of_single (ZMod.torusCast_single N)])
    (fun ν ↦ ?_) (fun ν ↦ ?_) <;>
  · have := chartOffset_mem_Ico_of_dvd (k := k) hdvd h1 h2 hy ν
    push_cast
    omega

/-- **FBM1's chamber lies over `W_□`** (FBM1 §3.3): for `a ∣ s` with `s / a` odd, the chamber of
the window `J = ⌊3 (s / a) / 2⌋` (`3 s / a` blocks, width `3 s`) lies over the neighbouring cubes
`□_k^{~1}`. -/
theorem chartSite_mem_cubeSites_three_mul_div_two {a : ℕ} [NeZero a] (hNK : sc * K = N)
    (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    {y : Fin (n + 1) → ZMod (chartSide a (3 * (sc / a) / 2))}
    (hy : ∀ ν, (y ν).val < chartWidth a (3 * (sc / a) / 2)) :
    chartSite (ZMod.torusCast N) a (3 * (sc / a) / 2) sc k y ∈ cubeSites sc K (cubeNeighbours k) :=
  chartSite_mem_cubeSites_of_dvd hNK hdvd (chartBounds_three_mul_div_two hdvd hodd).1
    (chartBounds_three_mul_div_two hdvd hodd).2 hy

theorem chartSite_mem_cubeSites {a : ℕ} [NeZero a] (hNK : sc * K = N) (hdvd : a ∣ sc)
    (h1 : a * J ≤ sc + a * (sc / 2 / a)) (h2 : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J) :
    chartSite (ZMod.torusCast N) a J sc k y ∈ cubeSites sc K (cubeNeighbours k) :=
  chartSite_mem_cubeSites_of_dvd hNK hdvd h1 h2 fun ν ↦ by
    simp only [chartWindow, mem_filter, mem_univ, true_and] at hy
    exact (hy ν).1

/-- **The fold lands over the neighbouring cubes.** -/
theorem chartSite_chartFold_mem_cubeSites {a : ℕ} [NeZero a] (hNK : sc * K = N) (hdvd : a ∣ sc)
    (h1 : a * J ≤ sc + a * (sc / 2 / a)) (h2 : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartSite (ZMod.torusCast N) a J sc k (chartFold a J y) ∈ cubeSites sc K (cubeNeighbours k) :=
  chartSite_mem_cubeSites_of_dvd hNK hdvd h1 h2 (val_chartFold_lt y)

/-- **Two sites of one aligned block of the auxiliary torus fold over one aligned block.** -/
theorem eq_of_val_div_eq_chartFold {a : ℕ} [NeZero a] {b : ℕ} {B' : Type*}
    {β' : (Fin (n + 1) → ZMod N) → B'} (hβ' : IsTorusBlocks b β') (hb : 0 < b) (hbL : b ∣ a)
    (hE : 2 * (a * (J + 1)) ≤ N) {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (h : ∀ ν, (y' ν).val / b = (y ν).val / b) :
    β' (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y')) =
      β' (chartSite (ZMod.torusCast N) a J sc k (chartFold a J y)) := by
  have hN : chartWidth a J ≤ N := by
    have := chartWidth_add_eq a J; omega
  exact (chart_block_iff hβ' hb hbL hE (chartFold_mem_chartWindow hN y')
    (chartFold_mem_chartWindow hN y)).1 (funext fun ν ↦ val_chartFold_div_eq hb hbL (h ν))

/-- The corner of the aligned block of side `b` of a site of the auxiliary torus. -/
theorem val_natCast_div_mul_div {M b : ℕ} [NeZero M] (hb : 0 < b) (x : ZMod M) :
    (((x.val / b * b : ℕ) : ZMod M)).val / b = x.val / b := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt x.val_lt),
    Nat.mul_div_cancel _ hb]

omit [NeZero N] in
/-- **The local operator is a localized operator of the whole auxiliary torus**: the window of
`localBlockedChamberDirac` is everything, so its gauge `g` does not enter. -/
theorem chartBlockedChamberDirac_eq_localBlockedChamberDirac (M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    (g : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) → Circle) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c =
      localBlockedChamberDirac (ZMod.torusCast (chartSide (L * ℓ₁) J)) γ w ρ
        (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) M
        (fun _ ↦ True) (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u) g Γ
        (fun v ↦ φ₁' (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
          v.2)) 1
        (fun v ↦ φL (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
          v.2)) c := by
  rw [chartBlockedChamberDirac, localBlockedChamberDirac]
  have hu : localLinkField (ZMod.torusCast (chartSide (L * ℓ₁) J)) (fun _ ↦ True)
      (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u) g =
        chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u :=
    funext fun b ↦ by simp only [localLinkField, ite_true]
  rw [hu]
  congr 2 <;> funext v <;> simp only [localPhase, imp_true_iff, ite_true]

/-- **The pulled-back data are near a pure gauge** (FBM1 §3.3: `A = B + dλ` on `W_□` gives
`A^W = B^W + dλ^W`): if the links of `F` are within `δ` and its phases within `δφ` of the pure
gauge `g` on the enlarged cube (up to block-constant phases), then on the whole auxiliary torus
the links and phases of `chartBlockedChamberDirac` are within `δ` and `δφ` of the pure gauge
`g ∘ chartSite ∘ chartFold` with the
reference fine phase `1` (up to block-constant phases): the fold maps aligned blocks into aligned
blocks (`eq_of_val_div_eq_chartFold`), and the reference fine phases `φ₁` are constant on the fine
blocks (`eq_of_blockMean_one_mul_blockMean_eq`), so they are absorbed in the block-constant
correction. -/
theorem chartData_near_gauge [Nonempty s] {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) {δ δφ : ℝ} (hδ : 0 ≤ δ)
    (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)))
    (hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 →
      Circle)
    (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hL₁ : blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (g : (Fin (n + 1) → ZMod N) → Circle)
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
          (φ₁ v * g v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ δφ)
    (hφL : ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) - (g v.1 * cL (β v.1) : Circle)‖ ≤
        δφ) :
    (∀ e, ‖((chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u e : Circle) : ℂ) -
        gaugeLinkField (ZMod.torusCast _)
          (fun y ↦ g (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J y))) e‖ ≤
          δ) ∧
    (∃ c₁ : (Fin (n + 1) → ℕ) → Circle,
      ∀ v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)),
        ‖(φ₁' (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1), v.2) :
          ℂ) - ((1 : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)) →
            Circle) v * g (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k
              (chartFold (L * ℓ₁) J v.1)) * c₁ (fun ν ↦ (v.1 ν).val / ℓ₁) : Circle)‖ ≤ δφ) ∧
    ∃ cL : (Fin (n + 1) → ℕ) → Circle,
      ∀ v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)),
        ‖(φL (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1), v.2) :
          ℂ) - (g (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1)) *
            cL (fun ν ↦ (v.1 ν).val / (L * ℓ₁)) : Circle)‖ ≤ δφ := by
  classical
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hφc : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      β₁ v'.1 = β₁ v.1 → φ₁ v' = φ₁ v := fun v v' h ↦
    eq_of_blockMean_one_mul_blockMean_eq (s := s) (fun _ _ h' ↦ hβ.nest hβ₁ h') hL₁ h
  set F := fun y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J) ↦
    chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J y) with hFdef
  obtain ⟨c₁, hc₁⟩ := hφ₁
  obtain ⟨cL, hcL⟩ := hφL
  refine ⟨fun e ↦ ?_,
    ⟨fun j ↦ φ₁ (F fun ν ↦ ((j ν * ℓ₁ : ℕ) : ZMod _), 1) *
      c₁ (β₁ (F fun ν ↦ ((j ν * ℓ₁ : ℕ) : ZMod _))), fun v ↦ ?_⟩,
    ⟨fun j ↦ cL (β (F fun ν ↦ ((j ν * (L * ℓ₁) : ℕ) : ZMod _))), fun v ↦ ?_⟩⟩
  · rw [← chartFoldLinkField_gaugeLinkField]
    exact norm_chartFoldLinkField_sub_le _ hδ (fun y μ ↦ hu _ μ
      (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ y)) e
  · have hb : β₁ (F fun ν ↦ (((v.1 ν).val / ℓ₁ * ℓ₁ : ℕ) : ZMod _)) = β₁ (F v.1) :=
      eq_of_val_div_eq_chartFold hβ₁ hℓ (dvd_mul_left ℓ₁ L) (by omega) fun ν ↦
        val_natCast_div_mul_div hℓ _
    have hrep : φ₁ (F fun ν ↦ (((v.1 ν).val / ℓ₁ * ℓ₁ : ℕ) : ZMod _), 1) *
        c₁ (β₁ (F fun ν ↦ (((v.1 ν).val / ℓ₁ * ℓ₁ : ℕ) : ZMod _))) =
        φ₁ (F v.1, v.2) * c₁ (β₁ (F v.1)) := by
      rw [hb, hφc (F v.1, v.2) (F fun ν ↦ (((v.1 ν).val / ℓ₁ * ℓ₁ : ℕ) : ZMod _), 1) hb]
    refine Eq.trans_le ?_
      (hc₁ (F v.1, v.2) (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v.1))
    dsimp only
    rw [hrep, Pi.one_apply, one_mul, mul_left_comm, ← mul_assoc]
  · have hb : β (F fun ν ↦ (((v.1 ν).val / (L * ℓ₁) * (L * ℓ₁) : ℕ) : ZMod _)) = β (F v.1) :=
      eq_of_val_div_eq_chartFold hβ hLℓ dvd_rfl (by omega) fun ν ↦ val_natCast_div_mul_div hLℓ _
    refine Eq.trans_le ?_
      (hcL (F v.1, v.2) (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v.1))
    dsimp only
    rw [hb]

/-- **The local operator of a corner is invertible with the bound of Proposition 3.2**
(FBM1 (local-inverse-bounds)): if the blocked operators of the auxiliary torus at links within
`δ` and phases within `δφ` of the zero field are invertible with `N(F⁻¹) ≤ D`, and the links and
phases of `F` are within `δ` and `δφ` of the pure gauge `g` on the enlarged cube (up to
block-constant phases), then so is `chartBlockedChamberDirac`: its data are as close to the pure
gauge `g ∘ chartSite ∘ chartFold` on the whole auxiliary torus (`chartData_near_gauge`), and FBM1
conjugates by that gauge. -/
theorem isUnit_and_weightedRowNorm_inv_chartBlockedChamberDirac_le {B B₁ : Type*}
    [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ : IsTorusBlocks (L * ℓ₁) β)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    (ω : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s →
      ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s → ℝ≥0)
    {D δ δφ : ℝ} (hD : 0 ≤ D)
    (hsmall : ∀ (v : CubicalCell (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) (Fin (n + 1)) 1 →
        Circle) (ψ₁ ψL : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)) →
        Circle), (∀ e, ‖(v e : ℂ) - 1‖ ≤ δ) → (∀ x, ‖(ψ₁ x : ℂ) - 1‖ ≤ δφ) →
      (∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δφ) →
      IsUnit (blockedChamberDirac γ w ρ (ZMod.torusCast _) M v (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) ψ₁)
        (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) ψL) c) ∧
      (weightedRowNorm ω (blockedChamberDirac γ w ρ (ZMod.torusCast _) M v (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) ψ₁)
        (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) ψL) c)⁻¹ : ℝ) ≤ D)
    (hδ : 0 ≤ δ) (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)))
    (hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hL₁ : blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (g : (Fin (n + 1) → ZMod N) → Circle)
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
          (φ₁ v * g v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ δφ)
    (hφL : ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) - (g v.1 * cL (β v.1) : Circle)‖ ≤
        δφ) :
    IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c) ∧
      (weightedRowNorm ω (chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c)⁻¹ : ℝ) ≤
        D := by
  classical
  rcases isEmpty_or_nonempty s with hs | hs
  · exact ⟨isUnit_of_subsingleton _, by
      rw [show weightedRowNorm ω (chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c)⁻¹ = 0
        from le_antisymm (weightedRowNorm_le_iff.2 fun i ↦ isEmptyElim i.2) zero_le]
      exact_mod_cast hD⟩
  obtain ⟨hu', ⟨c₁, hφ₁'⟩, ⟨cL, hφL'⟩⟩ :=
    chartData_near_gauge hβ hβ₁ hδ hNK hdvd hJ₁ hJ₂ hE u φ₁' φ₁ φL hL₁ g hu hφ₁ hφL
  rw [chartBlockedChamberDirac_eq_localBlockedChamberDirac γ w ρ M u Γ φ₁' φL c
    (fun y ↦ g (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J y)))]
  exact isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le (ZMod.torusCast _) γ w ρ
    (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) M Γ 1 c ω
    (fun v ψ₁ ψL hv h1 hL ↦ hsmall v ψ₁ ψL hv (fun x ↦ by simpa using h1 x) hL) hδ
    ((norm_nonneg _).trans (hφL' (0, 1))) _ _ _ _ _
    (fun x μ _ ↦ hu' _) ⟨c₁, fun v _ ↦ hφ₁' v⟩ ⟨cL, fun v _ ↦ hφL' v⟩

end Bounds

/-! ### The parametrix with the local inverses of FBM1 §3.3 -/

section Spec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The parametrix of the blocked inverse with the local inverses of FBM1 §3.3**
((local-inverse-bounds), (local-right-identity), (cutoff-commutator-bound), (parametrix-right)).
On the torus `(ℤ/N)^(n+1)`, `N = s K`, with aligned blocks of sides `ℓ₁` and `L ℓ₁`
(`IsTorusBlocks`), cubes of side `s > 4 L ℓ₁` (FBM1 l.291, `M > 4 L`) with cutoffs
`h_k = cosCubePartition s k`,
FBM1's window hypotheses `L ℓ₁ ∣ s`, `s / (L ℓ₁)` odd (FBM1 l.253: `M ≥ L²` a power of the odd
`L`; l.1102) and `3 s + L ℓ₁ ≤ N` (from FBM1 l.254, `ℓ ≥ 13 L M`; `window_hypotheses_of_pow`),
the local operators on FBM1's window `J = ⌊3 (s / (L ℓ₁)) / 2⌋`,
and links within `δ` and phases within `ℓ₁ δ` of the pure gauge `g_k` on each enlarged cube `W_k`
(`C_V δ C ℓ₁ ≤ 1/2`):
the operators `chartBlockedChamberDirac` of the auxiliary tori are invertible with
`N(F_aux⁻¹) ≤ 2 C ℓ₁`, the local inverses
`S_k = res F_aux⁻¹ ext` (`blockedLocalInverse`) have `N(S_k) ≤ 2 C ℓ₁`, the commutators satisfy
`N(⁅h_k, F⁆) ≤ C_C / s`, `F ∑_k h_k S_k h_k = 1 - ∑_k ⁅h_k, F⁆ S_k h_k`, and the majorants of the
two families are at most `2^(n+1) 2 C ℓ₁` and `2^(n+1) (C_C / s) 2 C ℓ₁`. The constants depend only
on the dimension, the spin matrices, the weights, `ρ`, `L`, `b`, `κ`; the local inverses do not
depend on `N` (`blockedLocalInverse_apply_eq_of_chart`). -/
theorem exists_parametrix_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      (∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c) : ℝ) ≤
            2 * (C * ℓ₁)) ∧
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc) ∧
      (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) *
          ∑ k : Fin (n + 1) → ZMod K, cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k =
        1 - ∑ k : Fin (n + 1) → ZMod K, ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (n + 1) * (2 * (C * ℓ₁)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, hsf⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small
    γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K' := (1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (ϑ * (n + 1) * L)) with hK'def
  have hcw : 0 ≤ cw := by positivity
  have hK' : 0 ≤ K' := by positivity
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, Real.pi * (Real.exp ϑ * (Fintype.card s * cw) + 4 * (b * (((n : ℝ)
    + 1) * L * K'))), by positivity, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
      ↦ ?_⟩
  set J := 3 * (sc / (L * ℓ₁)) / 2 with hJw
  set CC := Real.pi * (Real.exp ϑ * (Fintype.card s * cw) + 4 * (b * (((n : ℝ) + 1) * L * K')))
    with hCCdef
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hβ := fun x ↦ hβt.exists_photonCube hLℓ0 hp x
  have hβ₁ := fun x ↦ hβ₁t.exists_photonCube (NeZero.pos ℓ₁) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun x x' h ↦ hβt.nest hβ₁t h
  have hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)) :=
    (chartBounds_three_mul_div_two hdvd hodd).1
  have hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc :=
    (chartBounds_three_mul_div_two hdvd hodd).2
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin0 : 3 * sc + 4 * 0 + 3 ≤ 4 * (L * ℓ₁ * J) :=
    window_three_mul_div_two hdvd hodd (R := 0) (by omega)
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hpe : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hR4 : 4 * ((L * ℓ₁ : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set h := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix (s := s) (N := N) sc k with hhdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    blockedLocalInverse γ w ρ L ℓ₁ Mm sc k u Γ φ₁' φL c with hSdef
  -- the local inverses on the auxiliary torus
  set ω' := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hTa := isTorusBlocks_val_div (ι := Fin (n + 1)) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J dvd_rfl)
  have hT₁a := isTorusBlocks_val_div (ι := Fin (n + 1)) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J (dvd_mul_left ℓ₁ L))
  have hdiv : ∀ a : ℕ, a / (L * ℓ₁) = a / ℓ₁ / L := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hL₁a : blockMean (s := s) (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin (n + 1)) ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 *
        blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) 1 =
      blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 := by
    have e : (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)) ↦
        fun ν ↦ (v.1 ν).val / (L * ℓ₁)) = (fun j : Fin (n + 1) → ℕ ↦ fun ν ↦ j ν / L) ∘
          (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) := by
      funext v ν
      exact hdiv _
    rw [e]
    exact blockMean_one_comp_mul_blockMean_one _ _
  have hlocA : ∀ k, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c) ∧
      (weightedRowNorm ω' (chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c)⁻¹ :
        ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦
    isUnit_and_weightedRowNorm_inv_chartBlockedChamberDirac_le γ w ρ hβt hβ₁t Mm Γ c ω'
      (by positivity) (fun v ψ₁ ψL hv hψ₁ hψL ↦ (hsf (chartSide (L * ℓ₁) J) (ZMod.torusCast _)
        (ZMod.torusCast_single _) ℓ₁ (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (fun x ↦ hTa.exists_photonCube hLℓ0 (ZMod.torusCast_single _) x)
        (fun y ν ↦ (y ν).val / ℓ₁)
        (fun x ↦ hT₁a.exists_photonCube (NeZero.pos ℓ₁) (ZMod.torusCast_single _) x)
        (fun _ _ h' ↦ hTa.nest hT₁a h') 1 hL₁a Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 v ψ₁ ψL
        δ hδ hv (fun x ↦ by simpa using hψ₁ x) hψL hsmall).imp_right And.left)
      (δφ := ℓ₁ * δ) hδ hNK hdvd hJ₁ hJ₂ hE u φ₁' φ₁ φL hL₁ (g k)
      (fun x μ hx ↦ by rw [← hpe]; exact hu k x μ hx) (hφ₁ k) (hφL k)
  have hG : ∀ k, (weightedRowNorm ω (Sk k) : ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦ by
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_chartInverse_le (ω' := ω')
      (cornerChart (L * ℓ₁) J sc k) _ ?_)).trans ?_
    · intro x y a a' hx hy
      obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
      obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
      rw [hωdef, hω'def, ← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (torusDist_chartSite_le (ZMod.torusCast_single N) hxW hyW)
        hϑℓ
    · rw [← nonsing_inv_eq_ringInverse]
      exact (hlocA k).2
  -- the commutators
  have hcK : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      (hdisk a).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ Real.exp (ϑ * (n + 1) * L) := by
    intro a a' hβa
    have hd := torusDist_le_of_block_eq hp hβ hβa
    rw [hωdef, coe_expWeight, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hcomm : ∀ k, (weightedRowNorm ω ⁅h k, F⁆ : ℝ) ≤ CC / sc := fun k ↦ by
    have hf₁ : ∀ x y : Fin (n + 1) → ZMod N, torusDist x y ≤ 1 →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤ Real.pi / sc := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        calc Real.pi / sc * torusDist x y ≤ Real.pi / sc * 1 :=
              mul_le_mul_of_nonneg_left hxy (by positivity)
          _ = _ := mul_one _)
    have hfR : ∀ x y : Fin (n + 1) → ZMod N, β x = β y →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤
          Real.pi / sc * (((n : ℝ) + 1) * L * ℓ₁) := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        refine mul_le_mul_of_nonneg_left ((torusDist_le_of_block_eq hp hβ hxy).trans
          (le_of_eq ?_)) (by positivity)
        push_cast
        ring)
    refine (coe_weightedRowNorm_lie_blockedChamberDirac_le hp hγ hγγ w ρ Mm hϑℓ hnest hΓ hΓΓ u
      φ₁' φL c (cosCubePartition sc k) (by positivity) (by positivity) (Real.exp_pos _).le hf₁
      hfR hωK).trans ?_
    exact lie_bound_arith (E := Real.exp (ϑ / ℓ₁)) (X := Fintype.card s * cw)
      (lam₁ := Real.pi / sc) (R := ((n : ℝ) + 1) * L) (K := K') hℓ₁1 hscR (by positivity) hK'
      (by positivity) hcK rfl (Real.exp_le_exp.2 (div_le_self hϑ.le hℓ₁1))
  -- the partition of unity
  have hpart : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffMatrix, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← sum_cosCubePartition_sq_eq_one hNK hsc0 hK b.1.1]
      push_cast
      simp [sq]
    · simp [hab]
  -- the local identities (FBM1 (local-right-identity))
  have hlocid : ∀ k, h k * F * Sk k * h k = h k * h k := fun k ↦
    cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal (cornerChart (L * ℓ₁) J sc k) (hlocA k).1
      fun a ha ↦ exists_cornerChart_row_eq γ w ρ hp hβt hβ₁t Mm hNK (by omega) (R := 0) hwin0 u Γ
        φ₁' φL c ha
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        ZMod.torusSupDist a.1.1 y ≤ L * ℓ₁ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNₚ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (h k * Sk k * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have h0 := hS0 k hk x.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
    simp [hhdef, cutoffMatrix, mul_diagonal, diagonal_mul, h0]
  have hsupp : ∀ x e, F x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁ := fun x e hxe ↦
    torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ Mm u hLℓ hβ hnest Γ φ₁' φL c hxe
  have hNₜ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (⁅h k, F⁆ * Sk k * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have hz : ∀ e, ⁅h k, F⁆ x e = 0 := fun e ↦ by
      simp only [hhdef, cutoffMatrix]
      rw [lie_diagonal_apply]
      by_cases hxe : F x e = 0
      · simp [hxe]
      · rw [hS0 k hk x.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _),
          hS0 k hk e.1.1 (hsupp x e hxe)]
        simp
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun e _ ↦ by rw [hz e, zero_mul]
  -- the norms
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _) hωd
  have hsand : ∀ (k : Fin (n + 1) → ZMod K) (X : Matrix
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
      weightedRowNorm ω (X * Sk k * h k) ≤
        weightedRowNorm ω X * weightedRowNorm ω (Sk k) := fun k X ↦
    (weightedRowNorm_mul_le hωm _ _).trans ((mul_le_mul_of_nonneg_left (hh1 k) zero_le).trans
      (by rw [mul_one]; exact weightedRowNorm_mul_le hωm _ _))
  have hc : ∀ k, weightedRowNorm ω (h k * Sk k * h k) ≤
      (2 * (C * ℓ₁)).toNNReal := fun k ↦ by
    refine (hsand k (h k)).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (hh1 k)).trans (hG k)
  have hε : ∀ k, weightedRowNorm ω (⁅h k, F⁆ * Sk k * h k) ≤
      (CC / sc * (2 * (C * ℓ₁))).toNNReal := fun k ↦ by
    refine (hsand k ⁅h k, F⁆).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact mul_le_mul (hcomm k) (hG k) (NNReal.coe_nonneg _) (by positivity)
  refine ⟨fun k ↦ ⟨(hlocA k).1, by rw [← nonsing_inv_eq_ringInverse]; exact (hlocA k).2,
    hG k⟩, hcomm, mul_sum_eq_one_sub hpart hlocid, ?_, ?_⟩
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hc)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hε)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl

/-- **FBM1 Proposition 3.3, the walk expansion of the blocked inverse**
(`prop:walk-propagator-bounds`, (global-parametrix-inverse), (global-propagator-bounds), the
first bound). In the setting of `exists_parametrix_blockedChamberDirac`, if moreover
`2^(n+3) C_C C ℓ₁ ≤ s`, then `F` is invertible, `F⁻¹` is the absolutely convergent sum over all
walks of cubes of `(h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯ (⁅h, F⁆ F_k⁻¹ h)_{ω_j}`, and
`N(F⁻¹) ≤ 2^(n+3) C ℓ₁`; in three dimensions FBM1's `N_γ(S_y(A)) ≤ 32 a′`. -/
theorem exists_isUnit_and_hasSum_walkProd_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        walkProd (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
            L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁
            (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k) ω.2)
        (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL
      hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hq2 : (2 : ℝ) ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (n + 1) * (CC * (2 * (C * ℓ₁))) = 1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  obtain ⟨hU, hsum, hN⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm
    (w := expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1)) (expWeight_ne_zero _ _)
    (expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1) hAS
    (C := (2 ^ (n + 1) * (2 * (C * ℓ₁))).toNNReal)
    (q := (2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁)))).toNNReal)
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP)
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hT)
    (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      linarith)
  refine ⟨hU, hsum, (NNReal.coe_le_coe.2 hN).trans ?_⟩
  rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      linarith), Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    NNReal.coe_one, div_le_iff₀ (by linarith)]
  calc (2 : ℝ) ^ (n + 1) * (2 * (C * ℓ₁)) = 2 ^ (n + 3) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 2 ^ (n + 3) * (C * ℓ₁) * (1 - 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **FBM1 Proposition 4.1, the weakened walk expansion** (`prop:weakened-polymer-propagators`,
(weakened-propagator-bound) and (polymer-propagator-sum)). In the setting of
`exists_parametrix_blockedChamberDirac`, attach parameters `s_a`, `|s_a| ≤ r`, `r ≥ 1`, to a
finite set of cubes, and to each corner `k` a set `X'_k` of at most `K_c` of them (FBM1: the
`3^(n+1)` cubes of `□^{~1}`). Weight each walk by `s_ω = ∏_{a ∈ X_ω} s_a`,
`X_ω = X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}`. If `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`, the weakened series
`∑_ω s_ω (h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯` converges absolutely with
`N ≤ 2^(n+3) r^{K_c} C ℓ₁`, and at `s = 1` it is `F⁻¹`. With `r = M^{α₀}`, `K_c = 27`,
`α₀ = 1/54` in three dimensions this is FBM1's `N_γ(S_y(s, A)) ≤ 32 a′ M^{27 α₀}` under
(weakened-walk-contraction). -/
theorem exists_summable_and_weightedRowNorm_tsum_weakened_blockedChamberDirac_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      (∀ sv : κ' → ℂ, (∀ a, ‖sv a‖ ≤ r) →
        Summable (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
          (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) •
            walkProd (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁
              (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k) ω.2) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑' ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
            (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) •
            walkProd (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁
              (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k) ω.2) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) ∧
      ∑' ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
          (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, (1 : κ' → ℂ) a) •
            walkProd (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁
              (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k) ω.2 =
        Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM' u
      φ₁' φL g δ hδ
    hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set q : ℝ := 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hρq : r ^ Kc * q ≤ 1 / 2 := by
    rw [hqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * (2 ^ (n + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM' (by norm_num)
  have hq : q ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hq0 hrK) hρq
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP
  have hT' := (Real.le_toNNReal_iff_coe_le hq0).2 hT
  obtain ⟨-, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hP' hT'
    (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith)
  refine ⟨fun sv hsv ↦ ?_, by simpa using hsum.tsum_eq⟩
  set Pk := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix sc k *
      blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
      cutoffMatrix sc k with hPk
  set Tk := fun k : Fin (n + 1) → ZMod K ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
    blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
      (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
    blockedLocalInverse γ w ρ L ℓ₁
      (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k with hTk
  -- the weights, normalized by the factor of the first cube
  set σ : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) → ℂ := fun ω ↦
    ((r ^ Kc : ℝ) : ℂ)⁻¹ * ∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a with hσdef
  have hσ : ∀ ω, ‖σ ω‖₊ ≤ (r ^ Kc).toNNReal ^ ω.1 := fun ω ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, Real.coe_toNNReal _ (by positivity),
      hσdef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_succ', ← pow_mul]
    rw [norm_prod]
    calc ∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, ‖sv a‖ ≤
          ∏ _a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, r :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hsv a
      _ = r ^ #(X' (ω.2 0) ∪ walkSupport X' ω.2) := prod_const r
      _ ≤ r ^ (Kc * (ω.1 + 1)) := by
          refine pow_le_pow_right₀ hr ((card_union_le _ _).trans ?_)
          have := card_walkSupport_le hX' ω.2
          have := hX' (ω.2 0)
          nlinarith
  obtain ⟨hs, hN⟩ := summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le hω0 hωm 1 _ _
    (by simpa only [Matrix.one_mul] using hP') hT'
    (ρ := (r ^ Kc).toNNReal) (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith) hσ
  have hfun : (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) • walkProd Pk Tk ω.2) =
      fun ω ↦ ((r ^ Kc : ℝ) : ℂ) • (σ ω • (1 * walkProd Pk Tk ω.2)) := by
    funext ω
    rw [Matrix.one_mul, smul_smul, hσdef, ← mul_assoc, mul_inv_cancel₀ (by
      exact_mod_cast (by positivity : (0 : ℝ) < r ^ Kc).ne'), one_mul]
  rw [hfun]
  refine ⟨hs.const_smul _, ?_⟩
  rw [hs.tsum_const_smul]
  refine (coe_weightedRowNorm_smul_le ω _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hN' := NNReal.coe_le_coe.2 hN
  rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith), NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hq0, NNReal.coe_one] at hN'
  have hden : (1 : ℝ) / 2 ≤ 1 - r ^ Kc * q := by linarith
  calc r ^ Kc * (weightedRowNorm ω (∑' ω, σ ω • (1 * walkProd Pk Tk ω.2)) : ℝ)
      ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 - r ^ Kc * q)) :=
        mul_le_mul_of_nonneg_left hN' (by positivity)
    _ ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 / 2)) := by
        gcongr
    _ = 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by ring

end Spec

end AffineSignedPerm
