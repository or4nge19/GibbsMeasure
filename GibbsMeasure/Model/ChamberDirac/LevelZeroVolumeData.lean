/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymerVolume
public import GibbsMeasure.Model.ChamberDirac.BlockedChartUnits

/-!
# Aligned block means and the level-zero operator along two charts

The block penalty, including its normalization, and the full level-zero operator restrict to
identical matrices along two corner charts when their links and phases agree. The block maps
need only be aligned blocks of the same side; their target types may differ. The cutoff range
on the second torus follows from the first one and the chart correspondence.

These discharge the operator-row and second-cutoff inputs of
`localDeterminantZero_levelZeroPolymerKernel_eq_of_chart`. They do not construct the matching
corners or prove the agreement of the phases at the chamber connections on two tori.
-/

@[expose] public section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

section Blocks

variable {n N K a J sc : ℕ} [NeZero N] [NeZero a]
  {k : Fin (n + 1) → ZMod K}

/-- Aligned blocks in a window are precisely aligned blocks of its auxiliary torus. -/
theorem isTorusBlocks_chartSite_eq_iff {B : Type*} {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks a β) (hE : 2 * (a * (J + 1)) ≤ N)
    {x y : Fin (n + 1) → ZMod (chartSide a J)}
    (hx : x ∈ chartWindow N a J) (hy : y ∈ chartWindow N a J) :
    β (chartSite (ZMod.torusCast N) a J sc k x) =
        β (chartSite (ZMod.torusCast N) a J sc k y) ↔
      ∀ ν, (x ν).val / a = (y ν).val / a := by
  rw [hβ.2]
  refine val_chartSite_div_eq_iff (ZMod.torusCast_single N) (NeZero.pos a) dvd_rfl hβ.1
    fun ν ↦ ?_
  have hx' := (mem_filter.1 hx).2 ν
  have hy' := (mem_filter.1 hy).2 ν
  have heq := chartWidth_add_eq a J
  have hd : chartOffset a J sc k x ν - chartOffset a J sc k y ν =
      ((x ν).val : ℤ) - (y ν).val := by simp only [chartOffset]; ring
  rw [hd]
  have hb : |((x ν).val : ℤ) - (y ν).val| ≤ (N : ℤ) - a :=
    abs_le.2 ⟨by omega, by omega⟩
  omega

variable {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
  {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
  {s : Type*} [DecidableEq s]

/-- The normalized complex block means agree on two charts of aligned blocks of one side. -/
theorem blockMeanUnits_apply_chartIndex_eq_of_chart {B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂]
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks a β₁) (hβ₂ : IsTorusBlocks a β₂)
    (hE₁ : 2 * (a * (J + 1)) ≤ N₁) (hE₂ : 2 * (a * (J + 1)) ≤ N₂)
    {φ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hφ : ∀ z ∈ chartWindow N₁ a J, ∀ σ,
      φ₁ (chartSite (ZMod.torusCast N₁) a J sc k₁ z, σ) =
        φ₂ (chartSite (ZMod.torusCast N₂) a J sc k₂ z, σ))
    {x y : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ a J) (hy : y.1.1 ∈ chartWindow N₁ a J) :
    blockMeanUnits (fun v ↦ β₁ v.1) φ₁
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
      blockMeanUnits (fun v ↦ β₂ v.1) φ₂
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y) := by
  have hW := mem_chartWindow_iff_of_le (n := n) (a := a) (J := J)
    hE₁ hE₂
  have hb := (isTorusBlocks_chartSite_eq_iff (sc := sc) (k := k₁) hβ₁ hE₁ hx hy).trans
    (isTorusBlocks_chartSite_eq_iff (sc := sc) (k := k₂) hβ₂ hE₂
      ((hW _).1 hx) ((hW _).1 hy)).symm
  simp only [blockMeanUnits_apply, chartIndex]
  simp only [hb]
  rw [hφ _ hx, hφ _ hy,
    card_filter_fst_eq_mul (fun z ↦ β₁ z = _),
    card_filter_fst_eq_mul (fun z ↦ β₂ z = _),
    hβ₁.card_filter (NeZero.pos a) (ZMod.torusCast_single N₁),
    hβ₂.card_filter (NeZero.pos a) (ZMod.torusCast_single N₂)]

end Blocks

section Operator

variable {n : ℕ} {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {a J sc N₁ N₂ K₁ K₂ : ℕ} [NeZero a] [NeZero N₁] [NeZero N₂]
  {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}

/-- The full level-zero operator, with its aligned block penalty and spin shift, agrees along
matched corner charts at equal links and phases. -/
theorem levelZeroDiracAt_apply_chartIndex_eq_of_chart (M : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ)
    {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks a β₁) (hβ₂ : IsTorusBlocks a β₂)
    (hE₁ : 2 * (a * (J + 1)) ≤ N₁) (hE₂ : 2 * (a * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ z ∈ chartWindow N₁ a J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) a J sc k₁ z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) a J sc k₂ z, μ)))
    (hφ : ∀ z ∈ chartWindow N₁ a J, ∀ σ,
      φ₁ (chartSite (ZMod.torusCast N₁) a J sc k₁ z, σ) =
        φ₂ (chartSite (ZMod.torusCast N₂) a J sc k₂ z, σ))
    {x x' : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ a J) (hx' : x'.1.1 ∈ chartWindow N₁ a J) :
    levelZeroDiracAt (ZMod.torusCast N₁) γ w ρ M u₁ Γ
        (blockMeanUnits (fun v ↦ β₁ v.1) φ₁) bL y
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x') =
      levelZeroDiracAt (ZMod.torusCast N₂) γ w ρ M u₂ Γ
        (blockMeanUnits (fun v ↦ β₂ v.1) φ₂) bL y
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x') := by
  have hW := mem_chartWindow_iff_of_le (n := n) (a := a) (J := J)
    hE₁ hE₂
  have hd : ∀ {N K : ℕ} [NeZero N] {k : Fin (n + 1) → ZMod K},
      x.1.1 ∈ chartWindow N a J → x'.1.1 ∈ chartWindow N a J →
      ((chartIndex (chartSite (ZMod.torusCast N) a J sc k) x).1 =
          (chartIndex (chartSite (ZMod.torusCast N) a J sc k) x').1 ↔ x.1 = x'.1) := by
    intro N K _ k hx hx'
    simp only [chartIndex, Prod.ext_iff]
    exact and_congr_left fun _ ↦
      ⟨injOn_chartSite (s := sc) (k := k) (ZMod.torusCast_single N) hx hx', congrArg _⟩
  simp only [levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      Matrix.one_apply]
  rw [chamberDiracC_apply_chartIndex_eq_of_chart γ w ρ M hE₁ hE₂ hk hu hx hx',
    blockMeanUnits_apply_chartIndex_eq_of_chart hβ₁ hβ₂ hE₁ hE₂ hφ hx hx']
  simp only [hd (k := k₁) hx hx', hd (k := k₂) ((hW _).1 hx) ((hW _).1 hx')]
  rfl

end Operator

section Cutoff

variable {n a J sc N₁ N₂ K₁ K₂ : ℕ} [NeZero a] [NeZero N₁] [NeZero N₂]
  {s : Type*} {κ₁ κ₂ U : Type*}
  {X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁}
  {X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂} {Z₁ : Finset κ₁} {Z₂ : Finset κ₂}

/-- The cutoff range on the second torus follows from the first one and the chart
correspondence. No injectivity of the spinor maps or links is needed for this implication. -/
theorem range_cosCubePartition_of_chart (hNK₂ : sc * K₂ = N₂)
    (hE₁ : 2 * (a * (J + 1)) ≤ N₁) (hE₂ : 2 * (a * (J + 1)) ≤ N₂)
    (hwin : 3 * sc + 3 ≤ 4 * (a * J))
    (Φ : {k // X₁ k ⊆ Z₁} ≃ {k // X₂ k ⊆ Z₂})
    (hk : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ ν, sc * (k.1 ν).val % a = sc * ((Φ k).1 ν).val % a)
    {f₁ : U → ((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s}
    {f₂ : U → ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s}
    (hf : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ t x, x.1.1 ∈ chartWindow N₁ a J →
      (f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) a J sc k.1) x ↔
        f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) a J sc (Φ k).1) x))
    (hcut : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₁) :
    ∀ k : {k // X₂ k ⊆ Z₂}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₂ := by
  intro k₂ z hz
  obtain ⟨k, rfl⟩ := Φ.surjective k₂
  obtain ⟨x, hx, hxz, -⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
    hNK₂ hE₂ (R := 0) (by omega : 3 * sc + 4 * 0 + 3 ≤ 4 * (a * J)) hz
  have hx₁ := (mem_chartWindow_iff_of_le hE₁ hE₂ x).2 hx
  have hcos : cosCubePartition sc k.1 (chartSite (ZMod.torusCast N₁) a J sc k.1 x) =
      cosCubePartition sc (Φ k).1 (chartSite (ZMod.torusCast N₂) a J sc (Φ k).1 x) := by
    rw [cosCubePartition_chartSite hE₁ hx₁, cosCubePartition_chartSite hE₂ hx,
      chartOffset_eq_of_mod_eq (hk k)]
  obtain ⟨t, ht⟩ := hcut k ((chartSite (ZMod.torusCast N₁) a J sc k.1 x, z.1.2), z.2)
    (by rwa [hcos, hxz])
  exact ⟨t, ((hf k t ((x, z.1.2), z.2) hx₁).1 ht).trans (by simp [chartIndex, hxz])⟩

end Cutoff

end AffineSignedPerm
