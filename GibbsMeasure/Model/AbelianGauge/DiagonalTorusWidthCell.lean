/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusChessboard
public import GibbsMeasure.Model.AbelianGauge.TranslationGauge

/-!
# The open cells of the diagonal frame of `D(a, b, 2m)` of any widths

[QED3] `eq:slab-cells` (QED3.tex 31a47c5 L2018–2023) cuts the diagonal frame
`(x₁ - x₂, x₁ + x₂, x₃)` into open cells of one height width `h` at admissible offsets; for odd `h`
the translation by one cell along `e₋` or `e₊` is not a lattice translation, so the cells are moved
by the wall reflections only (L2023–2030). This file provides the cells of widths `h₀, h₁, h₂` of
`D(a, b, 2m)` (`a = N₀ h₀`, `b = N₁ h₁`, `m = N₂ h₂`), with the levels `ℓ₋ ∈ -1 + h₀ ℤ`
(`oddMinus`, the slabs `LatticeGauge.diagSlabSitesAt` with walls at `o + h ℤ`, `o = -1`) or
`ℓ₋ ∈ h₀ ℤ`, `ℓ₊ ∈ h₁ ℤ` and, in the direction `x₂`, the link planes `x₂ ∈ h₂ ℤ - ½` (offsets
`o₃ ∈ 1/2 + ℤ`) or the site planes `x₂ ∈ h₂ ℤ` (`site`, offsets `o₃ ∈ ℤ`; the slabs
`LatticeGauge.axisKindSlabSites`) as walls, and the facts the wall chessboard needs:

* **every translation moves the seams by level gauges** (`pullbackLinkField_translate_*_eq`):
  `τ_u^* seam = seam · dλ`, `λ = -1` on the levels `[-q, 0)` below the seam, `q` the shift of the
  level; for the antiperiodic background of `D(a, b, c)`,
  `τ_u^* τ_D = τ_D · d(diagTorusShiftGauge u)`
  (`pullbackLinkField_translate_diagTorusBackground_eq`);
* **a shift by whole slabs is a sign on each slab** (`levelSign_eq_of_mem_diagSlabSites` and the
  antidiagonal and link analogues), so the translations whose shifts are multiples of the widths
  leave the functional of products of cell-local insertions invariant
  (`chamberFunctional_diagTorus_shiftAut_eq_of_mem_closure`);
* **the translations and the three frame reflections move the cells**
  (`DiagTorusCellLocalOfWidth.shiftAut`, `.diagReflectAut` (the mirror `ℓ₋ = -1` or `ℓ₋ = 0`),
  `.antidiagReflectAut` (directly, `mem_diagTorusCellCellsOfWidth_of_antidiagRefl`),
  `.axisLinkReflectAut`, between site planes `.axisReflectAut`), the cell indices read modulo `2Nᵢ`
  (`natCast_val_intCast_mul_eq`);
* **Cauchy–Schwarz at the diagonal mirror `ℓ = o`** for the slabs with walls at `o + h ℤ`,
  `o ∈ {-1, 0}` (`AffineSignedPerm.norm_chamberFunctional_diagReflectAutAt_mul_sq_le`): the level
  gauge of the seam relation at `ℓ = o` changes sign on walls only.

The cells of `DiagonalTorusChessboard` are the widths `(2g₀, 2g₁, g₂)`
(`diagTorusCellLocal_iff_ofWidth`).

## Main definitions

* `LatticeGauge.diagSlabSitesAt`, `LatticeGauge.diagSlabCellsAt`: the open diagonal slabs with
  walls at `o + h ℤ` (`diagSlabSites` is `o = 0`).
* `LatticeGauge.axisKindSlabSites`, `LatticeGauge.axisKindSlabCells`: the slabs of `x_μ` between
  site planes (`axisSlabSites`) or link planes (`axisLinkSlabSites`).
* `AbelianGauge.diagTorusCellSitesOfWidth`, `AbelianGauge.diagTorusCellCellsOfWidth`,
  `AbelianGauge.DiagTorusCellLocalOfWidth` (even insertions with bounded measurable coefficients
  local in a cell, `IsLocalIns`; this class is incomparable with the source's `𝒜(Q_κ)`, which is
  reached by truncation in `DiagonalTorusWallSourceClass`).
* `AbelianGauge.diagTorusShiftGauge`: the gauge of a translation of the background of `D(a, b, c)`.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-cells` (L2018–2030).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

namespace LatticeGauge

/-! ### The seams under any translation -/

section Translate

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ}

/-- **Every translation moves the diagonal seam by a level gauge**: for the shift
`c = u_τ - u_σ (mod 2m)` of the level, the translate of the seam of the step `-1 → 0` is the seam
times the link field of the gauge `-1` on the levels `z` with `z + c ≥ 2m`. -/
theorem pullbackLinkField_translate_diagCoordSeam_eq (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (hτσ : τ ≠ σ) [NeZero m] (u : Fin (n + 1) → ℤ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hdvd) =
      diagCoordSeam τ σ hdvd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hdvd fun z ↦
          if 2 * m ≤ z.val + ((u τ - u σ : ℤ) : ZMod (2 * m)).val then -1 else 1) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply,
    gaugeLinkField_diagLevelGauge_linkEquiv hdvd hτσ, diagCoordSeam_linkEquiv,
    diagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply, diagCoord_add_mk]
  set c := ((u τ - u σ : ℤ) : ZMod (2 * m))
  set z := diagCoord τ σ 0 hdvd x
  have hz := z.val_lt
  have hc := c.val_lt
  have hzc : (z + c).val = if z.val + c.val < 2 * m then z.val + c.val
      else z.val + c.val - 2 * m := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_of_le (by omega)]
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have e1 : z + c = -1 ↔ (z + c).val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e2 : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e3 : z + c = 0 ↔ (z + c).val = 0 := (ZMod.val_eq_zero _).symm
  have e4 : z = 0 ↔ z.val = 0 := (ZMod.val_eq_zero _).symm
  rcases eq_or_ne ν τ with rfl | hντ
  · simp only [true_and, hτσ, false_and, or_false, ite_true, e1, e2, hzc,
      ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  rcases eq_or_ne ν σ with rfl | hνσ
  · simp only [true_and, hντ, false_and, false_or, ite_true, ite_false, e3, e4, hzc,
      ZMod.val_sub_one_eq_ite, ← sub_eq_add_neg]
    split_ifs <;> first | omega | simp
  · simp only [hντ, hνσ, false_and, or_self, ite_false, add_zero]
    split_ifs <;> simp

/-- **Every translation moves the antidiagonal seam by a level gauge**: for the shift
`c = u_τ + u_σ (mod 2m)` of the level `x_τ + x_σ`, the translate of the seam of the step
`-1 → 0` is the seam times the link field of the gauge `-1` on the levels `z` with
`z + c ≥ 2m`. -/
theorem pullbackLinkField_translate_antidiagCoordSeam_eq
    (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (hτσ : τ ≠ σ) [NeZero m] (u : Fin (n + 1) → ℤ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (antidiagCoordSeam τ σ hadd) =
      antidiagCoordSeam τ σ hadd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (fun x ↦ if 2 * m ≤ (antidiagCoord τ σ 0 hadd x).val +
          ((u τ + u σ : ℤ) : ZMod (2 * m)).val then -1 else 1) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply, gaugeLinkField_linkEquiv,
    antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, antidiagCoord_add_mk, antidiagCoord_add_mk]
  set c := ((u τ + u σ : ℤ) : ZMod (2 * m))
  set z := antidiagCoord τ σ 0 hadd x
  have hz := z.val_lt
  have hc := c.val_lt
  have hzc : (z + c).val = if z.val + c.val < 2 * m then z.val + c.val
      else z.val + c.val - 2 * m := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_of_le (by omega)]
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have e1 : z + c = -1 ↔ (z + c).val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e2 : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  by_cases hν : ν = τ ∨ ν = σ
  · have hs : (((Pi.single ν 1 : Fin (n + 1) → ℤ) τ + (Pi.single ν 1 : Fin (n + 1) → ℤ) σ :
        ℤ) : ZMod (2 * m)) = 1 := by
      rcases hν with rfl | rfl
      · simp [hτσ.symm]
      · simp [hτσ]
    rw [hs]
    simp only [hν, true_and, e1, e2, hzc, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  · have hs : (((Pi.single ν 1 : Fin (n + 1) → ℤ) τ + (Pi.single ν 1 : Fin (n + 1) → ℤ) σ :
        ℤ) : ZMod (2 * m)) = 0 := by
      obtain ⟨h1, h2⟩ := not_or.1 hν
      simp [Ne.symm h1, Ne.symm h2]
    rw [hs]
    simp only [hν, false_and, ite_false, add_zero, inv_mul_cancel, mul_one]

/-- **Every translation moves the coordinate seam by a level gauge**: for the shift
`c = u_μ (mod M)`, the translate of the seam of the step `-1 → 0` of `x_μ mod M` is the seam times
the link field of the gauge `-1` on the levels `z` with `z + c ≥ M`. -/
theorem pullbackLinkField_translate_axisCoordSeam_eq {M : ℕ} [NeZero M]
    (hΓ : ∀ γ ∈ Γ, (M : ℤ) ∣ γ μ) (u : Fin (n + 1) → ℤ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (axisCoordSeam μ hΓ) =
      axisCoordSeam μ hΓ * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (fun x ↦ if M ≤ (axisCoord μ hΓ x).val + ((u μ : ℤ) : ZMod M).val then -1 else 1) := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply, gaugeLinkField_linkEquiv,
    axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, axisCoord_add_mk, axisCoord_add_mk]
  set c := ((u μ : ℤ) : ZMod M)
  set z := axisCoord μ hΓ x
  have hz := z.val_lt
  have hc := c.val_lt
  have hzc : (z + c).val = if z.val + c.val < M then z.val + c.val else z.val + c.val - M := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_of_le (by omega)]
  rcases eq_or_ne ν μ with rfl | hνμ
  · rcases Nat.lt_or_ge 1 M with hM | hM
    · have : Fact (1 < M) := ⟨hM⟩
      have hn1 : (-1 : ZMod M).val = M - 1 := by
        rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
      have e1 : z + c = -1 ↔ (z + c).val = M - 1 := by
        rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
      have e2 : z = -1 ↔ z.val = M - 1 := by
        rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
      simp only [Pi.single_eq_same, Int.cast_one, true_and, e1, e2, hzc,
        ZMod.val_add_one_eq_ite]
      split_ifs <;> first | omega | simp
    · have hM1 : M = 1 := by have := NeZero.pos M; omega
      subst hM1
      have h0 (y : ZMod 1) : y.val = 0 := by have := y.val_lt; omega
      simp [h0, eq_iff_true_of_subsingleton]
  · simp only [hνμ, false_and, ite_false, Pi.single_eq_of_ne hνμ.symm, Int.cast_zero, add_zero,
      inv_mul_cancel, mul_one]

end Translate

/-! ### Shifts by whole slabs -/

section Level

/-- For `i < h`: `N h ≤ A h + i ↔ N ≤ A`. -/
theorem mul_le_mul_add_iff_of_lt {N h A i : ℕ} (hi : i < h) : N * h ≤ A * h + i ↔ N ≤ A := by
  constructor
  · intro H
    by_contra hlt
    have h1 := Nat.mul_le_mul_right h (Nat.succ_le_of_lt (not_le.1 hlt))
    rw [Nat.succ_mul] at h1
    omega
  · intro H
    have := Nat.mul_le_mul_right h H
    omega

/-- **The slab index modulo `2N` read in the levels modulo `2m = 2N h`**:
`(j mod 2N) h ≡ j h (mod 2m)`. -/
theorem natCast_val_intCast_mul_eq {m N h : ℕ} (hm : m = N * h) [NeZero N] (j : ℤ) :
    ((((j : ZMod (2 * N)).val * h : ℕ)) : ZMod (2 * m)) = ((j * h : ℤ) : ZMod (2 * m)) := by
  subst hm
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hv : (((j : ZMod (2 * N)).val : ℕ) : ℤ) = j % ((2 * N : ℕ) : ℤ) := ZMod.val_intCast j
  push_cast [hv]
  refine ⟨j / (2 * N), ?_⟩
  rw [Int.emod_def]
  ring

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ}

/-- **The chamber sites of the open diagonal slab `j` of width `h` with walls at the levels
`o + h ℤ`** of `ℓ = x_τ - x_σ mod 2m`: at the levels `o + j h + i`, `0 < i < h` (the levels of
`diagCoord τ σ o`). The walls at `0` are `diagSlabSites` (`diagSlabSitesAt_zero`). -/
def diagSlabSitesAt (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ) (h j : ℕ) :
    Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧
    diagCoord τ σ o hdvd x.1 = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The cells of the open diagonal slab `j` of width `h` with walls at the levels `o + h ℤ`**:
all their vertices are at levels in `(o + j h, o + (j + 1) h)`. The walls at `0` are
`diagSlabCells` (`diagSlabCellsAt_zero`). -/
def diagSlabCellsAt (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ) (h j : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  open Classical in
  {c | ∃ i : ℕ, 1 ≤ i ∧
    i + (if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) +
      (if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) + 1 ≤ h ∧
    diagCoord τ σ o hdvd c.site =
      ((j * h + i + (if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) : ℕ) :
        ZMod (2 * m))}

/-- The open diagonal slabs with walls at `0` are `diagSlabSites`. -/
theorem diagSlabSitesAt_zero (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (h j : ℕ) :
    diagSlabSitesAt hdvd 0 h j = diagSlabSites hdvd h j :=
  rfl

/-- The cells of the open diagonal slabs with walls at `0` are `diagSlabCells`. -/
theorem diagSlabCellsAt_zero (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (h j k : ℕ) :
    (diagSlabCellsAt hdvd 0 h j : Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k)) =
      diagSlabCells hdvd h j :=
  rfl

/-- **The level of a site of an open diagonal slab with walls at `0` or at `-1`**
(`oddMinus`): `ℓ = j h + i` with `i < h`; `1 ≤ i` for the walls at `0` and `i + 2 ≤ h` for the
walls at `-1`. -/
theorem exists_diagCoord_eq_of_mem_diagSlabSitesAt (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (oddMinus : Bool) {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j) :
    ∃ i : ℕ, i + 1 ≤ h ∧ (oddMinus = false → 1 ≤ i) ∧ (oddMinus = true → i + 2 ≤ h) ∧
      diagCoord τ σ 0 hdvd x.1 = ((j * h + i : ℕ) : ZMod (2 * m)) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  cases oddMinus
  · exact ⟨i, hih, fun _ ↦ hi1, fun h ↦ absurd h (by decide), hx⟩
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    refine ⟨i', by omega, fun h ↦ absurd h (by decide), fun _ ↦ by omega, ?_⟩
    have e := diagCoord_eq_diagCoord_zero_sub (k := -1) hdvd x.1
    rw [show (bif true then (-1 : ℤ) else 0) = -1 from rfl] at hx
    rw [hx] at e
    push_cast at e ⊢
    linear_combination -e

/-- **A shift by whole slabs is a sign on each open diagonal slab with walls at `0` or at `-1`**:
on the slab `j < 2N` of width `h` (`m = N h`), the gauge `-1` on the levels `z` with
`z + K h ≥ 2m` is `-1` iff `j + K ≥ 2N`. -/
theorem levelSign_eq_of_mem_diagSlabSitesAt (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (oddMinus : Bool) {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j < 2 * N) (K : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j) :
    (if 2 * m ≤ (diagCoord τ σ 0 hdvd x.1).val + K * h then (-1 : Circle) else 1) =
      if 2 * N ≤ j + K then -1 else 1 := by
  obtain ⟨i, hih, -, -, hx⟩ := exists_diagCoord_eq_of_mem_diagSlabSitesAt hdvd oddMinus hx
  rw [hx, val_slabLevel hm (by omega) (by omega)]
  have e : 2 * m ≤ j * h + i + K * h ↔ 2 * N ≤ j + K := by
    rw [show j * h + i + K * h = (j + K) * h + i by ring, show 2 * m = 2 * N * h by rw [hm]; ring]
    exact mul_le_mul_add_iff_of_lt (by omega)
  by_cases hK : 2 * N ≤ j + K
  · rw [ite_eq_left (e.2 hK), ite_eq_left hK]
  · rw [ite_eq_right (mt e.1 hK), ite_eq_right hK]

/-- **A translation by `k` slabs moves the open diagonal slab `j` with walls at `o + h ℤ` to
`j + k`** (sites; the slab indices modulo `2N`, `m = N h`, `u_τ - u_σ = k h`). -/
theorem mem_diagSlabSitesAt_of_shift_int (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u τ - u σ = k * h)
    (j : ℤ) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (QuotientAddGroup.mk' Γ u)).symm x ∈
      diagSlabSitesAt hdvd o h ((j : ZMod (2 * N)).val)) :
    x ∈ diagSlabSitesAt hdvd o h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ o hdvd (x.1 + -(QuotientAddGroup.mk' Γ u)) = _ at hx
  rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg, diagCoord_add_mk] at hx
  have e : diagCoord τ σ o hdvd x.1 = (diagCoord τ σ o hdvd x.1 +
      (((-u) τ - (-u) σ : ℤ) : ZMod (2 * m))) + ((u τ - u σ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hx]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm, natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A translation by `k` slabs moves the open diagonal slab `j` with walls at `o + h ℤ` to
`j + k`** (cells). -/
theorem mem_diagSlabCellsAt_of_shift_int (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u τ - u σ = k * h)
    (j : ℤ) {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (QuotientAddGroup.mk' Γ u)
      (diagSlabCellsAt hdvd o h ((j : ZMod (2 * N)).val))) :
    c ∈ diagSlabCellsAt hdvd o h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ o hdvd (c.site - QuotientAddGroup.mk' Γ u) = _ at hc
  rw [sub_eq_add_neg, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg,
    diagCoord_add_mk] at hc
  have e : diagCoord τ σ o hdvd c.site = (diagCoord τ σ o hdvd c.site +
      (((-u) τ - (-u) σ : ℤ) : ZMod (2 * m))) + ((u τ - u σ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hc]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm, natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A shift by whole slabs is a sign on each open diagonal slab**: on the slab `j < 2N` of width
`h` (`m = N h`), the gauge `-1` on the levels `z` with `z + K h ≥ 2m` is `-1` iff `j + K ≥ 2N`. -/
theorem levelSign_eq_of_mem_diagSlabSites (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {h N : ℕ}
    (hm : m = N * h) {j : ℕ} (hj : j < 2 * N) (K : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ diagSlabSites hdvd h j) :
    (if 2 * m ≤ (diagCoord τ σ 0 hdvd x.1).val + K * h then (-1 : Circle) else 1) =
      if 2 * N ≤ j + K then -1 else 1 :=
  levelSign_eq_of_mem_diagSlabSitesAt hdvd false hm hj K hx

/-- **A shift by whole slabs is a sign on each open antidiagonal slab.** -/
theorem levelSign_eq_of_mem_antidiagSlabSites (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j < 2 * N) (K : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ antidiagSlabSites hadd h j) :
    (if 2 * m ≤ (antidiagCoord τ σ 0 hadd x.1).val + K * h then (-1 : Circle) else 1) =
      if 2 * N ≤ j + K then -1 else 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [hx, val_slabLevel hm (by omega) (by omega)]
  have e : 2 * m ≤ j * h + i + K * h ↔ 2 * N ≤ j + K := by
    rw [show j * h + i + K * h = (j + K) * h + i by ring, show 2 * m = 2 * N * h by rw [hm]; ring]
    exact mul_le_mul_add_iff_of_lt (by omega)
  by_cases hK : 2 * N ≤ j + K
  · rw [ite_eq_left (e.2 hK), ite_eq_left hK]
  · rw [ite_eq_right (mt e.1 hK), ite_eq_right hK]

/-- **A shift by whole link slabs is a sign on each coordinate link slab.** -/
theorem levelSign_eq_of_mem_axisLinkSlabSites (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j < 2 * N) (K : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd h j) :
    (if 2 * m ≤ (axisCoord μ hdvd x.1).val + K * h then (-1 : Circle) else 1) =
      if 2 * N ≤ j + K then -1 else 1 := by
  obtain ⟨i, hih, hx⟩ := hx
  rw [hx, val_slabLevel hm (by omega) (by omega)]
  have e : 2 * m ≤ j * h + i + K * h ↔ 2 * N ≤ j + K := by
    rw [show j * h + i + K * h = (j + K) * h + i by ring, show 2 * m = 2 * N * h by rw [hm]; ring]
    exact mul_le_mul_add_iff_of_lt (by omega)
  by_cases hK : 2 * N ≤ j + K
  · rw [ite_eq_left (e.2 hK), ite_eq_left hK]
  · rw [ite_eq_right (mt e.1 hK), ite_eq_right hK]

/-- **A translation by `k` slabs moves the open diagonal slab `j` to `j + k`** (sites; the slab
indices modulo `2N`, `m = N h`, `u_τ - u_σ = k h`). -/
theorem mem_diagSlabSites_of_shift_int (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {h N : ℕ}
    (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u τ - u σ = k * h) (j : ℤ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (QuotientAddGroup.mk' Γ u)).symm x ∈
      diagSlabSites hdvd h ((j : ZMod (2 * N)).val)) :
    x ∈ diagSlabSites hdvd h (((j + k : ℤ) : ZMod (2 * N)).val) :=
  mem_diagSlabSitesAt_of_shift_int hdvd 0 hm hu j hx

/-- **A translation by `k` slabs moves the open diagonal slab `j` to `j + k`** (cells). -/
theorem mem_diagSlabCells_of_shift_int (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {h N : ℕ}
    (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u τ - u σ = k * h) (j : ℤ)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (QuotientAddGroup.mk' Γ u)
      (diagSlabCells hdvd h ((j : ZMod (2 * N)).val))) :
    c ∈ diagSlabCells hdvd h (((j + k : ℤ) : ZMod (2 * N)).val) :=
  mem_diagSlabCellsAt_of_shift_int hdvd 0 hm hu j hc

/-- **A translation by `k` slabs moves the open antidiagonal slab `j` to `j + k`** (sites). -/
theorem mem_antidiagSlabSites_of_shift_int (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ}
    (hu : u τ + u σ = k * h) (j : ℤ) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (QuotientAddGroup.mk' Γ u)).symm x ∈
      antidiagSlabSites hadd h ((j : ZMod (2 * N)).val)) :
    x ∈ antidiagSlabSites hadd h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hadd (x.1 + -(QuotientAddGroup.mk' Γ u)) = _ at hx
  rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg, antidiagCoord_add_mk] at hx
  have e : antidiagCoord τ σ 0 hadd x.1 = (antidiagCoord τ σ 0 hadd x.1 +
      (((-u) τ + (-u) σ : ℤ) : ZMod (2 * m))) + ((u τ + u σ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hx]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm,
    natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A translation by `k` slabs moves the open antidiagonal slab `j` to `j + k`** (cells). -/
theorem mem_antidiagSlabCells_of_shift_int (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ}
    (hu : u τ + u σ = k * h) (j : ℤ) {l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (QuotientAddGroup.mk' Γ u)
      (antidiagSlabCells hadd h ((j : ZMod (2 * N)).val))) :
    c ∈ antidiagSlabCells hadd h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hadd (c.site - QuotientAddGroup.mk' Γ u) = _ at hc
  rw [sub_eq_add_neg, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg,
    antidiagCoord_add_mk] at hc
  have e : antidiagCoord τ σ 0 hadd c.site = (antidiagCoord τ σ 0 hadd c.site +
      (((-u) τ + (-u) σ : ℤ) : ZMod (2 * m))) + ((u τ + u σ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hc]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm,
    natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A translation by `k` link slabs moves the link slab `j` to `j + k`** (sites). -/
theorem mem_axisLinkSlabSites_of_shift_int (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u μ = k * h)
    (j : ℤ) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (QuotientAddGroup.mk' Γ u)).symm x ∈
      axisLinkSlabSites hdvd h ((j : ZMod (2 * N)).val)) :
    x ∈ axisLinkSlabSites hdvd h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨i, hih, ?_⟩
  change axisCoord μ hdvd (x.1 + -(QuotientAddGroup.mk' Γ u)) = _ at hx
  rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg, axisCoord_add_mk] at hx
  have e : axisCoord μ hdvd x.1 = (axisCoord μ hdvd x.1 +
      (((-u) μ : ℤ) : ZMod (2 * m))) + ((u μ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hx]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm,
    natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A translation by `k` link slabs moves the link slab `j` to `j + k`** (cells). -/
theorem mem_axisLinkSlabCells_of_shift_int (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u μ = k * h)
    (j : ℤ) {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (QuotientAddGroup.mk' Γ u)
      (axisLinkSlabCells hdvd h ((j : ZMod (2 * N)).val))) :
    c ∈ axisLinkSlabCells hdvd h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  obtain ⟨i, hih, hc⟩ := hc
  refine ⟨i, hih, ?_⟩
  change axisCoord μ hdvd (c.site - QuotientAddGroup.mk' Γ u) = _ at hc
  rw [sub_eq_add_neg, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg,
    axisCoord_add_mk] at hc
  have e : axisCoord μ hdvd c.site = (axisCoord μ hdvd c.site +
      (((-u) μ : ℤ) : ZMod (2 * m))) + ((u μ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hc]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm,
    natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

end Level

/-! ### The open diagonal slabs with walls at `o + h ℤ` under the diagonal mirror `ℓ = o` -/

section OffsetReflect

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (hτσ : τ ≠ σ) [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)

/-- The value `m - 1` or `m` of the level `m + o` of the mirror `ℓ = o`, `o = -1` (`oddMinus`) or
`o = 0`. -/
theorem val_intCast_add_ite_eq (oddMinus : Bool) :
    ((m + (bif oddMinus then -1 else 0) : ℤ) : ZMod (2 * m)).val =
      m - bif oddMinus then 1 else 0 := by
  have hm := NeZero.pos m
  cases oddMinus
  · simp only [Bool.cond_false, add_zero, Int.cast_natCast, Nat.sub_zero]
    exact ZMod.val_natCast_of_lt (by omega)
  · simp only [Bool.cond_true]
    have e : ((m + -1 : ℤ) : ZMod (2 * m)) = ((m - 1 : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    exact ZMod.val_natCast_of_lt (by omega)

/-- **The level gauge of the seam relation at `ℓ = o` is `-1` on the open upper slabs with walls
at `o + h ℤ`**, `o = -1` (`oddMinus`) or `o = 0`. -/
theorem levelGauge_seam_of_lt_of_mem_diagSlabSitesAt (oddMinus : Bool) {h N : ℕ}
    (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j) :
    diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if z.val ≤ ((m + (bif oddMinus then -1 else 0) : ℤ) : ZMod (2 * m)).val then (-1 : Circle)
        else 1) x.1 = -1 := by
  obtain ⟨i, hih, -, hi2, hx⟩ := exists_diagCoord_eq_of_mem_diagSlabSitesAt hdvd oddMinus hx
  rw [diagLevelGauge, hx, val_intCast_add_ite_eq, val_slabLevel hm (by omega) (by omega)]
  refine ite_eq_left ?_
  cases oddMinus
  · simp only [Bool.cond_false, Nat.sub_zero]
    exact (slab_lt_of_lt hm hj (by omega)).le
  · simp only [Bool.cond_true]
    have := slab_lt_of_lt hm hj (i := i + 1) (by have := hi2 rfl; omega)
    omega

/-- **The level gauge of the seam relation at `ℓ = o` is `1` on the open lower slabs with walls
at `o + h ℤ`**, `o = -1` (`oddMinus`) or `o = 0`. -/
theorem levelGauge_seam_of_ge_of_mem_diagSlabSitesAt (oddMinus : Bool) {h N : ℕ}
    (hm : m = N * h) {j : ℕ} (hj : N ≤ j) (hj' : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j) :
    diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if z.val ≤ ((m + (bif oddMinus then -1 else 0) : ℤ) : ZMod (2 * m)).val then (-1 : Circle)
        else 1) x.1 = 1 := by
  obtain ⟨i, hih, hi1, -, hx⟩ := exists_diagCoord_eq_of_mem_diagSlabSitesAt hdvd oddMinus hx
  rw [diagLevelGauge, hx, val_intCast_add_ite_eq, val_slabLevel hm hj' (by omega)]
  refine ite_eq_right fun hle ↦ ?_
  have hm0 := NeZero.pos m
  cases oddMinus
  · simp only [Bool.cond_false, Nat.sub_zero] at hle
    exact absurd hle (not_le.2 (slab_gt_of_ge hm hj (hi1 rfl)))
  · simp only [Bool.cond_true] at hle
    have := slab_gt_of_ge hm hj (i := i + 1) (by omega)
    omega

open Classical in
/-- **The reflection in `ℓ = o` moves the open slab `j` with walls at `o + h ℤ` to the slab
`2N - 1 - j`** (sites). -/
theorem mem_diagSlabSitesAt_of_reflect (o : ℤ) {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection x ∈
      diagSlabSitesAt hdvd o h j) :
    x ∈ diagSlabSitesAt hdvd o h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨h - i, by omega, by omega, ?_⟩
  change diagCoord τ σ o hdvd (diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
    x.1) = _ at hx
  rw [diagCoord_diagRefl hτσ, neg_eq_iff_eq_neg] at hx
  rw [hx]
  symm
  apply natCast_eq_neg_of_add_eq
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  rw [hm, ← mul_assoc]
  have : i ≤ h := by omega
  generalize (2 * N - 1 - j) * h = A at h1 ⊢
  generalize j * h = B at h1 ⊢
  generalize 2 * N * h = C at h1 ⊢
  omega

open Classical in
/-- **The reflection in `ℓ = o` moves the open slab `j` with walls at `o + h ℤ` to the slab
`2N - 1 - j`** (cells). -/
theorem mem_diagSlabCellsAt_of_reflect (o : ℤ) {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap c ∈
      diagSlabCellsAt hdvd o h j) :
    c ∈ diagSlabCellsAt hdvd o h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hτ : τ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ σ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change τ ∈ ((LatticeReflection.diagonal τ σ o _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_left]
  have hσ : σ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ τ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change σ ∈ ((LatticeReflection.diagonal τ σ o _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_right]
  have hsite : ((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).site = diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h) c.site :=
    LatticeReflection.diagonal_cellMap_site c
  simp only [hτ, hσ, hsite, diagCoord_diagRefl hτσ, neg_eq_iff_eq_neg] at hih hc
  set tτ : ℕ := if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htτ
  set tσ : ℕ := if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htσ
  refine ⟨h - i - tτ - tσ, by omega, by omega, ?_⟩
  rw [hc]
  symm
  apply natCast_eq_neg_of_add_eq
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  rw [hm, ← mul_assoc]
  generalize (2 * N - 1 - j) * h = A at h1 ⊢
  generalize j * h = B at h1 ⊢
  generalize 2 * N * h = C at h1 ⊢
  omega

open Classical in
/-- **The open slabs `0, …, N - 1` with walls at `o + h ℤ` are upper chamber sites** of the mirror
`ℓ = o`. -/
theorem mem_upper_of_mem_diagSlabSitesAt (o : ℤ) {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ diagSlabSitesAt hdvd o h j) :
    x ∈ (MirrorHeight.diagonalOf hτσ m hmem hdvd o).upper := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  left
  change 0 < (diagCoord τ σ o hdvd x.1).val ∧ (diagCoord τ σ o hdvd x.1).val < m
  rw [hx, val_slabLevel hm (by omega) (by omega)]
  exact ⟨by positivity, slab_lt_of_lt hm hj (by omega)⟩

open Classical in
/-- **The cells of the open slabs `0, …, N - 1` with walls at `o + h ℤ` are upper cells** of the
mirror `ℓ = o`. -/
theorem mem_upper_of_mem_diagSlabCellsAt (o : ℤ) {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ diagSlabCellsAt hdvd o h j) :
    c ∈ (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.upper l ∪
      (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.boundary l := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  left
  change c ∈ diagonalUpperCells τ σ o hdvd l
  set tτ : ℕ := if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htτ
  set tσ : ℕ := if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htσ
  have hv : (diagCoord τ σ o hdvd c.site).val = j * h + (i + tσ) := by
    rw [hc, add_assoc]
    exact val_slabLevel hm (j := j) (i := i + tσ) (by omega) (by omega)
  have hlt := slab_lt_of_lt hm hj (i := i + tσ + tτ) (by omega)
  refine ⟨by rw [hv]; omega, fun h1 ↦ by rw [hv]; omega, fun h2 ↦ ?_, fun _ _ ↦ by
    rw [hv]; omega⟩
  have : tτ = 1 := by rw [htτ, ite_eq_left h2]
  rw [hv]
  omega

open Classical in
/-- **The gauge of the mirror `ℓ = o` is `1` on the open slabs with walls at `o + h ℤ`**: they
avoid the level `o + m`. -/
theorem gauge_diagonalOf_of_mem_diagSlabSitesAt (o : ℤ) {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hdvd o h j) :
    (MirrorHeight.diagonalOf hτσ m hmem hdvd o).gauge x = 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [MirrorHeight.gauge]
  refine ite_eq_right fun hx' ↦ ?_
  have h1 : (diagCoord τ σ o hdvd x.1).val = m := hx'.1
  rw [hx, val_slabLevel hm hj (by omega)] at h1
  by_cases hjN : j + 1 ≤ N
  · exact (slab_lt_of_lt hm hjN (by omega)).ne h1
  · exact (slab_gt_of_ge hm (by omega) hi1).ne' h1

end OffsetReflect

/-! ### The coordinate reflections keep the open diagonal slabs with walls at `o + h ℤ` -/

section OffsetAxis

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
/-- **The coordinate reflection in `x_μ = 0` keeps the transverse open diagonal slabs with walls
at `o + h ℤ`** (sites). -/
theorem mem_diagSlabSitesAt_of_axisReflect (o : ℤ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      diagSlabSitesAt hd o h j) :
    x ∈ diagSlabSitesAt hd o h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ o hd (axisRefl μ hneg x.1) = _ at hx
  rwa [diagCoord_axisRefl hneg hd hμτ hμσ] at hx

open Classical in
/-- **The coordinate reflection in `x_μ = 0` keeps the transverse open diagonal slabs with walls
at `o + h ℤ`** (cells). -/
theorem mem_diagSlabCellsAt_of_axisReflect (o : ℤ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      diagSlabCellsAt hd o h j) :
    c ∈ diagSlabCellsAt hd o h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisSite_cellMap hneg c
  have hsite : diagCoord τ σ o hd
      ((MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        diagCoord τ σ o hd c.site := by
    change diagCoord τ σ o hd ((LatticeReflection.axisSite μ hneg).cellMap c).site = _
    rw [hcm]
    split_ifs
    · rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, diagCoord_add_mk,
        diagCoord_axisRefl hneg hd hμτ hμσ]
      simp [Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]
    · exact diagCoord_axisRefl hneg hd hμτ hμσ _
  have hdirs : ((MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).dirs = c.dirs := by
    change ((LatticeReflection.axisSite μ hneg).cellMap c).dirs = _
    rw [hcm]
  rw [hsite, hdirs] at hc
  rw [hdirs] at hih
  exact ⟨i, hi1, hih, hc⟩

open Classical in
/-- **The coordinate link reflection in `x_μ = -1/2` keeps the transverse open diagonal slabs
with walls at `o + h ℤ`** (sites). -/
theorem mem_diagSlabSitesAt_of_axisLinkReflect (o : ℤ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      diagSlabSitesAt hd o h j) :
    x ∈ diagSlabSitesAt hd o h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ o hd (axisLinkRefl μ hneg x.1) = _ at hx
  rwa [diagCoord_axisLinkRefl hneg hd hμτ hμσ] at hx

open Classical in
/-- **The coordinate link reflection in `x_μ = -1/2` keeps the transverse open diagonal slabs
with walls at `o + h ℤ`** (cells). -/
theorem mem_diagSlabCellsAt_of_axisLinkReflect (o : ℤ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      diagSlabCellsAt hd o h j) :
    c ∈ diagSlabCellsAt hd o h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisLink_cellMap hneg c
  have hsite : diagCoord τ σ o hd
      ((MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        diagCoord τ σ o hd c.site := by
    change diagCoord τ σ o hd ((LatticeReflection.axisLink μ hneg).cellMap c).site = _
    rw [hcm]
    split_ifs
    · rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, diagCoord_add_mk,
        diagCoord_axisLinkRefl hneg hd hμτ hμσ]
      simp [Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]
    · exact diagCoord_axisLinkRefl hneg hd hμτ hμσ _
  have hdirs : ((MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).dirs = c.dirs := by
    change ((LatticeReflection.axisLink μ hneg).cellMap c).dirs = _
    rw [hcm]
  rw [hsite, hdirs] at hc
  rw [hdirs] at hih
  exact ⟨i, hi1, hih, hc⟩

end OffsetAxis

/-! ### The slabs of `x_μ` between site planes or between link planes -/

section Kind

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

/-- **The chamber sites of the slab `j` of width `h` of `x_μ` between site planes or between link
planes**: the open slab `axisSlabSites` (walls the site planes `x_μ ∈ h ℤ`, `site = true`) or the
link slab `axisLinkSlabSites` (walls the link planes `x_μ ∈ h ℤ - ½`, `site = false`). -/
def axisKindSlabSites (site : Bool) (h j : ℕ) :
    Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  bif site then axisSlabSites hdvd h j else axisLinkSlabSites hdvd h j

/-- **The cells of the slab `j` of width `h` of `x_μ` between site planes or between link
planes** (`axisSlabCells`, `axisLinkSlabCells`). -/
def axisKindSlabCells (site : Bool) (h j : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  bif site then axisSlabCells hdvd h j else axisLinkSlabCells hdvd h j

/-- **An open slab of `x_μ` lies in the link slab of the same index** (sites). -/
theorem mem_axisLinkSlabSites_of_mem_axisKindSlabSites {site : Bool} {h j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisKindSlabSites hdvd site h j) : x ∈ axisLinkSlabSites hdvd h j := by
  cases site
  · exact hx
  · obtain ⟨i, -, hih, hx⟩ := hx
    exact ⟨i, hih, hx⟩

/-- **An open slab of `x_μ` lies in the link slab of the same index** (cells). -/
theorem mem_axisLinkSlabCells_of_mem_axisKindSlabCells {site : Bool} {h j l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ axisKindSlabCells hdvd site h j) : c ∈ axisLinkSlabCells hdvd h j := by
  cases site
  · exact hc
  · obtain ⟨i, -, hih, hc⟩ := hc
    exact ⟨i, hih, hc⟩

/-- **A shift by whole slabs is a sign on each slab of `x_μ`**, between site planes or between link
planes (an open slab lies in the link slab of the same index). -/
theorem levelSign_eq_of_mem_axisKindSlabSites {site : Bool} {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j < 2 * N) (K : ℕ) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisKindSlabSites hdvd site h j) :
    (if 2 * m ≤ (axisCoord μ hdvd x.1).val + K * h then (-1 : Circle) else 1) =
      if 2 * N ≤ j + K then -1 else 1 :=
  levelSign_eq_of_mem_axisLinkSlabSites hdvd hm hj K
    (mem_axisLinkSlabSites_of_mem_axisKindSlabSites hdvd hx)

/-- **The coordinate `x_μ` after a translation by `k` slabs**: if `x - u` is at the level
`j h + i`, then `x` is at `(j + k) h + i`, the slab indices modulo `2N` (`m = N h`, `u_μ = k h`). -/
theorem axisCoord_eq_of_sub_mk_eq {h N : ℕ} (hm : m = N * h) [NeZero N] {u : Fin (n + 1) → ℤ}
    {k : ℤ} (hu : u μ = k * h) (j : ℤ) (i : ℕ) {x : (Fin (n + 1) → ℤ) ⧸ Γ}
    (hx : axisCoord μ hdvd (x - QuotientAddGroup.mk' Γ u) =
      (((j : ZMod (2 * N)).val * h + i : ℕ) : ZMod (2 * m))) :
    axisCoord μ hdvd x = ((((j + k : ℤ) : ZMod (2 * N)).val * h + i : ℕ) : ZMod (2 * m)) := by
  rw [sub_eq_add_neg, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_neg,
    axisCoord_add_mk] at hx
  have e : axisCoord μ hdvd x = (axisCoord μ hdvd x +
      (((-u) μ : ℤ) : ZMod (2 * m))) + ((u μ : ℤ) : ZMod (2 * m)) := by
    simp only [Pi.neg_apply]; push_cast; ring
  rw [e, hx]
  simp only [Nat.cast_add]
  rw [natCast_val_intCast_mul_eq hm, natCast_val_intCast_mul_eq hm, hu]
  push_cast
  ring

/-- **A translation by `k` slabs moves the slab `j` of `x_μ` to `j + k`** (sites; between site
planes or between link planes). -/
theorem mem_axisKindSlabSites_of_shift_int {site : Bool} {h N : ℕ} (hm : m = N * h) [NeZero N]
    {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u μ = k * h) (j : ℤ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (QuotientAddGroup.mk' Γ u)).symm x ∈
      axisKindSlabSites hdvd site h ((j : ZMod (2 * N)).val)) :
    x ∈ axisKindSlabSites hdvd site h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  cases site
  · exact mem_axisLinkSlabSites_of_shift_int hdvd hm hu j hx
  · obtain ⟨i, hi1, hih, hx⟩ := hx
    change axisCoord μ hdvd (x.1 + -(QuotientAddGroup.mk' Γ u)) = _ at hx
    rw [← sub_eq_add_neg] at hx
    exact ⟨i, hi1, hih, axisCoord_eq_of_sub_mk_eq hdvd hm hu j i hx⟩

/-- **A translation by `k` slabs moves the slab `j` of `x_μ` to `j + k`** (cells). -/
theorem mem_axisKindSlabCells_of_shift_int {site : Bool} {h N : ℕ} (hm : m = N * h) [NeZero N]
    {u : Fin (n + 1) → ℤ} {k : ℤ} (hu : u μ = k * h) (j : ℤ) {l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (QuotientAddGroup.mk' Γ u)
      (axisKindSlabCells hdvd site h ((j : ZMod (2 * N)).val))) :
    c ∈ axisKindSlabCells hdvd site h (((j + k : ℤ) : ZMod (2 * N)).val) := by
  cases site
  · exact mem_axisLinkSlabCells_of_shift_int hdvd hm hu j hc
  · obtain ⟨i, hi1, hih, hc⟩ := hc
    change axisCoord μ hdvd (c.site - QuotientAddGroup.mk' Γ u) = _ at hc
    exact ⟨i, hi1, hih, axisCoord_eq_of_sub_mk_eq hdvd hm hu j _ hc⟩

open Classical in
/-- **The diagonal reflection keeps the slabs of a transverse coordinate** (sites; between site
planes or between link planes). -/
theorem mem_axisKindSlabSites_of_diagReflect {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m₁ : ℕ}
    [NeZero m₁] (hmem : (m₁ : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hd : ∀ γ ∈ Γ, (2 * m₁ : ℤ) ∣ γ τ - γ σ) {o : ℤ} (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {site : Bool}
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m₁ hmem hd o).photon.toLatticeReflection x ∈
      axisKindSlabSites hdvd site h j) :
    x ∈ axisKindSlabSites hdvd site h j := by
  cases site
  · exact mem_axisLinkSlabSites_of_diagReflect hτσ hmem hd hμτ hμσ hdvd hx
  · exact mem_axisSlabSites_of_diagReflect hτσ hmem hd hμτ hμσ hdvd hx

open Classical in
/-- **The diagonal reflection keeps the slabs of a transverse coordinate** (cells). -/
theorem mem_axisKindSlabCells_of_diagReflect {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m₁ : ℕ}
    [NeZero m₁] (hmem : (m₁ : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hd : ∀ γ ∈ Γ, (2 * m₁ : ℤ) ∣ γ τ - γ σ) {o : ℤ} (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {site : Bool}
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m₁ hmem hd o).photon.toLatticeReflection.cellMap c ∈
      axisKindSlabCells hdvd site h j) :
    c ∈ axisKindSlabCells hdvd site h j := by
  cases site
  · exact mem_axisLinkSlabCells_of_diagReflect hτσ hmem hd hμτ hμσ hdvd hc
  · exact mem_axisSlabCells_of_diagReflect hτσ hmem hd hμτ hμσ hdvd hc

end Kind

end LatticeGauge

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### The background of `D(a, b, c)` under any translation -/

section ShiftGauge

variable (a b c : ℕ)

/-- **The gauge of a translation of the seam background of `D(a, b, c)`**: the product of the
gauges `-1` on the levels of `ℓ₋ (mod 2a)`, `ℓ₊ (mod 2b)` and `x₂ (mod c)` that the translation by
`u` carries across the three seams. -/
def diagTorusShiftGauge (u : Fin 3 → ℤ) (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) : Circle :=
  (if 2 * a ≤ (diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus a b c) x).val +
      ((u 0 - u 1 : ℤ) : ZMod (2 * a)).val then -1 else 1) *
    (if 2 * b ≤ (antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x).val +
      ((u 0 + u 1 : ℤ) : ZMod (2 * b)).val then -1 else 1) *
    (if c ≤ (axisCoord 2 (dvd_two_of_mem_diagTorus a b c) x).val + ((u 2 : ℤ) : ZMod c).val
      then -1 else 1)

/-- **Every translation moves the seam background of `D(a, b, c)` by a gauge**:
`τ_u^* τ_D = τ_D · d(diagTorusShiftGauge u)`. -/
theorem pullbackLinkField_translate_diagTorusBackground_eq [NeZero a] [NeZero b] [NeZero c]
    (u : Fin 3 → ℤ) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c) u))
        (diagTorusBackground a b c 1 1 1) =
      diagTorusBackground a b c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (diagTorusShiftGauge a b c u) := by
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul,
    pullbackLinkField_translate_diagCoordSeam_eq _ (by decide) u,
    pullbackLinkField_translate_antidiagCoordSeam_eq _ (by decide) u,
    pullbackLinkField_translate_axisCoordSeam_eq _ u]
  have hg : diagTorusShiftGauge a b c u = diagLevelGauge (dvd_sub_of_mem_diagTorus a b c)
      (fun z ↦ if 2 * a ≤ z.val + ((u 0 - u 1 : ℤ) : ZMod (2 * a)).val then -1 else 1) *
      (fun x ↦ if 2 * b ≤ (antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x).val +
        ((u 0 + u 1 : ℤ) : ZMod (2 * b)).val then -1 else 1) *
      (fun x ↦ if c ≤ (axisCoord 2 (dvd_two_of_mem_diagTorus a b c) x).val +
        ((u 2 : ℤ) : ZMod c).val then -1 else 1) := rfl
  rw [hg, gaugeLinkField_mul, gaugeLinkField_mul]
  ac_rfl

end ShiftGauge

/-! ### The quarter turn on the slabs of `x₂` between site planes or between link planes -/

section KindQuarter

/-- **The quarter turn keeps the slabs of `x₂`** (chamber sites; between site planes or between
link planes). -/
theorem chamberEquiv_quarterTurn_mem_axisKindSlabSites_iff (a b m : ℕ) (site : Bool) (h j : ℕ)
    (x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) :
    chamberEquiv (quarterTurn a b (2 * m)).toEquiv (quarterTurn a b (2 * m)).signedPerm x ∈
        axisKindSlabSites (dvd_two_of_mem_diagTorus b a (2 * m)) site h j ↔
      x ∈ axisKindSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) site h j := by
  cases site
  · exact chamberEquiv_quarterTurn_mem_axisLinkSlabSites_iff a b m h j x
  · exact chamberEquiv_quarterTurn_mem_axisSlabSites_iff a b m h j x

/-- **The quarter turn keeps the slabs of `x₂`** (cells; between site planes or between link
planes). -/
theorem cellMap_quarterTurn_mem_axisKindSlabCells_iff (a b m : ℕ) (site : Bool) (h j : ℕ) {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k) :
    (quarterTurn a b (2 * m)).cellMap q ∈
        axisKindSlabCells (dvd_two_of_mem_diagTorus b a (2 * m)) site h j ↔
      q ∈ axisKindSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) site h j := by
  cases site
  · exact cellMap_quarterTurn_mem_axisLinkSlabCells_iff a b m h j q
  · exact cellMap_quarterTurn_mem_axisSlabCells_iff a b m h j q

end KindQuarter

/-! ### The antidiagonal mirror on the open slabs, directly -/

section AntidiagOffset

variable (a b C : ℕ)

/-- **The antidiagonal mirror keeps `ℓ₋`** of `D(a, b, C)`, at every offset. -/
theorem diagCoord_antidiagRefl (o : ℤ) (x : (Fin 3 → ℤ) ⧸ diagTorus a b C) :
    diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) ((antidiagRefl a b C).toFun x) =
      diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [antidiagRefl_mk, diagCoord_mk, diagCoord_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    ring

/-- **The antidiagonal mirror reverses `ℓ₊`** of `D(a, b, C)`. -/
theorem antidiagCoord_antidiagRefl (x : (Fin 3 → ℤ) ⧸ diagTorus a b C) :
    antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b C) ((antidiagRefl a b C).toFun x) =
      -antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b C) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [antidiagRefl_mk, antidiagCoord_mk, antidiagCoord_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring

/-- **The antidiagonal mirror keeps `x₂`** of `D(a, b, C)`. -/
theorem axisCoord_antidiagRefl (x : (Fin 3 → ℤ) ⧸ diagTorus a b C) :
    axisCoord 2 (dvd_two_of_mem_diagTorus a b C) ((antidiagRefl a b C).toFun x) =
      axisCoord 2 (dvd_two_of_mem_diagTorus a b C) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [antidiagRefl_mk, axisCoord_mk, axisCoord_mk]
    rfl

/-- **The site of the image of a cell under the antidiagonal mirror**: `θ x - e₁` if `0 ∈ I`,
`- e₀` if `1 ∈ I`. -/
theorem antidiagRefl_cellMap_site {k : ℕ}
    (c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b C) (Fin 3) k) :
    ((antidiagRefl a b C).cellMap c).site = (antidiagRefl a b C).toFun c.site +
      QuotientAddGroup.mk' (diagTorus a b C)
        (-((if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then Pi.single 1 1 else 0) +
          (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then Pi.single 0 1 else 0))) := by
  have hs : (antidiagRefl a b C).sign = ![-1, -1, 1] := rfl
  have hd : (antidiagRefl a b C).dirs = Equiv.swap 0 1 := rfl
  have h (i : Fin 3) : (if (antidiagRefl a b C).sign i = -1 then
      QuotientAddGroup.mk' (diagTorus a b C) (Pi.single ((antidiagRefl a b C).dirs i) 1) else 0) =
      (if i = 0 then QuotientAddGroup.mk' (diagTorus a b C) (Pi.single 1 1) else 0) +
        (if i = 1 then QuotientAddGroup.mk' (diagTorus a b C) (Pi.single 0 1) else 0) := by
    rw [hs, hd]
    fin_cases i <;> simp
  rw [LatticeReflection.cellMap_site, Finset.sum_filter, Finset.sum_congr rfl fun i _ ↦ h i,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', map_neg, map_add,
    ← sub_eq_add_neg]
  congr 2 <;> split_ifs <;> simp

/-- **The antidiagonal mirror exchanges the directions `0` and `1` of a cell.** -/
theorem mem_antidiagRefl_cellMap_dirs {k : ℕ}
    (c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b C) (Fin 3) k) (i : Fin 3) :
    i ∈ (((antidiagRefl a b C).cellMap c).dirs : Finset (Fin 3)) ↔
      Equiv.swap 0 1 i ∈ (c.dirs : Finset (Fin 3)) := by
  rw [LatticeReflection.coe_cellMap_dirs, Finset.mem_map_equiv, LatticeReflection.dirs_symm_apply]
  rfl

/-- **The antidiagonal mirror on `ℓ₋` of the site of a cell**: `ℓ₋` grows by `[0 ∈ I] - [1 ∈ I]`.
-/
theorem diagCoord_antidiagRefl_cellMap_site (o : ℤ) {k : ℕ}
    (c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b C) (Fin 3) k) :
    diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) ((antidiagRefl a b C).cellMap c).site =
      diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) c.site +
        ((if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 : ℕ) : ZMod (2 * a)) -
          ((if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 : ℕ) : ZMod (2 * a)) := by
  rw [antidiagRefl_cellMap_site, QuotientAddGroup.mk'_apply, diagCoord_add_mk,
    diagCoord_antidiagRefl]
  split_ifs <;> simp
  ring

variable {a b C}

/-- **The antidiagonal mirror keeps the open diagonal slabs with walls at `o + h ℤ`** (sites). -/
theorem mem_diagSlabSitesAt_of_antidiagRefl (o : ℤ) {h j : ℕ}
    {x : ((Fin 3 → ℤ) ⧸ diagTorus a b C) × SignedPerm (Fin 3)}
    (hx : chamberReflect (antidiagRefl a b C) x ∈
      diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b C) o h j) :
    x ∈ diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b C) o h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [chamberReflect_fst, diagCoord_antidiagRefl] at hx
  exact ⟨i, hi1, hih, hx⟩

open Classical in
/-- **The antidiagonal mirror keeps the open diagonal slabs with walls at `o + h ℤ`** (cells). -/
theorem mem_diagSlabCellsAt_of_antidiagRefl (o : ℤ) {h j k : ℕ}
    {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b C) (Fin 3) k}
    (hc : (antidiagRefl a b C).cellMap c ∈
      diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b C) o h j) :
    c ∈ diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b C) o h j := by
  change ∃ i : ℕ, 1 ≤ i ∧
      i + (if (0 : Fin 3) ∈ (((antidiagRefl a b C).cellMap c).dirs : Finset (Fin 3)) then 1
          else 0) +
        (if (1 : Fin 3) ∈ (((antidiagRefl a b C).cellMap c).dirs : Finset (Fin 3)) then 1
          else 0) + 1 ≤ h ∧
      diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) ((antidiagRefl a b C).cellMap c).site =
        ((j * h + i +
          (if (1 : Fin 3) ∈ (((antidiagRefl a b C).cellMap c).dirs : Finset (Fin 3)) then 1
            else 0) : ℕ) : ZMod (2 * a)) at hc
  change ∃ i : ℕ, 1 ≤ i ∧
      i + (if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
        (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ h ∧
      diagCoord 0 1 o (dvd_sub_of_mem_diagTorus a b C) c.site =
        ((j * h + i + (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) : ℕ) :
          ZMod (2 * a))
  obtain ⟨i, hi1, hih, hc⟩ := hc
  simp only [mem_antidiagRefl_cellMap_dirs, Equiv.swap_apply_left, Equiv.swap_apply_right]
    at hih hc
  rw [diagCoord_antidiagRefl_cellMap_site] at hc
  refine ⟨i, hi1, by split_ifs at hih ⊢ <;> omega, ?_⟩
  push_cast at hc ⊢
  linear_combination hc

/-- **The antidiagonal mirror reflects the open antidiagonal slab `j` to `2N - 1 - j`** (sites,
`b = N h`). -/
theorem mem_antidiagSlabSites_of_antidiagRefl {h N : ℕ} (hb : b = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {x : ((Fin 3 → ℤ) ⧸ diagTorus a b C) × SignedPerm (Fin 3)}
    (hx : chamberReflect (antidiagRefl a b C) x ∈
      antidiagSlabSites (dvd_add_of_mem_diagTorus a b C) h j) :
    x ∈ antidiagSlabSites (dvd_add_of_mem_diagTorus a b C) h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨h - i, by omega, by omega, ?_⟩
  rw [chamberReflect_fst, antidiagCoord_antidiagRefl, neg_eq_iff_eq_neg] at hx
  rw [hx]
  symm
  apply natCast_eq_neg_of_add_eq
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  rw [hb, ← mul_assoc]
  have : i ≤ h := by omega
  generalize (2 * N - 1 - j) * h = A at h1 ⊢
  generalize j * h = B at h1 ⊢
  generalize 2 * N * h = D at h1 ⊢
  omega

/-- **The antidiagonal mirror keeps the slabs of `x₂`** (sites; between site planes or between
link planes). -/
theorem mem_axisKindSlabSites_of_antidiagRefl {m : ℕ} {site : Bool} {h j : ℕ}
    {x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)}
    (hx : chamberReflect (antidiagRefl a b (2 * m)) x ∈
      axisKindSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) site h j) :
    x ∈ axisKindSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) site h j := by
  cases site
  · obtain ⟨i, hih, hx⟩ := hx
    rw [chamberReflect_fst, axisCoord_antidiagRefl] at hx
    exact ⟨i, hih, hx⟩
  · obtain ⟨i, hi1, hih, hx⟩ := hx
    rw [chamberReflect_fst, axisCoord_antidiagRefl] at hx
    exact ⟨i, hi1, hih, hx⟩

end AntidiagOffset

/-! ### The open cells of widths `h₀, h₁, h₂` -/

section Width

variable (a b m : ℕ) (h : Fin 3 → ℕ) (site oddMinus : Bool)

/-- **The chamber sites of the open cell `(j₀, j₁, j₂)` of widths `h`** of the diagonal frame of
`D(a, b, 2m)`: those of the open diagonal slab `j₀` of width `h₀` with walls at `-1 + h₀ ℤ`
(`oddMinus`) or at `h₀ ℤ`, of the open antidiagonal slab `j₁` of width `h₁` and of the slab `j₂`
of width `h₂` of `x₂`, between the site planes `x₂ ∈ h₂ ℤ` (`site`) or the link planes
`x₂ ∈ h₂ ℤ - ½`. -/
def diagTorusCellSitesOfWidth (j₀ j₁ j₂ : ℕ) :
    Set (((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) :=
  diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) (h 0) j₀ ∩
    antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) (h 1) j₁ ∩
      axisKindSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) site (h 2) j₂

/-- **The cells of the open cell `(j₀, j₁, j₂)` of widths `h`** of the diagonal frame of
`D(a, b, 2m)`, the walls of `ℓ₋` at `-1 + h₀ ℤ` (`oddMinus`) or at `h₀ ℤ`, the walls of `x₂` the
site planes (`site`) or the link planes. -/
def diagTorusCellCellsOfWidth (j₀ j₁ j₂ : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k) :=
  diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) (h 0) j₀ ∩
    antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) (h 1) j₁ ∩
      axisKindSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) site (h 2) j₂

variable {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}

variable (s r) in
/-- **An insertion local in the open cell `(j₀, j₁, j₂)` of widths `h`** of the diagonal frame of
`D(a, b, 2m)`, the walls of `ℓ₋` at `-1 + h₀ ℤ` (`oddMinus`) or at `h₀ ℤ`, the walls of `x₂` the
site planes (`site`) or the link planes. -/
def DiagTorusCellLocalOfWidth [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    (j₀ j₁ j₂ : ℕ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) : Prop :=
  IsLocalIns (diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂)
    (diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂)
    (diagTorusCellSitesOfWidth a b m h site oddMinus j₀ j₁ j₂) G

variable {site oddMinus}
variable [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

omit [DecidableEq s] in
/-- **The cells of `DiagonalTorusChessboard` are the cells of widths `(2g₀, 2g₁, g₂)`** between the
link planes of `x₂`. -/
theorem diagTorusCellLocal_iff_ofWidth (g : Fin 3 → ℕ) (j₀ j₁ j₂ : ℕ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G ↔
      DiagTorusCellLocalOfWidth a b m ![2 * g 0, 2 * g 1, g 2] false false s r j₀ j₁ j₂ G :=
  Iff.rfl

omit [DecidableEq s] in
open Classical in
/-- **A translation by whole slabs moves the cells**: if `u₀ - u₁ = k₀ h₀`, `u₀ + u₁ = k₁ h₁` and
`u₂ = k₂ h₂`, the translation by `u` moves the cell `κ` to `κ + k` (indices modulo `2Nᵢ`). -/
theorem DiagTorusCellLocalOfWidth.shiftAut {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {u k : Fin 3 → ℤ}
    (hu₀ : u 0 - u 1 = k 0 * h 0) (hu₁ : u 0 + u 1 = k 1 * h 1) (hu₂ : u 2 = k 2 * h 2)
    (κ : Fin 3 → ℤ)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h site oddMinus s r ((κ 0 : ZMod (2 * N 0)).val)
      ((κ 1 : ZMod (2 * N 1)).val) ((κ 2 : ZMod (2 * N 2)).val) G) :
    DiagTorusCellLocalOfWidth a b m h site oddMinus s r (((κ 0 + k 0 : ℤ) : ZMod (2 * N 0)).val)
      (((κ 1 + k 1 : ℤ) : ZMod (2 * N 1)).val) (((κ 2 + k 2 : ℤ) : ZMod (2 * N 2)).val)
      (shiftAut (QuotientAddGroup.mk' _ u) G) := by
  have hh := IsLocalIns.shiftAut hG (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)
  refine hh.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_shift_int _ _ ha hu₀ _ hA,
      mem_antidiagSlabCells_of_shift_int _ hb hu₁ _ hB⟩,
      mem_axisKindSlabCells_of_shift_int _ hm hu₂ _ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_shift_int _ _ ha hu₀ _ hA,
      mem_antidiagSlabCells_of_shift_int _ hb hu₁ _ hB⟩,
      mem_axisKindSlabCells_of_shift_int _ hm hu₂ _ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSitesAt_of_shift_int _ _ ha hu₀ _ hA,
      mem_antidiagSlabSites_of_shift_int _ hb hu₁ _ hB⟩,
      mem_axisKindSlabSites_of_shift_int _ hm hu₂ _ hC⟩

end Width

/-! ### The frame reflections on the cells of widths `h` -/

section WidthReflect

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

open Classical in
/-- **The diagonal reflection** in the wall `ℓ₋ = -1` (`oddMinus`) or `ℓ₋ = 0` moves the cell
`(j₀, j₁, j₂)` to `(2N - 1 - j₀, j₁, j₂)` (`a = N h₀`). -/
theorem DiagTorusCellLocalOfWidth.diagReflectAut [NeZero a] {N : ℕ} (ha : a = N * h 0)
    {j₀ j₁ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h site oddMinus s r j₀ j₁ j₂ G) :
    DiagTorusCellLocalOfWidth a b m h site oddMinus s r (2 * N - 1 - j₀) j₁ j₂
      (diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0) G) := by
  have hh := IsLocalIns.reflectAut (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      (bif oddMinus then -1 else 0)).toChamberSplit.refl
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      (bif oddMinus then -1 else 0)).toChamberSplit.normal_dvd hγ hγγ hG
  refine hh.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) _ ha hj₀ hA,
      mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisKindSlabCells_of_diagReflect _ (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide) (by decide) hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) _ ha hj₀ hA,
      mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisKindSlabCells_of_diagReflect _ (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide) (by decide) hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSitesAt_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) _ ha hj₀ hA,
      mem_antidiagSlabSites_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisKindSlabSites_of_diagReflect _ (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide) (by decide) hC⟩

open Classical in
/-- **The coordinate link reflection** in `x₂ = -1/2` moves the cell `(j₀, j₁, j₂)` to
`(j₀, j₁, 2N - 1 - j₂)` (`m = N h₂`). -/
theorem DiagTorusCellLocalOfWidth.axisLinkReflectAut [NeZero m] {N : ℕ} (hm : m = N * h 2)
    {j₀ j₁ j₂ : ℕ} (hj₂ : j₂ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h false oddMinus s r j₀ j₁ j₂ G) :
    DiagTorusCellLocalOfWidth a b m h false oddMinus s r j₀ j₁ (2 * N - 1 - j₂)
      (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  have hh := IsLocalIns.reflectAut (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m))
      (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ hG
  refine hh.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSitesAt_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabSites_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabSites_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩

open Classical in
/-- **The coordinate reflection** in the site plane `x₂ = 0` moves the cell `(j₀, j₁, j₂)` to
`(j₀, j₁, 2N - 1 - j₂)` (`m = N h₂`). -/
theorem DiagTorusCellLocalOfWidth.axisReflectAut [NeZero m] {N : ℕ} (hm : m = N * h 2)
    {j₀ j₁ j₂ : ℕ} (hj₂ : j₂ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h true oddMinus s r j₀ j₁ j₂ G) :
    DiagTorusCellLocalOfWidth a b m h true oddMinus s r j₀ j₁ (2 * N - 1 - j₂)
      (axisReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  have hh := IsLocalIns.reflectAut (axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m))
      (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ hG
  refine hh.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCellsAt_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSitesAt_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
        (by decide) (by decide) _ hA,
      mem_antidiagSlabSites_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisSlabSites_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩

end WidthReflect

/-! ### The antidiagonal reflection on the cells of widths `h`, through the quarter turn -/

section WidthQuarter

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

open Classical in
/-- **The quarter turn carries the cell `(j₀, j₁, j₂)` of widths `h` of `D(a, b, 2m)` to the cell
`(j₁, 2N - 1 - j₀, j₂)` of widths `(h₁, h₀, h₂)` of `D(b, a, 2m)`** (`a = N h₀`). -/
theorem DiagTorusCellLocalOfWidth.quarterTurnIns {N : ℕ} (ha : a = N * h 0) {j₀ j₁ j₂ : ℕ}
    (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h site false s r j₀ j₁ j₂ G) :
    DiagTorusCellLocalOfWidth b a m ![h 1, h 0, h 2] site false s r j₁ (2 * N - 1 - j₀) j₂
      (quarterTurnIns a b (2 * m) s hγγ r G) := by
  have h' := (IsLocalIns.gaugeAut (quarterTurnGauge a b (2 * m)) hG).isometryIns
    (quarterTurn a b (2 * m)) (quarterTurnSpin_mul hγγ)
  have hj : 2 * N - 1 - (2 * N - 1 - j₀) = j₀ := by omega
  have hcell {k : ℕ} (d : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) (Fin 3) k)
      (hd : (quarterTurn a b (2 * m)).cellInv d ∈
        diagTorusCellCellsOfWidth a b m h site false j₀ j₁ j₂) :
      d ∈ diagTorusCellCellsOfWidth b a m ![h 1, h 0, h 2] site false j₁ (2 * N - 1 - j₀) j₂ := by
    obtain ⟨⟨hA, hB⟩, hC⟩ := hd
    rw [← (quarterTurn a b (2 * m)).cellMap_cellInv d]
    refine ⟨⟨(cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).2 hB,
      (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha (by omega) _).2 ?_⟩,
      (cellMap_quarterTurn_mem_axisKindSlabCells_iff a b m _ _ _ _).2 hC⟩
    rwa [hj]
  refine h'.mono (fun d hd ↦ hcell d hd) (fun d hd ↦ hcell d hd) (fun y hy ↦ ?_)
  obtain ⟨⟨hA, hB⟩, hC⟩ := hy
  rw [← Equiv.apply_symm_apply (chamberEquiv (quarterTurn a b (2 * m)).toEquiv
    (quarterTurn a b (2 * m)).signedPerm) y]
  refine ⟨⟨(chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b (2 * m) _ _ _).2 hB,
    (chamberEquiv_quarterTurn_mem_antidiagSlabSites_iff a b (2 * m) ha (by omega) _).2 ?_⟩,
    (chamberEquiv_quarterTurn_mem_axisKindSlabSites_iff a b m _ _ _ _).2 hC⟩
  rwa [hj]

open Classical in
/-- **The inverse quarter turn carries the cell `(j₁, 2N - 1 - j₀, j₂)` of `D(b, a, 2m)` back to
the cell `(j₀, j₁, j₂)` of widths `h` of `D(a, b, 2m)`.** -/
theorem DiagTorusCellLocalOfWidth.quarterTurnIns_symm {N : ℕ} (ha : a = N * h 0)
    {j₀ j₁ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus b a ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth b a m ![h 1, h 0, h 2] site false s r j₁ (2 * N - 1 - j₀) j₂
      G) :
    DiagTorusCellLocalOfWidth a b m h site false s r j₀ j₁ j₂
      ((AbelianGauge.quarterTurnIns a b (2 * m) s hγγ r).symm G) := by
  have h' := IsLocalIns.gaugeAut_symm (quarterTurnGauge a b (2 * m))
    (IsLocalIns.isometryIns_symm (quarterTurn a b (2 * m)) (quarterTurnSpin_mul hγγ) hG)
  have hj : 2 * N - 1 - (2 * N - 1 - j₀) = j₀ := by omega
  have hcell {k : ℕ} (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k)
      (hq : (quarterTurn a b (2 * m)).cellMap q ∈
        diagTorusCellCellsOfWidth b a m ![h 1, h 0, h 2] site false j₁ (2 * N - 1 - j₀) j₂) :
      q ∈ diagTorusCellCellsOfWidth a b m h site false j₀ j₁ j₂ := by
    obtain ⟨⟨hA, hB⟩, hC⟩ := hq
    have hA' := (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha (by omega) q).1 hB
    rw [hj] at hA'
    exact ⟨⟨hA', (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ q).1 hA⟩,
      (cellMap_quarterTurn_mem_axisKindSlabCells_iff a b m _ _ _ q).1 hC⟩
  refine h'.mono (fun q hq ↦ hcell q hq) (fun q hq ↦ hcell q hq) (fun x hx ↦ ?_)
  obtain ⟨⟨hA, hB⟩, hC⟩ := hx
  have hA' := (chamberEquiv_quarterTurn_mem_antidiagSlabSites_iff a b (2 * m) ha (by omega) x).1 hB
  rw [hj] at hA'
  exact ⟨⟨hA', (chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b (2 * m) _ _ x).1 hA⟩,
    (chamberEquiv_quarterTurn_mem_axisKindSlabSites_iff a b m _ _ _ x).1 hC⟩

open Classical in
/-- **The quarter turn carries the insertions local in the open antidiagonal slabs `j < N` of
`D(a, b, 2m)` to insertions local in the open diagonal slabs `j < N` of `D(b, a, 2m)`**
(`cellMap_quarterTurn_mem_diagSlabCells_iff`, `chamberEquiv_quarterTurn_mem_diagSlabSites_iff`),
for the Cauchy–Schwarz inequality at the antidiagonal mirror. -/
theorem isLocalIns_quarterTurnIns_of_antidiagSlab {g N : ℕ}
    {z : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hz : IsLocalIns
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) g j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) g j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) g j} z) :
    IsLocalIns
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells (dvd_sub_of_mem_diagTorus b a (2 * m)) g j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells (dvd_sub_of_mem_diagTorus b a (2 * m)) g j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSites (dvd_sub_of_mem_diagTorus b a (2 * m)) g j}
      (quarterTurnIns a b (2 * m) s hγγ r z) := by
  have h' := (IsLocalIns.gaugeAut (quarterTurnGauge a b (2 * m)) hz).isometryIns
    (quarterTurn a b (2 * m)) (quarterTurnSpin_mul hγγ)
  have hcell {k : ℕ} (d : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) (Fin 3) k)
      (hd : (quarterTurn a b (2 * m)).cellInv d ∈
        {c | ∃ j, j + 1 ≤ N ∧ c ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) g j}) :
      d ∈ {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells (dvd_sub_of_mem_diagTorus b a (2 * m)) g j} := by
    obtain ⟨j, hj, hd⟩ := hd
    have h1 := (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).2 hd
    rw [(quarterTurn a b (2 * m)).cellMap_cellInv] at h1
    exact ⟨j, hj, h1⟩
  refine h'.mono (fun d hd ↦ hcell d hd) (fun d hd ↦ hcell d hd) (fun y hy ↦ ?_)
  obtain ⟨j, hj, hy⟩ := hy
  refine ⟨j, hj, ?_⟩
  rw [← Equiv.apply_symm_apply (chamberEquiv (quarterTurn a b (2 * m)).toEquiv
    (quarterTurn a b (2 * m)).signedPerm) y]
  exact (chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b (2 * m) _ _ _).2 hy

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The antidiagonal mirror carries the cells of the cell `(j₀, j₁, j₂)` of widths `h` into the
cell `(j₀, 2N₁ - 1 - j₁, j₂)`** (`b = N₁ h₁`): `ℓ₋` directly
(`mem_diagSlabCellsAt_of_antidiagRefl`), `ℓ₊` and `x₂` through the quarter turn
(`antidiagRefl_trans_quarterTurn`), the diagonal mirror of `D(b, a, 2m)`
(`mem_diagSlabCells_of_reflect`). -/
theorem mem_diagTorusCellCellsOfWidth_of_antidiagRefl [NeZero b] {N₁ : ℕ} (hb : b = N₁ * h 1)
    {j₀ j₁ j₂ : ℕ} (hj₁ : j₁ + 1 ≤ 2 * N₁) {k : ℕ}
    {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k}
    (hc : (antidiagRefl a b (2 * m)).cellMap c ∈
      diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂) :
    c ∈ diagTorusCellCellsOfWidth a b m h site oddMinus j₀ (2 * N₁ - 1 - j₁) j₂ := by
  have e := congrArg (fun φ ↦ LatticeIsometry.cellMap φ c)
    (antidiagRefl_trans_quarterTurn a b (2 * m))
  simp only [LatticeIsometry.cellMap_trans, LatticeReflection.toLatticeIsometry_cellMap] at e
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  have hB' := (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).2 hB
  have hC' := (cellMap_quarterTurn_mem_axisKindSlabCells_iff a b m _ _ _ _).2 hC
  rw [e] at hB' hC'
  have h1 := mem_diagSlabCells_of_reflect (dvd_sub_of_mem_diagTorus b a (2 * m)) (by decide)
    (smul_diagonal_mem_diagTorus b a (2 * m)) hb hj₁ hB'
  have h3 := mem_axisKindSlabCells_of_diagReflect _ (by decide)
    (smul_diagonal_mem_diagTorus b a (2 * m)) (dvd_sub_of_mem_diagTorus b a (2 * m))
    (by decide) (by decide) hC'
  exact ⟨⟨mem_diagSlabCellsAt_of_antidiagRefl _ hA,
    (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).1 h1⟩,
    (cellMap_quarterTurn_mem_axisKindSlabCells_iff a b m _ _ _ _).1 h3⟩

omit [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
/-- **The antidiagonal mirror carries the chamber sites of the cell `(j₀, j₁, j₂)` of widths `h`
into the cell `(j₀, 2N₁ - 1 - j₁, j₂)`** (`b = N₁ h₁`). -/
theorem mem_diagTorusCellSitesOfWidth_of_antidiagRefl {N₁ : ℕ} (hb : b = N₁ * h 1)
    {j₀ j₁ j₂ : ℕ} (hj₁ : j₁ + 1 ≤ 2 * N₁)
    {x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)}
    (hx : chamberReflect (antidiagRefl a b (2 * m)) x ∈
      diagTorusCellSitesOfWidth a b m h site oddMinus j₀ j₁ j₂) :
    x ∈ diagTorusCellSitesOfWidth a b m h site oddMinus j₀ (2 * N₁ - 1 - j₁) j₂ := by
  obtain ⟨⟨hA, hB⟩, hC⟩ := hx
  exact ⟨⟨mem_diagSlabSitesAt_of_antidiagRefl _ hA,
    mem_antidiagSlabSites_of_antidiagRefl hb hj₁ hB⟩, mem_axisKindSlabSites_of_antidiagRefl hC⟩

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The antidiagonal reflection** in `ℓ₊ = 0` moves the cell `(j₀, j₁, j₂)` to
`(j₀, 2N₁ - 1 - j₁, j₂)` (`b = N₁ h₁`), for the walls of `ℓ₋` at `-1 + h₀ ℤ` (`oddMinus`) or at
`h₀ ℤ` (`mem_diagTorusCellCellsOfWidth_of_antidiagRefl`,
`mem_diagTorusCellSitesOfWidth_of_antidiagRefl`). -/
theorem DiagTorusCellLocalOfWidth.antidiagReflectAut [NeZero b] {N₁ : ℕ} (hb : b = N₁ * h 1)
    {j₀ j₁ j₂ : ℕ} (hj₁ : j₁ + 1 ≤ 2 * N₁)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h site oddMinus s r j₀ j₁ j₂ G) :
    DiagTorusCellLocalOfWidth a b m h site oddMinus s r j₀ (2 * N₁ - 1 - j₁) j₂
      (antidiagReflectAut a b (2 * m) s hγ hγγ r G) :=
  (IsLocalIns.reflectAut (antidiagRefl a b (2 * m)) antidiagNormal_dvd hγ hγγ hG).mono
    (fun _ hc ↦ mem_diagTorusCellCellsOfWidth_of_antidiagRefl a b m h hb hj₁ hc)
    (fun _ hc ↦ mem_diagTorusCellCellsOfWidth_of_antidiagRefl a b m h hb hj₁ hc)
    (fun _ hx ↦ mem_diagTorusCellSitesOfWidth_of_antidiagRefl a b m h hb hj₁ hx)

end WidthQuarter

/-! ### Translations by whole slabs keep the functional of cell-local products -/

section WidthShift

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

/-- A sign squares to `1`. -/
theorem ite_neg_one_mul_self (P : Prop) [Decidable P] :
    (if P then (-1 : Circle) else 1) * (if P then -1 else 1) = 1 := by
  split_ifs <;> simp

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The gauge of a translation by whole slabs is a sign on each open cell**: if `h₀ ∣ u₀ - u₁`,
`h₁ ∣ u₀ + u₁` and `h₂ ∣ u₂`, `diagTorusShiftGauge u` is constant `±1` on the chamber sites of
every open cell of widths `h` of `D(a, b, 2m)`. -/
theorem exists_diagTorusShiftGauge_eq_of_mem_cellSites [NeZero a] [NeZero b] [NeZero m]
    {N : Fin 3 → ℕ} (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2)
    {u : Fin 3 → ℤ} (hu₀ : (h 0 : ℤ) ∣ u 0 - u 1) (hu₁ : (h 1 : ℤ) ∣ u 0 + u 1)
    (hu₂ : (h 2 : ℤ) ∣ u 2) {j₀ j₁ j₂ : ℕ} (h₀ : j₀ < 2 * N 0) (h₁ : j₁ < 2 * N 1)
    (h₂ : j₂ < 2 * N 2) :
    ∃ ε : Circle, ε * ε = 1 ∧ ∀ x ∈ diagTorusCellSitesOfWidth a b m h site oddMinus j₀ j₁ j₂,
      diagTorusShiftGauge a b (2 * m) u x.1 = ε := by
  -- `P ∣ (z mod M)` for `P ∣ z`, `P ∣ M` (as `LatticeGauge.dvd_val_intCast`, DomainCubePartition)
  have hdv {M P : ℕ} [NeZero M] {z : ℤ} (hz : (P : ℤ) ∣ z) (hP : P ∣ M) :
      P ∣ ((z : ZMod M)).val := by
    rw [← Int.natCast_dvd_natCast, ZMod.val_intCast, Int.emod_def]
    exact dvd_sub hz (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hP) _)
  obtain ⟨K₀, hK₀⟩ := hdv (M := 2 * a) hu₀ ⟨2 * N 0, by rw [ha]; ring⟩
  obtain ⟨K₁, hK₁⟩ := hdv (M := 2 * b) hu₁ ⟨2 * N 1, by rw [hb]; ring⟩
  obtain ⟨K₂, hK₂⟩ := hdv (M := 2 * m) hu₂ ⟨2 * N 2, by rw [hm]; ring⟩
  refine ⟨(if 2 * N 0 ≤ j₀ + K₀ then -1 else 1) * (if 2 * N 1 ≤ j₁ + K₁ then -1 else 1) *
    (if 2 * N 2 ≤ j₂ + K₂ then -1 else 1), ?_, fun x hx ↦ ?_⟩
  · rw [show ∀ e₀ e₁ e₂ : Circle, e₀ * e₁ * e₂ * (e₀ * e₁ * e₂) =
        (e₀ * e₀) * (e₁ * e₁) * (e₂ * e₂) from fun _ _ _ ↦ by ac_rfl,
      ite_neg_one_mul_self, ite_neg_one_mul_self, ite_neg_one_mul_self, one_mul, one_mul]
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    unfold diagTorusShiftGauge
    rw [hK₀, hK₁, hK₂, mul_comm (h 0) K₀, mul_comm (h 1) K₁, mul_comm (h 2) K₂,
      levelSign_eq_of_mem_diagSlabSitesAt _ oddMinus ha h₀ K₀ hA,
      levelSign_eq_of_mem_antidiagSlabSites _ hb h₁ K₁ hB,
      levelSign_eq_of_mem_axisKindSlabSites _ hm h₂ K₂ hC]

open Classical in
/-- **The translations by whole slabs keep the functional of products of cell-local insertions**:
if `h₀ ∣ u₀ - u₁`, `h₁ ∣ u₀ + u₁` and `h₂ ∣ u₂`, then `Z_D[T_u X] = Z_D[X]` for every `X` in the
submonoid generated by the insertions local in the open cells of widths `h` of `D(a, b, 2m)`
(`τ_u^* τ_D = τ_D · dλ`, `λ` a sign on each cell, `IsLocalIns.gaugeAut_eq_self`). -/
theorem chamberFunctional_diagTorus_shiftAut_eq_of_mem_closure [NeZero a] [NeZero b] [NeZero m]
    {N : Fin 3 → ℕ} (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2)
    {u : Fin 3 → ℤ} (hu₀ : (h 0 : ℤ) ∣ u 0 - u 1) (hu₁ : (h 1 : ℤ) ∣ u 0 + u 1)
    (hu₂ : (h 2 : ℤ) ∣ u 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    {X : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : X ∈ Submonoid.closure {y | ∃ j₀ j₁ j₂ : ℕ, j₀ < 2 * N 0 ∧ j₁ < 2 * N 1 ∧
      j₂ < 2 * N 2 ∧ DiagTorusCellLocalOfWidth a b m h site oddMinus s r j₀ j₁ j₂ y}) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ (shiftAut (QuotientAddGroup.mk' _ u) X q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (X q : ExteriorAlgebra ℂ _)) := by
  have hfix : gaugeAut s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
      (diagTorusShiftGauge a b (2 * m) u) X = X := by
    induction hX using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j₀, j₁, j₂, h₀, h₁, h₂, hy⟩ := hy
      obtain ⟨ε, hε, hg⟩ := exists_diagTorusShiftGauge_eq_of_mem_cellSites a b m h ha hb hm
        hu₀ hu₁ hu₂ h₀ h₁ h₂
      exact hy.gaugeAut_eq_self hε hg
    | one => exact map_one _
    | mul y z _ _ hy hz => rw [map_mul, hy, hz]
  rw [chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_diagTorusBackground_eq a b (2 * m) u), hfix]

end WidthShift

end AbelianGauge

/-! ### Cauchy–Schwarz at the diagonal mirror `ℓ = o` on the open slabs with walls at `o + h ℤ` -/

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

section OffsetMirror

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **Cauchy–Schwarz at the diagonal mirror `ℓ = o` on the open upper slabs with walls at
`o + h ℤ`**, `o = -1` (`oddMinus`) or `o = 0` (`norm_chamberFunctional_diagReflectAut_mul_sq_le` is
`o = 0`): for even insertions `x, y` local in the open slabs `0, …, N - 1` and a background `τ₀`
invariant under the reflection, `‖Z(Θ y · x)‖² ≤ ‖Z(Θ x · x)‖ ‖Z(Θ y · y)‖` for the functional with
background `τ₀ · diagCoordSeam`. The diagonal seam is the seam of the mirror times the level gauge
`-1` on the levels `[0, m + o]` (`MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge`), which is
`-1` on the upper slabs and `1` on their reflections (its two steps lie on walls exactly for
`o ∈ {0, -1} + h ℤ`), and the gauge of the mirror is `1` on the open slabs. -/
theorem norm_chamberFunctional_diagReflectAutAt_mul_sq_le (oddMinus : Bool) {h N : ℕ}
    (hm : m = N * h) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.diagonalOf hτσ m hmem hdvd
      (bif oddMinus then -1 else 0)).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x y : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j} x)
    (hy : IsLocalIns
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j} y) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAutAt hτσ hmem hdvd hγ hγγ (bif oddMinus then -1 else 0) y * x) c :
          _))‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAutAt hτσ hmem hdvd hγ hγγ (bif oddMinus then -1 else 0) x * x) c :
          _))‖ *
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAutAt hτσ hmem hdvd hγ hγγ (bif oddMinus then -1 else 0) y * y) c :
          _))‖ := by
  have hseam : τ₀ * diagCoordSeam τ σ hdvd =
      τ₀ * (MirrorHeight.diagonalOf hτσ m hmem hdvd
        (bif oddMinus then -1 else 0)).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ ((m + (bif oddMinus then -1 else 0) : ℤ) : ZMod (2 * m)).val then
            (-1 : Circle) else 1) := by
    rw [MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge hτσ m hmem hdvd
      (bif oddMinus then -1 else 0), ← mul_assoc]
    rfl
  rw [hseam]
  refine (MirrorHeight.diagonalOf hτσ m hmem hdvd (bif oddMinus then -1 else 0)).toChamberMirror
    |>.norm_chamberFunctional_reflectAut_mul_sq_le hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (MirrorHeight.not_mem_cut_diagonalOf hτσ m hmem hdvd _ b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx hy
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCellsAt hdvd hτσ hmem _ hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCellsAt hdvd hτσ hmem _ hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_lt_of_mem_diagSlabSitesAt hdvd oddMinus hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_ge_of_mem_diagSlabSitesAt hdvd oddMinus hm (j := 2 * N - 1 - j)
      (by omega) (by omega) (mem_diagSlabSitesAt_of_reflect hdvd hτσ hmem _ hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm (j := 2 * N - 1 - j)
      (by omega) (mem_diagSlabSitesAt_of_reflect hdvd hτσ hmem _ hm (by omega) hu)

end OffsetMirror

end AffineSignedPerm
