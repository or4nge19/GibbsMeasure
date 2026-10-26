/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalSlab
public import GibbsMeasure.Specification.ReflectionPositivity.TranslationChessboard

/-!
# The chessboard estimate in a diagonal direction

Let `Γ ≤ ℤⁿ⁺¹` be split along `e_τ - e_σ` with half period `m = N h`, `h = 2g`, and let the
diagonal level be `ℓ = x_τ - x_σ mod 2m`. The **open diagonal slabs** are the regions
`j h < ℓ < (j + 1) h`: their chamber sites (`diagSlabSites`) and their cells, all of whose
vertices are in the open slab (`diagSlabCells`). The translation by `g (e_τ - e_σ)` moves the
slab `j` to the slab `j + 1` and the reflection in `ℓ = 0` moves it to the slab `2N - 1 - j`
(`mem_diagSlabSites_of_shift`, `mem_diagSlabSites_of_reflect`, and the same for the cells). The
open slabs `0, …, N - 1` lie in the open upper half of the mirror `ℓ = 0`.

## Main definitions

* `LatticeGauge.diagSlabSites`, `LatticeGauge.diagSlabCells`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Proposition `thm:slab-chessboard`, the cells `eq:slab-cells`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)

/-- **The chamber sites of the open diagonal slab `j`**: at the levels `j h + i`,
`0 < i < h`. -/
def diagSlabSites (h j : ℕ) : Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧
    diagCoord τ σ 0 hdvd x.1 = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The cells of the open diagonal slab `j`**: all their vertices are at levels in
`(j h, (j + 1) h)`. The vertex levels of a cell at `x` are `ℓ x - [σ ∈ dirs], …, ℓ x + [τ ∈ dirs]`.
-/
def diagSlabCells (h j : ℕ) {k : ℕ} : Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  open Classical in
  {c | ∃ i : ℕ, 1 ≤ i ∧
    i + (if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) +
      (if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) + 1 ≤ h ∧
    diagCoord τ σ 0 hdvd c.site =
      ((j * h + i + (if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) : ℕ) :
        ZMod (2 * m))}

/-- The diagonal vector `g (e_τ - e_σ)`. -/
def diagStep (g : ℕ) : Fin (n + 1) → ℤ := (g : ℤ) • (Pi.single τ 1 - Pi.single σ 1)

theorem diagCoord_sub_diagStep (hτσ : τ ≠ σ) (g k : ℕ) (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    diagCoord τ σ 0 hdvd (x - ((k • diagStep (τ := τ) (σ := σ) g : Fin (n + 1) → ℤ) :
      (Fin (n + 1) → ℤ) ⧸ Γ)) = diagCoord τ σ 0 hdvd x - ((k * (2 * g) : ℕ) : ZMod (2 * m)) := by
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, diagCoord_add_mk]
  simp [diagStep, hτσ, Ne.symm hτσ]
  ring

/-- **The translation moves the slab `j` to the slab `j + k`** (sites). -/
theorem mem_diagSlabSites_of_shift (hτσ : τ ≠ σ) {g : ℕ} (k j : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (((k • diagStep (τ := τ) (σ := σ) g : Fin (n + 1) → ℤ) :
      (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ diagSlabSites hdvd (2 * g) j) :
    x ∈ diagSlabSites hdvd (2 * g) (j + k) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  have h := diagCoord_sub_diagStep hdvd hτσ g k x.1
  change diagCoord τ σ 0 hdvd (x.1 + -_) = _ at hx
  rw [← sub_eq_add_neg, h, sub_eq_iff_eq_add] at hx
  rw [hx]
  push_cast
  ring

/-- **The translation moves the slab `j` to the slab `j + k`** (cells). -/
theorem mem_diagSlabCells_of_shift (hτσ : τ ≠ σ) {g : ℕ} (k j : ℕ) {l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (((k • diagStep (τ := τ) (σ := σ) g :
      Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) (diagSlabCells hdvd (2 * g) j)) :
    c ∈ diagSlabCells hdvd (2 * g) (j + k) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  have h := diagCoord_sub_diagStep hdvd hτσ g k c.site
  rw [h, sub_eq_iff_eq_add] at hc
  rw [hc]
  push_cast
  ring

theorem natCast_eq_neg_of_add_eq {A B : ℕ} (hAB : A + B = 2 * m) :
    (A : ZMod (2 * m)) = -(B : ZMod (2 * m)) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, hAB, ZMod.natCast_self]

variable (hτσ : τ ≠ σ) [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
/-- **The reflection in `ℓ = 0` moves the slab `j` to the slab `2N - 1 - j`** (sites). -/
theorem mem_diagSlabSites_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection x ∈
      diagSlabSites hdvd h j) :
    x ∈ diagSlabSites hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨h - i, by omega, by omega, ?_⟩
  change diagCoord τ σ 0 hdvd (diagRefl τ σ 0 (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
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
/-- **The reflection in `ℓ = 0` moves the slab `j` to the slab `2N - 1 - j`** (cells). -/
theorem mem_diagSlabCells_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection.cellMap c ∈
      diagSlabCells hdvd h j) :
    c ∈ diagSlabCells hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hτ : τ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ σ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change τ ∈ ((LatticeReflection.diagonal τ σ 0 _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_left]
  have hσ : σ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ τ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change σ ∈ ((LatticeReflection.diagonal τ σ 0 _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_right]
  have hsite : ((MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection.cellMap
      c).site = diagRefl τ σ 0 (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h) c.site :=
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

omit [NeZero m] in
/-- The level of the slab `j` below `2N` is a natural number below `2m`. -/
theorem val_slabLevel {h N : ℕ} (hm : m = N * h) {j i : ℕ} (hj : j + 1 ≤ 2 * N) (hi : i < h) :
    ((j * h + i : ℕ) : ZMod (2 * m)).val = j * h + i := by
  refine ZMod.val_natCast_of_lt ?_
  have h1 : (j + 1) * h ≤ 2 * N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at h1
  rw [hm, ← mul_assoc]
  omega

omit [NeZero m] in
theorem slab_lt_of_lt {h N : ℕ} (hm : m = N * h) {j i : ℕ} (hj : j + 1 ≤ N) (hi : i < h) :
    j * h + i < m := by
  have h1 : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at h1
  omega

omit [NeZero m] in
theorem slab_gt_of_ge {h N : ℕ} (hm : m = N * h) {j i : ℕ} (hj : N ≤ j) (hi : 1 ≤ i) :
    m < j * h + i := by
  have h1 : N * h ≤ j * h := Nat.mul_le_mul_right h hj
  omega

open Classical in
/-- **The open slabs `0, …, N - 1` are upper chamber sites** of the mirror `ℓ = 0`. -/
theorem mem_upper_of_mem_diagSlabSites {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ diagSlabSites hdvd h j) :
    x ∈ (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).upper := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  left
  change 0 < (diagCoord τ σ 0 hdvd x.1).val ∧ (diagCoord τ σ 0 hdvd x.1).val < m
  rw [hx, val_slabLevel hm (by omega) (by omega)]
  exact ⟨by positivity, slab_lt_of_lt hm hj (by omega)⟩

open Classical in
/-- **The cells of the open slabs `0, …, N - 1` are upper cells** of the mirror `ℓ = 0`. -/
theorem mem_upper_of_mem_diagSlabCells {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ diagSlabCells hdvd h j) :
    c ∈ (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.upper l ∪
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection.boundary l := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  left
  change c ∈ diagonalUpperCells τ σ 0 hdvd l
  set tτ : ℕ := if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htτ
  set tσ : ℕ := if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with htσ
  have hv : (diagCoord τ σ 0 hdvd c.site).val = j * h + (i + tσ) := by
    rw [hc, add_assoc]
    exact val_slabLevel hm (j := j) (i := i + tσ) (by omega) (by omega)
  have hlt := slab_lt_of_lt hm hj (i := i + tσ + tτ) (by omega)
  refine ⟨by rw [hv]; omega, fun h1 ↦ by rw [hv]; omega, fun h2 ↦ ?_, fun _ _ ↦ by
    rw [hv]; omega⟩
  have : tτ = 1 := by rw [htτ, ite_eq_left h2]
  rw [hv]
  omega

/-! ### The gauges on the slabs -/

/-- **The level gauge of the seam relation at `ℓ = 0` is `-1` on the open upper slabs.** -/
theorem levelGauge_seam_of_lt {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ diagSlabSites hdvd h j) :
    diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if z.val ≤ ((m + 0 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) x.1 = -1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  have hmv : ((m + 0 : ℤ) : ZMod (2 * m)).val = m := by
    rw [add_zero, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)
  rw [diagLevelGauge, hx, hmv, val_slabLevel hm (by omega) (by omega)]
  exact ite_eq_left (slab_lt_of_lt hm hj (by omega)).le

/-- **The level gauge of the seam relation at `ℓ = 0` is `1` on the open lower slabs.** -/
theorem levelGauge_seam_of_ge {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : N ≤ j)
    (hj' : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ diagSlabSites hdvd h j) :
    diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if z.val ≤ ((m + 0 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) x.1 = 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  have hmv : ((m + 0 : ℤ) : ZMod (2 * m)).val = m := by
    rw [add_zero, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)
  rw [diagLevelGauge, hx, hmv, val_slabLevel hm hj' (by omega)]
  exact ite_eq_right (not_le.2 (slab_gt_of_ge hm hj hi1))

omit [NeZero m] in
/-- **The translation gauge is a constant sign on each open slab.** -/
theorem levelGauge_shift_eq {g N : ℕ} (hm : m = N * (2 * g)) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSites hdvd (2 * g) j) :
    diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if 2 * m ≤ z.val + 2 * g then (-1 : Circle) else 1) x.1 =
      if j + 1 = 2 * N then -1 else 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [diagLevelGauge, hx, val_slabLevel hm hj (by omega)]
  have h1 : (j + 1) * (2 * g) ≤ 2 * N * (2 * g) := Nat.mul_le_mul_right _ hj
  have h2 : 2 * m = 2 * N * (2 * g) := by rw [hm, mul_assoc]
  by_cases hjN : j + 1 = 2 * N
  · rw [ite_eq_left hjN, ite_eq_left]
    rw [h2, ← hjN, Nat.succ_mul]
    omega
  · rw [ite_eq_right hjN, ite_eq_right]
    have h3 : (j + 2) * (2 * g) ≤ 2 * N * (2 * g) := Nat.mul_le_mul_right _ (by omega)
    rw [show j + 2 = j + 1 + 1 from rfl, Nat.succ_mul, Nat.succ_mul] at h3
    omega

end LatticeGauge

/-! ### Slab-local insertions -/

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

section Local

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}

variable (s r) in
open Classical in
/-- **An insertion local in the open diagonal slab `j`**: its cells and its chamber sites are in
the slab. -/
def SlabLocal (h j : ℕ) (G : ConfigEven s (QuotientAddGroup.mk' Γ) r) : Prop :=
  IsLocalIns (diagSlabCells hdvd h j) (diagSlabCells hdvd h j) (diagSlabSites hdvd h j) G

open Classical in
theorem SlabLocal.shiftAut (hτσ : τ ≠ σ) {g j : ℕ} {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : SlabLocal hdvd s r (2 * g) j G) (k : ℕ) :
    SlabLocal hdvd s r (2 * g) (j + k)
      (shiftAut (k • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)) G) := by
  have ha : k • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g) =
      (((k • diagStep (τ := τ) (σ := σ) g : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ) :=
    (map_nsmul (QuotientAddGroup.mk' Γ) k _).symm
  have h := IsLocalIns.shiftAut hG (k • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))
  rw [ha] at h ⊢
  exact h.mono (fun c hc ↦ mem_diagSlabCells_of_shift hdvd hτσ k j hc)
    (fun c hc ↦ mem_diagSlabCells_of_shift hdvd hτσ k j hc)
    (fun x hx ↦ mem_diagSlabSites_of_shift hdvd hτσ k j hx)

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
theorem mem_diagSlabSites_of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSites hdvd h (j + 2 * N)) : x ∈ diagSlabSites hdvd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  rw [hx, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
theorem mem_diagSlabCells_of_add {h N : ℕ} (hm : m = N * h) {j l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ diagSlabCells hdvd h (j + 2 * N)) : c ∈ diagSlabCells hdvd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  rw [hc]
  set t : ℕ := if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0
  rw [show (j + 2 * N) * h + i + t = (j * h + i + t) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

end Local

end AffineSignedPerm
