/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalQuarterTurn
public import GibbsMeasure.Model.AbelianGauge.AxisLinkSlabChessboard
public import GibbsMeasure.Specification.ReflectionPositivity.CellChessboard

/-!
# The chessboard estimate of the diagonal torus through its frame

On the diagonal torus `D(a, b, 2m)` (periods `a e₋`, `b e₊`, `2m e₃`, `e_± = e₀ ± e₁`) with the
antiperiodic background, the one-direction chessboard estimates in the directions `ℓ₋ = x₀ - x₁`
(`norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold`), `ℓ₊ = x₀ + x₁` (the same estimate
on `D(b, a, 2m)` read through the quarter turn,
`norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_antidiag`) and `x₂` at link planes
(`norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink`) iterate over the frame
(`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_cellMove_of_slabFold`) to the chessboard
estimate of [LP1] `eq:slab-chessboard-rectangular` on `D(a, b, 2m)`, a torus rectangular in the
diagonal frame, for arrays of even insertions local in the open cells of the frame. LP1's
`Dᵢ = D(mᵢ/2, mᵢ, mᵢ)` is `a = mᵢ/2`, `b = mᵢ`, `2m = mᵢ`. The diagonal directions are cut at the
levels `ℓ_± ∈ 2gℤ` and the direction `x₂` at the link planes `x₂ ∈ g ℤ - ½`, as in LP1 §8.3
(`c₀, c₊ ∈ ℤ`, `c₃ ∈ ℤ + ½`; here `c₀ = c₊ = 0`, `c₃ = -½`).

Owed: [LP1] `eq:slab-chessboard-diagonal` proper, the straightenings
`C(n, n, n) → D'(n/2, n, n) → D(n/2, n, n)` of `eq:slab-three-untwistings` (with the change of the
character of `b e₊`), which compare the functional of `C(n)` or `D'` with norms on `D`; they need
the transfer operators of a twisted closing
(`MeasureTheory.tsum_inner_mul_list_prod_eq_integral_trace_twist`).

The class of cell-local arrays is closed under the slab moves of each direction because the moves
of one direction keep the open slabs of the two others: a translation keeps the slabs of every
coordinate it does not move (`mem_diagSlabCells_of_shift_eq`, …), the diagonal reflection keeps
`ℓ₊` and `x₂` (`mem_antidiagSlabCells_of_diagReflect`, `mem_axisLinkSlabCells_of_diagReflect`), the
coordinate link reflection keeps `ℓ₋` and `ℓ₊` (`mem_diagSlabCells_of_axisLinkReflect`, …), and the
quarter
turn `R(x₀, x₁, x₂) = (x₁, -x₀, x₂)` carries `ℓ₊` to `ℓ₋`, `ℓ₋` to `-ℓ₊` (the slab `j` to the slab
`2N - 1 - j`) and keeps `x₂` (`cellMap_quarterTurn_mem_antidiagSlabCells_iff`,
`cellMap_quarterTurn_mem_axisLinkSlabCells_iff`, `DiagTorusCellLocal.quarterTurnIns`). The same
facts for the site planes `x₂ ∈ g ℤ` are kept for the coordinate site mirror
(`mem_axisSlabCells_of_shift_eq`, `mem_diagSlabCells_of_axisReflect`, …).

## Main definitions

* `AbelianGauge.diagTorusCellSites`, `AbelianGauge.diagTorusCellCells`: the open cell
  `(j₀, j₁, j₂)` of widths `2g₀`, `2g₁`, `g₂`, between the levels `ℓ₋ ∈ 2g₀ ℤ`, `ℓ₊ ∈ 2g₁ ℤ` and the
  link planes `x₂ ∈ g₂ ℤ - ½`.
* `AbelianGauge.DiagTorusCellLocal`: an even insertion local in an open cell.
* `AbelianGauge.diagTorusFrameShift`, `AbelianGauge.diagTorusFrameReflect`: the translations and
  reflections of the frame.

## Main results

* `AbelianGauge.diagTorusCellLocal_slabMove`: the slab moves of a direction carry a cell-local
  insertion to the target cell.
* `AbelianGauge.norm_chamberFunctional_diagTorus_layer_pow_le`: the one-direction estimates of
  the frame for cell-local arrays.
* `AbelianGauge.norm_chamberFunctional_diagTorus_pow_le_prod_cellMove` ([LP1]
  `eq:slab-chessboard-rectangular` on `D(a, b, 2m)`): `‖Z(∏_κ G_κ)‖^{∏ 2Nᵢ} ≤ ∏_κ ‖Z(Fold_κ G_κ)‖`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_div_pow_le` ([LP1] `eq:diag-amplified-power`):
  for a cell-local array `V` equivariant under the slab moves and `x` local in the cell `κ₀`,
  `‖Z(V x)/Z(V)‖^{∏ 2Nᵢ} ≤ ‖Z(V ∏_κ Fold_κ₀ x)/Z(V)‖`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Proposition `thm:slab-chessboard`, `eq:slab-chessboard-rectangular`,
  `eq:slab-chessboard-diagonal` (owed), `eq:diag-amplified-power`, `eq:diag-coarse-widths`.
* [FILS78] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection
  positivity. I*, Comm. Math. Phys. 62 (1978), §4.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

/-! ### Slabs transverse to a translation or a reflection -/

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ}

section Shift

variable (v : Fin (n + 1) → ℤ)

/-- A translation not moving `x_τ - x_σ` keeps the open diagonal slabs (sites). -/
theorem mem_diagSlabSites_of_shift_eq (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (hv : v τ - v σ = 0) {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift ((v : (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ diagSlabSites hdvd h j) :
    x ∈ diagSlabSites hdvd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ 0 hdvd (x.1 + -_) = _ at hx
  rw [← QuotientAddGroup.mk_neg, diagCoord_add_mk] at hx
  simpa [show -v τ - -v σ = 0 by linarith] using hx

/-- A translation not moving `x_τ - x_σ` keeps the open diagonal slabs (cells). -/
theorem mem_diagSlabCells_of_shift_eq (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (hv : v τ - v σ = 0) {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells ((v : (Fin (n + 1) → ℤ) ⧸ Γ)) (diagSlabCells hdvd h j)) :
    c ∈ diagSlabCells hdvd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ 0 hdvd (c.site - _) = _ at hc
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, diagCoord_add_mk] at hc
  simpa [show -v τ - -v σ = 0 by linarith] using hc

/-- A translation not moving `x_τ + x_σ` keeps the open antidiagonal slabs (sites). -/
theorem mem_antidiagSlabSites_of_shift_eq (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    (hv : v τ + v σ = 0) {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift ((v : (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ antidiagSlabSites hadd h j) :
    x ∈ antidiagSlabSites hadd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hadd (x.1 + -_) = _ at hx
  rw [← QuotientAddGroup.mk_neg, antidiagCoord_add_mk] at hx
  simpa [show -v τ + -v σ = 0 by linarith] using hx

/-- A translation not moving `x_τ + x_σ` keeps the open antidiagonal slabs (cells). -/
theorem mem_antidiagSlabCells_of_shift_eq (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    (hv : v τ + v σ = 0) {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells ((v : (Fin (n + 1) → ℤ) ⧸ Γ))
      (antidiagSlabCells hadd h j)) :
    c ∈ antidiagSlabCells hadd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hadd (c.site - _) = _ at hc
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, antidiagCoord_add_mk] at hc
  simpa [show -v τ + -v σ = 0 by linarith] using hc

theorem antidiagCoord_sub_antidiagStep (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (hτσ : τ ≠ σ)
    (g : ℕ) (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    antidiagCoord τ σ 0 hadd (x - (((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1) :
      Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) =
      antidiagCoord τ σ 0 hadd x - ((2 * g : ℕ) : ZMod (2 * m)) := by
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, antidiagCoord_add_mk]
  simp [hτσ, Ne.symm hτσ]
  ring

/-- **The translation by `g (e_τ + e_σ)` moves the open antidiagonal slab `j` of width `2g` to the
slab `j + 1`** (sites). -/
theorem mem_antidiagSlabSites_of_shift (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (hτσ : τ ≠ σ)
    {g : ℕ} (j : ℕ) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift ((((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) :
      (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ antidiagSlabSites hadd (2 * g) j) :
    x ∈ antidiagSlabSites hadd (2 * g) (j + 1) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  have h := antidiagCoord_sub_antidiagStep hadd hτσ g x.1
  change antidiagCoord τ σ 0 hadd (x.1 + -_) = _ at hx
  rw [← sub_eq_add_neg, h, sub_eq_iff_eq_add] at hx
  rw [hx]
  push_cast
  ring

/-- **The translation by `g (e_τ + e_σ)` moves the open antidiagonal slab `j` of width `2g` to the
slab `j + 1`** (cells). -/
theorem mem_antidiagSlabCells_of_shift (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (hτσ : τ ≠ σ)
    {g : ℕ} (j : ℕ) {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells ((((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1) :
      Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) (antidiagSlabCells hadd (2 * g) j)) :
    c ∈ antidiagSlabCells hadd (2 * g) (j + 1) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  have h := antidiagCoord_sub_antidiagStep hadd hτσ g c.site
  rw [h, sub_eq_iff_eq_add] at hc
  rw [hc]
  push_cast
  ring

/-- A translation not moving `x_μ` keeps the open coordinate slabs (sites). -/
theorem mem_axisSlabSites_of_shift_eq (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ) (hv : v μ = 0)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift ((v : (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ axisSlabSites hdvd h j) :
    x ∈ axisSlabSites hdvd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change axisCoord μ hdvd (x.1 + -_) = _ at hx
  rw [← QuotientAddGroup.mk_neg, axisCoord_add_mk] at hx
  simpa [hv] using hx

/-- A translation not moving `x_μ` keeps the open coordinate slabs (cells). -/
theorem mem_axisSlabCells_of_shift_eq (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ) (hv : v μ = 0)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells ((v : (Fin (n + 1) → ℤ) ⧸ Γ)) (axisSlabCells hdvd h j)) :
    c ∈ axisSlabCells hdvd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  change axisCoord μ hdvd (c.site - _) = _ at hc
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, axisCoord_add_mk] at hc
  simpa [hv] using hc

/-- A translation not moving `x_μ` keeps the coordinate link slabs (sites). -/
theorem mem_axisLinkSlabSites_of_shift_eq (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    (hv : v μ = 0) {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift ((v : (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ axisLinkSlabSites hdvd h j) :
    x ∈ axisLinkSlabSites hdvd h j := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨i, hih, ?_⟩
  change axisCoord μ hdvd (x.1 + -_) = _ at hx
  rw [← QuotientAddGroup.mk_neg, axisCoord_add_mk] at hx
  simpa [hv] using hx

/-- A translation not moving `x_μ` keeps the coordinate link slabs (cells). -/
theorem mem_axisLinkSlabCells_of_shift_eq (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    (hv : v μ = 0) {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells ((v : (Fin (n + 1) → ℤ) ⧸ Γ))
      (axisLinkSlabCells hdvd h j)) :
    c ∈ axisLinkSlabCells hdvd h j := by
  obtain ⟨i, hih, hc⟩ := hc
  refine ⟨i, hih, ?_⟩
  change axisCoord μ hdvd (c.site - _) = _ at hc
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, axisCoord_add_mk] at hc
  simpa [hv] using hc

end Shift

section Reflect

/-! The diagonal reflection in `ℓ = o` keeps the antidiagonal and the transverse coordinate
slabs. -/

variable (hτσ : τ ≠ σ) [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {o : ℤ}

open Classical in
theorem mem_antidiagSlabSites_of_diagReflect {m' : ℕ} (hadd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection x ∈
      antidiagSlabSites hadd h j) :
    x ∈ antidiagSlabSites hadd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hadd (diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
    x.1) = _ at hx
  rwa [antidiagCoord_diagRefl hτσ] at hx

open Classical in
theorem mem_antidiagSlabCells_of_diagReflect {m' : ℕ} (hadd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap c ∈
      antidiagSlabCells hadd h j) :
    c ∈ antidiagSlabCells hadd h j := by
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
  simp only [hτ, hσ, hsite, antidiagCoord_diagRefl hτσ] at hih hc
  refine ⟨i, hi1, ?_, hc⟩
  split_ifs at hih ⊢ <;> omega

open Classical in
theorem mem_axisSlabSites_of_diagReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hΓ : ∀ γ ∈ Γ, ((2 * m' : ℕ) : ℤ) ∣ γ μ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection x ∈
      axisSlabSites hΓ h j) :
    x ∈ axisSlabSites hΓ h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change axisCoord μ hΓ (diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
    x.1) = _ at hx
  rwa [axisCoord_diagRefl hμτ hμσ] at hx

open Classical in
theorem mem_axisSlabCells_of_diagReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hΓ : ∀ γ ∈ Γ, ((2 * m' : ℕ) : ℤ) ∣ γ μ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap c ∈
      axisSlabCells hΓ h j) :
    c ∈ axisSlabCells hΓ h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hμ : μ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ μ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change μ ∈ ((LatticeReflection.diagonal τ σ o _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
  have hsite : ((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).site = diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h) c.site :=
    LatticeReflection.diagonal_cellMap_site c
  simp only [hμ, hsite, axisCoord_diagRefl hμτ hμσ] at hih hc
  exact ⟨i, hi1, hih, hc⟩

open Classical in
theorem mem_axisLinkSlabSites_of_diagReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hΓ : ∀ γ ∈ Γ, ((2 * m' : ℕ) : ℤ) ∣ γ μ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection x ∈
      axisLinkSlabSites hΓ h j) :
    x ∈ axisLinkSlabSites hΓ h j := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨i, hih, ?_⟩
  change axisCoord μ hΓ (diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
    x.1) = _ at hx
  rwa [axisCoord_diagRefl hμτ hμσ] at hx

open Classical in
theorem mem_axisLinkSlabCells_of_diagReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hΓ : ∀ γ ∈ Γ, ((2 * m' : ℕ) : ℤ) ∣ γ μ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap c ∈
      axisLinkSlabCells hΓ h j) :
    c ∈ axisLinkSlabCells hΓ h j := by
  obtain ⟨i, hih, hc⟩ := hc
  have hμ : μ ∈ (((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).dirs : Finset (Fin (n + 1))) ↔ μ ∈ (c.dirs : Finset (Fin (n + 1))) := by
    change μ ∈ ((LatticeReflection.diagonal τ σ o _).cellMap c).dirs.val ↔ _
    rw [LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
  have hsite : ((MirrorHeight.diagonalOf hτσ m hmem hdvd o).photon.toLatticeReflection.cellMap
      c).site = diagRefl τ σ o (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h) c.site :=
    LatticeReflection.diagonal_cellMap_site c
  simp only [hμ, hsite, axisCoord_diagRefl hμτ hμσ] at hih hc
  exact ⟨i, hih, hc⟩

end Reflect

section AxisReflect

/-! The coordinate reflection keeps the transverse diagonal and antidiagonal slabs. -/

variable [NeZero m] (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
theorem mem_diagSlabSites_of_axisReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      diagSlabSites hd h j) :
    x ∈ diagSlabSites hd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ 0 hd (axisRefl μ hneg x.1) = _ at hx
  rwa [diagCoord_axisRefl hneg hd hμτ hμσ] at hx

open Classical in
theorem mem_antidiagSlabSites_of_axisReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      antidiagSlabSites hd h j) :
    x ∈ antidiagSlabSites hd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hd (axisRefl μ hneg x.1) = _ at hx
  rwa [antidiagCoord_axisRefl hneg hd hμτ hμσ] at hx

open Classical in
theorem mem_diagSlabCells_of_axisReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      diagSlabCells hd h j) :
    c ∈ diagSlabCells hd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisSite_cellMap hneg c
  have hsite : diagCoord τ σ 0 hd
      ((MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        diagCoord τ σ 0 hd c.site := by
    change diagCoord τ σ 0 hd ((LatticeReflection.axisSite μ hneg).cellMap c).site = _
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
theorem mem_antidiagSlabCells_of_axisReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      antidiagSlabCells hd h j) :
    c ∈ antidiagSlabCells hd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisSite_cellMap hneg c
  have hsite : antidiagCoord τ σ 0 hd
      ((MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        antidiagCoord τ σ 0 hd c.site := by
    change antidiagCoord τ σ 0 hd ((LatticeReflection.axisSite μ hneg).cellMap c).site = _
    rw [hcm]
    split_ifs
    · rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, antidiagCoord_add_mk,
        antidiagCoord_axisRefl hneg hd hμτ hμσ]
      simp [Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]
    · exact antidiagCoord_axisRefl hneg hd hμτ hμσ _
  have hdirs : ((MirrorHeight.axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).dirs = c.dirs := by
    change ((LatticeReflection.axisSite μ hneg).cellMap c).dirs = _
    rw [hcm]
  rw [hsite] at hc
  rw [hdirs] at hih
  exact ⟨i, hi1, hih, hc⟩

end AxisReflect

section AxisLinkReflect

/-! The coordinate link reflection keeps the transverse diagonal and antidiagonal slabs. -/

variable [NeZero m] (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
theorem mem_diagSlabSites_of_axisLinkReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      diagSlabSites hd h j) :
    x ∈ diagSlabSites hd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change diagCoord τ σ 0 hd (axisLinkRefl μ hneg x.1) = _ at hx
  rwa [diagCoord_axisLinkRefl hneg hd hμτ hμσ] at hx

open Classical in
theorem mem_antidiagSlabSites_of_axisLinkReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      antidiagSlabSites hd h j) :
    x ∈ antidiagSlabSites hd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  change antidiagCoord τ σ 0 hd (axisLinkRefl μ hneg x.1) = _ at hx
  rwa [antidiagCoord_axisLinkRefl hneg hd hμτ hμσ] at hx

open Classical in
theorem mem_diagSlabCells_of_axisLinkReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      diagSlabCells hd h j) :
    c ∈ diagSlabCells hd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisLink_cellMap hneg c
  have hsite : diagCoord τ σ 0 hd
      ((MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        diagCoord τ σ 0 hd c.site := by
    change diagCoord τ σ 0 hd ((LatticeReflection.axisLink μ hneg).cellMap c).site = _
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

open Classical in
theorem mem_antidiagSlabCells_of_axisLinkReflect (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    {h j l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      antidiagSlabCells hd h j) :
    c ∈ antidiagSlabCells hd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm := LatticeReflection.axisLink_cellMap hneg c
  have hsite : antidiagCoord τ σ 0 hd
      ((MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).site =
        antidiagCoord τ σ 0 hd c.site := by
    change antidiagCoord τ σ 0 hd ((LatticeReflection.axisLink μ hneg).cellMap c).site = _
    rw [hcm]
    split_ifs
    · rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, antidiagCoord_add_mk,
        antidiagCoord_axisLinkRefl hneg hd hμτ hμσ]
      simp [Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]
    · exact antidiagCoord_axisLinkRefl hneg hd hμτ hμσ _
  have hdirs : ((MirrorHeight.axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).dirs = c.dirs := by
    change ((LatticeReflection.axisLink μ hneg).cellMap c).dirs = _
    rw [hcm]
  rw [hsite] at hc
  rw [hdirs] at hih
  exact ⟨i, hi1, hih, hc⟩

end AxisLinkReflect

section Add

variable (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)

theorem mem_antidiagSlabSites_of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ antidiagSlabSites hadd h (j + 2 * N)) : x ∈ antidiagSlabSites hadd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  rw [hx, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

theorem mem_antidiagSlabCells_of_add {h N : ℕ} (hm : m = N * h) {j l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ antidiagSlabCells hadd h (j + 2 * N)) : c ∈ antidiagSlabCells hadd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  rw [hc, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

end Add

end LatticeGauge

namespace AffineSignedPerm

section Prod

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [DecidableEq X] [DecidableEq s] in
/-- A product of insertions local in the same cells and sites is local there. -/
theorem isLocalIns_prod_of_forall {ι : Type*} (t : Finset ι)
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))} {Y : ι → ConfigEven s p r}
    (hY : ∀ i ∈ t, IsLocalIns R₁ R₂ U (Y i)) : IsLocalIns R₁ R₂ U (∏ i ∈ t, Y i) :=
  (isLocalIns_prod t (R₁ := fun _ ↦ R₁) (R₂ := fun _ ↦ R₂) (U := fun _ ↦ U) hY).mono
    (Set.iUnion₂_subset fun _ _ ↦ subset_rfl) (Set.iUnion₂_subset fun _ _ ↦ subset_rfl)
    (Set.iUnion₂_subset fun _ _ ↦ subset_rfl)

end Prod

section DiagReflectAt

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The reflection of the insertions in the diagonal mirror `ℓ = o`**; `diagReflectAut` is the
mirror `ℓ = 0`. -/
abbrev diagReflectAutAt (o : ℤ) : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (MirrorHeight.diagonalOf hτσ m hmem hdvd o).toChamberSplit.refl.reflectAut
    (MirrorHeight.diagonalOf hτσ m hmem hdvd o).toChamberSplit.normal_dvd (r := r) hγ hγγ

end DiagReflectAt

end AffineSignedPerm

/-! ### The diagonal and coordinate slabs under the quarter turn -/

namespace AbelianGauge

open AffineSignedPerm LatticeGauge

section QuarterTurn

variable (a b c : ℕ)

/-- The quarter turn carries `ℓ₋` of `D(a, b, c)` to `-ℓ₊` of `D(b, a, c)`. -/
theorem antidiagCoord_quarterTurn (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) :
    antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus b a c) ((quarterTurn a b c).toFun x) =
      -diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus a b c) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [quarterTurn_mk, antidiagCoord_mk, diagCoord_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring

/-- The quarter turn keeps the coordinate `x₂`. -/
theorem axisCoord_quarterTurn (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) :
    axisCoord 2 (dvd_two_of_mem_diagTorus b a c) ((quarterTurn a b c).toFun x) =
      axisCoord 2 (dvd_two_of_mem_diagTorus a b c) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [quarterTurn_mk, axisCoord_mk, axisCoord_mk]
    rfl

theorem quarterTurn_cellMap_site {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) k) :
    ((quarterTurn a b c).cellMap q).site = (quarterTurn a b c).toFun q.site -
      if (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) then
        QuotientAddGroup.mk' (diagTorus b a c) (Pi.single 1 1) else 0 := by
  have hf : (q.dirs : Finset (Fin 3)).filter (fun i ↦ (quarterTurn a b c).sign i = -1) =
      (q.dirs : Finset (Fin 3)).filter (fun i ↦ i = 0) := by
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [quarterTurn_sign]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Pi.mulSingle_eq_of_ne hi]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hi⟩
  rw [LatticeIsometry.cellMap_site, hf, Finset.sum_filter, Finset.sum_ite_eq']
  simp

theorem quarterTurn_mem_cellMap_dirs {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) k) (i : Fin 3) :
    i ∈ (((quarterTurn a b c).cellMap q).dirs : Finset (Fin 3)) ↔
      Equiv.swap 0 1 i ∈ (q.dirs : Finset (Fin 3)) := by
  rw [LatticeIsometry.coe_cellMap_dirs, Finset.mem_map_equiv, quarterTurn_dirs, Equiv.symm_swap]

/-- **The quarter turn keeps the coordinate slabs** (chamber sites). -/
theorem chamberEquiv_quarterTurn_mem_axisSlabSites_iff (m h j : ℕ)
    (x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) :
    chamberEquiv (quarterTurn a b (2 * m)).toEquiv (quarterTurn a b (2 * m)).signedPerm x ∈
        axisSlabSites (dvd_two_of_mem_diagTorus b a (2 * m)) h j ↔
      x ∈ axisSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) h j := by
  change (∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧ axisCoord 2 (dvd_two_of_mem_diagTorus b a (2 * m))
    ((quarterTurn a b (2 * m)).toFun x.1) = _) ↔ _
  rw [axisCoord_quarterTurn]
  rfl

open Classical in
/-- **The quarter turn keeps the coordinate slabs** (cells). -/
theorem cellMap_quarterTurn_mem_axisSlabCells_iff (m h j : ℕ) {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k) :
    (quarterTurn a b (2 * m)).cellMap q ∈ axisSlabCells (dvd_two_of_mem_diagTorus b a (2 * m)) h j ↔
      q ∈ axisSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j := by
  have h2 : (2 : Fin 3) ∈ (((quarterTurn a b (2 * m)).cellMap q).dirs : Finset (Fin 3)) ↔
      (2 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [quarterTurn_mem_cellMap_dirs, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hc : axisCoord 2 (dvd_two_of_mem_diagTorus b a (2 * m))
      ((quarterTurn a b (2 * m)).cellMap q).site =
      axisCoord 2 (dvd_two_of_mem_diagTorus a b (2 * m)) q.site := by
    rw [quarterTurn_cellMap_site]
    split_ifs
    · rw [sub_eq_add_neg, ← map_neg, QuotientAddGroup.mk'_apply, axisCoord_add_mk,
        axisCoord_quarterTurn]
      simp
    · rw [sub_zero, axisCoord_quarterTurn]
  change (∃ i : ℕ, 1 ≤ i ∧ _ ∧ _) ↔ (∃ i : ℕ, 1 ≤ i ∧ _ ∧ _)
  simp only [h2, hc]

/-- **The quarter turn keeps the coordinate link slabs** (chamber sites). -/
theorem chamberEquiv_quarterTurn_mem_axisLinkSlabSites_iff (m h j : ℕ)
    (x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) :
    chamberEquiv (quarterTurn a b (2 * m)).toEquiv (quarterTurn a b (2 * m)).signedPerm x ∈
        axisLinkSlabSites (dvd_two_of_mem_diagTorus b a (2 * m)) h j ↔
      x ∈ axisLinkSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) h j := by
  change (∃ i : ℕ, i + 1 ≤ h ∧ axisCoord 2 (dvd_two_of_mem_diagTorus b a (2 * m))
    ((quarterTurn a b (2 * m)).toFun x.1) = _) ↔ _
  rw [axisCoord_quarterTurn]
  rfl

open Classical in
/-- **The quarter turn keeps the coordinate link slabs** (cells). -/
theorem cellMap_quarterTurn_mem_axisLinkSlabCells_iff (m h j : ℕ) {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k) :
    (quarterTurn a b (2 * m)).cellMap q ∈
        axisLinkSlabCells (dvd_two_of_mem_diagTorus b a (2 * m)) h j ↔
      q ∈ axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j := by
  have h2 : (2 : Fin 3) ∈ (((quarterTurn a b (2 * m)).cellMap q).dirs : Finset (Fin 3)) ↔
      (2 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [quarterTurn_mem_cellMap_dirs, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hc : axisCoord 2 (dvd_two_of_mem_diagTorus b a (2 * m))
      ((quarterTurn a b (2 * m)).cellMap q).site =
      axisCoord 2 (dvd_two_of_mem_diagTorus a b (2 * m)) q.site := by
    rw [quarterTurn_cellMap_site]
    split_ifs
    · rw [sub_eq_add_neg, ← map_neg, QuotientAddGroup.mk'_apply, axisCoord_add_mk,
        axisCoord_quarterTurn]
      simp
    · rw [sub_zero, axisCoord_quarterTurn]
  change (∃ i : ℕ, _ ∧ _) ↔ (∃ i : ℕ, _ ∧ _)
  simp only [h2, hc]

open Classical in
/-- **The quarter turn carries the open diagonal slab `2N - 1 - j` of `D(a, b, c)` to the open
antidiagonal slab `j` of `D(b, a, c)`** (cells), for `a = N h`: `ℓ₊ ∘ R = -ℓ₋`. -/
theorem cellMap_quarterTurn_mem_antidiagSlabCells_iff {h N : ℕ} (ha : a = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {k : ℕ} (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) k) :
    (quarterTurn a b c).cellMap q ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus b a c) h j ↔
      q ∈ diagSlabCells (dvd_sub_of_mem_diagTorus a b c) h (2 * N - 1 - j) := by
  have h0 : (0 : Fin 3) ∈ (((quarterTurn a b c).cellMap q).dirs : Finset (Fin 3)) ↔
      (1 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [quarterTurn_mem_cellMap_dirs, Equiv.swap_apply_left]
  have h1 : (1 : Fin 3) ∈ (((quarterTurn a b c).cellMap q).dirs : Finset (Fin 3)) ↔
      (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [quarterTurn_mem_cellMap_dirs, Equiv.swap_apply_right]
  set t₀ : ℕ := if (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) then 1 else 0 with ht₀
  set t₁ : ℕ := if (1 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) then 1 else 0 with ht₁
  have ht₀1 : t₀ ≤ 1 := by rw [ht₀]; split_ifs <;> omega
  have ht₁1 : t₁ ≤ 1 := by rw [ht₁]; split_ifs <;> omega
  have hc : antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus b a c)
      ((quarterTurn a b c).cellMap q).site =
        -diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus a b c) q.site - (t₀ : ZMod (2 * a)) := by
    rw [quarterTurn_cellMap_site, ← antidiagCoord_quarterTurn, ht₀]
    split_ifs
    · rw [sub_eq_add_neg, ← map_neg, QuotientAddGroup.mk'_apply, antidiagCoord_add_mk]
      simp [sub_eq_add_neg]
    · simp
  have h1' : (2 * N - 1 - j) * h + j * h + h = 2 * a := by
    rw [← Nat.add_mul, ← Nat.succ_mul, ha, ← mul_assoc]
    congr 1
    omega
  change (∃ i : ℕ, 1 ≤ i ∧ i + (if (0 : Fin 3) ∈ _ then 1 else 0) +
      (if (1 : Fin 3) ∈ _ then 1 else 0) + 1 ≤ h ∧ _ = _) ↔
    (∃ i : ℕ, 1 ≤ i ∧ i + t₀ + t₁ + 1 ≤ h ∧ _ = ((_ + i + t₁ : ℕ) : ZMod (2 * a)))
  simp only [h0, h1, ← ht₀, ← ht₁, hc]
  constructor
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨h - i - t₀ - t₁, by omega, by omega, ?_⟩
    rw [sub_eq_iff_eq_add, neg_eq_iff_eq_neg] at hq
    rw [hq, ← Nat.cast_add, eq_comm]
    apply natCast_eq_neg_of_add_eq
    generalize (2 * N - 1 - j) * h = A at h1' ⊢
    generalize j * h = B at h1' ⊢
    omega
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨h - i - t₀ - t₁, by omega, by omega, ?_⟩
    rw [hq, sub_eq_iff_eq_add, neg_eq_iff_eq_neg, ← Nat.cast_add]
    apply natCast_eq_neg_of_add_eq
    generalize (2 * N - 1 - j) * h = A at h1' ⊢
    generalize j * h = B at h1' ⊢
    omega

/-- **The quarter turn carries the open diagonal slab `2N - 1 - j` of `D(a, b, c)` to the open
antidiagonal slab `j` of `D(b, a, c)`** (chamber sites). -/
theorem chamberEquiv_quarterTurn_mem_antidiagSlabSites_iff {h N : ℕ} (ha : a = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) (x : ((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) :
    chamberEquiv (quarterTurn a b c).toEquiv (quarterTurn a b c).signedPerm x ∈
        antidiagSlabSites (dvd_add_of_mem_diagTorus b a c) h j ↔
      x ∈ diagSlabSites (dvd_sub_of_mem_diagTorus a b c) h (2 * N - 1 - j) := by
  have h1' : (2 * N - 1 - j) * h + j * h + h = 2 * a := by
    rw [← Nat.add_mul, ← Nat.succ_mul, ha, ← mul_assoc]
    congr 1
    omega
  change (∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧ antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus b a c)
    ((quarterTurn a b c).toFun x.1) = _) ↔ (∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧ _ = _)
  rw [antidiagCoord_quarterTurn]
  constructor
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨h - i, by omega, by omega, ?_⟩
    rw [neg_eq_iff_eq_neg] at hq
    rw [hq, eq_comm]
    apply natCast_eq_neg_of_add_eq
    generalize (2 * N - 1 - j) * h = A at h1' ⊢
    generalize j * h = B at h1' ⊢
    omega
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨h - i, by omega, by omega, ?_⟩
    rw [hq, neg_eq_iff_eq_neg]
    apply natCast_eq_neg_of_add_eq
    generalize (2 * N - 1 - j) * h = A at h1' ⊢
    generalize j * h = B at h1' ⊢
    omega

end QuarterTurn

end AbelianGauge

/-! ### Insertions local in a cell of the frame of `D(a, b, 2m)` -/

namespace AbelianGauge

open AffineSignedPerm LatticeGauge MirrorHeight

section Frame

variable (a b m : ℕ) (g : Fin 3 → ℕ)

/-- **The chamber sites of the open cell `(j₀, j₁, j₂)` of the diagonal frame of `D(a, b, 2m)`**:
those of the open diagonal slab `j₀` of width `2g₀`, of the open antidiagonal slab `j₁` of width
`2g₁` and of the coordinate link slab `j₂` of width `g₂` (`j₂ g₂ ≤ x₂ ≤ (j₂ + 1) g₂ - 1`). -/
def diagTorusCellSites (j₀ j₁ j₂ : ℕ) :
    Set (((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) :=
  diagSlabSites (dvd_sub_of_mem_diagTorus a b (2 * m)) (2 * g 0) j₀ ∩
    antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) (2 * g 1) j₁ ∩
      axisLinkSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) (g 2) j₂

/-- **The cells of the open cell `(j₀, j₁, j₂)` of the diagonal frame of `D(a, b, 2m)`.** -/
def diagTorusCellCells (j₀ j₁ j₂ : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k) :=
  diagSlabCells (dvd_sub_of_mem_diagTorus a b (2 * m)) (2 * g 0) j₀ ∩
    antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) (2 * g 1) j₁ ∩
      axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) (g 2) j₂

variable {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

variable (s r) in
/-- **An insertion local in the open cell `(j₀, j₁, j₂)`** of the diagonal frame of
`D(a, b, 2m)`. -/
def DiagTorusCellLocal [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    (j₀ j₁ j₂ : ℕ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) : Prop :=
  IsLocalIns (diagTorusCellCells a b m g j₀ j₁ j₂) (diagTorusCellCells a b m g j₀ j₁ j₂)
    (diagTorusCellSites a b m g j₀ j₁ j₂) G

variable [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

omit [DecidableEq s] in
open Classical in
/-- **The translation up by one diagonal slab** moves the cell `(j₀, j₁, j₂)` to
`(j₀ + 1, j₁, j₂)`. -/
theorem DiagTorusCellLocal.shiftAut₀ {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G) :
    DiagTorusCellLocal a b m g s r (j₀ + 1) j₁ j₂
      (shiftAut (QuotientAddGroup.mk' _ (diagStep (τ := 0) (σ := 1) (g 0))) G) := by
  have h := IsLocalIns.shiftAut hG
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (diagStep (τ := 0) (σ := 1) (g 0)))
  have h0 : (diagStep (n := 2) (τ := 0) (σ := 1) (g 0) : Fin 3 → ℤ) 0 +
      diagStep (n := 2) (τ := 0) (σ := 1) (g 0) 1 = 0 := by simp [diagStep]
  have h2 : (diagStep (n := 2) (τ := 0) (σ := 1) (g 0) : Fin 3 → ℤ) 2 = 0 := by simp [diagStep]
  refine h.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift _ (by decide) 1 j₀ (by rw [one_smul]; exact hA),
      mem_antidiagSlabCells_of_shift_eq _ _ h0 hB⟩, mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift _ (by decide) 1 j₀ (by rw [one_smul]; exact hA),
      mem_antidiagSlabCells_of_shift_eq _ _ h0 hB⟩, mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSites_of_shift _ (by decide) 1 j₀ (by rw [one_smul]; exact hA),
      mem_antidiagSlabSites_of_shift_eq _ _ h0 hB⟩, mem_axisLinkSlabSites_of_shift_eq _ _ h2 hC⟩

omit [DecidableEq s] in
open Classical in
/-- The diagonal slab `j₀ + 2N` is the diagonal slab `j₀` when `a = N · 2g₀`. -/
theorem DiagTorusCellLocal.of_add₀ {N : ℕ} (ha : a = N * (2 * g 0)) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r (j₀ + 2 * N) j₁ j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G := by
  refine IsLocalIns.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_) hG
  · exact ⟨⟨mem_diagSlabCells_of_add _ ha hc.1.1, hc.1.2⟩, hc.2⟩
  · exact ⟨⟨mem_diagSlabCells_of_add _ ha hc.1.1, hc.1.2⟩, hc.2⟩
  · exact ⟨⟨mem_diagSlabSites_of_add _ ha hx.1.1, hx.1.2⟩, hx.2⟩

open Classical in
/-- **The diagonal reflection** moves the cell `(0, j₁, j₂)` to `(2N - 1, j₁, j₂)`. -/
theorem DiagTorusCellLocal.diagReflectAut [NeZero a] {N : ℕ} (ha : a = N * (2 * g 0))
    (hN : 0 < N) {j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r 0 j₁ j₂ G) :
    DiagTorusCellLocal a b m g s r (2 * N - 1) j₁ j₂
      (diagReflectAut (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      0).toChamberSplit.refl (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      0).toChamberSplit.normal_dvd hγ hγγ hG
  refine h.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) ha (by omega) hA,
      mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisLinkSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m))
        (by decide) (by decide) _ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) ha (by omega) hA,
      mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisLinkSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m))
        (by decide) (by decide) _ hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSites_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
        (smul_diagonal_mem_diagTorus a b (2 * m)) ha (by omega) hA,
      mem_antidiagSlabSites_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
      mem_axisLinkSlabSites_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m))
        (by decide) (by decide) _ hC⟩

omit [DecidableEq s] in
open Classical in
/-- **The translation up by one coordinate link slab** moves the cell `(j₀, j₁, j₂)` to
`(j₀, j₁, j₂ + 1)`. -/
theorem DiagTorusCellLocal.shiftAut₂ {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ (j₂ + 1)
      (shiftAut (QuotientAddGroup.mk' _ (axisStep 2 (g 2))) G) := by
  have h := IsLocalIns.shiftAut hG
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (axisStep 2 (g 2)))
  have h0 : (axisStep (n := 2) 2 (g 2) : Fin 3 → ℤ) 0 - axisStep (n := 2) 2 (g 2) 1 = 0 := by
    simp [axisStep]
  have h1 : (axisStep (n := 2) 2 (g 2) : Fin 3 → ℤ) 0 + axisStep (n := 2) 2 (g 2) 1 = 0 := by
    simp [axisStep]
  refine h.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA, mem_antidiagSlabCells_of_shift_eq _ _ h1 hB⟩,
      mem_axisLinkSlabCells_of_shift _ 1 j₂ (by rw [one_smul]; exact hC)⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA, mem_antidiagSlabCells_of_shift_eq _ _ h1 hB⟩,
      mem_axisLinkSlabCells_of_shift _ 1 j₂ (by rw [one_smul]; exact hC)⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSites_of_shift_eq _ _ h0 hA, mem_antidiagSlabSites_of_shift_eq _ _ h1 hB⟩,
      mem_axisLinkSlabSites_of_shift _ 1 j₂ (by rw [one_smul]; exact hC)⟩

omit [DecidableEq s] in
open Classical in
/-- The link slab `j₂ + 2N` is the link slab `j₂` when `m = N g₂`. -/
theorem DiagTorusCellLocal.of_add₂ {N : ℕ} (hm : m = N * g 2) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ (j₂ + 2 * N) G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G := by
  refine IsLocalIns.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_) hG
  · exact ⟨hc.1, mem_axisLinkSlabCells_of_add _ hm hc.2⟩
  · exact ⟨hc.1, mem_axisLinkSlabCells_of_add _ hm hc.2⟩
  · exact ⟨hx.1, mem_axisLinkSlabSites_of_add _ hm hx.2⟩

open Classical in
/-- **The coordinate link reflection** moves the cell `(j₀, j₁, 0)` to `(j₀, j₁, 2N - 1)`. -/
theorem DiagTorusCellLocal.axisLinkReflectAut [NeZero m] {N : ℕ} (hm : m = N * g 2)
    (hN : 0 < N) {j₀ j₁ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ 0 G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ (2 * N - 1)
      (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m))
      (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd
      hγ hγγ hG
  refine h.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm (by omega) hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hA,
      mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm (by omega) hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSites_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hA,
      mem_antidiagSlabSites_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
        (by decide) (by decide) _ hB⟩,
      mem_axisLinkSlabSites_of_reflect (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm (by omega) hC⟩

omit [DecidableEq s] in
open Classical in
/-- The antidiagonal slab `j₁ + 2N` is the antidiagonal slab `j₁` when `b = N · 2g₁`. -/
theorem DiagTorusCellLocal.of_add₁ {N : ℕ} (hb : b = N * (2 * g 1)) {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ (j₁ + 2 * N) j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G := by
  refine IsLocalIns.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_) hG
  · exact ⟨⟨hc.1.1, mem_antidiagSlabCells_of_add _ hb hc.1.2⟩, hc.2⟩
  · exact ⟨⟨hc.1.1, mem_antidiagSlabCells_of_add _ hb hc.1.2⟩, hc.2⟩
  · exact ⟨⟨hx.1.1, mem_antidiagSlabSites_of_add _ hb hx.1.2⟩, hx.2⟩

end Frame

section QuarterFrame

variable (a b m : ℕ) (g : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

open Classical in
/-- **The quarter turn carries the cell `(j₀, j₁, j₂)` of `D(a, b, 2m)` to the cell
`(j₁, 2N - 1 - j₀, j₂)` of `D(b, a, 2m)`**, the widths of the diagonal directions exchanged. -/
theorem DiagTorusCellLocal.quarterTurnIns {N : ℕ} (ha : a = N * (2 * g 0)) {j₀ j₁ j₂ : ℕ}
    (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G) :
    DiagTorusCellLocal b a m ![g 1, g 0, g 2] s r j₁ (2 * N - 1 - j₀) j₂
      (quarterTurnIns a b (2 * m) s hγγ r G) := by
  have h' := (IsLocalIns.gaugeAut (quarterTurnGauge a b (2 * m)) hG).isometryIns
    (quarterTurn a b (2 * m)) (quarterTurnSpin_mul hγγ)
  have hj : 2 * N - 1 - (2 * N - 1 - j₀) = j₀ := by omega
  have hcell {k : ℕ} (d : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) (Fin 3) k)
      (hd : (quarterTurn a b (2 * m)).cellInv d ∈ diagTorusCellCells a b m g j₀ j₁ j₂) :
      d ∈ diagTorusCellCells b a m ![g 1, g 0, g 2] j₁ (2 * N - 1 - j₀) j₂ := by
    obtain ⟨⟨hA, hB⟩, hC⟩ := hd
    rw [← (quarterTurn a b (2 * m)).cellMap_cellInv d]
    refine ⟨⟨(cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ _).2 hB,
      (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha (by omega) _).2 ?_⟩,
      (cellMap_quarterTurn_mem_axisLinkSlabCells_iff a b m _ _ _).2 hC⟩
    rwa [hj]
  refine h'.mono (fun d hd ↦ hcell d hd) (fun d hd ↦ hcell d hd) (fun y hy ↦ ?_)
  obtain ⟨⟨hA, hB⟩, hC⟩ := hy
  rw [← Equiv.apply_symm_apply (chamberEquiv (quarterTurn a b (2 * m)).toEquiv
    (quarterTurn a b (2 * m)).signedPerm) y]
  refine ⟨⟨(chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b (2 * m) _ _ _).2 hB,
    (chamberEquiv_quarterTurn_mem_antidiagSlabSites_iff a b (2 * m) ha (by omega) _).2 ?_⟩,
    (chamberEquiv_quarterTurn_mem_axisLinkSlabSites_iff a b m _ _ _).2 hC⟩
  rwa [hj]

open Classical in
/-- **The inverse quarter turn carries the cell `(j₁, 2N - 1 - j₀, j₂)` of `D(b, a, 2m)` back to
the cell `(j₀, j₁, j₂)` of `D(a, b, 2m)`.** -/
theorem DiagTorusCellLocal.quarterTurnIns_symm {N : ℕ} (ha : a = N * (2 * g 0))
    {j₀ j₁ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus b a ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal b a m ![g 1, g 0, g 2] s r j₁ (2 * N - 1 - j₀) j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ j₁ j₂
      ((AbelianGauge.quarterTurnIns a b (2 * m) s hγγ r).symm G) := by
  have h' := IsLocalIns.gaugeAut_symm (quarterTurnGauge a b (2 * m))
    (IsLocalIns.isometryIns_symm (quarterTurn a b (2 * m)) (quarterTurnSpin_mul hγγ) hG)
  have hj : 2 * N - 1 - (2 * N - 1 - j₀) = j₀ := by omega
  have hcell {k : ℕ} (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k)
      (hq : (quarterTurn a b (2 * m)).cellMap q ∈
        diagTorusCellCells b a m ![g 1, g 0, g 2] j₁ (2 * N - 1 - j₀) j₂) :
      q ∈ diagTorusCellCells a b m g j₀ j₁ j₂ := by
    obtain ⟨⟨hA, hB⟩, hC⟩ := hq
    have hA' := (cellMap_quarterTurn_mem_antidiagSlabCells_iff a b (2 * m) ha (by omega) q).1 hB
    rw [hj] at hA'
    exact ⟨⟨hA', (cellMap_quarterTurn_mem_diagSlabCells_iff a b (2 * m) _ _ q).1 hA⟩,
      (cellMap_quarterTurn_mem_axisLinkSlabCells_iff a b m _ _ q).1 hC⟩
  refine h'.mono (fun q hq ↦ hcell q hq) (fun q hq ↦ hcell q hq) (fun x hx ↦ ?_)
  obtain ⟨⟨hA, hB⟩, hC⟩ := hx
  have hA' := (chamberEquiv_quarterTurn_mem_antidiagSlabSites_iff a b (2 * m) ha (by omega) x).1 hB
  rw [hj] at hA'
  exact ⟨⟨hA', (chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b (2 * m) _ _ x).1 hA⟩,
    (chamberEquiv_quarterTurn_mem_axisLinkSlabSites_iff a b m _ _ x).1 hC⟩

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
omit [DecidableEq s] in
open Classical in
/-- **The translation up by one antidiagonal slab** moves the cell `(j₀, j₁, j₂)` to
`(j₀, j₁ + 1, j₂)`: it keeps `ℓ₋` and `x₂` and raises `ℓ₊` by `2g₁`. -/
theorem DiagTorusCellLocal.antidiagShiftAut_inv {j₀ j₁ j₂ : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ j₁ j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ (j₁ + 1) j₂
      ((antidiagShiftAut a b (2 * m) s r (g 1))⁻¹ G) := by
  have h := IsLocalIns.shiftAut hG (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
    (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
  have h0 : (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 -
      (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 = 0 := by simp
  have h2 : (((g 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 2 = 0 := by simp
  rw [antidiagShiftAut, inv_inv]
  refine h.mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA,
      mem_antidiagSlabCells_of_shift _ (by decide) j₁ hB⟩,
      mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hc
    exact ⟨⟨mem_diagSlabCells_of_shift_eq _ _ h0 hA,
      mem_antidiagSlabCells_of_shift _ (by decide) j₁ hB⟩,
      mem_axisLinkSlabCells_of_shift_eq _ _ h2 hC⟩
  · obtain ⟨⟨hA, hB⟩, hC⟩ := hx
    exact ⟨⟨mem_diagSlabSites_of_shift_eq _ _ h0 hA,
      mem_antidiagSlabSites_of_shift _ (by decide) j₁ hB⟩,
      mem_axisLinkSlabSites_of_shift_eq _ _ h2 hC⟩

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The antidiagonal reflection** moves the cell `(j₀, 0, j₂)` to `(j₀, 2N₁ - 1, j₂)`: through
its quarter-turn reading (`antidiagReflectAut_eq_mulAutConj`), the diagonal reflection of
`D(b, a, 2m)`. -/
theorem DiagTorusCellLocal.antidiagReflectAut [NeZero b] {N₀ N₁ : ℕ} (ha : a = N₀ * (2 * g 0))
    (hb : b = N₁ * (2 * g 1)) (hN₁ : 0 < N₁) {j₀ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N₀)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r j₀ 0 j₂ G) :
    DiagTorusCellLocal a b m g s r j₀ (2 * N₁ - 1) j₂
      (antidiagReflectAut a b (2 * m) s hγ hγγ r G) := by
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) :=
    Fintype.ofEquiv _ (quarterTurn a b (2 * m)).toEquiv
  let _ : LinearOrder
      ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [antidiagReflectAut_eq_mulAutConj]
  exact DiagTorusCellLocal.quarterTurnIns_symm a b m g hγγ ha hj₀
    (DiagTorusCellLocal.diagReflectAut b a m ![g 1, g 0, g 2] hγ hγγ hb hN₁
      (DiagTorusCellLocal.quarterTurnIns a b m g hγγ ha hj₀ hG))

end QuarterFrame

section Assembly

open MeasureTheory.GibbsMeasure (slabMove slabFold cellMove slabMove_mapsTo pow_mapsTo_zero
  layerMove_slabMove_mapsTo norm_pow_prod_le_prod_cellMove_of_slabFold val_finEquiv
  norm_div_pow_le_of_cellMove cellMove_eq_of_layer)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

variable (s) in
open Classical in
/-- **The translations of the frame of `D(a, b, 2m)`**: down by one slab of widths `2g₀`, `2g₁`,
`g₂` in the directions `ℓ₋`, `ℓ₊`, `x₂`. -/
abbrev diagTorusFrameShift :
    Fin 3 → @MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
        (@CommMonoid.toMonoid _ inferInstance)))) :=
  ![diagShiftAut (s := s) (r := r) (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (τ := 0) (σ := 1)
      (g 0), antidiagShiftAut a b (2 * m) s r (g 1),
    axisShiftAut (s := s) (r := r) (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (2 : Fin 3) (g 2)]

variable (s) in
open Classical in
/-- **The reflections of the frame of `D(a, b, 2m)`** in the mirrors `ℓ₋ = -1` (`oddMinus`) or
`ℓ₋ = 0`, `ℓ₊ = 0` and, in the direction `x₂`, the site plane `x₂ = 0` (`site`, the coordinate
mirror `axisReflectAut`) or the link plane `x₂ = -1/2` (`axisLinkReflectAut`): the walls of the
cells of [QED3] `eq:slab-cells` (QED3.tex 31a47c5 L2018–2023) at the offsets `o₋ ∈ -1 + ℤ h` or
`o₋ ∈ ℤ h`, `o₊ ∈ ℤ h`, and `o₃ ∈ ℤ` or `o₃ ∈ 1/2 + ℤ`. -/
abbrev diagTorusFrameReflectOf [NeZero a] [NeZero b] [NeZero m] (site oddMinus : Bool) :
    Fin 3 → @MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
        (@CommMonoid.toMonoid _ inferInstance)))) :=
  ![diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0),
    antidiagReflectAut a b (2 * m) s hγ hγγ r,
    bif site then axisReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ
    else axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ]

variable (s) in
/-- **The reflections of the frame of `D(a, b, 2m)`** in the mirrors `ℓ₋ = 0`, `ℓ₊ = 0` and the
link plane `x₂ = -1/2`: `diagTorusFrameReflectOf` with the link walls of `x₂` and the walls of
`ℓ₋` at `ℓ₋ ∈ ℤ h`. -/
abbrev diagTorusFrameReflect [NeZero a] [NeZero b] [NeZero m] :
    Fin 3 → @MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
        (@CommMonoid.toMonoid _ inferInstance)))) :=
  diagTorusFrameReflectOf a b m s r hγ hγγ false false

variable [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The frame moves keep the cell-local arrays cell-local**: the slab moves of the direction `i`
carry an insertion local in a cell of the layer `j` to one local in the cell of the layer `k`
with the same transverse indices. -/
theorem diagTorusCellLocal_slabMove (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) (i : Fin 3) (κ : ∀ i, Fin (2 * N i)) (j k : Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellLocal a b m g s r (Function.update κ i j 0) (Function.update κ i j 1)
      (Function.update κ i j 2) x) :
    DiagTorusCellLocal a b m g s r (Function.update κ i k 0) (Function.update κ i k 1)
      (Function.update κ i k 2) (slabMove (N i) (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) := by
  fin_cases i
  · simp only [Fin.zero_eta, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)] at hx ⊢
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellLocal a b m g s r n (κ 1) (κ 2) y)
      (diagShiftAut_pow (smul_diagonal_mem_diagTorus a b (2 * m)) ha)
      (fun n y hy ↦ DiagTorusCellLocal.shiftAut₀ a b m g hy)
      (fun y hy ↦ DiagTorusCellLocal.diagReflectAut a b m g hγ hγγ ha (NeZero.pos _) hy)
      (fun n y hy ↦ DiagTorusCellLocal.of_add₀ a b m g ha hy) j k hx
  · simp only [Fin.mk_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] at hx ⊢
    have hT : antidiagShiftAut a b (2 * m) s r (g 1) ^ (2 * N 1) = 1 :=
      antidiagShiftAut_pow a b (2 * m) r hb
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellLocal a b m g s r (κ 0) n (κ 2) y) hT
      (fun n y hy ↦ DiagTorusCellLocal.antidiagShiftAut_inv a b m g hy)
      (fun y hy ↦ DiagTorusCellLocal.antidiagReflectAut a b m g hγ hγγ ha hb (NeZero.pos _)
        (κ 0).isLt hy)
      (fun n y hy ↦ DiagTorusCellLocal.of_add₁ a b m g hb hy) j k hx
  · simp only [Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)] at hx ⊢
    exact slabMove_mapsTo
      (Q := fun n y ↦ DiagTorusCellLocal a b m g s r (κ 0) (κ 1) n y)
      (axisShiftAut_pow (smul_axis_mem_diagTorus a b m) hm)
      (fun n y hy ↦ DiagTorusCellLocal.shiftAut₂ a b m g hy)
      (fun y hy ↦ DiagTorusCellLocal.axisLinkReflectAut a b m g hγ hγγ hm (NeZero.pos _) hy)
      (fun n y hy ↦ DiagTorusCellLocal.of_add₂ a b m g hm hy) j k hx

include hγ hγγ in
open Classical in
/-- **The frame translations move the cells of the layer `j` to the layer `0`.** -/
theorem diagTorusCellLocal_pow (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) (i : Fin 3) (κ : ∀ i, Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) x) :
    DiagTorusCellLocal a b m g s r (Function.update κ i 0 0) (Function.update κ i 0 1)
      (Function.update κ i 0 2) ((diagTorusFrameShift a b m g s r i ^ (κ i).val) x) := by
  have h := diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm i κ (κ i) 0 x
    (by simpa only [Function.update_eq_self] using hx)
  have e : slabMove (N i) (diagTorusFrameShift a b m g s r i)
      (diagTorusFrameReflect a b m s r hγ hγγ i) (κ i) 0 =
        diagTorusFrameShift a b m g s r i ^ (κ i).val := by
    rw [slabMove, ite_eq_left (by simp), Fin.val_zero, pow_zero, one_mul]
  rwa [e] at h

open Classical in
/-- **The one-direction estimates of the frame of `D(a, b, 2m)` for cell-local arrays**: in each
direction `i` the contents `T_i^z ∏_{κ_i = z} G_κ` of the layers moved to the slab `0` satisfy
`‖Z(∏_z T_i^{-z} Y_z)‖^{2Nᵢ} ≤ ∏_z ‖Z(Fold_i Y_z)‖`. -/
theorem norm_chamberFunctional_diagTorus_layer_pow_le (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (i : Fin 3)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ z : ZMod (2 * N i),
          ((diagTorusFrameShift a b m g s r i)⁻¹ ^ z.val)
            ((diagTorusFrameShift a b m g s r i ^ z.val) (∏ κ ∈ Finset.univ.filter
              (fun κ : ∀ i, Fin (2 * N i) ↦ κ i = (ZMod.finEquiv (2 * N i)).symm z), G κ))) q :
                _))‖ ^ (2 * N i) ≤
      ∏ z : ZMod (2 * N i), ‖chamberFunctional
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (slabFold (N i)
          (diagTorusFrameShift a b m g s r i) (diagTorusFrameReflect a b m s r hγ hγγ i)
          ((diagTorusFrameShift a b m g s r i ^ z.val) (∏ κ ∈ Finset.univ.filter
            (fun κ : ∀ i, Fin (2 * N i) ↦ κ i = (ZMod.finEquiv (2 * N i)).symm z), G κ)) q :
              _))‖ := by
  -- the layer contents moved to the slab `0` are local in the slab `0` of the direction `i`
  have hlay (z : ZMod (2 * N i)) :
      ∀ κ ∈ Finset.univ.filter (fun κ : ∀ i, Fin (2 * N i) ↦ κ i = (ZMod.finEquiv _).symm z),
        DiagTorusCellLocal a b m g s r (Function.update κ i 0 0) (Function.update κ i 0 1)
          (Function.update κ i 0 2) ((diagTorusFrameShift a b m g s r i ^ z.val) (G κ)) := by
    intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hz : z.val = (κ i).val := by
      rw [hκ.2, ← val_finEquiv, RingEquiv.apply_symm_apply]
    rw [hz]
    exact diagTorusCellLocal_pow a b m g N r hγ hγγ ha hb hm i κ (G κ) (hG κ)
  fin_cases i
  · refine norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold a b (2 * m) ha hγ hγγ hw hρ
      M hr fun z ↦ ?_
    rw [map_prod]
    refine isLocalIns_prod_of_forall _ fun κ hκ ↦ (hlay z κ hκ).mono ?_ ?_ ?_
    all_goals exact fun _ h ↦ h.1.1
  · refine norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_antidiag a b (2 * m) hγ hγγ
      r hb hw hρ M hr fun z ↦ ?_
    rw [map_prod]
    refine isLocalIns_prod_of_forall _ fun κ hκ ↦ (hlay z κ hκ).mono ?_ ?_ ?_
    all_goals exact fun _ h ↦ h.1.2
  · refine norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink a b m hm hγ hγγ hw hρ
      M hr fun z ↦ ?_
    rw [map_prod]
    refine isLocalIns_prod_of_forall _ fun κ hκ ↦ (hlay z κ hκ).mono ?_ ?_ ?_
    all_goals exact fun _ h ↦ h.2

open Classical in
/-- **The chessboard estimate of `D(a, b, 2m)` through its diagonal frame** ([LP1]
`eq:slab-chessboard-rectangular` on `D(a, b, 2m)`, rectangular in the diagonal frame, iterated over
the directions `ℓ₋`, `ℓ₊`, `x₂` as in Proposition `thm:slab-chessboard`): for the antiperiodic
background, `a = N₀ · 2g₀`, `b = N₁ · 2g₁`,
`m = N₂ g₂`, and an array `G_κ` of even insertions local in the open cells `κ` of the frame
(`DiagTorusCellLocal`),

  `‖Z(∏_κ G_κ)‖^{∏_i 2N_i} ≤ ∏_κ ‖Z(Fold_κ G_κ)‖`,

`Fold_κ G_κ = ∏_κ' cellMove θ κ G_κ κ'` the copies of `G_κ` moved to every cell by the slab moves of
the frame (`slabMove`; the direction `ℓ₊` is the direction `ℓ₋` of `D(b, a, 2m)` read through the
quarter turn). No transfer operator enters: in each direction the one-direction estimate is
Georgii's Lemma (17.9) from the Cauchy–Schwarz inequality at a mirror. NOT the source statement in
the class and in the cells. The class: `DiagTorusCellLocal` asks bounded coefficients, while the
source's `G_κ ∈ 𝒜(Q_κ)` (`eq:slab-admissible-product`, QED3.tex 31a47c5 L1552–1565) have box
factors of growth `eq:slab-box-growth` (L1484–1487); their truncations are in the class
(`isLocalIns_quotRead_curvatureTrunc`) and converge in the functional
(`tendsto_chamberFunctional_prod_quotRead_curvatureTrunc`); the limit of both sides is owed
(Divergences LP1-GRASSMANN-SLAB, W103 r88 B4). The cells: those of the diagonal frame of
`D(a, b, 2m)` with the offsets `(0, 0, -1/2)` and the widths `2g₀, 2g₁, g₂`
(`eq:slab-cells`, L2018–2023, takes any admissible offsets and one width `h`). -/
theorem norm_chamberFunctional_diagTorus_pow_le_prod_cellMove (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, G κ) q : _))‖ ^
          ∏ i, (2 * N i) ≤
      ∏ κ, ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun i j k x ↦ slabMove (N i) (diagTorusFrameShift a b m g s r i)
            (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) κ (G κ) κ') q : _))‖ :=
  norm_pow_prod_le_prod_cellMove_of_slabFold (L := N)
    (diagTorusFrameShift a b m g s r) (diagTorusFrameReflect a b m s r hγ hγγ)
    (fun G ↦ ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ))
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (G q : _)))
    (fun i j _ hG ↦ layerMove_slabMove_mapsTo _ _
      (loc := fun κ x ↦ DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) x)
      (fun i κ j k x hx ↦ diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm i κ j k x hx)
      i j hG)
    (fun i G hG ↦ norm_chamberFunctional_diagTorus_layer_pow_le a b m g N r hγ hγγ ha hb hm hw hρ
      M hr i G hG) G hG

open Classical in
/-- **[LP1] `eq:diag-amplified-power` on `D(a, b, 2m)`**: for an array `V` of even insertions local
in the open cells of the frame and equivariant under the slab moves of each direction (`hE`), and
an even insertion `x` local in the cell `κ₀`,

  `‖Z(V x) / Z(V)‖^{∏ 2Nᵢ} ≤ ‖Z(V ∏_κ Fold_κ₀ x) / Z(V)‖`,  `V = ∏_κ V_κ`,

`Fold_κ₀ x` the copies of `x` moved to every cell.

`hE` says that the cell contents are the copies of one content carried by the slab moves, and it
includes the symmetry of each content in the midplanes of its own cell
(`MeasureTheory.GibbsMeasure.inv_apply_apply_eq_of_slabMove_eq`). For LP1's coarse content
`P = exp(t ∑_{Q_κ ⊂ Q'₀} O^{[κ]})` (`thm:diag-amplification`) the midplanes of a coarse cell are
original walls exactly when it consists of an even number `k` of original cells in each direction;
`eq:diag-coarse-widths` leaves `k` free (any multiple of an admissible `2kh` in the divisor set `𝒟`
is admissible), so `k` can be taken even. -/
theorem norm_chamberFunctional_diagTorus_div_pow_le (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (V : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hV : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (V κ))
    (hE : ∀ i κ (j k : Fin (2 * N i)), slabMove (N i) (diagTorusFrameShift a b m g s r i)
      (diagTorusFrameReflect a b m s r hγ hγγ i) j k (V (Function.update κ i j)) =
        V (Function.update κ i k))
    (κ₀ : ∀ i, Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellLocal a b m g s r (κ₀ 0) (κ₀ 1) (κ₀ 2) x)
    (hZ : chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, V κ) q : _)) ≠ 0) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (((∏ κ, V κ) * x) q : _)) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, V κ) q : _))‖ ^
          ∏ i, (2 * N i) ≤
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (((∏ κ, V κ) * ∏ κ, cellMove
          (fun i j k x ↦ slabMove (N i) (diagTorusFrameShift a b m g s r i)
            (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) κ₀ x κ) q : _)) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, V κ) q : _))‖ := by
  have hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (Function.update V κ₀ (V κ₀ * x) κ) := by
    intro κ
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [Function.update_self]
      refine ((hV κ).mul hx).mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun y hc ↦ ?_) <;>
        rcases hc with h | h <;> exact h
    · rw [Function.update_of_ne hκ]
      exact hV κ
  exact norm_div_pow_le_of_cellMove (L := N)
    (diagTorusFrameShift a b m g s r) (diagTorusFrameReflect a b m s r hγ hγγ)
    (fun G ↦ ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ))
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (G q : _)))
    (fun i j _ hG ↦ layerMove_slabMove_mapsTo _ _
      (loc := fun κ x ↦ DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) x)
      (fun i κ j k x hx ↦ diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm i κ j k x hx)
      i j hG)
    (fun i G hG ↦ norm_chamberFunctional_diagTorus_layer_pow_le a b m g N r hγ hγγ ha hb hm hw hρ
      M hr i G hG) V (cellMove_eq_of_layer V hE) κ₀ x hG hZ

end Assembly

end AbelianGauge
