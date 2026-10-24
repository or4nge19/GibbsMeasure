/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeWick

/-!
# The cell copies of the probe

The reference cells of [RRM1] §4 are the cubes of side `ℓ = n η` of the torus of sides `2L ℓ`,
indexed by `c ∈ {0, …, 2L - 1}³`; the wall map carrying the first cell to the cell `c` acts in the
coordinate `μ` by the translation `y_μ ↦ y_μ + c_μ ℓ` for even `c_μ` and by the reflection
`y_μ ↦ (c_μ + 1) ℓ - y_μ` for odd `c_μ` (`wallLayer`, `wallPoint`). The cell copy
`(W_c)_* β` of a two-form (`wallForm`) is the composite in the three coordinates, and its
periodized curvature (`periodizedSample`, the image on the torus of the plaquette sample of
`probeTest`) is `d â_c`. On the lattice torus the same wall maps are `LatticeGauge.cellMap`
(`LatticeGauge/CellCopy.lean`, acting on gauge fields); here they act on continuum two-forms.

## Main results

* `wallForm_support`, `wallCentre_apply`: the copy of a form supported in `‖y - z‖ ≤ r` is
  supported in `‖y - W_c z‖ ≤ r`, `(W_c z)_μ = z_μ + c_μ ℓ` or `(c_μ + 1) ℓ - z_μ`;
* `tsum_plaquetteSample_probeTest_wallForm_sq`: the copies have the counting norm of the probe
  (translations and reflections preserve it, `ProbePlacement`);
* `le_abs_sub_sub_of_cells`: points of distinct cells with margins `ℓ/8 + s` are at circular
  distance at least `ℓ/4 + 2s` on the circle of length `2Lℓ`;
* `pairing_periodizedSample_wallForm` (**[RRM1] `eq:cells-orthogonality`**): for a smooth `β`
  supported in `‖y - z‖ ≤ r` with `z_μ ∈ [ℓ/8 + r + 2η, 7ℓ/8 - r - 2η]` (an admitted placement in
  the first cell, with the margin `2η` of the supports of `f^η` and of its plaquette sample),
  `⟨d â_c, d â_{c'}⟩ = v_η 1_{c = c'}`.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §4
  (lines 1584–1600, wall maps; lines 1745–1777, disjoint plaquette supports and
  `eq:cells-orthogonality`).

## Searches

The carrier proves the translation and reflection compatibility of the probe and the orthogonality
of separated placements (`ProbePlacement`); `LatticeGauge.cellMap` and `LatticeGauge.cellCopy`
(`LatticeGauge/CellCopy.lean`) are the wall maps on lattice gauge fields of the torus; no wall map
of a continuum two-form (searched `wall`, `cellCopy`, `periodize` in `GibbsMeasure/Model/`).
-/

@[expose] public section

open Finset MeasureTheory Set CubicalCochain
open scoped ContDiff

namespace AbelianGauge

/-! ### The periodized sample -/

open Classical in
/-- The periodization on the torus `∏ᵢ ℤ/mᵢ` of the plaquette sample `g_{[η]}` of a two-form:
the image of the covering cochain under `RandomField.torusCell`, when it is finitely supported
(`0` otherwise). -/
noncomputable def periodizedSample (m : Fin 3 → ℕ) (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 →₀ ℝ :=
  if h : (Function.support (plaquetteSample η g)).Finite then
    (Finsupp.ofSupportFinite _ h).mapDomain (RandomField.torusCell (cubicProjHom m) 2)
  else 0

theorem periodizedSample_eq {m : Fin 3 → ℕ} {η : ℝ} {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (h : (Function.support (plaquetteSample η g)).Finite) :
    periodizedSample m η g =
      (Finsupp.ofSupportFinite _ h).mapDomain (RandomField.torusCell (cubicProjHom m) 2) := by
  rw [periodizedSample, dite_eq_left h]

/-! ### Supports under translations and reflections -/

theorem translateForm_support {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace) :
    ∀ μ ν y, translateForm v β μ ν y ≠ 0 → ‖y - (z + v)‖ ≤ r := fun μ ν y hy ↦ by
  have := hβ μ ν (y - v) hy
  rwa [sub_sub, add_comm v z] at this

theorem norm_reflectPoint_sub (μ : Fin 3) (h : ℝ) (y z : ProbeSpace) :
    ‖reflectPoint μ h y - z‖ = ‖y - reflectPoint μ h z‖ := by
  have hc : ∀ i, ‖(reflectPoint μ h y - z) i‖ = ‖(y - reflectPoint μ h z) i‖ := fun i ↦ by
    by_cases hi : i = μ
    · subst hi
      simp only [Pi.sub_apply, reflectPoint, Function.update_self, Real.norm_eq_abs]
      rw [← abs_neg]; ring_nf
    · simp [reflectPoint, hi]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · rw [hc i]; exact norm_le_pi_norm _ i
  · rw [← hc i]; exact norm_le_pi_norm _ i

theorem reflectForm_support {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (μ : Fin 3) (h : ℝ) :
    ∀ α γ y, reflectForm μ h β α γ y ≠ 0 → ‖y - reflectPoint μ h z‖ ≤ r := fun α γ y hy ↦ by
  rw [← norm_reflectPoint_sub]
  refine hβ α γ _ fun h0 ↦ hy ?_
  simp [reflectForm, h0]

/-! ### The wall maps of the reference cells -/

/-- The wall map of the reference cell `c` in the coordinate `μ`, for cells of side `ℓ = η n`:
translation by `c_μ ℓ` for even `c_μ`, reflection `y_μ ↦ (c_μ + 1) ℓ - y_μ` for odd `c_μ`
([RRM1] §4). -/
noncomputable def wallLayer (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) : Fin 3 → Fin 3 → ProbeSpace → ℝ :=
  if Even (c μ) then translateForm (latticePoint η (Pi.single μ ((c μ * n : ℕ) : ℤ))) β
  else reflectForm μ (η * (((c μ + 1) * n : ℕ) : ℤ)) β

/-- The image of a point under the wall map of `c` in the coordinate `μ`. -/
noncomputable def wallPoint (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3) (z : ProbeSpace) :
    ProbeSpace :=
  if Even (c μ) then z + latticePoint η (Pi.single μ ((c μ * n : ℕ) : ℤ))
  else reflectPoint μ (η * (((c μ + 1) * n : ℕ) : ℤ)) z

/-- **The cell copy** `(W_c)_* β` of a two-form: the composite of the wall maps in the three
coordinates. -/
noncomputable def wallForm (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    Fin 3 → Fin 3 → ProbeSpace → ℝ :=
  wallLayer n η c 2 (wallLayer n η c 1 (wallLayer n η c 0 β))

/-- The centre `W_c z` of the cell copy of a cube of centre `z`. -/
noncomputable def wallCentre (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (z : ProbeSpace) : ProbeSpace :=
  wallPoint n η c 2 (wallPoint n η c 1 (wallPoint n η c 0 z))

theorem wallLayer_support {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3) :
    ∀ α γ y, wallLayer n η c μ β α γ y ≠ 0 → ‖y - wallPoint n η c μ z‖ ≤ r := by
  unfold wallLayer wallPoint
  split_ifs
  · exact translateForm_support hβ _
  · exact reflectForm_support hβ μ _

theorem wallForm_support {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) :
    ∀ α γ y, wallForm n η c β α γ y ≠ 0 → ‖y - wallCentre n η c z‖ ≤ r :=
  wallLayer_support (wallLayer_support (wallLayer_support hβ n η c 0) n η c 1) n η c 2

theorem tsum_plaquetteSample_probeTest_wallLayer_sq (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    ∑' σ, plaquetteSample η (probeTest η (wallLayer n η c μ β)) σ ^ 2 =
      ∑' σ, plaquetteSample η (probeTest η β) σ ^ 2 := by
  unfold wallLayer
  split_ifs
  · rw [probeTest_translateForm, tsum_plaquetteSample_translateForm_sq]
  · rw [probeTest_reflectForm, tsum_plaquetteSample_reflectForm_sq]

/-- **The cell copies have the counting norm of the probe.** -/
theorem tsum_plaquetteSample_probeTest_wallForm_sq (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    ∑' σ, plaquetteSample η (probeTest η (wallForm n η c β)) σ ^ 2 =
      ∑' σ, plaquetteSample η (probeTest η β) σ ^ 2 := by
  rw [wallForm, tsum_plaquetteSample_probeTest_wallLayer_sq,
    tsum_plaquetteSample_probeTest_wallLayer_sq, tsum_plaquetteSample_probeTest_wallLayer_sq]

theorem wallPoint_apply (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ : Fin 3) (z : ProbeSpace)
    (i : Fin 3) :
    wallPoint n η c μ z i = if i = μ then
      (if Even (c μ) then z μ + c μ * n * η else (c μ + 1) * n * η - z μ) else z i := by
  unfold wallPoint
  by_cases hi : i = μ
  · subst hi
    by_cases he : Even (c i)
    · simp [he, latticePoint]; ring
    · simp [he, reflectPoint]; ring
  · by_cases he : Even (c μ)
    · simp [he, latticePoint, hi]
    · simp [he, reflectPoint, hi]

/-- The coordinates of the cell centre: `(W_c z)_μ = z_μ + c_μ ℓ` for even `c_μ` and
`(c_μ + 1) ℓ - z_μ` for odd `c_μ`, with `ℓ = n η`. -/
theorem wallCentre_apply (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (z : ProbeSpace) (μ : Fin 3) :
    wallCentre n η c z μ =
      if Even (c μ) then z μ + c μ * n * η else (c μ + 1) * n * η - z μ := by
  fin_cases μ <;> simp [wallCentre, wallPoint_apply]

/-- **The circular separation of the reference cells**: points of the cells `a ≠ b` of the
circle `ℝ / 2Lℓ ℤ` with margins `ℓ/8 + s` are at circular distance at least `ℓ/4 + 2s`. -/
theorem le_abs_sub_sub_of_cells {L a b : ℕ} (ha : a < 2 * L) (hb : b < 2 * L) (hab : a ≠ b)
    {ℓ s x y : ℝ} (hx : a * ℓ + ℓ / 8 + s ≤ x ∧ x ≤ (a + 1) * ℓ - ℓ / 8 - s)
    (hy : b * ℓ + ℓ / 8 + s ≤ y ∧ y ≤ (b + 1) * ℓ - ℓ / 8 - s) (hℓ : 0 < ℓ) (k : ℤ) :
    ℓ / 4 + 2 * s ≤ |x - y - 2 * L * ℓ * k| := by
  set j : ℤ := a - b - 2 * L * k
  have hj : j ≠ 0 := by
    intro h
    have h' : (a : ℤ) - b = 2 * L * k := by simp only [j] at h; linarith
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have : (2 * L : ℤ) * k ≤ -(2 * L) := by nlinarith
      omega
    · subst hk; simp at h'; omega
    · have : (2 * L : ℤ) * k ≥ 2 * L := by nlinarith
      omega
  have hjR : (j : ℝ) = a - b - 2 * L * k := by simp [j]
  have key : x - y - 2 * L * ℓ * k = j * ℓ + ((x - a * ℓ) - (y - b * ℓ)) := by
    rw [hjR]; ring
  rw [key]
  have hd1 : (x - a * ℓ) - (y - b * ℓ) ≤ 3 * ℓ / 4 - 2 * s := by linarith [hx.2, hy.1]
  have hd2 : -(3 * ℓ / 4 - 2 * s) ≤ (x - a * ℓ) - (y - b * ℓ) := by linarith [hx.1, hy.2]
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have : (j : ℝ) * ℓ ≤ -ℓ := by nlinarith
    exact le_abs.2 (Or.inr (by linarith))
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
    have : ℓ ≤ (j : ℝ) * ℓ := by nlinarith
    exact le_abs.2 (Or.inl (by linarith))

theorem pairing_self_eq_normSq {S : Type*} (g : S →₀ ℝ) :
    RandomField.pairing g ⇑g = RandomField.normSq g := by
  simp only [RandomField.pairing, RandomField.normSq, sq, Finsupp.sum]

/-- The cell centre lies in its cell with the margins of the admitted placement. -/
theorem wallCentre_mem_cell {n : ℕ} {η r : ℝ} {z : ProbeSpace} (c : Fin 3 → ℕ) (μ : Fin 3)
    (hadm : n * η / 8 + r ≤ z μ ∧ z μ ≤ 7 * (n * η) / 8 - r) :
    c μ * (n * η) + n * η / 8 + r ≤ wallCentre n η c z μ ∧
      wallCentre n η c z μ ≤ (c μ + 1) * (n * η) - n * η / 8 - r := by
  rw [wallCentre_apply]
  split_ifs
  · constructor <;> nlinarith [hadm.1, hadm.2]
  · constructor <;> nlinarith [hadm.1, hadm.2]

/-- **The cell copies are orthonormal up to the variance** ([RRM1] `eq:cells-orthogonality`):
for a smooth two-form `β` supported in the cube `‖y - z‖ ≤ r`, placed with the margins of an
admitted placement in the first reference cell of side `ℓ = n η`, the periodized curvatures of its
cell copies `(W_c)_* β` on the torus of sides `2 L ℓ` satisfy
`⟨d â_c, d â_{c'}⟩ = v_η 1_{c = c'}`. -/
theorem pairing_periodizedSample_wallForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {n L : ℕ}
    (hL : 0 < L)
    (hadm : ∀ μ, n * η / 8 + (r + 2 * η) ≤ z μ ∧ z μ ≤ 7 * (n * η) / 8 - (r + 2 * η))
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) :
    RandomField.pairing
        (periodizedSample (fun _ ↦ 2 * L * n) η (probeTest η (wallForm n η c β)))
        ⇑(periodizedSample (fun _ ↦ 2 * L * n) η (probeTest η (wallForm n η c' β))) =
      if c = c' then latticeVariance η β else 0 := by
  have hℓ : 0 < (n : ℝ) * η := by
    have := hadm 0
    nlinarith [this.1, this.2]
  -- the supports of the copies
  have hs : ∀ d : Fin 3 → ℕ, ∀ μ ν y, probeTest η (wallForm n η d β) μ ν y ≠ 0 →
      ‖y - wallCentre n η d z‖ ≤ r + η := fun d μ ν y hy ↦ by
    by_contra h
    exact hy (probeTest_eq_zero_of_far (wallForm_support hsupp n η d) hη.le μ ν
      (lt_of_not_ge h))
  have hfin : ∀ d : Fin 3 → ℕ,
      (Function.support (plaquetteSample η (probeTest η (wallForm n η d β)))).Finite :=
    fun d ↦ finite_support_plaquetteSample (hs d) hη
  rw [periodizedSample_eq (hfin c), periodizedSample_eq (hfin c')]
  split_ifs with hcc
  · subst hcc
    rw [pairing_self_eq_normSq, normSq_mapDomain_plaquetteSample (hs c) hη ?_ (hfin c),
      tsum_plaquetteSample_probeTest_wallForm_sq, ← tsum_coboundary_probeSource_sq hβ hsupp hη,
      coboundary_probeSource hη.ne' fun μ ν ↦ (hβ μ ν).continuous]
    intro i
    have := hadm i
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    push_cast
    nlinarith [this.1, this.2]
  · obtain ⟨μ, hμ⟩ : ∃ μ, c μ ≠ c' μ := by
      by_contra h
      push Not at h
      exact hcc (funext h)
    refine pairing_mapDomain_plaquetteSample_eq_zero (hs c) (hs c') hη ⟨μ, fun k ↦ ?_⟩
      (hfin c) (hfin c')
    have hx := wallCentre_mem_cell (z := z) (n := n) (η := η) (r := r + 2 * η) c μ (hadm μ)
    have hy := wallCentre_mem_cell (z := z) (n := n) (η := η) (r := r + 2 * η) c' μ (hadm μ)
    have hsep := le_abs_sub_sub_of_cells (hc μ) (hc' μ) hμ hx hy hℓ k
    have heq : wallCentre n η c z μ - wallCentre n η c' z μ - η * ((2 * L * n : ℕ) : ℝ) * k =
        wallCentre n η c z μ - wallCentre n η c' z μ - 2 * L * (n * η) * k := by
      push_cast; ring
    rw [heq]
    linarith

end AbelianGauge
