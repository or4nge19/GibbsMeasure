/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Int.CoordinateBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverReconstructionSigns
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftSeamFree

/-!
# The sets of the common lift of a flat polymer at the levels `k ≥ 1`

QED3.tex 31a47c5 l.13060–13068 and prop:rgcov-common-lifts l.13070–13093: for a covering union
`X̃` of cubes, the neighbourhood `N(X̃) = box(X̃)^{∼6d}` of its smallest rectangular cube union
projects injectively when `X̃` is admissible, "Each neighborhood side is at most `ℓ₁ - 2dM`".
At a level `k ≥ 1` the comparison of the local calculus on two tori reads four sets around a
covering polymer: the admissible set of cubes `Ỹ^{∼1}`, the unit blocks `B_u` of the sites over
it and of their neighbours, the sites `R'` of those blocks and of their forward neighbours, and
the unit sites `B_s` over the cubes within one of the admissible set. Here they are produced for
EVERY nonempty finite set of cubes, as boxes around its smallest rectangular cube union, with
the reductions injective as soon as the torus sides exceed the box sides.

* `OddCover.exists_coordinateBounds`: the corners of the smallest rectangular cube union, each
  side attained by two cubes of the set.
* `OddCover.smul_translationPart_wallReflection_last_apply_bounds`: the wall translation, moved
  by a signed permutation, has coordinates in `[-1, 1]`.
* `OddCover.exists_commonLiftBoxes`: the four boxes at corners `a ≤ b`.
* `OddCover.exists_commonLiftSets_of_abs_sub_le`: the four sets for a nonempty finite set of
  cubes of coordinate spans at most `D`, in the form of the geometric hypotheses of the
  comparison of the local calculus.

The injectivities consume `Int.abs_sub_lt_width_of_mem_coordinateBox` and
`injOn_latticeProj_of_abs_sub_lt`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

open Finset LatticeGauge AffineSignedPerm

namespace AbelianGauge

namespace OddCover

/-- **The corners of the smallest rectangular cube union of a nonempty finite set of cubes**
(QED3.tex 31a47c5 l.13060–13062, "its smallest rectangular cube union"): there are `a`, `b` with
`a_μ ≤ x_μ ≤ b_μ` on the set, and every side `b_μ - a_μ` is the difference of the coordinates of
two cubes of the set. -/
theorem exists_coordinateBounds {X : Finset (Fin 3 → ℤ)} (hX : X.Nonempty) :
    ∃ a b : Fin 3 → ℤ, (∀ x ∈ X, ∀ μ, a μ ≤ x μ ∧ x μ ≤ b μ) ∧
      ∀ μ, ∃ x ∈ X, ∃ y ∈ X, b μ - a μ = x μ - y μ := by
  refine ⟨fun μ ↦ X.inf' hX fun x ↦ x μ, fun μ ↦ X.sup' hX fun x ↦ x μ,
    fun x hx μ ↦ ⟨Finset.inf'_le (fun x : Fin 3 → ℤ ↦ x μ) hx,
      Finset.le_sup' (fun x : Fin 3 → ℤ ↦ x μ) hx⟩, fun μ ↦ ?_⟩
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hX fun x : Fin 3 → ℤ ↦ x μ
  obtain ⟨y, hy, hye⟩ := Finset.exists_mem_eq_inf' hX fun x : Fin 3 → ℤ ↦ x μ
  exact ⟨x, hx, y, hy, congrArg₂ (· - ·) hxe hye⟩

/-- **The wall translation moved by a signed permutation has coordinates in `[-1, 1]`**: the
translation part of the reflection in the last wall is `e₀`
(`translationPart_wallReflection`), and a signed permutation moves it to `± e_ν`. -/
theorem smul_translationPart_wallReflection_last_apply_bounds (g : SignedPerm (Fin 3))
    (μ : Fin 3) :
    -1 ≤ (g • translationPart (wallReflection (Fin.last 3))) μ ∧
      (g • translationPart (wallReflection (Fin.last 3))) μ ≤ 1 := by
  simp only [translationPart_wallReflection, ↓reduceIte, SignedPerm.smul_apply]
  rcases Int.units_eq_one_or (g.left μ) with h | h <;>
    simp only [h, Pi.single_apply, one_smul, Units.neg_smul] <;> split_ifs <;> norm_num

/-- **The boxes of the common lift at corners `a`, `b`** (QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13093, the neighbourhood of the smallest rectangular cube union;
the sets of the comparison of the local calculus at a level `k ≥ 1`, block side `ℓ ≥ 2`, `u`
blocks per cube side): for corners with `b_μ - a_μ ≤ D` there are
`Y_n` = the cubes `c` with `a - 1 ≤ c ≤ b + 1`;
`B_u` = the unit blocks of the sites over `Y_n` and their neighbours;
`R'` = the sites of the blocks of `B_u` and their forward neighbours;
`B_s` = the unit sites over the cubes within one of `Y_n`;
such that the reduction modulo `n` is injective on `R'` when `((D + 3) u + 2) ℓ + 1 ≤ n`, on
`B_u` when `(D + 3) u + 2 ≤ n` and on `B_s` when `(D + 5) u ≤ n`; a site whose block lies in
`B_u` lies in `R'` with its forward neighbours; the block centres of `B_u` lie in `R'`; a site
over a cube of `Y_n` lies in `R'` and its displacements by `δ` with `-2 ≤ δ_μ ≤ 1` have their
blocks in `B_u`; a unit site whose cube is within one of a cube of `Y_n` lies in `B_s`. -/
theorem exists_commonLiftBoxes {ℓ u : ℕ} (hℓ : 2 ≤ ℓ) (hu : 0 < u) (a b : Fin 3 → ℤ) {D : ℕ}
    (hab : ∀ μ, b μ - a μ ≤ (D : ℤ)) :
    ∃ Yn R' Bu Bs : Finset (Fin 3 → ℤ),
      (∀ c : Fin 3 → ℤ, c ∈ Yn ↔ ∀ μ, a μ - 1 ≤ c μ ∧ c μ ≤ b μ + 1) ∧
      (∀ n : ℕ, ((D + 3) * u + 2) * ℓ + 1 ≤ n →
        Set.InjOn (latticeProj n) (R' : Set (Fin 3 → ℤ))) ∧
      (∀ n : ℕ, (D + 3) * u + 2 ≤ n → Set.InjOn (latticeProj n) (Bu : Set (Fin 3 → ℤ))) ∧
      (∀ n : ℕ, (D + 5) * u ≤ n → Set.InjOn (latticeProj n) (Bs : Set (Fin 3 → ℤ))) ∧
      (∀ z : Fin 3 → ℤ, latticeCoarse ℓ z ∈ Bu → z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R') ∧
      (∀ bt ∈ Bu, blockCenter ℓ bt ∈ R') ∧
      (∀ z : Fin 3 → ℤ, latticeCoarse (ℓ * u) z ∈ Yn → z ∈ R' ∧
        ∀ δ : Fin 3 → ℤ, (∀ μ, -2 ≤ δ μ ∧ δ μ ≤ 1) → latticeCoarse ℓ (z + δ) ∈ Bu) ∧
      (∀ z : Fin 3 → ℤ, ∀ y ∈ Yn, (∀ μ, |latticeCoarse u z μ - y μ| ≤ 1) → z ∈ Bs) := by
  have hℓ0 : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2 : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  have hu0 : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hul : (0 : ℤ) ≤ (u : ℤ) * ℓ := mul_nonneg hu0.le hℓ0.le
  obtain ⟨Yn, mY⟩ : ∃ Yn : Finset (Fin 3 → ℤ),
      ∀ c : Fin 3 → ℤ, c ∈ Yn ↔ ∀ μ, a μ - 1 ≤ c μ ∧ c μ ≤ b μ + 1 :=
    ⟨Fintype.piFinset fun μ : Fin 3 ↦ Finset.Icc (a μ - 1) (b μ + 1), fun c ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]⟩
  obtain ⟨R', mR⟩ : ∃ R' : Finset (Fin 3 → ℤ), ∀ z : Fin 3 → ℤ, z ∈ R' ↔
      ∀ μ, ((a μ - 1) * u - 1) * ℓ ≤ z μ ∧ z μ < ((b μ + 2) * u + 1) * ℓ + 1 :=
    ⟨Fintype.piFinset fun μ : Fin 3 ↦
      Finset.Ico (((a μ - 1) * u - 1) * ℓ) (((b μ + 2) * u + 1) * ℓ + 1), fun z ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_Ico]⟩
  obtain ⟨Bu, mU⟩ : ∃ Bu : Finset (Fin 3 → ℤ), ∀ c : Fin 3 → ℤ, c ∈ Bu ↔
      ∀ μ, (a μ - 1) * u - 1 ≤ c μ ∧ c μ < (b μ + 2) * u + 1 :=
    ⟨Fintype.piFinset fun μ : Fin 3 ↦ Finset.Ico ((a μ - 1) * u - 1) ((b μ + 2) * u + 1),
      fun c ↦ by simp only [Fintype.mem_piFinset, Finset.mem_Ico]⟩
  obtain ⟨Bs, mS⟩ : ∃ Bs : Finset (Fin 3 → ℤ), ∀ z : Fin 3 → ℤ, z ∈ Bs ↔
      ∀ μ, (a μ - 2) * u ≤ z μ ∧ z μ < (b μ + 3) * u :=
    ⟨Fintype.piFinset fun μ : Fin 3 ↦ Finset.Ico ((a μ - 2) * u) ((b μ + 3) * u),
      fun z ↦ by simp only [Fintype.mem_piFinset, Finset.mem_Ico]⟩
  -- the sites of the blocks of `B_u`
  have hblk : ∀ z : Fin 3 → ℤ, latticeCoarse ℓ z ∈ Bu ↔
      ∀ μ, ((a μ - 1) * u - 1) * ℓ ≤ z μ ∧ z μ < ((b μ + 2) * u + 1) * ℓ := fun z ↦ by
    rw [mU]
    refine forall_congr' fun μ ↦ ?_
    change (a μ - 1) * (u : ℤ) - 1 ≤ z μ / (ℓ : ℤ) ∧ z μ / (ℓ : ℤ) < (b μ + 2) * u + 1 ↔ _
    exact and_congr (Int.le_ediv_iff_mul_le hℓ0) (Int.ediv_lt_iff_lt_mul hℓ0)
  have hsingle : ∀ ν μ : Fin 3,
      (0 : ℤ) ≤ (Pi.single ν 1 : Fin 3 → ℤ) μ ∧ (Pi.single ν 1 : Fin 3 → ℤ) μ ≤ 1 := fun ν μ ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  -- the injectivities
  have h2 : ∀ n : ℕ, ((D + 3) * u + 2) * ℓ + 1 ≤ n →
      Set.InjOn (latticeProj n) (R' : Set (Fin 3 → ℤ)) := by
    intro n hn
    refine injOn_latticeProj_of_abs_sub_lt fun z hz z' hz' μ ↦ ?_
    have hw := Int.abs_sub_lt_width_of_mem_coordinateBox (x := z) (y := z')
      (a := fun μ : Fin 3 ↦ ((a μ - 1) * u - 1) * ℓ)
      (b := fun μ : Fin 3 ↦ ((b μ + 2) * u + 1) * ℓ + 1)
      ((mR z).1 (Finset.mem_coe.1 hz)) ((mR z').1 (Finset.mem_coe.1 hz')) μ
    have hw' : |z μ - z' μ| <
        ((b μ + 2) * (u : ℤ) + 1) * ℓ + 1 - ((a μ - 1) * u - 1) * ℓ := hw
    have h1 : (b μ - a μ) * ((u : ℤ) * ℓ) ≤ (D : ℤ) * ((u : ℤ) * ℓ) :=
      mul_le_mul_of_nonneg_right (hab μ) hul
    have hn' : (((D + 3) * u + 2) * ℓ + 1 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : ∀ n : ℕ, (D + 3) * u + 2 ≤ n →
      Set.InjOn (latticeProj n) (Bu : Set (Fin 3 → ℤ)) := by
    intro n hn
    refine injOn_latticeProj_of_abs_sub_lt fun z hz z' hz' μ ↦ ?_
    have hw := Int.abs_sub_lt_width_of_mem_coordinateBox (x := z) (y := z')
      (a := fun μ : Fin 3 ↦ (a μ - 1) * u - 1) (b := fun μ : Fin 3 ↦ (b μ + 2) * u + 1)
      ((mU z).1 (Finset.mem_coe.1 hz)) ((mU z').1 (Finset.mem_coe.1 hz')) μ
    have hw' : |z μ - z' μ| < (b μ + 2) * (u : ℤ) + 1 - ((a μ - 1) * u - 1) := hw
    have h1 : (b μ - a μ) * (u : ℤ) ≤ (D : ℤ) * u := mul_le_mul_of_nonneg_right (hab μ) hu0.le
    have hn' : ((D + 3) * u + 2 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  have h4 : ∀ n : ℕ, (D + 5) * u ≤ n → Set.InjOn (latticeProj n) (Bs : Set (Fin 3 → ℤ)) := by
    intro n hn
    refine injOn_latticeProj_of_abs_sub_lt fun z hz z' hz' μ ↦ ?_
    have hw := Int.abs_sub_lt_width_of_mem_coordinateBox (x := z) (y := z')
      (a := fun μ : Fin 3 ↦ (a μ - 2) * u) (b := fun μ : Fin 3 ↦ (b μ + 3) * u)
      ((mS z).1 (Finset.mem_coe.1 hz)) ((mS z').1 (Finset.mem_coe.1 hz')) μ
    have hw' : |z μ - z' μ| < (b μ + 3) * (u : ℤ) - (a μ - 2) * u := hw
    have h1 : (b μ - a μ) * (u : ℤ) ≤ (D : ℤ) * u := mul_le_mul_of_nonneg_right (hab μ) hu0.le
    have hn' : ((D + 5) * u : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  -- the sites of the blocks and their forward neighbours
  have h5 : ∀ z : Fin 3 → ℤ, latticeCoarse ℓ z ∈ Bu →
      z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R' := by
    intro z hz
    have hz' := (hblk z).1 hz
    refine ⟨(mR z).2 fun μ ↦ ⟨(hz' μ).1, by linarith [(hz' μ).2]⟩,
      fun ν ↦ (mR _).2 fun μ ↦ ?_⟩
    have h1 := hsingle ν μ
    rw [Pi.add_apply]
    exact ⟨by linarith [(hz' μ).1, h1.1], by linarith [(hz' μ).2, h1.2]⟩
  have h6 : ∀ bt ∈ Bu, blockCenter ℓ bt ∈ R' := fun bt hbt ↦
    (h5 (blockCenter ℓ bt) (by
      rw [latticeCoarse_blockCenter (by omega : 0 < ℓ)]
      exact hbt)).1
  -- the sites over the cubes of `Y_n`
  have h7 : ∀ z : Fin 3 → ℤ, latticeCoarse (ℓ * u) z ∈ Yn → z ∈ R' ∧
      ∀ δ : Fin 3 → ℤ, (∀ μ, -2 ≤ δ μ ∧ δ μ ≤ 1) → latticeCoarse ℓ (z + δ) ∈ Bu := by
    intro z hz
    have hs : (0 : ℤ) < (ℓ : ℤ) * u := mul_pos hℓ0 hu0
    have hc : ∀ μ, (a μ - 1) * ((ℓ : ℤ) * u) ≤ z μ ∧ z μ < (b μ + 2) * ((ℓ : ℤ) * u) :=
      fun μ ↦ by
        have h := (mY _).1 hz μ
        have h1 : a μ - 1 ≤ z μ / ((ℓ : ℤ) * u) := by
          have h' := h.1
          simpa only [latticeCoarse, Nat.cast_mul] using h'
        have h2 : z μ / ((ℓ : ℤ) * u) < b μ + 2 := by
          have h' := h.2
          simp only [latticeCoarse, Nat.cast_mul] at h'
          linarith
        exact ⟨(Int.le_ediv_iff_mul_le hs).1 h1, (Int.ediv_lt_iff_lt_mul hs).1 h2⟩
    refine ⟨(mR z).2 fun μ ↦ ?_, fun δ hδ ↦ (hblk _).2 fun μ ↦ ?_⟩
    · have h1 := hc μ
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1 := hc μ
      have h2 := hδ μ
      rw [Pi.add_apply]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  -- the unit sites over the cubes within one of `Y_n`
  have h8 : ∀ z : Fin 3 → ℤ, ∀ y ∈ Yn, (∀ μ, |latticeCoarse u z μ - y μ| ≤ 1) → z ∈ Bs := by
    intro z y hy hzy
    refine (mS z).2 fun μ ↦ ?_
    have h := (mY y).1 hy μ
    have h1 := abs_le.1 (hzy μ)
    have h2 : a μ - 2 ≤ z μ / (u : ℤ) := by
      have h' := h1.1
      simp only [latticeCoarse] at h'
      linarith [h.1]
    have h3 : z μ / (u : ℤ) < b μ + 3 := by
      have h' := h1.2
      simp only [latticeCoarse] at h'
      linarith [h.2]
    exact ⟨(Int.le_ediv_iff_mul_le hu0).1 h2, (Int.ediv_lt_iff_lt_mul hu0).1 h3⟩
  exact ⟨Yn, R', Bu, Bs, mY, h2, h3, h4, h5, h6, h7, h8⟩

/-- HYPOTHESIS, said first: `hD`, the coordinate spans of the set of cubes are at most `D` (for
a flat polymer, `D` is below the number of cubes per side by the margin, QED3.tex 31a47c5
l.13066–13068).
**The sets of the common lift of a nonempty finite set of cubes at a level `k ≥ 1`** (QED3.tex
31a47c5 prop:rgcov-common-lifts l.13070–13093, "Projection identifies all local indices and
incidences in `N(X̃)`"), in the form of the geometric hypotheses of the comparison of the local
calculus on two tori: for block side `ℓ ≥ 2` and `u` blocks per cube side there are an
admissible set `Y_n` containing the cubes within one of the set, of spans at most `D + 2`, and
sets `R'`, `B_u`, `B_s` such that the reductions are injective on them as soon as the moduli
exceed the box sides; the sites of the blocks of `B_u` lie in `R'` with their forward
neighbours, as do the block centres; every site `z` over a cube of `Y_n` lies in `R'`, its block
and the blocks of `z + g·t` and `z + g·t - e_ν` (`t` the wall translation, `g` a signed
permutation) lie in `B_u`; the unit sites over the cubes within one of `Y_n` lie in `B_s`.
Proof: `exists_commonLiftBoxes` at the corners of `exists_coordinateBounds`. -/
theorem exists_commonLiftSets_of_abs_sub_le {ℓ u : ℕ} (hℓ : 2 ≤ ℓ) (hu : 0 < u)
    {X : Finset (Fin 3 → ℤ)} (hX : X.Nonempty) {D : ℕ}
    (hD : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| ≤ (D : ℤ)) :
    ∃ Yn R' Bu Bs : Finset (Fin 3 → ℤ),
      (∀ c : Fin 3 → ℤ, (∃ y ∈ X, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn) ∧
      (∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ ≤ (D : ℤ) + 2) ∧
      (∀ n : ℕ, ((D + 3) * u + 2) * ℓ + 1 ≤ n →
        Set.InjOn (latticeProj n) (R' : Set (Fin 3 → ℤ))) ∧
      (∀ n : ℕ, (D + 3) * u + 2 ≤ n → Set.InjOn (latticeProj n) (Bu : Set (Fin 3 → ℤ))) ∧
      (∀ n : ℕ, (D + 5) * u ≤ n → Set.InjOn (latticeProj n) (Bs : Set (Fin 3 → ℤ))) ∧
      (∀ z : Fin 3 → ℤ, latticeCoarse ℓ z ∈ Bu → z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R') ∧
      (∀ bt ∈ Bu, blockCenter ℓ bt ∈ R') ∧
      (∀ z : Fin 3 → ℤ, latticeCoarse (ℓ * u) z ∈ Yn → z ∈ R' ∧ latticeCoarse ℓ z ∈ Bu ∧
        (∀ g : SignedPerm (Fin 3),
          latticeCoarse ℓ (z + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu) ∧
        ∀ (g : SignedPerm (Fin 3)) (ν : Fin 3), latticeCoarse ℓ
          (z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1) ∈ Bu) ∧
      (∀ z : Fin 3 → ℤ, ∀ y ∈ Yn, (∀ μ, |latticeCoarse u z μ - y μ| ≤ 1) → z ∈ Bs) := by
  obtain ⟨a, b, hab, hspan⟩ := exists_coordinateBounds hX
  have habD : ∀ μ, b μ - a μ ≤ (D : ℤ) := fun μ ↦ by
    obtain ⟨x, hx, y, hy, e⟩ := hspan μ
    rw [e]
    exact (le_abs_self _).trans (hD x hx y hy μ)
  obtain ⟨Yn, R', Bu, Bs, mY, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_commonLiftBoxes hℓ hu a b habD
  refine ⟨Yn, R', Bu, Bs, ?_, ?_, h2, h3, h4, h5, h6, ?_, h8⟩
  · rintro c ⟨y, hy, hcy⟩
    refine (mY c).2 fun μ ↦ ?_
    have h1 := abs_le.1 (hcy μ)
    have h9 := hab y hy μ
    exact ⟨by linarith [h1.1, h9.1], by linarith [h1.2, h9.2]⟩
  · intro y hy y' hy' μ
    have h1 := (mY y).1 hy μ
    have h9 := (mY y').1 hy' μ
    linarith [h1.2, h9.1, habD μ]
  · intro z hz
    obtain ⟨hzR, hδ⟩ := h7 z hz
    refine ⟨hzR, ?_, fun g ↦ hδ _ fun μ ↦ ?_, fun g ν ↦ ?_⟩
    · have h0 := hδ 0 fun μ ↦ ⟨by norm_num, by norm_num⟩
      rwa [add_zero] at h0
    · have h1 := smul_translationPart_wallReflection_last_apply_bounds g μ
      exact ⟨by linarith [h1.1], h1.2⟩
    · rw [add_sub_assoc]
      refine hδ _ fun μ ↦ ?_
      have h1 := smul_translationPart_wallReflection_last_apply_bounds g μ
      have h9 : (0 : ℤ) ≤ (Pi.single ν 1 : Fin 3 → ℤ) μ ∧
          (Pi.single ν 1 : Fin 3 → ℤ) μ ≤ 1 := by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      rw [Pi.sub_apply]
      exact ⟨by linarith [h1.1, h9.2], by linarith [h1.2, h9.1]⟩

end OddCover

end AbelianGauge
