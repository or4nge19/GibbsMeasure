/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSupported

/-!
# The chart of a comparison neighbourhood is the projection of the cover with a lift

QED3.tex 31a47c5 prop:rgcov-common-lifts (l.13070–13076): "Projection identifies all local
indices and incidences in `N(X̃)`", with the proof "Thus projection is injective. To lift an
index or incidence, place one support point in the chosen lift" (l.13084–13090). The two tori
`(ℤ/m)^ι` and `(ℤ/n)^ι`, `m ∣ n`, are reductions of the covering lattice `ℤ^ι`. On a set `U` of
the comparison neighbourhood `N(X̃)` of a box admissible at the side `m` (l.13063–13067), a map
`g` with `g (u mod m) = u mod n` carries the local objects of the smaller torus to the cover; it
is the cell map of a local comparison of the two tori. This file shows that this chart is the
inverse of the reduction `(ℤ/n)^ι → (ℤ/m)^ι` on the lifted region, and gives two clauses of such
a comparison at the level of fields and kernels:

* `IsAdmissibleComparisonBox.mono_side`: admissibility passes to a larger side;
* `exists_latticeChart`: the chart exists;
* `torusReduce_latticeChart`, `latticeChart_torusReduce`, `bijOn_latticeChart`: the chart is a
  bijection of the two lifted regions, inverse to the reduction;
* `eq_latticeChart_of_section`: a section of the reduction that lands in the lifted region is the
  chart there;
* `latticeChart_eq_add_iff`: displacements of size at most `2 d_U M` are preserved both ways;
* `indicator_image_indicator_comp_of_invOn`, `indicator_image_latticeChart_comp_torusReduce`:
  restriction to `Y` commutes with the transport of fields along a chart;
* `indicator_prod_image_of_invOn`: a kernel restricted to `g X × g X` is the transport of a
  kernel restricted to `X × X` whose entries agree with it along the chart;
* `exists_latticeChart_witness`: an admissible box and its chart at `m = 15`, `n = 45`.
-/

@[expose] public section

open Function

namespace AbelianGauge

variable {ι : Type*}

/-- **Admissibility passes to a larger side**: a box admissible at the side `m` is admissible at
every side `n ≥ m` (QED3.tex 31a47c5 l.13065–13066, `diam X̃ ≤ ℓ₁ - 14 d M`). -/
theorem IsAdmissibleComparisonBox.mono_side {m n dU Mc : ℕ} {a e : ι → ℤ} (hmn : m ≤ n)
    (hadm : IsAdmissibleComparisonBox m dU Mc a e) : IsAdmissibleComparisonBox n dU Mc a e := by
  intro μ
  have h1 := hadm μ
  have h2 : (m : ℤ) ≤ n := by exact_mod_cast hmn
  linarith

end AbelianGauge

namespace AbelianGauge.OddCover

section Transport

variable {α β R : Type*} [Zero R] {g : α → β} {p : β → α} {A : Set α} {B : Set β}

/-- **Restriction commutes with the transport along a chart** (the field form of a clause
`φ ∘ sub₁ Y = sub₂ (g Y) ∘ φ` of a local comparison; QED3.tex 31a47c5 l.13070–13072,
"Projection identifies all local indices and incidences"): let `g : α → β` and `p : β → α` be
inverse on `A` and `B` (`p (g x) = x` on `A`, `g (p y) = y` on `B`, `g` maps `A` into `B`), and
transport a field `f` on `α` to `1_B (f ∘ p)`. For `Y ⊆ A`, restricting the transported field to
`g Y` is transporting the restriction of `f` to `Y`. -/
theorem indicator_image_indicator_comp_of_invOn (hpg : ∀ x ∈ A, p (g x) = x)
    (hgp : ∀ y ∈ B, g (p y) = y) (hgA : ∀ x ∈ A, g x ∈ B) {Y : Set α} (hY : Y ⊆ A)
    (f : α → R) :
    (g '' Y).indicator (B.indicator (f ∘ p)) = B.indicator (Y.indicator f ∘ p) := by
  funext y
  by_cases hy : y ∈ B
  · by_cases hpy : p y ∈ Y
    · have hyY : y ∈ g '' Y := ⟨p y, hpy, hgp y hy⟩
      rw [Set.indicator_of_mem hyY, Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        Function.comp_apply, Function.comp_apply, Set.indicator_of_mem hpy]
    · have hyY : y ∉ g '' Y := by
        rintro ⟨x, hx, rfl⟩
        exact hpy (by rw [hpg x (hY hx)]; exact hx)
      rw [Set.indicator_of_notMem hyY, Set.indicator_of_mem hy, Function.comp_apply,
        Set.indicator_of_notMem hpy]
  · have hyY : y ∉ g '' Y := by
      rintro ⟨x, hx, rfl⟩
      exact hy (hgA x (hY hx))
    rw [Set.indicator_of_notMem hyY, Set.indicator_of_notMem hy]

/-- **A kernel restricted to `g X` is the transport of a kernel restricted to `X`** (the kernel
form of a clause `φ (I₁ X) = I₂ (g X)` of a local comparison; QED3.tex 31a47c5 l.13070–13072):
with `g`, `p` inverse on `A` and `B` as above, `X ⊆ A`, and kernels `O₁` on `α`, `O₂` on `β`
whose entries agree along the chart on `X` (`O₂ (g x) (g x') = O₁ x x'`), the restriction of
`O₂` to `g X × g X` is the restriction to `B × B` of the pullback along `p × p` of the restriction
of `O₁` to `X × X`. The entrywise agreement is a hypothesis here. -/
theorem indicator_prod_image_of_invOn (hpg : ∀ x ∈ A, p (g x) = x) (hgp : ∀ y ∈ B, g (p y) = y)
    (hgA : ∀ x ∈ A, g x ∈ B) {X : Set α} (hX : X ⊆ A) (O₁ : α → α → R) (O₂ : β → β → R)
    (hO : ∀ x ∈ X, ∀ x' ∈ X, O₂ (g x) (g x') = O₁ x x') :
    ((g '' X) ×ˢ (g '' X)).indicator (fun yy ↦ O₂ yy.1 yy.2) =
      (B ×ˢ B).indicator fun yy ↦
        (X ×ˢ X).indicator (fun xx ↦ O₁ xx.1 xx.2) (p yy.1, p yy.2) := by
  funext yy
  have hmem : ∀ y ∈ B, y ∈ g '' X ↔ p y ∈ X := fun y hy ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, hpg x (hX hx)]; exact hx, fun h ↦ ⟨p y, h, hgp y hy⟩⟩
  have hgB : ∀ y ∈ g '' X, y ∈ B := fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ hgA x (hX hx)
  by_cases hB : yy.1 ∈ B ∧ yy.2 ∈ B
  · rw [Set.indicator_of_mem (Set.mem_prod.2 hB)]
    by_cases hX' : p yy.1 ∈ X ∧ p yy.2 ∈ X
    · rw [Set.indicator_of_mem (Set.mem_prod.2 ⟨(hmem _ hB.1).2 hX'.1, (hmem _ hB.2).2 hX'.2⟩),
        Set.indicator_of_mem (Set.mem_prod.2 hX')]
      dsimp only
      rw [← hO _ hX'.1 _ hX'.2, hgp _ hB.1, hgp _ hB.2]
    · rw [Set.indicator_of_notMem (fun h ↦ hX' ⟨(hmem _ hB.1).1 (Set.mem_prod.1 h).1,
          (hmem _ hB.2).1 (Set.mem_prod.1 h).2⟩),
        Set.indicator_of_notMem (fun h ↦ hX' (Set.mem_prod.1 h))]
  · rw [Set.indicator_of_notMem (fun h ↦ hB ⟨hgB _ (Set.mem_prod.1 h).1,
        hgB _ (Set.mem_prod.1 h).2⟩), Set.indicator_of_notMem (fun h ↦ hB (Set.mem_prod.1 h))]

end Transport

section Chart

variable {ι : Type*} {m n dU Mc : ℕ} {a e : ι → ℤ} {U : Set (ι → ℤ)}
  {g : (ι → ZMod m) → ι → ZMod n}

/-- **The chart of a comparison neighbourhood exists** (QED3.tex 31a47c5 l.13084, "Thus
projection is injective"): on a set `U` of the neighbourhood `N(X̃)` of a box admissible at the
side `m` (l.13063–13067), there is a map `g` of `(ℤ/m)^ι` to `(ℤ/n)^ι` with
`g (u mod m) = u mod n` for `u ∈ U`. -/
theorem exists_latticeChart (hdU : 0 < dU) (hMc : 0 < Mc)
    (hadm : IsAdmissibleComparisonBox m dU Mc a e) (hU : U ⊆ comparisonNeighborhood a e dU Mc) :
    ∃ g : (ι → ZMod m) → ι → ZMod n, ∀ u ∈ U, g (latticeProj m u) = latticeProj n u := by
  classical
  have hinj : Set.InjOn (latticeProj m) U :=
    (intCast_injOn_comparisonNeighborhood hdU hMc hadm).mono hU
  exact ⟨fun x ↦ latticeProj n (Function.invFunOn (latticeProj m) U x),
    fun u hu ↦ congrArg (latticeProj n) (hinj.leftInvOn_invFunOn hu)⟩

/-- **The reduction undoes the chart** on the lifted region of the smaller torus. -/
theorem torusReduce_latticeChart (h : m ∣ n)
    (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) {x : ι → ZMod m}
    (hx : x ∈ latticeProj m '' U) : LatticeGauge.Abelian.torusReduce ι h (g x) = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [hg u hu, torusReduce_latticeProj]

/-- **The chart undoes the reduction** on the lifted region of the cover. -/
theorem latticeChart_torusReduce (h : m ∣ n)
    (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) {y : ι → ZMod n}
    (hy : y ∈ latticeProj n '' U) : g (LatticeGauge.Abelian.torusReduce ι h y) = y := by
  obtain ⟨u, hu, rfl⟩ := hy
  rw [torusReduce_latticeProj, hg u hu]

/-- **The chart is a bijection of the lifted regions** (QED3.tex 31a47c5 l.13070–13072): it maps
the reduction of `U` on the smaller torus bijectively onto its reduction on the cover, and is
injective there (the injectivity of the cell map of a local comparison). -/
theorem bijOn_latticeChart (h : m ∣ n) (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) :
    Set.BijOn g (latticeProj m '' U) (latticeProj n '' U) := by
  have hl : Set.LeftInvOn (LatticeGauge.Abelian.torusReduce ι h) g (latticeProj m '' U) := by
    intro x hx
    exact torusReduce_latticeChart h hg hx
  refine ⟨?_, hl.injOn, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, (hg u hu).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨latticeProj m u, ⟨u, hu, rfl⟩, hg u hu⟩

/-- **A section of the reduction that lands in the lifted region is the chart there** (the
projection with a lift and the chart agree; QED3.tex 31a47c5 l.13084–13087, "place one support
point in the chosen lift … a different period would contradict this separation"). -/
theorem eq_latticeChart_of_section (h : m ∣ n)
    (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) {σ : (ι → ZMod m) → ι → ZMod n}
    {x : ι → ZMod m} (hσ : LatticeGauge.Abelian.torusReduce ι h (σ x) = x)
    (hσU : σ x ∈ latticeProj n '' U) : σ x = g x := by
  calc σ x = g (LatticeGauge.Abelian.torusReduce ι h (σ x)) :=
        (latticeChart_torusReduce h hg hσU).symm
    _ = g x := by rw [hσ]

/-- **The chart preserves short displacements in both directions** (QED3.tex 31a47c5
l.13084–13090: "All relevant incidences have diameter at most `4LM < 2dM`"): for points of the
lifted region and a displacement `v` with `|v_μ| ≤ 2 d_U M`, `x' = x + v` on the smaller torus iff
`g x' = g x + v` on the cover; nearest neighbours (`v = e_μ`) are the case of the cube graphs. -/
theorem latticeChart_eq_add_iff [NeZero n] (h : m ∣ n)
    (hadm : IsAdmissibleComparisonBox m dU Mc a e) (hU : U ⊆ comparisonNeighborhood a e dU Mc)
    (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) {x x' : ι → ZMod m}
    (hx : x ∈ latticeProj m '' U) (hx' : x' ∈ latticeProj m '' U) {v : ι → ℤ}
    (hv : ∀ μ, |v μ| ≤ 2 * dU * Mc) :
    x' = x + latticeProj m v ↔ g x' = g x + latticeProj n v := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨u', hu', rfl⟩ := hx'
  have hmn : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) h
  rw [hg u hu, hg u' hu', ← eq_add_iff_latticeProj_eq_add hadm (hU hu) (hU hu') hv,
    ← eq_add_iff_latticeProj_eq_add (hadm.mono_side hmn) (hU hu) (hU hu') hv]

/-- **Restriction commutes with the transport of fields along the chart** (the field form of a
clause `φ ∘ sub₁ Y = sub₂ (g Y) ∘ φ`, with `φ f = 1_{p U} (f ∘ π)`, `π` the reduction of the
tori; QED3.tex 31a47c5 l.13070–13072): for `Y` in the lifted region of the smaller torus. -/
theorem indicator_image_latticeChart_comp_torusReduce {R : Type*} [Zero R] (h : m ∣ n)
    (hg : ∀ u ∈ U, g (latticeProj m u) = latticeProj n u) {Y : Set (ι → ZMod m)}
    (hY : Y ⊆ latticeProj m '' U) (f : (ι → ZMod m) → R) :
    (g '' Y).indicator
        ((latticeProj n '' U).indicator (f ∘ LatticeGauge.Abelian.torusReduce ι h)) =
      (latticeProj n '' U).indicator (Y.indicator f ∘ LatticeGauge.Abelian.torusReduce ι h) :=
  indicator_image_indicator_comp_of_invOn (fun _ hx ↦ torusReduce_latticeChart h hg hx)
    (fun _ hy ↦ latticeChart_torusReduce h hg hy) (fun _ hx ↦ (bijOn_latticeChart h hg).mapsTo hx)
    hY f

/-- **Witness: an admissible box and its chart** (QED3.tex 31a47c5 l.13063–13067, l.13070): on
`ℤ^3` the box `[0, 1)^3` is admissible at the side `15` with `d_U = M = 1`, its neighbourhood
`[-6, 7)^3` reduces onto a nonempty set of `(ℤ/15)^3`, and a chart to `(ℤ/45)^3` exists, maps
it bijectively onto the reduction on the cover and is undone by the reduction. It does NOT show:
any kernel identity, the entrywise agreement premise of `indicator_prod_image_of_invOn` at any
datum, charts of links or of fluctuation indices, or the print's sizes `ℓ₁ > (31L+16)M`. -/
theorem exists_latticeChart_witness :
    IsAdmissibleComparisonBox 15 1 1 (0 : Fin 3 → ℤ) (fun _ ↦ 1) ∧
      (latticeProj 15 '' comparisonNeighborhood (0 : Fin 3 → ℤ) (fun _ ↦ 1) 1 1).Nonempty ∧
      ∃ g : (Fin 3 → ZMod 15) → Fin 3 → ZMod 45,
        Set.BijOn g (latticeProj 15 '' comparisonNeighborhood (0 : Fin 3 → ℤ) (fun _ ↦ 1) 1 1)
          (latticeProj 45 '' comparisonNeighborhood (0 : Fin 3 → ℤ) (fun _ ↦ 1) 1 1) ∧
        ∀ x ∈ latticeProj 15 '' comparisonNeighborhood (0 : Fin 3 → ℤ) (fun _ ↦ 1) 1 1,
          LatticeGauge.Abelian.torusReduce (Fin 3) (by norm_num : 15 ∣ 45) (g x) = x := by
  have hadm : IsAdmissibleComparisonBox 15 1 1 (0 : Fin 3 → ℤ) (fun _ ↦ 1) := fun μ ↦ by
    norm_num
  obtain ⟨g, hg⟩ := exists_latticeChart (n := 45) one_pos one_pos hadm subset_rfl
  refine ⟨hadm, ⟨_, 0, ?_, rfl⟩, g, bijOn_latticeChart (by norm_num) hg,
    fun x hx ↦ torusReduce_latticeChart (by norm_num) hg hx⟩
  norm_num [comparisonNeighborhood, Int.thickenedCoordinateBox, Int.coordinateBox]

end Chart

end AbelianGauge.OddCover
