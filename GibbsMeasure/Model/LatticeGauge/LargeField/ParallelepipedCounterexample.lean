/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.History

/-!
# The domain `Z_k″ = (Ω^{∼5}_{k₀+1})ᶜ ∩ Z` of CMP 122 (1.10) need not be a parallelepiped

T. Bałaban, CMP 122 (1989) 175, p. 192: "The new large field region `Z_k″` is given by (1.10),
i.e., `Z_k″ = (Ω^{-5}_{k₀+1})ᶜ ∩ Z`, hence it is a union of `M`-cubes, by the definition of the
index `k₀`, and it is a rectangular parallelepiped" (also p. 178, "for such a component all the
regions connected with the last `N` steps are rectangular parallelepipeds", and p. 180, "all
components of the domains `Z_j″` are also rectangular parallelepipeds"). The construction rule
(CMP 119 p. 251 after (1.20), p. 269 after (3.20)) boxes the components of the large-field
regions `Z_t = Λ_tᶜ`, not the complements `Ω_tᶜ` of the small-field domains. Inside a component
of the class (i)–(ii) of CMP 122 p. 178, `Ω_tᶜ` contains the enlargement `Ŷ̃⁸` of the cubes
meeting the regions of the previous step; when two components of `Z_{t-1}` (boxes, disjoint)
merge into one component of `Z_t`, `Ŷ̃⁸` is the union of two overlapping boxes, offset in two
directions, and so is its erosion. Neither the tail of (ii), nor the whole-component condition,
nor the absence of any action prevents this.

The OCR prints the superscripts as `-5`, `-4`; the set is the erosion `Z ∩ E₅(Ωᶜ)` of
`preparedDomains` (`coe_sdiff_preparedDomains_eq`, [CA] I:53737–53744: `Ω^{∼5}` enlarges `Ω`),
the reading in which `Λ = (Ω^{∼4}_{k₀+1})ᶜ ∩ Z` is one layer larger than `Z_k″` ((1.73)) and
`Z″_{k₀+1} = (Ω^{∼7}_{k₀+1})ᶜ ∩ Z ⊆ Z_k″` ((1.10)). `E₅` is `cubeInterior 5`.

* `not_forall_regionBox_cubeInterior_smallFieldComplement_inter_subset`: on the torus `(ℤ/128)⁴`
  with the identity tower of cells and waiting depth `1`, a history with no action at any level
  creates two cells at level `1`; at level `2` the component `C ∋ 0` of `Z_2` accepts the action,
  and `E₅(Ω_2ᶜ) ∩ C` misses a cell of its box. So the claim fails on the hypotheses of the
  carrier's class (i)–(ii) with its tail.
* `not_forall_regionBox_cubeInterior_smallFieldComplement_inter_subset_largeFieldRegion`: the
  single-hull repair (`Z_t″ :=` the parallelepiped hull of `E₅(Ω_tᶜ) ∩ X`) fails. The scale
  `t - 1` variables live on `Z_t` ((1.72)), so `Z_t″ ⊆ Z_t` is forced; on `(ℤ/128)⁴` with waiting
  depth `2`, `j = 3`, `t = 2`, the level-`2` cells of `C` meet two components of `Z_2`, and the
  box of `E₅(Ω_2ᶜ) ∩ C`, hence every parallelepiped containing it (`regionBox_subset_pi`), leaves
  `Z_2`. The components of `Z_t` inside `X` are boxes
  (`AcceptsAction.regionComponent_eq_regionBox_of_subset`); a hull per component (a forest of
  boxes) is the remaining repair, not formalized here.
* scope: the witnesses are at the generality of `History` (any tower of cells, any waiting depth).
  The same merge occurs on the physical towers of block factor `L ≥ 2` at every waiting depth,
  with `k₀ + 1 < k`; that instance is not formalized here (Divergences row m16-par). The set is
  taken at the cells of the history; it is `Z ∖ preparedDomains` of the domain sequence of the
  sites whose cells miss `Ω_tᶜ` when the cells are the cubes; that bridge is not formalized here.
* host lemmas: `regionComponent_union_subset_left`, `boxing_union_eq_self` (two separated
  box-closed sets are not changed by the boxing), `regionBox_subset_pi`,
  `boxing_subset_of_regionBox_subset` (the boxing of a part of a box-closed set stays in it),
  `cubeNbhd_singleton_subset_cubeNbhd_singleton`, `fitsIn_cubeNbhd_singleton`,
  `torusCast_mem_cubeNbhd_singleton_iff`, `torusCast_mem_cubeInterior_iff`.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

section Host

variable {ι : Type*} {N : ℕ}

/-- **A component of a union of two separated sets lies in the part of its cell**: if no cell of
`P` touches a cell of `Q`, the component of `x ∈ P` in `P ∪ Q` lies in `P`. -/
theorem regionComponent_union_subset_left {P Q : Set (ι → ZMod N)}
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, ¬ CellsTouch a b) {x : ι → ZMod N} (hx : x ∈ P) :
    regionComponent (P ∪ Q) x ⊆ P := by
  rintro y ⟨-, hc⟩
  induction hc with
  | refl => exact hx
  | tail _ hbc ih => exact hbc.2.1.resolve_right fun hc ↦ hPQ _ ih _ hc hbc.2.2

/-- **Two separated box-closed sets are not changed by the boxing**: if `A` and `B` contain their
boxes and no cell of `A` touches a cell of `B`, each component of `A ∪ B` lies in `A` or in `B`,
and the stabilised boxing of `A ∪ B` is `A ∪ B`. -/
theorem boxing_union_eq_self {s : ℕ} {A B : Set (ι → ZMod N)} (hA : regionBox A ⊆ A)
    (hB : regionBox B ⊆ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ CellsTouch a b) :
    boxing s (A ∪ B) = A ∪ B := by
  have key : ∀ {P Q : Set (ι → ZMod N)}, (∀ a ∈ P, ∀ b ∈ Q, ¬ CellsTouch a b) →
      ∀ x ∈ P, regionComponent (P ∪ Q) x ⊆ P := fun hPQ _ hx ↦
    regionComponent_union_subset_left hPQ hx
  have hBA : ∀ b ∈ B, ∀ a ∈ A, ¬ CellsTouch b a := fun b hb a ha h ↦ hAB a ha b hb h.symm
  have hstep : boxStep s (A ∪ B) = A ∪ B := by
    refine (union_subset le_rfl (iUnion₂_subset fun x hx ↦ iUnion_subset fun _ ↦ ?_)).antisymm
      (subset_boxStep s _)
    rcases hx with hx | hx
    · exact (regionBox_mono (key hAB x hx)).trans (hA.trans subset_union_left)
    · have hBx := key hBA x hx
      rw [union_comm B A] at hBx
      exact (regionBox_mono hBx).trans (hB.trans subset_union_right)
  exact Function.iterate_fixed hstep _

/-- **The boxing of a part of a box-closed set stays in it**: if `X ⊆ Y` and `Y` contains its
box, every boxing step, hence the stabilised boxing of `X`, lies in `Y`. -/
theorem boxing_subset_of_regionBox_subset {s : ℕ} {X Y : Set (ι → ZMod N)} (hXY : X ⊆ Y)
    (hY : regionBox Y ⊆ Y) : boxing s X ⊆ Y := by
  have step : ∀ Z ⊆ Y, boxStep s Z ⊆ Y := fun Z hZ ↦ union_subset hZ
    (iUnion₂_subset fun x _ ↦ iUnion_subset fun _ ↦
      (regionBox_mono ((regionComponent_subset Z x).trans hZ)).trans hY)
  suffices ∀ n, (boxStep s)^[n] X ⊆ Y from this _
  intro n
  induction n with
  | zero => exact hXY
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

/-- **Enlargements of cells are nested** when the centres are close: `□̃^r ⊆ □′̃^R` if
`□′ = □ + e` with `|e| + r ≤ R` in every coordinate. -/
theorem cubeNbhd_singleton_subset_cubeNbhd_singleton {r R : ℕ} {c d : ι → ZMod N} (e : ι → ℤ)
    (he : d = c + fun ν ↦ (e ν : ZMod N)) (h : ∀ ν, |e ν| + r ≤ R) :
    cubeNbhd r {c} ⊆ cubeNbhd R {d} := by
  rintro x ⟨t, ht, hx⟩
  refine ⟨t + e, fun ν ↦ (abs_add_le _ _).trans ?_, ?_⟩
  · have h₁ := ht ν
    have h₂ := h ν
    linarith
  · rw [mem_singleton_iff] at hx ⊢
    rw [he, ← hx]
    funext ν
    simp [add_assoc]

/-- **The `r`-cell enlargement of a cell fits in `s` cells** when `2 r < s` and `2 r < N`. -/
theorem fitsIn_cubeNbhd_singleton [NeZero N] {r s : ℕ} (hrs : 2 * r < s) (hrN : 2 * r < N)
    (c : ι → ZMod N) : FitsIn s (cubeNbhd r {c}) := by
  refine ⟨c - fun _ : ι ↦ (r : ZMod N), fun x ⟨t, ht, hx⟩ ν ↦ ?_⟩
  rw [mem_singleton_iff] at hx
  have e : x ν - (c - fun _ : ι ↦ (r : ZMod N)) ν = (((r : ℤ) - t ν : ℤ) : ZMod N) := by
    rw [← hx]
    push_cast
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e]
  have hv := ZMod.val_intCast (n := N) ((r : ℤ) - t ν)
  have := abs_le.1 (ht ν)
  have hlt : ((((r : ℤ) - t ν : ℤ) : ZMod N).val : ℤ) < s := by
    rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  exact_mod_cast hlt

/-- **Membership in the enlargement of a cell, in integer coordinates**: `torusCast v ∈ □̃^r` for
`□ = torusCast w` iff `v + t ≡ w (mod N)` coordinatewise for an integer `t`, `|t| ≤ r`. -/
theorem torusCast_mem_cubeNbhd_singleton_iff {r : ℕ} {v w : ι → ℤ} :
    ZMod.torusCast N v ∈ cubeNbhd r {ZMod.torusCast N w} ↔
      ∃ t : ι → ℤ, (∀ ν, |t ν| ≤ r) ∧ ∀ ν, (v ν + t ν) % N = w ν % N := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [mem_singleton_iff, funext_iff]
  refine forall_congr' fun ν ↦ ?_
  rw [← ZMod.intCast_eq_intCast_iff']
  simp

/-- **Membership in the `r`-layer interior, in integer coordinates**: `torusCast v ∈ X^{∼-r}`
(`cubeInterior r X`) iff `torusCast (v + t) ∈ X` for every integer `t`, `|t| ≤ r`. -/
theorem torusCast_mem_cubeInterior_iff {r : ℕ} {v : ι → ℤ} {X : Set (ι → ZMod N)} :
    ZMod.torusCast N v ∈ cubeInterior r X ↔
      ∀ t : ι → ℤ, (∀ ν, |t ν| ≤ r) → ZMod.torusCast N (v + t) ∈ X := by
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [map_add]
  rfl

/-- **A rectangular parallelepiped containing a set contains its box**: `regionBox S ⊆ P` for
every product set `P = Π_ν P_ν ⊇ S`. -/
theorem regionBox_subset_pi {S : Set (ι → ZMod N)} {P : ι → Set (ZMod N)}
    (hS : S ⊆ univ.pi P) : regionBox S ⊆ univ.pi P := fun x hx ν _ ↦ by
  obtain ⟨c, hc, hcx⟩ := hx ν
  exact hcx ▸ hS hc ν trivial

end Host

namespace ParallelepipedCounterexample

/-- **The identity tower of cells** on `(ℤ/128)⁴`: every level is the torus itself. -/
abbrev cells : ℕ → (Fin 4 → ZMod 128) → Fin 4 → ZMod 128 := fun _ ↦ id

/-- **The quiet histories of the counterexamples**: at level `1` the hull `P′` is the two cells
`0` and `w`; there is no other hull and no tested cube, every run stops at stage `0`, and no
component is acted upon at any level. -/
def history (w : Fin 4 → ℤ) (j : ℕ) : HistoryStep (Fin 4 → ZMod 128) where
  hullP := if j = 1 then {ZMod.torusCast 128 0, ZMod.torusCast 128 w} else ∅
  hullQ := ∅
  hullR := ∅
  tested _ := ∅
  stop := 0
  acted := ∅
  residual := id

/-- **Enlargements of `0` and of a far cell are separated**: no cell of `0̃ʳ` touches a cell of
`w̃ʳ` when the first coordinates differ by `w₀ ± 2r ∉ {-1, 0, 1} (mod 128)`. -/
theorem not_cellsTouch {r : ℕ} {w : Fin 4 → ℤ} (hw : 2 * r + 1 < w 0) (hw' : w 0 + 2 * r + 1 < 128)
    {a b : Fin 4 → ZMod 128} (ha : a ∈ cubeNbhd r {ZMod.torusCast 128 0})
    (hb : b ∈ cubeNbhd r {ZMod.torusCast 128 w}) : ¬ CellsTouch a b := by
  obtain ⟨t, ht, ha⟩ := ha
  obtain ⟨t', ht', hb⟩ := hb
  intro hab
  have ha0 := congrFun (mem_singleton_iff.1 ha) 0
  have hb0 := congrFun (mem_singleton_iff.1 hb) 0
  simp only [Pi.add_apply, ZMod.torusCast_apply, Pi.zero_apply] at ha0 hb0
  have key : b 0 - a 0 = ((w 0 - t' 0 + t 0 : ℤ) : ZMod 128) := by
    push_cast at ha0 hb0 ⊢
    linear_combination hb0 - ha0
  have h₁ := abs_le.1 (ht 0)
  have h₂ := abs_le.1 (ht' 0)
  rcases hab 0 with e | e | e
  · exact absurd ((ZMod.intCast_eq_intCast_iff' (w 0 - t' 0 + t 0) (-1) 128).1
      (by rw [← key, e]; simp)) (by omega)
  · exact absurd ((ZMod.intCast_eq_intCast_iff' (w 0 - t' 0 + t 0) 0 128).1
      (by rw [← key, e]; simp)) (by omega)
  · exact absurd ((ZMod.intCast_eq_intCast_iff' (w 0 - t' 0 + t 0) 1 128).1
      (by rw [← key, e]; simp)) (by omega)

/-- **The large-field region of level `1`** is the two separated boxes `0̃⁶ ∪ w̃⁶`:
`Ω_1ᶜ = P′̃⁴`, its two-layer enlargement, unchanged by the boxing. -/
theorem largeFieldRegion_one {w : Fin 4 → ℤ} (hw : 13 < w 0) (hw' : w 0 + 13 < 128) :
    largeFieldRegion cells (history w) 1 =
      cubeNbhd 6 {ZMod.torusCast 128 0} ∪ cubeNbhd 6 {ZMod.torusCast 128 w} := by
  have e : largeFieldRegion cells (history w) 1 =
      boxing 100 (cubeNbhd 2 (cubeNbhd 2 ∅ ∪ cubeNbhd 4
        ({ZMod.torusCast 128 0} ∪ {ZMod.torusCast 128 w}) ∪
          cubeNbhd 8 (id '' (id ⁻¹' ∅))) ∪ cubeNbhd 1 ∅) := by
    rw [← insert_eq]
    rfl
  rw [e, preimage_id, image_empty, cubeNbhd_empty, cubeNbhd_empty, cubeNbhd_empty, union_empty,
    empty_union, union_empty, cubeNbhd_union, cubeNbhd_union, cubeNbhd_cubeNbhd,
    cubeNbhd_cubeNbhd]
  exact boxing_union_eq_self (regionBox_cubeNbhd_singleton_subset _ _)
    (regionBox_cubeNbhd_singleton_subset _ _) fun a ha b hb ↦
      not_cellsTouch (r := 6) (by omega) (by omega) ha hb

/-- **The small-field complement of level `2`** is `Ŷ̃⁸` for the cells `Ŷ` of the region of
level `1`: the union `0̃¹⁴ ∪ w̃¹⁴` of two boxes. -/
theorem smallFieldComplement_two {w : Fin 4 → ℤ} (hw : 13 < w 0) (hw' : w 0 + 13 < 128) :
    smallFieldComplement cells (history w) 2 =
      cubeNbhd 14 {ZMod.torusCast 128 0} ∪ cubeNbhd 14 {ZMod.torusCast 128 w} := by
  have hpost : postRegion cells (history w) 1 = largeFieldRegion cells (history w) 1 :=
    (postRegion_succ cells (history w) 0).trans
      (HistoryStep.afterActions_of_acted_eq_empty _ _ rfl)
  have e : smallFieldComplement cells (history w) 2 =
      cubeNbhd 2 ∅ ∪ cubeNbhd 4 ∅ ∪ cubeNbhd 8 (id '' (id ⁻¹' postRegion cells (history w) 1)) :=
    rfl
  rw [e, hpost, largeFieldRegion_one hw hw', preimage_id, image_id, cubeNbhd_empty,
    cubeNbhd_empty, union_empty, empty_union, cubeNbhd_union, cubeNbhd_cubeNbhd,
    cubeNbhd_cubeNbhd]

/-- **The large-field region of level `2` as a boxing**: `Z_2 = M((Ω_2ᶜ)̃²)`, the boxing of
`0̃¹⁶ ∪ w̃¹⁶`. -/
theorem largeFieldRegion_two {w : Fin 4 → ℤ} (hw : 13 < w 0) (hw' : w 0 + 13 < 128) :
    largeFieldRegion cells (history w) 2 = boxing 100
      (cubeNbhd 16 {ZMod.torusCast 128 0} ∪ cubeNbhd 16 {ZMod.torusCast 128 w}) := by
  have e : largeFieldRegion cells (history w) 2 =
      boxing 100 (cubeNbhd 2 (smallFieldComplement cells (history w) 2) ∪ cubeNbhd 1 ∅) :=
    rfl
  rw [e, smallFieldComplement_two hw hw', cubeNbhd_empty, union_empty, cubeNbhd_union,
    cubeNbhd_cubeNbhd, cubeNbhd_cubeNbhd]

/-- **The region of level `2` lies in a box of side `47`**: `Z_2 ⊆ (7, 3, 0, 0)̃²³`. -/
theorem largeFieldRegion_two_subset :
    largeFieldRegion cells (history ![14, 5, 0, 0]) 2 ⊆
      cubeNbhd 23 {ZMod.torusCast 128 ![7, 3, 0, 0]} := by
  rw [largeFieldRegion_two (w := ![14, 5, 0, 0]) (by simp) (by simp)]
  refine boxing_subset_of_regionBox_subset (union_subset ?_ ?_)
    (regionBox_cubeNbhd_singleton_subset _ _)
  · refine cubeNbhd_singleton_subset_cubeNbhd_singleton ![7, 3, 0, 0] ?_ fun ν ↦ ?_
    · funext ν
      simp
    · fin_cases ν <;> simp
  · refine cubeNbhd_singleton_subset_cubeNbhd_singleton ![-7, -2, 0, 0] ?_ fun ν ↦ ?_
    · funext ν
      fin_cases ν <;> simp <;> norm_num
    · fin_cases ν <;> simp

/-- **Cells near a centre are chained to it inside `Z_2`**: for the centre `c = 0` or
`c = (14, 5, 0, 0)` and `|t| ≤ 16`, the cells `c` and `c + t` are joined by a chain in `Z_2`. -/
theorem chainIn_largeFieldRegion_two {v : Fin 4 → ℤ} (hv : v = 0 ∨ v = ![14, 5, 0, 0])
    {t : Fin 4 → ℤ} (ht : ∀ ν, |t ν| ≤ 16) :
    ChainIn (largeFieldRegion cells (history ![14, 5, 0, 0]) 2) (ZMod.torusCast 128 v)
      (ZMod.torusCast 128 (v + t)) := by
  have hsub : cubeNbhd 16 {ZMod.torusCast 128 v} ⊆
      largeFieldRegion cells (history ![14, 5, 0, 0]) 2 := by
    rw [largeFieldRegion_two (w := ![14, 5, 0, 0]) (by simp) (by simp)]
    refine Subset.trans ?_ (subset_boxing _ _)
    rcases hv with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have := chainIn_add_of_forall_mem (X := largeFieldRegion cells (history ![14, 5, 0, 0]) 2)
    (r := 16)
    (y := ZMod.torusCast 128 v) ht fun s hs ↦ hsub ⟨-s, fun ν ↦ by simpa using hs ν, by
      rw [mem_singleton_iff]
      funext ν
      simp⟩
  rwa [map_add]

/-- **The component of `0` in `Z_2` accepts the action** at level `2` with waiting depth `1`:
it fits in `100` cells (it lies in `(7, 3, 0, 0)̃²³`), no large-field region is created at level
`2`, and the tail of (ii) is empty. -/
theorem acceptsAction :
    AcceptsAction cells (history ![14, 5, 0, 0]) (fun _ ↦ 1) 2
      (regionComponent (largeFieldRegion cells (history ![14, 5, 0, 0]) 2)
        (ZMod.torusCast 128 0)) := by
  have h0 : ZMod.torusCast 128 0 ∈ largeFieldRegion cells (history ![14, 5, 0, 0]) 2 := by
    rw [largeFieldRegion_two (w := ![14, 5, 0, 0]) (by simp) (by simp)]
    exact subset_boxing _ _ (Or.inl (subset_cubeNbhd _ _ rfl))
  refine ⟨⟨_, h0, rfl⟩, ?_, by norm_num, fun t ht ht' ↦ ?_,
    fun t ht ht' ↦ absurd ht' (by beta_reduce at ht; omega)⟩
  · obtain ⟨y, hy⟩ := fitsIn_cubeNbhd_singleton (r := 23) (s := 100) (by norm_num) (by norm_num)
      (ZMod.torusCast 128 ![7, 3, 0, 0] : Fin 4 → ZMod 128)
    exact ⟨y, fun c hc ↦ hy c (largeFieldRegion_two_subset (regionComponent_subset _ _ hc))⟩
  · obtain rfl : t = 2 := by
      beta_reduce at ht
      omega
    have hc : creationRegion (history ![14, 5, 0, 0]) 2 = ∅ := by
      rw [creationRegion_eq]
      simp [history]
    rw [hc, preimage_empty]
    exact disjoint_empty _

/-- **The parallelepiped claim of CMP 122 (1.10) fails on the class (i)–(ii)** (p. 192: "`Z_k″ =
(Ω^{-5}_{k₀+1})ᶜ ∩ Z` … is a rectangular parallelepiped"; p. 178: "for such a component all the
regions connected with the last `N` steps are rectangular parallelepipeds"), in the erosion
reading of `preparedDomains` (`Z″ = Z ∩ E₅(Ωᶜ)`, `coe_sdiff_preparedDomains_eq`; here the cells
are the cubes). It is not true that for every tower of cells, every admissible history with no
action at any level (so the whole-component condition holds at every level), every component
`C` of `Z_j` accepting the action (conditions (i), (ii) and the tail of (ii)) and every level `t`
of the waiting window, the set `E₅(Ω_tᶜ) ∩ C` of cells of level `t` contains its box. On
`(ℤ/128)⁴` with the identity tower, waiting depth `1`, `j = t = 2` and `C ∋ 0`:
`Ω_2ᶜ = 0̃¹⁴ ∪ (14, 5, 0, 0)̃¹⁴`, `E₅(Ω_2ᶜ)` contains `(23, 5, 0, 0)` and `(0, -9, 0, 0)` of
`C`, but not `(23, -9, 0, 0)` (`(28, -14, 0, 0) ∉ Ω_2ᶜ`). A rectangular parallelepiped contains
its box, so `E₅(Ω_2ᶜ) ∩ C` is none. -/
theorem not_forall_regionBox_cubeInterior_smallFieldComplement_inter_subset :
    ¬ ∀ (cell : ℕ → (Fin 4 → ZMod 128) → Fin 4 → ZMod 128)
        (h : ℕ → HistoryStep (Fin 4 → ZMod 128)) (N j t : ℕ) (C : Set (Fin 4 → ZMod 128)),
        (∀ i, (h i).acted = ∅) → IsCellTower cell j →
        IsAdmissibleHistory cell h (fun _ ↦ N) j → AcceptsAction cell h (fun _ ↦ N) j C →
        j - N < t → t ≤ j →
        regionBox (cubeInterior 5 (smallFieldComplement cell h t) ∩ cell t '' (cell j ⁻¹' C)) ⊆
          cubeInterior 5 (smallFieldComplement cell h t) ∩ cell t '' (cell j ⁻¹' C) := by
  intro H
  set C :=
    regionComponent (largeFieldRegion cells (history ![14, 5, 0, 0]) 2) (ZMod.torusCast 128 0)
  have key := H cells (history ![14, 5, 0, 0]) 1 2 2 C (fun _ ↦ rfl)
    (fun _ _ _ _ ↦ CellRefines.refl _)
    (isAdmissibleHistory_of_quiet cells (history ![14, 5, 0, 0]) _ 2 fun _ ↦ ⟨rfl, rfl, rfl⟩)
    acceptsAction
    (by norm_num) le_rfl
  have hS : cells 2 '' (cells 2 ⁻¹' C) = C := by
    change id '' (id ⁻¹' C) = C
    rw [preimage_id, image_id]
  rw [hS, smallFieldComplement_two (w := ![14, 5, 0, 0]) (by simp) (by simp)] at key
  have h0 : ZMod.torusCast 128 0 ∈ largeFieldRegion cells (history ![14, 5, 0, 0]) 2 := by
    rw [largeFieldRegion_two (w := ![14, 5, 0, 0]) (by simp) (by simp)]
    exact subset_boxing _ _ (Or.inl (subset_cubeNbhd _ _ rfl))
  have c₁ := chainIn_largeFieldRegion_two (Or.inl rfl) (t := ![0, -9, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  have c₂ := chainIn_largeFieldRegion_two (Or.inl rfl) (t := ![14, 5, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  have c₃ := chainIn_largeFieldRegion_two (Or.inr rfl) (t := ![9, 0, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  rw [zero_add] at c₁ c₂
  have e : (![14, 5, 0, 0] + ![9, 0, 0, 0] : Fin 4 → ℤ) = ![23, 5, 0, 0] := by
    ext ν
    fin_cases ν <;> simp
  rw [e] at c₃
  have c₄ : ChainIn (largeFieldRegion cells (history ![14, 5, 0, 0]) 2) (ZMod.torusCast 128 0)
      (ZMod.torusCast 128 ![23, 5, 0, 0]) := c₂.trans c₃
  have hw₁ : ZMod.torusCast 128 ![0, -9, 0, 0] ∈ cubeInterior 5
      (cubeNbhd 14 {ZMod.torusCast 128 0} ∪ cubeNbhd 14 {ZMod.torusCast 128 ![14, 5, 0, 0]}) ∩
        C := by
    have hb : ∀ ν, |(![0, -9, 0, 0] : Fin 4 → ℤ) ν| ≤ 9 := fun ν ↦ by fin_cases ν <;> norm_num
    refine ⟨torusCast_mem_cubeInterior_iff.2 fun t ht ↦ Or.inl ?_, c₁.mem h0, c₁⟩
    refine torusCast_mem_cubeNbhd_singleton_iff.2 ⟨-(![0, -9, 0, 0] + t), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · rw [Pi.neg_apply, abs_neg, Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      have h₁ := hb ν
      have h₂ := ht ν
      push_cast at h₂ ⊢
      linarith
    · change ((![0, -9, 0, 0] + t + -(![0, -9, 0, 0] + t) : Fin 4 → ℤ) ν) % _ = _
      rw [add_neg_cancel]
  have hw₀ : ZMod.torusCast 128 ![23, 5, 0, 0] ∈ cubeInterior 5
      (cubeNbhd 14 {ZMod.torusCast 128 0} ∪ cubeNbhd 14 {ZMod.torusCast 128 ![14, 5, 0, 0]}) ∩
        C := by
    have hb : ∀ ν, |(![-9, 0, 0, 0] : Fin 4 → ℤ) ν| ≤ 9 := fun ν ↦ by fin_cases ν <;> norm_num
    refine ⟨torusCast_mem_cubeInterior_iff.2 fun t ht ↦ Or.inr ?_, c₄.mem h0, c₄⟩
    have e₂ : (![23, 5, 0, 0] : Fin 4 → ℤ) + t + (![-9, 0, 0, 0] + -t) = ![14, 5, 0, 0] := by
      rw [add_add_add_comm, add_neg_cancel, add_zero]
      ext ν
      fin_cases ν <;> rfl
    refine torusCast_mem_cubeNbhd_singleton_iff.2
      ⟨![-9, 0, 0, 0] + -t, fun ν ↦ ?_, fun ν ↦ ?_⟩
    · rw [Pi.add_apply, Pi.neg_apply]
      refine (abs_add_le _ _).trans ?_
      have h₁ := hb ν
      have h₂ := ht ν
      rw [abs_neg]
      push_cast at h₂ ⊢
      linarith
    · change ((![23, 5, 0, 0] + t + (![-9, 0, 0, 0] + -t) : Fin 4 → ℤ) ν) % _ = _
      rw [e₂]
  have hp := key (a := ZMod.torusCast 128 ![23, -9, 0, 0]) fun ν ↦ by
    fin_cases ν
    · exact ⟨_, hw₀, by simp⟩
    · exact ⟨_, hw₁, by simp⟩
    · exact ⟨_, hw₀, by simp⟩
    · exact ⟨_, hw₀, by simp⟩
  have hq := torusCast_mem_cubeInterior_iff.1 hp.1 ![5, -5, 0, 0] fun ν ↦ by
    fin_cases ν <;> norm_num
  rcases hq with hq | hq
  · obtain ⟨t, ht, hpt⟩ := torusCast_mem_cubeNbhd_singleton_iff.1 hq
    have h₁ := hpt 0
    have h₂ := abs_le.1 (ht 0)
    simp only [Pi.add_apply, Matrix.cons_val_zero, Pi.zero_apply] at h₁
    omega
  · obtain ⟨t, ht, hpt⟩ := torusCast_mem_cubeNbhd_singleton_iff.1 hq
    have h₁ := hpt 1
    have h₂ := abs_le.1 (ht 1)
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h₁
    omega

/-! ### No parallelepiped between `E₅(Ω_tᶜ) ∩ X` and `Z_t`

With the second cell at `w = (40, 40, 0, 0)` the two boxes of level `2` are still separated and
merge at level `3`; with waiting depth `2` the component of `0` in `Z_3` accepts the action and
level `2` is in its window. -/

/-- **The large-field region of level `2` is two separated boxes** when `33 < w₀ < 95`:
`Z_2 = 0̃¹⁶ ∪ w̃¹⁶`. -/
theorem largeFieldRegion_two_eq_union {w : Fin 4 → ℤ} (hw : 33 < w 0) (hw' : w 0 + 33 < 128) :
    largeFieldRegion cells (history w) 2 =
      cubeNbhd 16 {ZMod.torusCast 128 0} ∪ cubeNbhd 16 {ZMod.torusCast 128 w} := by
  rw [largeFieldRegion_two (by omega) (by omega)]
  exact boxing_union_eq_self (regionBox_cubeNbhd_singleton_subset _ _)
    (regionBox_cubeNbhd_singleton_subset _ _) fun a ha b hb ↦
      not_cellsTouch (r := 16) (by omega) (by omega) ha hb

/-- **The small-field complement of level `3`** is `Ŷ̃⁸ = 0̃²⁴ ∪ w̃²⁴`. -/
theorem smallFieldComplement_three {w : Fin 4 → ℤ} (hw : 33 < w 0) (hw' : w 0 + 33 < 128) :
    smallFieldComplement cells (history w) 3 =
      cubeNbhd 24 {ZMod.torusCast 128 0} ∪ cubeNbhd 24 {ZMod.torusCast 128 w} := by
  have hpost : postRegion cells (history w) 2 = largeFieldRegion cells (history w) 2 :=
    (postRegion_succ cells (history w) 1).trans
      (HistoryStep.afterActions_of_acted_eq_empty _ _ rfl)
  have e : smallFieldComplement cells (history w) 3 =
      cubeNbhd 2 ∅ ∪ cubeNbhd 4 ∅ ∪ cubeNbhd 8 (id '' (id ⁻¹' postRegion cells (history w) 2)) :=
    rfl
  rw [e, hpost, largeFieldRegion_two_eq_union hw hw', preimage_id, image_id, cubeNbhd_empty,
    cubeNbhd_empty, union_empty, empty_union, cubeNbhd_union, cubeNbhd_cubeNbhd,
    cubeNbhd_cubeNbhd]

/-- **The large-field region of level `3` as a boxing**: the boxing of `0̃²⁶ ∪ w̃²⁶`. -/
theorem largeFieldRegion_three {w : Fin 4 → ℤ} (hw : 33 < w 0) (hw' : w 0 + 33 < 128) :
    largeFieldRegion cells (history w) 3 = boxing 100
      (cubeNbhd 26 {ZMod.torusCast 128 0} ∪ cubeNbhd 26 {ZMod.torusCast 128 w}) := by
  have e : largeFieldRegion cells (history w) 3 =
      boxing 100 (cubeNbhd 2 (smallFieldComplement cells (history w) 3) ∪ cubeNbhd 1 ∅) :=
    rfl
  rw [e, smallFieldComplement_three hw hw', cubeNbhd_empty, union_empty, cubeNbhd_union,
    cubeNbhd_cubeNbhd, cubeNbhd_cubeNbhd]

/-- **The region of level `3` lies in a box of side `93`**: `Z_3 ⊆ (20, 20, 0, 0)̃⁴⁶` for
`w = (40, 40, 0, 0)`. -/
theorem largeFieldRegion_three_subset :
    largeFieldRegion cells (history ![40, 40, 0, 0]) 3 ⊆
      cubeNbhd 46 {ZMod.torusCast 128 ![20, 20, 0, 0]} := by
  rw [largeFieldRegion_three (by simp) (by simp)]
  refine boxing_subset_of_regionBox_subset (union_subset ?_ ?_)
    (regionBox_cubeNbhd_singleton_subset _ _)
  · refine cubeNbhd_singleton_subset_cubeNbhd_singleton ![20, 20, 0, 0] ?_ fun ν ↦ ?_
    · funext ν
      simp
    · fin_cases ν <;> simp
  · refine cubeNbhd_singleton_subset_cubeNbhd_singleton ![-20, -20, 0, 0] ?_ fun ν ↦ ?_
    · funext ν
      fin_cases ν <;> simp <;> norm_num
    · fin_cases ν <;> simp

/-- **Cells near a centre are chained to it inside `Z_3`**: for the centre `c = 0` or
`c = (40, 40, 0, 0)` and `|t| ≤ 26`, the cells `c` and `c + t` are joined by a chain in `Z_3`. -/
theorem chainIn_largeFieldRegion_three {v : Fin 4 → ℤ} (hv : v = 0 ∨ v = ![40, 40, 0, 0])
    {t : Fin 4 → ℤ} (ht : ∀ ν, |t ν| ≤ 26) :
    ChainIn (largeFieldRegion cells (history ![40, 40, 0, 0]) 3) (ZMod.torusCast 128 v)
      (ZMod.torusCast 128 (v + t)) := by
  have hsub : cubeNbhd 26 {ZMod.torusCast 128 v} ⊆
      largeFieldRegion cells (history ![40, 40, 0, 0]) 3 := by
    rw [largeFieldRegion_three (by simp) (by simp)]
    refine Subset.trans ?_ (subset_boxing _ _)
    rcases hv with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have := chainIn_add_of_forall_mem (X := largeFieldRegion cells (history ![40, 40, 0, 0]) 3)
    (r := 26) (y := ZMod.torusCast 128 v) ht fun s hs ↦ hsub ⟨-s, fun ν ↦ by simpa using hs ν, by
      rw [mem_singleton_iff]
      funext ν
      simp⟩
  rwa [map_add]

/-- **The component of `0` in `Z_3` accepts the action** at level `3` with waiting depth `2`: it
fits in `100` cells (it lies in `(20, 20, 0, 0)̃⁴⁶`), no large-field region is created at the
levels `2` and `3`, and the components of `Z_2 = 0̃¹⁶ ∪ (40, 40, 0, 0)̃¹⁶` fit in `100` cells. -/
theorem acceptsAction_three :
    AcceptsAction cells (history ![40, 40, 0, 0]) (fun _ ↦ 2) 3
      (regionComponent (largeFieldRegion cells (history ![40, 40, 0, 0]) 3)
        (ZMod.torusCast 128 0)) := by
  have h0 : ZMod.torusCast 128 0 ∈ largeFieldRegion cells (history ![40, 40, 0, 0]) 3 := by
    rw [largeFieldRegion_three (by simp) (by simp)]
    exact subset_boxing _ _ (Or.inl (subset_cubeNbhd _ _ rfl))
  have hcr : ∀ t, t ≠ 1 → creationRegion (history ![40, 40, 0, 0]) t = ∅ := fun t ht ↦ by
    rw [creationRegion_eq]
    simp [history, ht]
  have hfit : ∀ c : Fin 4 → ZMod 128, FitsIn 100 (cubeNbhd 16 {c}) :=
    fitsIn_cubeNbhd_singleton (by norm_num) (by norm_num)
  refine ⟨⟨_, h0, rfl⟩, ?_, by norm_num, fun t ht ht' ↦ ?_, fun t ht ht' y hy _ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := fitsIn_cubeNbhd_singleton (r := 46) (s := 100) (by norm_num) (by norm_num)
      (ZMod.torusCast 128 ![20, 20, 0, 0] : Fin 4 → ZMod 128)
    exact ⟨y, fun c hc ↦ hy c (largeFieldRegion_three_subset (regionComponent_subset _ _ hc))⟩
  · rw [hcr t (by beta_reduce at ht; omega), preimage_empty]
    exact disjoint_empty _
  · obtain rfl : t = 2 := by
      beta_reduce at ht ht'
      omega
    have hsep := fun a (ha : a ∈ cubeNbhd 16 {ZMod.torusCast 128 0}) b
      (hb : b ∈ cubeNbhd 16 {ZMod.torusCast 128 ![40, 40, 0, 0]}) ↦
        not_cellsTouch (r := 16) (by simp) (by simp) ha hb
    rw [largeFieldRegion_two_eq_union (by simp) (by simp)] at hy ⊢
    rcases hy with hy | hy
    · obtain ⟨z, hz⟩ := hfit (ZMod.torusCast 128 0)
      exact ⟨z, fun c hc ↦ hz c (regionComponent_union_subset_left hsep hy hc)⟩
    · obtain ⟨z, hz⟩ := hfit (ZMod.torusCast 128 ![40, 40, 0, 0])
      rw [union_comm] at ⊢
      exact ⟨z, fun c hc ↦ hz c (regionComponent_union_subset_left
        (fun b hb a ha h ↦ hsep a ha b hb h.symm) hy hc)⟩

/-- **No rectangular parallelepiped lies between `E₅(Ω_tᶜ) ∩ X` and `Z_t`** (the single-hull
repair of CMP 122 (1.10)–(1.11), `Z_t″ :=` the parallelepiped hull of `E₅(Ω_tᶜ) ∩ X`, fails): it
is not true that for every tower of cells, every admissible history with no action at any level,
every component `C` of `Z_j` accepting the action (conditions (i), (ii) and the tail of (ii)) and
every level `t` of the waiting window, the box of `E₅(Ω_tᶜ) ∩ C` (cells of level `t`) lies in
`Z_t`. Every rectangular parallelepiped containing a set contains its box (`regionBox_subset_pi`),
and the scale-`(t-1)` variables of (1.72) live on `Z_t`, so `Z_t″ ⊆ Z_t` is forced. On `(ℤ/128)⁴`
with the identity tower, waiting depth `2`, `j = 3`, `t = 2`, `C ∋ 0`: `Z_2 = 0̃¹⁶ ∪ w̃¹⁶`,
`w = (40, 40, 0, 0)`, two components of `Z_2` inside `C`; `E₅(Ω_2ᶜ)` contains `(-9, 0, 0, 0)`
and `(40, 49, 0, 0)` of `C`, but `(-9, 49, 0, 0) ∉ Z_2`. -/
theorem not_forall_regionBox_cubeInterior_smallFieldComplement_inter_subset_largeFieldRegion :
    ¬ ∀ (cell : ℕ → (Fin 4 → ZMod 128) → Fin 4 → ZMod 128)
        (h : ℕ → HistoryStep (Fin 4 → ZMod 128)) (N j t : ℕ) (C : Set (Fin 4 → ZMod 128)),
        (∀ i, (h i).acted = ∅) → IsCellTower cell j →
        IsAdmissibleHistory cell h (fun _ ↦ N) j → AcceptsAction cell h (fun _ ↦ N) j C →
        j - N < t → t ≤ j →
        regionBox (cubeInterior 5 (smallFieldComplement cell h t) ∩ cell t '' (cell j ⁻¹' C)) ⊆
          largeFieldRegion cell h t := by
  intro H
  set C :=
    regionComponent (largeFieldRegion cells (history ![40, 40, 0, 0]) 3) (ZMod.torusCast 128 0)
  have key := H cells (history ![40, 40, 0, 0]) 2 3 2 C (fun _ ↦ rfl)
    (fun _ _ _ _ ↦ CellRefines.refl _)
    (isAdmissibleHistory_of_quiet cells (history ![40, 40, 0, 0]) _ 3 fun _ ↦ ⟨rfl, rfl, rfl⟩)
    acceptsAction_three (by norm_num) (by norm_num)
  have hS : cells 2 '' (cells 3 ⁻¹' C) = C := by
    change id '' (id ⁻¹' C) = C
    rw [preimage_id, image_id]
  rw [hS, smallFieldComplement_two (w := ![40, 40, 0, 0]) (by simp) (by simp),
    largeFieldRegion_two_eq_union (w := ![40, 40, 0, 0]) (by simp) (by simp)] at key
  have h0 : ZMod.torusCast 128 0 ∈ largeFieldRegion cells (history ![40, 40, 0, 0]) 3 := by
    rw [largeFieldRegion_three (by simp) (by simp)]
    exact subset_boxing _ _ (Or.inl (subset_cubeNbhd _ _ rfl))
  have c₁ := chainIn_largeFieldRegion_three (Or.inl rfl) (t := ![-9, 0, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  have c₂ := chainIn_largeFieldRegion_three (Or.inl rfl) (t := ![20, 20, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  have c₃ := chainIn_largeFieldRegion_three (Or.inr rfl) (t := ![-20, -20, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  have c₅ := chainIn_largeFieldRegion_three (Or.inr rfl) (t := ![0, 9, 0, 0])
    fun ν ↦ by fin_cases ν <;> norm_num
  rw [zero_add] at c₁ c₂
  have e₃ : (![40, 40, 0, 0] + ![-20, -20, 0, 0] : Fin 4 → ℤ) = ![20, 20, 0, 0] := by
    ext ν
    fin_cases ν <;> rfl
  have e₅ : (![40, 40, 0, 0] + ![0, 9, 0, 0] : Fin 4 → ℤ) = ![40, 49, 0, 0] := by
    ext ν
    fin_cases ν <;> rfl
  rw [e₃] at c₃
  rw [e₅] at c₅
  have c₄ : ChainIn (largeFieldRegion cells (history ![40, 40, 0, 0]) 3) (ZMod.torusCast 128 0)
      (ZMod.torusCast 128 ![40, 49, 0, 0]) := c₂.trans (c₃.symm.trans c₅)
  have hw₁ : ZMod.torusCast 128 ![-9, 0, 0, 0] ∈ cubeInterior 5
      (cubeNbhd 14 {ZMod.torusCast 128 0} ∪ cubeNbhd 14 {ZMod.torusCast 128 ![40, 40, 0, 0]}) ∩
        C := by
    have hb : ∀ ν, |(![-9, 0, 0, 0] : Fin 4 → ℤ) ν| ≤ 9 := fun ν ↦ by fin_cases ν <;> norm_num
    refine ⟨torusCast_mem_cubeInterior_iff.2 fun t ht ↦ Or.inl ?_, c₁.mem h0, c₁⟩
    refine torusCast_mem_cubeNbhd_singleton_iff.2 ⟨-(![-9, 0, 0, 0] + t), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · rw [Pi.neg_apply, abs_neg, Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      have h₁ := hb ν
      have h₂ := ht ν
      push_cast at h₂ ⊢
      linarith
    · change ((![-9, 0, 0, 0] + t + -(![-9, 0, 0, 0] + t) : Fin 4 → ℤ) ν) % _ = _
      rw [add_neg_cancel]
  have hw₂ : ZMod.torusCast 128 ![40, 49, 0, 0] ∈ cubeInterior 5
      (cubeNbhd 14 {ZMod.torusCast 128 0} ∪ cubeNbhd 14 {ZMod.torusCast 128 ![40, 40, 0, 0]}) ∩
        C := by
    have hb : ∀ ν, |(![0, -9, 0, 0] : Fin 4 → ℤ) ν| ≤ 9 := fun ν ↦ by fin_cases ν <;> norm_num
    refine ⟨torusCast_mem_cubeInterior_iff.2 fun t ht ↦ Or.inr ?_, c₄.mem h0, c₄⟩
    have e₂ : (![40, 49, 0, 0] : Fin 4 → ℤ) + t + (![0, -9, 0, 0] + -t) = ![40, 40, 0, 0] := by
      rw [add_add_add_comm, add_neg_cancel, add_zero]
      ext ν
      fin_cases ν <;> rfl
    refine torusCast_mem_cubeNbhd_singleton_iff.2 ⟨![0, -9, 0, 0] + -t, fun ν ↦ ?_, fun ν ↦ ?_⟩
    · rw [Pi.add_apply, Pi.neg_apply]
      refine (abs_add_le _ _).trans ?_
      have h₁ := hb ν
      have h₂ := ht ν
      rw [abs_neg]
      push_cast at h₂ ⊢
      linarith
    · change ((![40, 49, 0, 0] + t + (![0, -9, 0, 0] + -t) : Fin 4 → ℤ) ν) % _ = _
      rw [e₂]
  have hp := key (a := ZMod.torusCast 128 ![-9, 49, 0, 0]) fun ν ↦ by
    fin_cases ν
    · exact ⟨_, hw₁, by simp⟩
    · exact ⟨_, hw₂, by simp⟩
    · exact ⟨_, hw₁, by simp⟩
    · exact ⟨_, hw₁, by simp⟩
  rcases hp with hp | hp
  · obtain ⟨t, ht, hpt⟩ := torusCast_mem_cubeNbhd_singleton_iff.1 hp
    have h₁ := hpt 1
    have h₂ := abs_le.1 (ht 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h₁
    omega
  · obtain ⟨t, ht, hpt⟩ := torusCast_mem_cubeNbhd_singleton_iff.1 hp
    have h₁ := hpt 0
    have h₂ := abs_le.1 (ht 0)
    simp only [Matrix.cons_val_zero] at h₁
    omega

end ParallelepipedCounterexample

end LatticeGauge.LargeField
