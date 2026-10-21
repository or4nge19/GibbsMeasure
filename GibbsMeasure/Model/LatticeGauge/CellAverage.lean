/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CellCopy

/-!
# The cell average of the bulk energies

On `(ℤ/2Nℓ)^d`, tiled by the cells `c`, let a weight `w` of the plaquettes vanish off the
plaquettes whose corners lie in the cell `c₀` at depth `D` (`cellCore`, positions
`D, …, ℓ - 1 - D` in each direction). Its copies `cellWeightCopy ℓ c₀ c w` then vanish off the
plaquettes at depth `D` in `c`, and the periodised weight `w^{ch} = ∑_c u_c` agrees with the copy
`u_c` on every plaquette that lies at depth `D` in no other cell
(`periodisedWeight_eq_cellWeightCopy`).

For local terms `E X v` that depend on the weight `v` only through its values on a set `P X` of
plaquettes ([Y]'s (d1), `P X = plaq(X⁺)`), and a family `𝒳 c` of domains whose plaquettes lie at
depth `D` in no cell other than `c` ([Y]'s `𝒳_c`, `X⁺ ⊂ c°`), the bulk energy of the cell `c` is the
same at the copy and at the periodised weight (`sum_cellWeightCopy_eq_sum_periodisedWeight`,
[Y] Lemma 3.13 (ii)). Hence the real part of the re-centred bulk counterterm, the bulk energies of
the copies conjugated on the odd cells, is the real part of the bulk energy of `w^{ch}`
(`re_sum_cellConj_eq_re_sum_periodisedWeight`, [Y] (3.18), (6.18)), and the comparison (6.19) of
`|𝒞|⁻¹ Re ℰ(w^{ch})` with the counterterm involves only the face terms
(`re_sub_re_eq_face`, `re_sub_re_le_face`).

The corners of a plaquette move with a cubical bijection (`corners_plaquetteMap`), and the cell map
carries the depth-`D` sites of one cell onto those of another (`mem_cellCore_cellMap_iff`).

That Bałaban's local terms satisfy (d1) with `P X = plaq(X⁺)`, and that the plaquettes of `X⁺` for
`X⁺ ⊂ c°` meet no other cell at depth `D` when the sources are at distance `≥ R + 2` from the faces
(`D ≥ (R + 2)/ε`), are inputs, not proved here.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.6 (Lemma 3.13, (3.16)–(3.18)), §6.4 ((6.17)–(6.19)).
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace LatticeGauge

/-! ### The corners of a plaquette -/

section Corners

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [DecidableEq X] (e : ι → X)

/-- The corners of a plaquette: the end points of its links. -/
def LatticePlaquette.corners (p : LatticePlaquette X ι) : Set X :=
  {x | ∃ l ∈ p.links e, x = l.site ∨ x = l.site + e l.dir}

variable {e}

omit [LinearOrder ι] [DecidableEq X] in
/-- The end points of the image of a link under a cubical bijection are the images of its end
points. -/
theorem eq_or_eq_linkMap_iff {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (l : LatticeLink X ι) (y : X) :
    (y = (linkMap e φ σ s l).site ∨ y = (linkMap e φ σ s l).site + e (linkMap e φ σ s l).dir) ↔
      (y = φ l.site ∨ y = φ (l.site + e l.dir)) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rw [linkMap_apply, hφ]
  rcases Int.units_eq_one_or (s l.dir) with h | h
  · simp [edgeLink, h]
  · simp only [edgeLink, h, h1, ↓reduceIte, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_add_cancel, ← sub_eq_add_neg]
    tauto

/-- **The corners of the image of a plaquette** under a cubical bijection are the images of its
corners. -/
theorem corners_plaquetteMap {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (p : LatticePlaquette X ι) :
    (plaquetteMap e φ σ s p).corners e = φ '' p.corners e := by
  ext y
  simp only [LatticePlaquette.corners, links_plaquetteMap hφ, Finset.mem_map,
    Equiv.coe_toEmbedding, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hy⟩
    rcases (eq_or_eq_linkMap_iff hφ l y).1 hy with hy | hy
    · exact ⟨l.site, ⟨l, hl, .inl rfl⟩, hy.symm⟩
    · exact ⟨l.site + e l.dir, ⟨l, hl, .inr rfl⟩, hy.symm⟩
  · rintro ⟨x, ⟨l, hl, hx⟩, rfl⟩
    refine ⟨_, ⟨l, hl, rfl⟩, (eq_or_eq_linkMap_iff hφ l _).2 ?_⟩
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

end Corners

/-! ### The sites of a cell at a given depth -/

variable {d N ℓ : ℕ}

/-- The sites of the cell `c` at depth `D`: `ℓ c + r` with `D ≤ r_k ≤ ℓ - 1 - D` in every
direction. -/
def cellCore (ℓ D : ℕ) (c : Fin d → ZMod (2 * N)) : Set (Fin d → ZMod (2 * (N * ℓ))) :=
  {x | ∃ r : Fin d → Fin ℓ, (∀ k, D ≤ (r k : ℕ) ∧ (r k : ℕ) + D < ℓ) ∧
    x = fun k ↦ GibbsMeasure.blockSite N ℓ (c k) (r k)}

theorem cellCore_mono {D D' : ℕ} (h : D' ≤ D) (c : Fin d → ZMod (2 * N)) :
    cellCore ℓ D c ⊆ cellCore ℓ D' c := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, fun k ↦ ⟨(h.trans (hr k).1), by have := (hr k).2; omega⟩, rfl⟩

variable [NeZero N]

/-- **Different cells are disjoint.** -/
theorem disjoint_cellCore [NeZero ℓ] {c c' : Fin d → ZMod (2 * N)} (h : c ≠ c') (D D' : ℕ) :
    Disjoint (cellCore ℓ D c) (cellCore ℓ D' c') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨r, -, rfl⟩ ⟨r', -, hx⟩
  refine h (funext fun k ↦ ?_)
  have hk := congrArg ZMod.val (congrFun hx k)
  rw [GibbsMeasure.val_blockSite, GibbsMeasure.val_blockSite] at hk
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hd : ∀ (a : ZMod (2 * N)) (t : Fin ℓ), (ℓ * a.val + t.val) / ℓ = a.val := fun a t ↦ by
    rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt t.isLt, add_zero]
  have := congrArg (· / ℓ) hk
  simp only [hd] at this
  exact ZMod.val_injective _ this

/-- **The cell map carries the depth-`D` sites of `c₀` onto those of `c`.** -/
theorem cellMap_mem_cellCore [NeZero ℓ] {c₀ : Fin d → ZMod (2 * N)} {D : ℕ}
    {x : Fin d → ZMod (2 * (N * ℓ))} (hx : x ∈ cellCore ℓ D c₀) (c : Fin d → ZMod (2 * N)) :
    cellMap ℓ c₀ c x ∈ cellCore ℓ D c := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨parityPosRefl (c - c₀) r, fun k ↦ ?_, cellMap_blockSite c₀ c r⟩
  have := hr k
  unfold parityPosRefl
  split_ifs
  · exact this
  · rw [Fin.val_rev]
    omega

theorem mem_cellCore_cellMap_iff [NeZero ℓ] (c₀ c : Fin d → ZMod (2 * N)) (D : ℕ)
    (x : Fin d → ZMod (2 * (N * ℓ))) :
    cellMap ℓ c₀ c x ∈ cellCore ℓ D c ↔ x ∈ cellCore ℓ D c₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ cellMap_mem_cellCore h c⟩
  have := cellMap_mem_cellCore h c₀
  rwa [← cellMap_symm, Equiv.symm_apply_apply] at this

/-- **A plaquette is at depth `D` in the cell `c` iff its image under `ω⁻¹ = cellMap ℓ c c₀` is at
depth `D` in `c₀`.** -/
theorem corners_plaquetteMap_cellMap_subset_iff [NeZero ℓ] (c₀ c : Fin d → ZMod (2 * N))
    (D : ℕ) (p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) :
    (plaquetteMap (Pi.single · 1) (cellMap ℓ c c₀) (Equiv.refl _) (cellSign c c₀) p).corners
        (Pi.single · 1) ⊆ cellCore ℓ D c₀ ↔
      p.corners (Pi.single · 1) ⊆ cellCore ℓ D c := by
  have hφ : ∀ x i, cellMap ℓ c c₀ (x + Pi.single i 1) =
      cellMap ℓ c c₀ x + ((cellSign c c₀ i : ℤˣ) : ℤ) • Pi.single ((Equiv.refl (Fin d)) i) 1 :=
    fun x i ↦ cellMap_add_single c c₀ x i
  rw [corners_plaquetteMap hφ, Set.image_subset_iff]
  exact ⟨fun h x hx ↦ (mem_cellCore_cellMap_iff c c₀ D x).1 (h hx),
    fun h x hx ↦ (mem_cellCore_cellMap_iff c c₀ D x).2 (h hx)⟩

/-- A plaquette with a corner in the cell `c` is at no depth in another cell. -/
theorem not_corners_subset_cellCore [NeZero ℓ]
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)} {x : Fin d → ZMod (2 * (N * ℓ))}
    (hx : x ∈ p.corners (Pi.single · 1)) {c c' : Fin d → ZMod (2 * N)} {D' : ℕ}
    (hxc : x ∈ cellCore ℓ D' c) (h : c' ≠ c) (D : ℕ) :
    ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c' :=
  fun hp ↦ Set.disjoint_left.1 (disjoint_cellCore h D D') (hp hx) hxc

/-! ### The copies of a weight of one cell -/

variable [NeZero ℓ]

/-- **The copy in the cell `c` of a weight at depth `D` in `c₀` is at depth `D` in `c`.** -/
theorem cellWeightCopy_eq_zero {c₀ : Fin d → ZMod (2 * N)} {D : ℕ}
    {w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ}
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) (c : Fin d → ZMod (2 * N))
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c) : cellWeightCopy ℓ c₀ c w p = 0 := by
  have h0 : w (plaquetteMap (Pi.single · 1) (cellMap ℓ c c₀) (Equiv.refl _) (cellSign c c₀) p) =
      0 := by
    by_contra h
    exact hp ((corners_plaquetteMap_cellMap_subset_iff c₀ c D p).1 (hw _ h))
  unfold cellWeightCopy
  split_ifs <;> simp [h0]

/-- **The periodised weight agrees with the copy in `c`** ([Y] Lemma 3.12 (iii)) on a plaquette
at depth `D` in no other cell. -/
theorem periodisedWeight_eq_cellWeightCopy {c₀ : Fin d → ZMod (2 * N)} {D : ℕ}
    {w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ}
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) {c : Fin d → ZMod (2 * N)}
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)}
    (hp : ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c') :
    periodisedWeight ℓ c₀ w p = cellWeightCopy ℓ c₀ c w p :=
  Fintype.sum_eq_single c fun c' hc' ↦ cellWeightCopy_eq_zero hw c' (hp c' hc')

/-! ### The bulk energies -/

variable {𝔇 : Type*} {𝒳 : (Fin d → ZMod (2 * N)) → Finset 𝔇}
  {P : 𝔇 → Set (LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d))}
  {E : 𝔇 → (LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ) → ℂ}
  {c₀ : Fin d → ZMod (2 * N)} {D : ℕ}
  {w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ}

/-- **Locality across cells** ([Y] Lemma 3.13 (ii)): for local terms `E X` that depend on the
weight only on the plaquettes `P X` ([Y]'s (d1)), and domains `X ∈ 𝒳 c` whose plaquettes are at
depth `D` in no cell other than `c`, the bulk energy of the cell `c` is the same at the copy of a
weight at depth `D` in `c₀` and at the periodised weight. -/
theorem sum_cellWeightCopy_eq_sum_periodisedWeight
    (hE : ∀ X v v', (∀ p ∈ P X, v p = v' p) → E X v = E X v')
    (h𝒳 : ∀ c, ∀ X ∈ 𝒳 c, ∀ p ∈ P X, ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c')
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) (c : Fin d → ZMod (2 * N)) :
    ∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w) = ∑ X ∈ 𝒳 c, E X (periodisedWeight ℓ c₀ w) :=
  Finset.sum_congr rfl fun X hX ↦ hE X _ _ fun p hp ↦
    (periodisedWeight_eq_cellWeightCopy hw (h𝒳 c X hX p hp)).symm

/-- **The cell average of the bulk energies** ([Y] (3.18), (6.18)): the real part of the re-centred
bulk counterterm `∑_c [ℰ_c^{bulk}(u_c)]^{⟨sg⟩}` (the bulk energy of each cell at the copy of `w`
in it, conjugated on the odd cells, [Y] (3.16), (6.17)) is the real part of the bulk energy
`∑_c ℰ_c^{bulk}(w^{ch})` of the periodised weight. -/
theorem re_sum_cellConj_eq_re_sum_periodisedWeight
    (hE : ∀ X v v', (∀ p ∈ P X, v p = v' p) → E X v = E X v')
    (h𝒳 : ∀ c, ∀ X ∈ 𝒳 c, ∀ p ∈ P X, ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c')
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) :
    (∑ c, if Even (∑ k, (c k - c₀ k).val) then ∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w)
      else conj (∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w))).re =
      (∑ c, ∑ X ∈ 𝒳 c, E X (periodisedWeight ℓ c₀ w)).re := by
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sum_cellWeightCopy_eq_sum_periodisedWeight hE h𝒳 hw c]
  split_ifs
  · rfl
  · exact Complex.conj_re _

/-- **The comparison (6.19) involves only the face terms**: with `ℰ = ∑_c ℰ_c^{bulk} + ℰ^∂`, the
difference between `|𝒞|⁻¹ Re ℰ(w^{ch})` and the real part of the re-centred counterterm
`ℰ'' = |𝒞|⁻¹ ∑_c [ℰ_c^{bulk}(u_c)]^{⟨sg⟩} + ℰ^∂(w)` is `|𝒞|⁻¹ Re ℰ^∂(w^{ch}) - Re ℰ^∂(w)`. -/
theorem re_sub_re_eq_face (𝒳₀ : Finset 𝔇)
    (hE : ∀ X v v', (∀ p ∈ P X, v p = v' p) → E X v = E X v')
    (h𝒳 : ∀ c, ∀ X ∈ 𝒳 c, ∀ p ∈ P X, ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c')
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) :
    (Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ *
        ((∑ c, ∑ X ∈ 𝒳 c, E X (periodisedWeight ℓ c₀ w)) +
          ∑ X ∈ 𝒳₀, E X (periodisedWeight ℓ c₀ w)).re -
      ((Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ *
        (∑ c, if Even (∑ k, (c k - c₀ k).val) then ∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w)
          else conj (∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w))).re +
        (∑ X ∈ 𝒳₀, E X w).re) =
      (Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ * (∑ X ∈ 𝒳₀, E X (periodisedWeight ℓ c₀ w)).re -
        (∑ X ∈ 𝒳₀, E X w).re := by
  rw [re_sum_cellConj_eq_re_sum_periodisedWeight hE h𝒳 hw, Complex.add_re]
  ring

/-- **The comparison (6.19)**: if the face terms at `w^{ch}` sum to at most `|𝒞| C` in norm and
those at `w` to at most `C` (Proposition 6.2 (ii) with one source per cell, resp. one source:
`EuclideanSpace.sum_norm_le_card_mul_tsum_cubeCount_torus`), the difference is at most `2 C`. -/
theorem re_sub_re_le_face (𝒳₀ : Finset 𝔇)
    (hE : ∀ X v v', (∀ p ∈ P X, v p = v' p) → E X v = E X v')
    (h𝒳 : ∀ c, ∀ X ∈ 𝒳 c, ∀ p ∈ P X, ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c')
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) {C : ℝ}
    (hW : ∑ X ∈ 𝒳₀, ‖E X (periodisedWeight ℓ c₀ w)‖ ≤ Fintype.card (Fin d → ZMod (2 * N)) * C)
    (hw₀ : ∑ X ∈ 𝒳₀, ‖E X w‖ ≤ C) :
    (Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ *
        ((∑ c, ∑ X ∈ 𝒳 c, E X (periodisedWeight ℓ c₀ w)) +
          ∑ X ∈ 𝒳₀, E X (periodisedWeight ℓ c₀ w)).re -
      ((Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ *
        (∑ c, if Even (∑ k, (c k - c₀ k).val) then ∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w)
          else conj (∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w))).re +
        (∑ X ∈ 𝒳₀, E X w).re) ≤ 2 * C := by
  rw [re_sub_re_eq_face 𝒳₀ hE h𝒳 hw]
  have hcard : (0 : ℝ) < Fintype.card (Fin d → ZMod (2 * N)) := by
    exact_mod_cast Fintype.card_pos
  have h1 : (∑ X ∈ 𝒳₀, E X (periodisedWeight ℓ c₀ w)).re ≤
      Fintype.card (Fin d → ZMod (2 * N)) * C :=
    (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans hW)
  have h2 : -(∑ X ∈ 𝒳₀, E X w).re ≤ C :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans hw₀))
  have h3 : (Fintype.card (Fin d → ZMod (2 * N)) : ℝ)⁻¹ *
      (∑ X ∈ 𝒳₀, E X (periodisedWeight ℓ c₀ w)).re ≤ C := by
    rw [inv_mul_le_iff₀ hcard]
    exact h1
  linarith

end LatticeGauge
