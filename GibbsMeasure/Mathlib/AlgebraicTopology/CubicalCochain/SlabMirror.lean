/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainWeight
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigmaReflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CutBlocks

/-!
# The reflection of the variables of a slab onto its mirror slab

A lattice reflection `θ` with `h (θ x) = 2 a - h x` carries the window `[o, H]` of a slab onto the
window `[o', H']` of its mirror slab, `o + H' = H + o' = 2 a`, interior onto interior, and the two
collars of the slab onto the two collars of the mirror slab (`windowMirror`, `interiorMirror`).
For `o' = o`, `H' = H` this is the reflection of a slab in its middle level; along a chain whose
slabs are translates of one another, it is the reflection of a slab in its upper level read from
the base point of the slab above (`LatticeReflection.translate`). Two windows occur at a link
level between site levels: the slabs on its two sides, read from their base sites, have windows
of different parities.

* **The reflected variables** (`slabMirrorVar`): the potentials and integers of the mirror slab
  pulled back by `θ`
  with the orientation signs, the potentials of the reversed cells shifted by `r`,
  `A' = s A ∘ θ + r [s = -1]`, `z' = s z ∘ θ`. The shift keeps the potentials in `(0, r]`
  (`measurePreserving_mirrorInterior`), and its coboundary vanishes because the reversal of a
  cell depends only on its directions (`coboundary_eq_zero_of_dirs`), so the field strength and
  the curl are pulled back (`slabField_slabMirrorVar`, `slabCurl_slabMirrorVar`).
* **The assembled form** (`slabMirrorVar_slabAssemble`): if `θ` carries the lower collar of the
  slab to the upper collar of the mirror slab and the upper collar of the slab to the lower
  collar of the mirror slab with orientation `1` (a coordinate site plane, the collars lying in
  the plane), the reflected variables are the variables assembled from the collars exchanged and
  the reflected interior (`mirrorInterior`): the hypothesis of the reflection rule
  `CubicalCochain.transferOp_sigmaSlabKernel_reflect_of_fixed`.
* **The data at the cut cells** (`cutLower_slabMirrorVar_fst`, `cutLower_slabMirrorVar_snd`): at
  half-width `0`, if the reflection carries the cells cut by the upper level of the slab onto those
  cut by the lower level of the mirror slab with orientation `-1` (and the shift `r` of the
  reversed potentials is closed there, `reversalIndicator`), the reflected variables
  have at the upper cut cells the data of the mirror slab at its lower cut cells
  (`CubicalCochain.cutLower`, `CubicalCochain.cutUpper`): the Gram vectors of a link level are
  exchanged by the reflection.
* **The slab weight is invariant** (`slabWeight_slabMirrorVar`) with the symmetric collar split
  `θ = 1/4`, when the collars hold no `(k + 2)`-cells (`collarCells_one_eq_empty_of_even`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2, proof
  of `thm:slab-operators` (reflection: "integer shift invariance makes any interval of length
  `r_q` equivalent to `[0, r_q)`").
-/

@[expose] public section

open MeasureTheory Finset CubicalCell

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ}

/-! ### Cochains depending only on the directions are closed -/

omit [Fintype ι] in
/-- **A cochain depending only on the directions of the cells is closed**: the two faces of a cell
in a direction have the same directions. -/
theorem coboundary_eq_zero_of_dirs [Finite ι] {R : Type*} [CommRing R] {n : ℕ}
    {u : CubicalCell X ι n → R} (hu : ∀ c c' : CubicalCell X ι n, c.dirs = c'.dirs → u c = u c') :
    coboundary e n u = 0 := by
  have := Fintype.ofFinite ι
  funext σ
  rw [coboundary_eq_sum_faces]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hu (σ.face e j true) (σ.face e j false) rfl, sub_self, mul_zero]

/-! ### The reflection of the cells of a slab -/

section Cells

variable (θ : LatticeReflection e) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

omit [LinearOrder ι] in
include hθ in
theorem cellMap_mem_slabWindowCells {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) {n : ℕ} {c : CubicalCell X ι n}
    (hc : c ∈ slabWindowCells e hfin δ o H n) :
    θ.cellMap c ∈ slabWindowCells e hfin δ o' H' n := by
  have h1 := cellMap_mem_heightWindow θ hθ ((mem_windowCells hfin).1 hc)
  refine (mem_windowCells hfin).2 (heightWindow_mono ?_ ?_ h1) <;> omega

omit [LinearOrder ι] [Fintype ι] in
include hθ in
theorem cellMap_mem_interiorCells [Finite ι] {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) {n : ℕ} {c : CubicalCell X ι n}
    (hc : c ∈ interiorCells e hfin δ o H n) :
    θ.cellMap c ∈ interiorCells e hfin δ o' H' n := by
  have hw := (mem_interiorCells hfin).1 hc
  refine (mem_interiorCells hfin).2 ⟨?_, fun h12 ↦ hw.2 ?_⟩
  · have h1 := cellMap_mem_heightWindow θ hθ hw.1
    exact heightWindow_mono (by omega) (by omega) h1
  · have key : ∀ b : ℤ, θ.cellMap c ∈ collar h e b δ n → c ∈ collar h e (2 * a - b) δ n := by
      intro b hb
      have := cellMap_mem_heightWindow θ hθ hb
      rw [θ.cellMap_cellMap] at this
      exact heightWindow_mono (by omega) (by omega) this
    rcases h12 with h1 | h1
    · exact Or.inr (by have := key o' h1; rwa [show 2 * a - o' = H by omega] at this)
    · exact Or.inl (by have := key H' h1; rwa [show 2 * a - H' = o by omega] at this)

include hθ in
/-- **The reflection of the window cells of a slab** onto the window of its mirror slab
(`o + H' = H + o' = 2a`; the window onto itself for `o' = o`, `H' = H`). -/
def windowMirror {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) (n : ℕ) :
    slabWindowCells e hfin δ o H n ≃ slabWindowCells e hfin δ o' H' n where
  toFun c := ⟨θ.cellMap c.1, cellMap_mem_slabWindowCells θ hθ hoH hHo c.2⟩
  invFun c := ⟨θ.cellMap c.1, cellMap_mem_slabWindowCells θ hθ ((add_comm o' H).trans hHo)
    ((add_comm H' o).trans hoH) c.2⟩
  left_inv c := Subtype.ext (θ.cellMap_cellMap c.1)
  right_inv c := Subtype.ext (θ.cellMap_cellMap c.1)

include hθ in
/-- **The reflection of the interior cells of a slab** onto the interior of its mirror slab. -/
def interiorMirror {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) (n : ℕ) :
    interiorCells e hfin δ o H n ≃ interiorCells e hfin δ o' H' n where
  toFun c := ⟨θ.cellMap c.1, cellMap_mem_interiorCells θ hθ hoH hHo c.2⟩
  invFun c := ⟨θ.cellMap c.1, cellMap_mem_interiorCells θ hθ ((add_comm o' H).trans hHo)
    ((add_comm H' o).trans hoH) c.2⟩
  left_inv c := Subtype.ext (θ.cellMap_cellMap c.1)
  right_inv c := Subtype.ext (θ.cellMap_cellMap c.1)

end Cells

/-! ### The reflected variables -/

section Var

variable (θ : LatticeReflection e) (r : ℝ)

/-- The orientation sign of a cell under the reflection, as an integer. -/
abbrev cellSign {n : ℕ} (c : CubicalCell X ι n) : ℤ :=
  orientation (R := ℤ) θ.dirs θ.sign (c.dirs : Finset ι)

/-- **The reflected potential of a cell**: `s A + r [s = -1]`. -/
def mirrorPotential {n : ℕ} (c : CubicalCell X ι n) (A : ℝ) : ℝ :=
  (cellSign θ c : ℝ) * A + if cellSign θ c = -1 then r else 0

variable {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

include hθ in
/-- **The reflected variables of a slab**: the variables of the mirror slab (window `[o', H']`)
pulled back onto the slab (window `[o, H]`), `A' = s A ∘ θ + r [s = -1]`, `z' = s z ∘ θ`. -/
def slabMirrorVar {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
    (D : SlabCellVar e hfin δ ℝ ℤ k o' H') : SlabCellVar e hfin δ ℝ ℤ k o H :=
  (fun c ↦ mirrorPotential θ r c.1 (D.1 (windowMirror θ hθ hoH hHo k c)),
    fun σ ↦ cellSign θ σ.1 * D.2 (windowMirror θ hθ hoH hHo (k + 1) σ))

include hθ in
/-- **The reflected interior variables**, `A' = s A ∘ θ + r [s = -1]`, `z' = s z ∘ θ`. -/
def mirrorInterior {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
    (w : InteriorCellVar e hfin δ ℝ ℤ k o' H') : InteriorCellVar e hfin δ ℝ ℤ k o H :=
  (fun c ↦ mirrorPotential θ r c.1 (w.1 (interiorMirror θ hθ hoH hHo k c)),
    fun σ ↦ cellSign θ σ.1 * w.2 (interiorMirror θ hθ hoH hHo (k + 1) σ))

end Var

/-! ### Field strength and curl of the reflected variables -/

section Field

variable (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

omit [Fintype ι] in
theorem cellSign_eq_one_or {n : ℕ} (c : CubicalCell X ι n) :
    cellSign θ c = 1 ∨ cellSign θ c = -1 :=
  θ.orientation_eq_one_or _

omit [Fintype ι] in
theorem cellSign_cellMap {n : ℕ} (c : CubicalCell X ι n) :
    cellSign θ (θ.cellMap c) = cellSign θ c :=
  θ.orientation_cellMap ℤ c

omit [Fintype ι] in
theorem cellSign_mul_self {n : ℕ} (c : CubicalCell X ι n) : cellSign θ c * cellSign θ c = 1 :=
  orientation_mul_orientation _ _ _

omit [Fintype ι] in
theorem cellSign_ne_zero {n : ℕ} (c : CubicalCell X ι n) : cellSign θ c ≠ 0 := fun h0 ↦ by
  have := cellSign_mul_self θ c
  rw [h0, zero_mul] at this
  exact zero_ne_one this

open Classical in
/-- The reflected potentials, extended by zero, on the window: the pullback plus the shift. -/
theorem extendCells_slabMirrorVar_fst {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') {c : CubicalCell X ι k}
    (hc : c ∈ slabWindowCells e hfin δ o H k) :
    extendCells _ (slabMirrorVar θ r hθ hoH hHo D).1 c =
      pullback θ.toFun θ.dirs θ.sign e k (extendCells _ D.1) c +
        (fun c' : CubicalCell X ι k ↦
          if orientation (R := ℤ) θ.dirs θ.sign (c'.dirs : Finset ι) = -1 then r else 0) c := by
  rw [extendCells_of_mem _ hc, θ.pullback_eq,
    extendCells_of_mem _ (cellMap_mem_slabWindowCells θ hθ hoH hHo hc), ← θ.intCast_orientation]
  rfl

open Classical in
theorem extendCells_slabMirrorVar_snd {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') {σ : CubicalCell X ι (k + 1)}
    (hσ : σ ∈ slabWindowCells e hfin δ o H (k + 1)) :
    extendCells _ (slabMirrorVar θ r hθ hoH hHo D).2 σ =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (extendCells _ D.2) σ := by
  rw [extendCells_of_mem _ hσ, θ.pullback_eq,
    extendCells_of_mem _ (cellMap_mem_slabWindowCells θ hθ hoH hHo hσ)]
  rfl

/-- **The field strength of the reflected variables is the reflected field strength**:
`F'(σ) = s(σ) F(θ σ)` on the window. -/
theorem slabField_slabMirrorVar {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') {σ : CubicalCell X ι (k + 1)}
    (hσ : σ ∈ slabWindowCells e hfin δ o H (k + 1)) :
    slabField e hfin δ r (slabMirrorVar θ r hθ hoH hHo D) σ =
      (cellSign θ σ : ℝ) * slabField e hfin δ r D (θ.cellMap σ) := by
  classical
  have hface : ∀ j b, extendCells _ (slabMirrorVar θ r hθ hoH hHo D).1 (σ.face e j b) =
      (pullback θ.toFun θ.dirs θ.sign e k (extendCells _ D.1) +
        fun c' : CubicalCell X ι k ↦
          if orientation (R := ℤ) θ.dirs θ.sign (c'.dirs : Finset ι) = -1 then r else 0)
        (σ.face e j b) := fun j b ↦
    extendCells_slabMirrorVar_fst θ r hθ hoH hHo D
      ((mem_windowCells hfin).2 (face_mem_heightWindow ((mem_windowCells hfin).1 hσ) j b))
  have hχ : coboundary e k (fun c' : CubicalCell X ι k ↦
      if orientation (R := ℤ) θ.dirs θ.sign (c'.dirs : Finset ι) = -1 then r else 0) = 0 :=
    coboundary_eq_zero_of_dirs fun c c' hcc ↦ by simp only [hcc]
  have h2 : extendCells _ (slabMirrorVar θ r hθ hoH hHo D).2 σ =
      orientation θ.dirs θ.sign (σ.dirs : Finset ι) * extendCells _ D.2 (θ.cellMap σ) := by
    rw [extendCells_slabMirrorVar_snd θ r hθ hoH hHo D hσ, θ.pullback_eq]
  rw [slabField, coboundary_eq_of_eq_on_faces hface, map_add, Pi.add_apply, hχ,
    Pi.zero_apply, add_zero, θ.coboundary_pullback, θ.pullback_eq, h2, slabField,
    ← θ.intCast_orientation]
  push_cast
  ring

/-- **The curl of the reflected variables is the reflected curl**: `dz'(Q) = s(Q) dz(θ Q)`. -/
theorem slabCurl_slabMirrorVar {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') {Q : CubicalCell X ι (k + 2)}
    (hQ : Q ∈ slabWindowCells e hfin δ o H (k + 2)) :
    slabCurl e hfin δ (slabMirrorVar θ r hθ hoH hHo D) Q =
      cellSign θ Q * slabCurl e hfin δ D (θ.cellMap Q) := by
  have hface : ∀ j b, extendCells _ (slabMirrorVar θ r hθ hoH hHo D).2 (Q.face e j b) =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (extendCells _ D.2) (Q.face e j b) := fun j b ↦
    extendCells_slabMirrorVar_snd θ r hθ hoH hHo D
      ((mem_windowCells hfin).2 (face_mem_heightWindow ((mem_windowCells hfin).1 hQ) j b))
  rw [slabCurl, coboundary_eq_of_eq_on_faces hface, θ.coboundary_pullback, θ.pullback_eq,
    slabCurl]

end Field

/-! ### The reflected variables of an assembled slab -/

section Assemble

variable (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

omit [LinearOrder ι] in
theorem slabValue_val {M : Type*} [Zero M] {o H : ℤ} {n : ℕ}
    (u : slabWindowCells e hfin δ o H n → M) (c : slabWindowCells e hfin δ o H n) :
    slabValue u c.1 = u c := by
  simp [slabValue, c.2]

omit [LinearOrder ι] in
theorem assembleCells_eq_slabValue {M : Type*} [Zero M] (v : X) (o o' H : ℤ) {n : ℕ}
    (x : collarCells e hfin δ o n → M) (w : interiorCells e hfin δ o H n → M)
    (x' : collarCells e hfin δ o' n → M) (c : slabWindowCells e hfin δ o H n) :
    assembleCells e hfin δ v o o' H x w x' c =
      slabValue (assembleCells e hfin δ v o o' H x w x') c.1 :=
  (slabValue_val _ c).symm

omit [LinearOrder ι] in
include hθ in
/-- **The reflection of assembled cells**: for a slab from the level `o` to the level `o'` along
`v` and its mirror slab from `o'` to `o` along `v'`, a pointwise map `f` trivial on the collars,
and a reflection carrying the lower collar of the slab to the upper collar of its mirror
(`θ c = c + v'`) and the upper collar of the slab to the lower collar of its mirror
(`θ (c + v) = c`), reflecting the assembled cells of the mirror assembles the reflected interior
with the collars exchanged. -/
theorem assembleCells_windowMirror {M : Type*} [Zero M] (hδ0 : 0 ≤ δ)
    (hδ : δ = 0 ∨ ∑ i, |h (e i)| ≤ δ + 1) {v v' : X} {o o' : ℤ} (hoH : o + (h v' + o) = 2 * a)
    (hHo : h v + o' + o' = 2 * a) (hgap : o + δ + δ < h v + o') (hgap' : o' + δ + δ < h v' + o)
    {n : ℕ} (hcol : ∀ c ∈ collarCells e hfin δ o n, θ.cellMap c = cellTranslate v' c)
    (hcol' : ∀ c ∈ collarCells e hfin δ o' n, θ.cellMap (cellTranslate v c) = c)
    (f : CubicalCell X ι n → M → M) (hf : ∀ c ∈ collarCells e hfin δ o n, ∀ A, f c A = A)
    (hf' : ∀ c ∈ collarCells e hfin δ o' n, ∀ A, f (cellTranslate v c) A = A)
    (x : collarCells e hfin δ o' n → M) (w : interiorCells e hfin δ o' (h v' + o) n → M)
    (x' : collarCells e hfin δ o n → M) (c : slabWindowCells e hfin δ o (h v + o') n) :
    f c.1 (assembleCells e hfin δ v' o' o (h v' + o) x w x' (windowMirror θ hθ hoH hHo n c)) =
      assembleCells e hfin δ v o o' (h v + o') x'
        (fun c ↦ f c.1 (w (interiorMirror θ hθ hoH hHo n c))) x c := by
  have hH0 : o ≤ h v + o' := by omega
  have hH0' : o' ≤ h v' + o := by omega
  rw [assembleCells_eq_slabValue, assembleCells_eq_slabValue]
  rcases slabWindowCells_cases (e := e) (hfin := hfin) hδ0 hδ (o₁ := o') rfl c with h1 | h1 | h1
  · have hm : (windowMirror θ hθ hoH hHo n c).1 = cellTranslate v' c.1 := hcol c.1 h1
    rw [hm, slabValue_assembleCells_upper hgap' x w x' h1,
      slabValue_assembleCells_lower hH0 x' _ x h1, hf c.1 h1]
  · set c₀ := cellTranslate (-v) c.1
    have hc : c.1 = cellTranslate v c₀ := (cellTranslate_cellTranslate_neg v c.1).symm
    have hm : (windowMirror θ hθ hoH hHo n c).1 = c₀ := by
      change θ.cellMap c.1 = c₀
      rw [hc, hcol' c₀ h1]
    rw [hm, slabValue_assembleCells_lower hH0' x w x' h1, hc,
      slabValue_assembleCells_upper hgap x' _ x h1, hf' c₀ h1]
  · have hi := cellMap_mem_interiorCells θ hθ hoH hHo h1
    rw [show (windowMirror θ hθ hoH hHo n c).1 = θ.cellMap c.1 from rfl,
      slabValue_assembleCells_interior hδ0 x w x' hi,
      slabValue_assembleCells_interior hδ0 x' _ x h1]
    rfl

include hθ in
/-- **The reflected variables of an assembled mirror slab** ([LP1], proof of
`thm:slab-operators`, reflection): for a slab from the level `o` to `o'` along `v` and its mirror
slab from `o'` to `o` along `v'`, if the reflection carries the lower collar of the slab to the
upper collar of its mirror and the upper collar of the slab to the lower collar of its mirror,
with orientation `1`, the reflected variables of the mirror slab are assembled from its upper
collar as the lower one, its reflected interior, and its lower collar as the upper one: the
hypothesis `hΘ` of `transferOp_sigmaSlabKernel_reflect_of_fixed`. -/
theorem slabMirrorVar_slabAssemble (hδ0 : 0 ≤ δ) (hδ : δ = 0 ∨ ∑ i, |h (e i)| ≤ δ + 1)
    {v v' : X} {o o' H H' : ℤ} (hH : H = h v + o') (hH' : H' = h v' + o)
    (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
    (hgap : o + δ + δ < h v + o') (hgap' : o' + δ + δ < h v' + o)
    (hcol : ∀ (n : ℕ), ∀ c ∈ collarCells e hfin δ o n,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ (n : ℕ), ∀ c ∈ collarCells e hfin δ o' n,
      θ.cellMap (cellTranslate v c) = c ∧ cellSign θ c = 1)
    (y : CollarCellVar e hfin δ ℝ ℤ k o') (w : InteriorCellVar e hfin δ ℝ ℤ k o' H')
    (y' : CollarCellVar e hfin δ ℝ ℤ k o) :
    slabMirrorVar θ r hθ hoH hHo (slabAssemble e hfin δ v' o' o H' y w y') =
      slabAssemble e hfin δ v o o' H y' (mirrorInterior θ r hθ hoH hHo w) y := by
  subst hH hH'
  refine Prod.ext (funext fun c ↦ ?_) (funext fun σ ↦ ?_)
  · exact assembleCells_windowMirror θ hθ hδ0 hδ hoH hHo hgap hgap'
      (fun c hc ↦ (hcol k c hc).1) (fun c hc ↦ (hcol' k c hc).1) (mirrorPotential θ r)
      (fun c hc A ↦ by simp [mirrorPotential, (hcol k c hc).2])
      (fun c hc A ↦ by
        have hs : cellSign θ (cellTranslate v c) = 1 := (hcol' k c hc).2
        simp [mirrorPotential, hs]) y.1 w.1 y'.1 c
  · exact assembleCells_windowMirror θ hθ hδ0 hδ hoH hHo hgap hgap'
      (fun c hc ↦ (hcol (k + 1) c hc).1) (fun c hc ↦ (hcol' (k + 1) c hc).1)
      (fun c z ↦ cellSign θ c * z) (fun c hc A ↦ by simp [(hcol (k + 1) c hc).2])
      (fun c hc A ↦ by
        have hs : cellSign θ (cellTranslate v c) = 1 := (hcol' (k + 1) c hc).2
        simp [hs]) y.2 w.2 y'.2 σ

end Assemble

/-! ### The data of the reflected variables at the cells cut by a level -/

section Cut

variable (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

open Classical in
include hθ in
/-- The reflected potentials, extended by zero, agree with the pulled-back potentials of the
mirror slab on every cell outside the window or of orientation `1`. -/
theorem extendCells_slabMirrorVar_fst_eq_pullback {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') {c : CubicalCell X ι k}
    (hc : c ∈ slabWindowCells e hfin δ o H k → cellSign θ c = 1) :
    extendCells _ (slabMirrorVar θ r hθ hoH hHo D).1 c =
      pullback θ.toFun θ.dirs θ.sign e k (extendCells _ D.1) c := by
  by_cases hw : c ∈ slabWindowCells e hfin δ o H k
  · have h1 : orientation (R := ℤ) θ.dirs θ.sign (c.dirs : Finset ι) = 1 := hc hw
    rw [extendCells_slabMirrorVar_fst θ r hθ hoH hHo D hw]
    simp only [h1]
    norm_num
  · have hw' : θ.cellMap c ∉ slabWindowCells e hfin δ o' H' k := fun h' ↦ hw (by
      simpa only [θ.cellMap_cellMap] using cellMap_mem_slabWindowCells θ hθ
        ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH) h')
    rw [extendCells_of_not_mem _ hw, θ.pullback_eq, extendCells_of_not_mem _ hw', mul_zero]

open Classical in
include hθ in
/-- The reflected integers, extended by zero, are the pulled-back integers of the mirror slab. -/
theorem extendCells_slabMirrorVar_snd_eq_pullback {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') :
    extendCells _ (slabMirrorVar θ r hθ hoH hHo D).2 =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (extendCells _ D.2) := by
  funext σ
  by_cases hw : σ ∈ slabWindowCells e hfin δ o H (k + 1)
  · exact extendCells_slabMirrorVar_snd θ r hθ hoH hHo D hw
  · have hw' : θ.cellMap σ ∉ slabWindowCells e hfin δ o' H' (k + 1) := fun h' ↦ hw (by
      simpa only [θ.cellMap_cellMap] using cellMap_mem_slabWindowCells θ hθ
        ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH) h')
    rw [extendCells_of_not_mem _ hw, θ.pullback_eq, extendCells_of_not_mem _ hw', mul_zero]

variable (hfin) in
open Classical in
/-- **The reversal indicator of a window**: `1` on the cells of the window `[o, H]` reversed by the
reflection, `0` elsewhere; `r` times it is the shift of the reflected potentials
(`extendCells_slabMirrorVar_fst_eq_pullback_add`). -/
noncomputable def reversalIndicator (δ o H : ℤ) (k : ℕ) : CubicalCell X ι k → ℝ :=
  fun c ↦ if c ∈ slabWindowCells e hfin δ o H k ∧ cellSign θ c = -1 then 1 else 0

include hθ in
/-- **The reflected potentials, extended by zero**, are the pulled-back potentials of the mirror
slab plus `r` on the reversed cells of the window. -/
theorem extendCells_slabMirrorVar_fst_eq_pullback_add {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') :
    extendCells _ (slabMirrorVar θ r hθ hoH hHo D).1 =
      pullback θ.toFun θ.dirs θ.sign e k (extendCells _ D.1) +
        r • reversalIndicator hfin θ δ o H k := by
  classical
  funext c
  by_cases hw : c ∈ slabWindowCells e hfin δ o H k
  · rw [extendCells_slabMirrorVar_fst θ r hθ hoH hHo D hw]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reversalIndicator, hw, true_and]
    split_ifs <;> simp
  · rw [extendCells_slabMirrorVar_fst_eq_pullback θ r hθ hoH hHo D (fun h' ↦ absurd h' hw)]
    simp [reversalIndicator, hw]

/-- **The reversal indicator of a window is closed at a cell whose faces in the window keep their
orientation.** -/
theorem coboundary_reversalIndicator_eq_zero {o H : ℤ} {σ : CubicalCell X ι (k + 1)}
    (hface : ∀ j b, σ.face e j b ∈ slabWindowCells e hfin δ o H k →
      cellSign θ (σ.face e j b) = 1) :
    coboundary e k (reversalIndicator hfin θ δ o H k) σ = 0 := by
  classical
  rw [coboundary_eq_of_eq_on_faces (u' := 0) fun j b ↦ ?_, map_zero, Pi.zero_apply]
  rw [Pi.zero_apply, reversalIndicator, ite_eq_right_iff]
  rintro ⟨hw, hs⟩
  rw [hface j b hw] at hs
  exact absurd hs (by decide)

include hθ in
/-- **The reflected potentials at the cells cut by the upper level** ([LP1], proof of
`thm:slab-operators`, reflection: "the two boundary phases exchange their roles"): for a slab
from `o` to `h v + o'` and its mirror slab from `o'` to `H'`, if the reflection carries every cell
`v + σ` cut by the upper level of the slab to the cell `σ` cut by the lower level of the mirror
slab with orientation `-1`, and the reversal indicator of the window of the slab is closed at
`v + σ` (e.g. when the faces of `v + σ` in the window have orientation `1`,
`coboundary_reversalIndicator_eq_zero`), the data of the reflected potentials at the cut cells
of the upper level are the data of the mirror slab at the cut cells of its lower level. -/
theorem cutLower_slabMirrorVar_fst {v : X} {o o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : h v + o' + o' = 2 * a)
    (hcut : ∀ σ ∈ cutCells e hfin o' (k + 1), θ.cellMap (cellTranslate v σ) = σ ∧
      cellSign θ (cellTranslate v σ) = -1)
    (hface : ∀ σ ∈ cutCells e hfin o' (k + 1),
      coboundary e k (reversalIndicator hfin θ 0 o (h v + o') k) (cellTranslate v σ) = 0)
    (D : SlabCellVar e hfin 0 ℝ ℤ k o' H') :
    cutLower e hfin v o' (slabMirrorVar θ r hθ hoH hHo D).1 = cutUpper e hfin D.1 := by
  funext σ
  obtain ⟨h1, h2⟩ := hcut σ.1 σ.2
  rw [cutLower, cutUpper, extendCells_slabMirrorVar_fst_eq_pullback_add θ r hθ hoH hHo D,
    map_add, coboundary_smul, Pi.add_apply, Pi.smul_apply, hface σ.1 σ.2, smul_zero, add_zero,
    θ.coboundary_pullback, θ.pullback_eq, h1, ← θ.intCast_orientation]
  change -(((cellSign θ (cellTranslate v σ.1) : ℤ) : ℝ) * _) = _
  rw [h2]
  push_cast
  ring

include hθ in
/-- **The reflected integers at the cells cut by the upper level**: the data of the mirror slab at
the cut cells of its lower level, when the reflection carries the cut cell `v + σ` to `σ` with
orientation `-1`. -/
theorem cutLower_slabMirrorVar_snd {v : X} {o o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : h v + o' + o' = 2 * a)
    (hcut : ∀ σ ∈ cutCells e hfin o' (k + 2), θ.cellMap (cellTranslate v σ) = σ ∧
      cellSign θ (cellTranslate v σ) = -1)
    (D : SlabCellVar e hfin 0 ℝ ℤ k o' H') :
    cutLower e hfin v o' (slabMirrorVar θ r hθ hoH hHo D).2 = cutUpper e hfin D.2 := by
  funext σ
  obtain ⟨h1, h2⟩ := hcut σ.1 σ.2
  have h2' : orientation (R := ℤ) θ.dirs θ.sign ((cellTranslate v σ.1).dirs : Finset ι) = -1 :=
    h2
  rw [cutLower, cutUpper, extendCells_slabMirrorVar_snd_eq_pullback θ r hθ hoH hHo D,
    θ.coboundary_pullback, θ.pullback_eq, h1, h2']
  ring

end Cut

/-! ### The reflected interior preserves the interior measure -/

section Measure

variable (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

/-- **The reflected variables depend measurably on the variables of the mirror slab.** -/
theorem measurable_slabMirrorVar {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) :
    Measurable (slabMirrorVar θ r hθ hoH hHo :
      SlabCellVar e hfin δ ℝ ℤ k o' H' → SlabCellVar e hfin δ ℝ ℤ k o H) := by
  refine Measurable.prodMk (Measurable.of_eval fun c ↦ ?_) (Measurable.of_eval fun σ ↦ ?_)
  · unfold mirrorPotential
    exact ((measurable_const_mul _).add measurable_const).comp
      ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_of_countable _).comp ((measurable_pi_apply _).comp measurable_snd)

/-- **The shift of a reversed potential preserves the box measure**: `A ↦ r - A` on `(0, r]`. -/
theorem measurePreserving_neg_add_Ioc (r : ℝ) :
    MeasurePreserving (fun A : ℝ ↦ -A + r) (volume.restrict (Set.Ioc 0 (0 + r)))
      (volume.restrict (Set.Ioc 0 (0 + r))) := by
  have hneg : MeasurePreserving (fun A : ℝ ↦ -1 * A) volume volume :=
    ⟨measurable_const_mul _, by rw [Real.map_volume_mul_left (by norm_num)]; simp⟩
  have hmp : MeasurePreserving (fun A : ℝ ↦ -A + r) volume volume := by
    have := (measurePreserving_add_right volume r).comp hneg
    convert this using 1
    funext A
    simp
  have h1 := hmp.restrict_preimage (s := Set.Ioc 0 (0 + r)) measurableSet_Ioc
  have hpre : (fun A : ℝ ↦ -A + r) ⁻¹' Set.Ioc 0 (0 + r) = Set.Ico 0 r := by
    ext A
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico, zero_add]
    constructor <;> intro hA <;> constructor <;> linarith [hA.1, hA.2]
  rw [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at h1
  simpa only [zero_add] using h1

omit [Fintype ι] in
theorem measurePreserving_mirrorPotential {n : ℕ} (c : CubicalCell X ι n) :
    MeasurePreserving (mirrorPotential θ r c) (volume.restrict (Set.Ioc 0 (0 + r)))
      (volume.restrict (Set.Ioc 0 (0 + r))) := by
  rcases cellSign_eq_one_or θ c with hs | hs
  · have : mirrorPotential θ r c = id := by
      funext A
      simp [mirrorPotential, hs]
    rw [this]
    exact MeasurePreserving.id _
  · have : mirrorPotential θ r c = fun A ↦ -A + r := by
      funext A
      simp [mirrorPotential, hs]
    rw [this]
    exact measurePreserving_neg_add_Ioc r

omit [Fintype ι] in
theorem measurePreserving_cellSign_mul {n : ℕ} (c : CubicalCell X ι n) :
    MeasurePreserving (fun z : ℤ ↦ cellSign θ c * z) Measure.count Measure.count := by
  rcases cellSign_eq_one_or θ c with hs | hs
  · simp only [hs, one_mul]
    exact MeasurePreserving.id _
  · simp only [hs, neg_one_mul]
    exact MeasurableEquiv.measurePreserving_count (MeasurableEquiv.neg ℤ)

include hθ in
/-- **The reflected interior preserves the interior measure** (the box measure `(0, r]` on the
potentials, counting measure on the integers): a bijection of the cells and coordinatewise
measure-preserving maps. -/
theorem measurePreserving_mirrorInterior {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) :
    MeasurePreserving (mirrorInterior θ r hθ hoH hHo)
      (interiorMeasure e hfin δ k (volume.restrict (Set.Ioc 0 (0 + r))) Measure.count o' H')
      (interiorMeasure e hfin δ k (volume.restrict (Set.Ioc 0 (0 + r))) Measure.count o H) := by
  have hperm : ∀ {n : ℕ} {β : Type} [MeasurableSpace β] (μ : Measure β) [SigmaFinite μ],
      MeasurePreserving (fun A : interiorCells e hfin δ o' H' n → β ↦
        fun c ↦ A (interiorMirror (hfin := hfin) (δ := δ) θ hθ hoH hHo n c))
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
    intro n β _ μ _
    have h := measurePreserving_arrowCongr' (fun _ ↦ μ) (fun _ ↦ μ)
      (interiorMirror (hfin := hfin) (δ := δ) θ hθ hoH hHo n).symm (MeasurableEquiv.refl β)
      fun _ ↦ MeasurePreserving.id μ
    have hfun : ⇑(MeasurableEquiv.arrowCongr'
        (interiorMirror (hfin := hfin) (δ := δ) θ hθ hoH hHo n).symm (MeasurableEquiv.refl β)) =
        fun A c ↦ A (interiorMirror θ hθ hoH hHo n c) := by
      funext A c
      rfl
    rwa [hfun] at h
  have h1 : MeasurePreserving (fun A : interiorCells e hfin δ o' H' k → ℝ ↦
      fun c ↦ mirrorPotential θ r c.1 (A (interiorMirror θ hθ hoH hHo k c)))
      (Measure.pi fun _ ↦ volume.restrict (Set.Ioc 0 (0 + r)))
      (Measure.pi fun _ ↦ volume.restrict (Set.Ioc 0 (0 + r))) :=
    (measurePreserving_pi (ι := interiorCells e hfin δ o H k)
      (fun _ ↦ volume.restrict (Set.Ioc 0 (0 + r))) (fun _ ↦ volume.restrict (Set.Ioc 0 (0 + r)))
      (f := fun c ↦ mirrorPotential θ r c.1)
      fun c ↦ measurePreserving_mirrorPotential θ r c.1).comp (hperm _)
  have h2 : MeasurePreserving (fun z : interiorCells e hfin δ o' H' (k + 1) → ℤ ↦
      fun σ ↦ cellSign θ σ.1 * z (interiorMirror θ hθ hoH hHo (k + 1) σ))
      (Measure.pi fun _ ↦ (Measure.count : Measure ℤ))
      (Measure.pi fun _ ↦ (Measure.count : Measure ℤ)) :=
    (measurePreserving_pi (ι := interiorCells e hfin δ o H (k + 1))
      (fun _ ↦ (Measure.count : Measure ℤ)) (fun _ ↦ (Measure.count : Measure ℤ))
      (f := fun σ z ↦ cellSign θ σ.1 * z)
      fun σ ↦ measurePreserving_cellSign_mul θ σ.1).comp (hperm _)
  have hprod : mirrorInterior θ r hθ hoH hHo = Prod.map
      (fun A : interiorCells e hfin δ o' H' k → ℝ ↦
        fun c ↦ mirrorPotential θ r c.1 (A (interiorMirror θ hθ hoH hHo k c)))
      (fun z : interiorCells e hfin δ o' H' (k + 1) → ℤ ↦
        fun σ ↦ cellSign θ σ.1 * z (interiorMirror θ hθ hoH hHo (k + 1) σ)) := rfl
  rw [hprod]
  exact h1.prod h2

omit [Fintype ι] in
/-- The shift of a reversed potential is an involution. -/
theorem mirrorPotential_mirrorPotential {n : ℕ} (c : CubicalCell X ι n) (A : ℝ) :
    mirrorPotential θ r c (mirrorPotential θ r c A) = A := by
  rcases cellSign_eq_one_or θ c with hs | hs <;> simp [mirrorPotential, hs]

include hθ in
/-- **The reflected interior is an involution**: reflecting back from the slab onto its mirror
slab returns the interior variables. -/
theorem mirrorInterior_mirrorInterior {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (w : InteriorCellVar e hfin δ ℝ ℤ k o' H') :
    mirrorInterior θ r hθ ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH)
      (mirrorInterior θ r hθ hoH hHo w) = w := by
  refine Prod.ext (funext fun c ↦ ?_) (funext fun σ ↦ ?_)
  · change mirrorPotential θ r c.1 (mirrorPotential θ r (θ.cellMap c.1)
      (w.1 (interiorMirror θ hθ hoH hHo k (interiorMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) k c)))) = w.1 c
    rw [show interiorMirror θ hθ hoH hHo k (interiorMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) k c) = c from Subtype.ext (θ.cellMap_cellMap c.1)]
    rw [show mirrorPotential θ r (θ.cellMap c.1) = mirrorPotential θ r c.1 by
      funext A; simp only [mirrorPotential, cellSign_cellMap]]
    exact mirrorPotential_mirrorPotential θ r c.1 _
  · change cellSign θ σ.1 * (cellSign θ (θ.cellMap σ.1) *
      w.2 (interiorMirror θ hθ hoH hHo (k + 1) (interiorMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) (k + 1) σ))) = w.2 σ
    rw [show interiorMirror θ hθ hoH hHo (k + 1) (interiorMirror θ hθ
        ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH) (k + 1) σ) = σ from
      Subtype.ext (θ.cellMap_cellMap σ.1), cellSign_cellMap, ← mul_assoc, cellSign_mul_self,
      one_mul]

include hθ in
/-- **The reflected variables are an involution**: reflecting back from the slab onto its mirror
slab returns the variables of the mirror slab. -/
theorem slabMirrorVar_slabMirrorVar {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) (D : SlabCellVar e hfin δ ℝ ℤ k o' H') :
    slabMirrorVar θ r hθ ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH)
      (slabMirrorVar θ r hθ hoH hHo D) = D := by
  refine Prod.ext (funext fun c ↦ ?_) (funext fun σ ↦ ?_)
  · change mirrorPotential θ r c.1 (mirrorPotential θ r (θ.cellMap c.1)
      (D.1 (windowMirror θ hθ hoH hHo k (windowMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) k c)))) = D.1 c
    rw [show windowMirror θ hθ hoH hHo k (windowMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) k c) = c from Subtype.ext (θ.cellMap_cellMap c.1)]
    rw [show mirrorPotential θ r (θ.cellMap c.1) = mirrorPotential θ r c.1 by
      funext A; simp only [mirrorPotential, cellSign_cellMap]]
    exact mirrorPotential_mirrorPotential θ r c.1 _
  · change cellSign θ σ.1 * (cellSign θ (θ.cellMap σ.1) *
      D.2 (windowMirror θ hθ hoH hHo (k + 1) (windowMirror θ hθ ((add_comm o' H).trans hHo)
        ((add_comm H' o).trans hoH) (k + 1) σ))) = D.2 σ
    rw [show windowMirror θ hθ hoH hHo (k + 1) (windowMirror θ hθ
        ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH) (k + 1) σ) = σ from
      Subtype.ext (θ.cellMap_cellMap σ.1), cellSign_cellMap, ← mul_assoc, cellSign_mul_self,
      one_mul]

/-- **The reflected interior as a measurable equivalence** from the interior variables of the
mirror slab onto those of the slab (an involution for `o' = o`, `H' = H`). -/
noncomputable def mirrorInteriorEquiv {o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a) :
    InteriorCellVar e hfin δ ℝ ℤ k o' H' ≃ᵐ InteriorCellVar e hfin δ ℝ ℤ k o H where
  toFun := mirrorInterior θ r hθ hoH hHo
  invFun := mirrorInterior θ r hθ ((add_comm o' H).trans hHo) ((add_comm H' o).trans hoH)
  left_inv := mirrorInterior_mirrorInterior θ r hθ hoH hHo
  right_inv := mirrorInterior_mirrorInterior θ r hθ ((add_comm o' H).trans hHo)
    ((add_comm H' o).trans hoH)
  measurable_toFun := (measurePreserving_mirrorInterior θ r hθ hoH hHo).measurable
  measurable_invFun := (measurePreserving_mirrorInterior θ r hθ ((add_comm o' H).trans hHo)
    ((add_comm H' o).trans hoH)).measurable

@[simp]
theorem coe_mirrorInteriorEquiv {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) :
    ⇑(mirrorInteriorEquiv (hfin := hfin) (δ := δ) (k := k) θ r hθ hoH hHo) =
      mirrorInterior θ r hθ hoH hHo :=
  rfl

end Measure

/-! ### The slab weight of the reflected variables -/

section Weight

variable (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

omit [LinearOrder ι] [Fintype ι] in
include hθ in
/-- A product over the interior cells of the mirror slab is the product over the interior cells
of the slab of the reflected factors. -/
theorem prod_interiorCells_cellMap [Finite ι] {M : Type*} [CommMonoid M] {o H o' H' : ℤ}
    (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) {n : ℕ} (g : CubicalCell X ι n → M) :
    ∏ c ∈ interiorCells e hfin δ o H n, g (θ.cellMap c) =
      ∏ c ∈ interiorCells e hfin δ o' H' n, g c :=
  Finset.prod_nbij' θ.cellMap θ.cellMap (fun _ hc ↦ cellMap_mem_interiorCells θ hθ hoH hHo hc)
    (fun _ hc ↦ cellMap_mem_interiorCells θ hθ ((add_comm o' H).trans hHo)
      ((add_comm H' o).trans hoH) hc) (fun c _ ↦ θ.cellMap_cellMap c)
    (fun c _ ↦ θ.cellMap_cellMap c) fun _ _ ↦ rfl

include hθ in
/-- **The slab weight of the reflected variables** with the symmetric collar split `1/4`: for a
slab from the level `o` to `o'` along `v` and its mirror slab from `o'` to `o` along `v'`, the
interior Gaussians and curl constraints of the mirror slab are reflected onto those of the slab
and its two collar Gaussians exchanged, when the collars hold no `(k + 2)`-cells. -/
theorem slabWeight_slabMirrorVar (hδ0 : 0 ≤ δ) {v v' : X} {o o' H H' : ℤ}
    (hH : H = h v + o') (hH' : H' = h v' + o) (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
    (hH0 : o ≤ h v + o')
    (hcol : ∀ c ∈ collarCells e hfin δ o (k + 1), θ.cellMap c = cellTranslate v' c)
    (hcol' : ∀ c ∈ collarCells e hfin δ o' (k + 1), θ.cellMap (cellTranslate v c) = c)
    (hcube : collarCells e hfin δ o (k + 2) = ∅) (hcube' : collarCells e hfin δ o' (k + 2) = ∅)
    (D : SlabCellVar e hfin δ ℝ ℤ k o' H') :
    slabWeight e hfin δ r (fun _ ↦ 1 / 4) v o' (slabMirrorVar θ r hθ hoH hHo D) =
      slabWeight e hfin δ r (fun _ ↦ 1 / 4) v' o D := by
  subst hH hH'
  have hF : ∀ σ ∈ slabWindowCells e hfin δ o (h v + o') (k + 1),
      slabField e hfin δ r (slabMirrorVar θ r hθ hoH hHo D) σ ^ 2 =
        slabField e hfin δ r D (θ.cellMap σ) ^ 2 := fun σ hσ ↦ by
    have hs : ((cellSign θ σ : ℤ) : ℝ) ^ 2 = 1 := by
      rw [sq]; exact_mod_cast cellSign_mul_self θ σ
    rw [slabField_slabMirrorVar θ r hθ hoH hHo D hσ, mul_pow, hs, one_mul]
  have hC : ∀ Q ∈ slabWindowCells e hfin δ o (h v + o') (k + 2),
      (slabCurl e hfin δ (slabMirrorVar θ r hθ hoH hHo D) Q = 0 ↔
        slabCurl e hfin δ D (θ.cellMap Q) = 0) := fun Q hQ ↦ by
    rw [slabCurl_slabMirrorVar θ r hθ hoH hHo D hQ, mul_eq_zero,
      or_iff_right (cellSign_ne_zero θ Q)]
  simp only [slabWeight, hcube, hcube', Finset.prod_empty, mul_one]
  have hI : ∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
      Real.exp (-slabField e hfin δ r (slabMirrorVar θ r hθ hoH hHo D) σ ^ 2 / 2) =
      ∏ σ ∈ interiorCells e hfin δ o' (h v' + o) (k + 1),
        Real.exp (-slabField e hfin δ r D σ ^ 2 / 2) := by
    rw [← prod_interiorCells_cellMap θ hθ hoH hHo
      (fun σ ↦ Real.exp (-slabField e hfin δ r D σ ^ 2 / 2))]
    refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    rw [hF σ (mem_slabWindowCells_of_mem_interiorCells hδ0 hσ)]
  have hQ : ∏ Q ∈ interiorCells e hfin δ o (h v + o') (k + 2),
      (if slabCurl e hfin δ (slabMirrorVar θ r hθ hoH hHo D) Q = 0 then (1 : ℝ) else 0) =
      ∏ Q ∈ interiorCells e hfin δ o' (h v' + o) (k + 2),
        (if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) := by
    rw [← prod_interiorCells_cellMap θ hθ hoH hHo
      (fun Q ↦ if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    rw [if_congr (hC Q (mem_slabWindowCells_of_mem_interiorCells hδ0 hQ)) rfl rfl]
  have hL : ∏ c ∈ collarCells e hfin δ o (k + 1),
      Real.exp (-((1 / 4 : ℝ) * slabField e hfin δ r (slabMirrorVar θ r hθ hoH hHo D) c ^ 2)) =
      ∏ c ∈ collarCells e hfin δ o (k + 1),
        Real.exp (-((1 / 2 - 1 / 4 : ℝ) * slabField e hfin δ r D (cellTranslate v' c) ^ 2)) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [hF c (mem_slabWindowCells_of_mem_collarCells hH0 hc), hcol c hc]
    norm_num
  have hU : ∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-((1 / 2 - 1 / 4 : ℝ) *
        slabField e hfin δ r (slabMirrorVar θ r hθ hoH hHo D) (cellTranslate v c) ^ 2)) =
      ∏ c ∈ collarCells e hfin δ o' (k + 1),
        Real.exp (-((1 / 4 : ℝ) * slabField e hfin δ r D c ^ 2)) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [hF _ (cellTranslate_mem_slabWindowCells hH0 (by ring) hc), hcol' c hc]
    norm_num
  rw [hI, hQ, hL, hU]
  ring

end Weight

/-! ### The reflection rule with fixed collars, for an integrand given pointwise -/

section Rule

open scoped Matrix

variable {O : Type*} {ofs : O → ℤ} {J : Type*} [MeasurableSpace J] [Countable J]
  [MeasurableSingletonClass J] {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂]
  [Zero M₁] [Zero M₂] [Finite O] [DecidableEq O] (μ₁ : Measure M₁) (μ₂ : Measure M₂)
  [SigmaFinite μ₁] [SigmaFinite μ₂]

omit [LinearOrder ι] in
/-- **The reflection rule at a fixed mirror, the reflected integrand given pointwise**
([LP1] `eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`): if the reflection of the variables
exchanges the collars unchanged and reflects the interior measure-preservingly, and the
integrand `G'` of the reflected slab is the adjoint of `G ∘ Θ`, the slab operators are adjoint. -/
theorem transferOp_sigmaSlabKernel_eq_adjoint {v v' : X} {a b : O} {H H' : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (G' : SlabCellVar e hfin δ M₁ M₂ k (ofs b) H' → Matrix J J ℂ)
    (Θ : SlabCellVar e hfin δ M₁ M₂ k (ofs b) H' → SlabCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (θ : InteriorCellVar e hfin δ M₁ M₂ k (ofs b) H' ≃ᵐ
      InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (hθ : MeasurePreserving θ (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
      (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H))
    (hΘ : ∀ y w y', Θ (slabAssemble e hfin δ v' (ofs b) (ofs a) H' y w y') =
      slabAssemble e hfin δ v (ofs a) (ofs b) H y' (θ w) y)
    (hGG : ∀ D, G' D = (G (Θ D))ᴴ)
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1)
          p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) ≠ ⊤) :
    transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs b) H')
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v' b a G') =
      ContinuousLinearMap.adjoint (transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v a b G)) := by
  have key := transferOp_sigmaSlabKernel_reflect_of_fixed μ₁ μ₂ G Θ θ hθ
    (ρ := fun _ ↦ MeasurableEquiv.refl _) (fun _ ↦ MeasurePreserving.id _) (Equiv.refl J) hΘ
    hG h2
  have hG' : (fun D ↦ ((G (Θ D)).submatrix id (Equiv.refl J))ᴴ) = G' := by
    funext D
    rw [hGG D, Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [hG'] at key
  refine key.trans (ContinuousLinearMap.ext fun f ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply]
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans (ae_of_all _ fun z ↦ rfl))

end Rule

end CubicalCochain
