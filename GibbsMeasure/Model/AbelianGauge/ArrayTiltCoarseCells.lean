/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.ArrayTilt

/-!
# The array tilt over the coarse cells

On a rectangular torus `ℤⁱ ⧸ Γ` carrying a fine cell structure `(n, A, W)`, the copies `[g]` of
the whole-torus array tilt `V = ∑_{[g]} O ∘ g*` ([LP1, eq:slab-two-arrays]) are grouped by the
cell of a coarse structure `(n, A', m W)` (`W ∣ A' - A`) holding their fine cell `g Q₀`: the
parts are LP1's coarse contents `∑_{Q_κ ⊂ Q'_κ'} O^{[κ]}` (`thm:diag-amplification`).

* `foldOn S`: the part `∑_{[g] ∈ S} O(g* ũ)` of the folded array over a set `S` of copies;
  `lift_arrayTilt_eq_sum_foldOn`: the array is the sum of its parts over the fibers of any map;
  `foldOn_torusAct`: a copy `[g₀]` acting on the field moves the parts, `S ↦ [g₀] S`;
  `foldOn_congr`: the part over `S` reads the field only on the cells `g c`, `[g] ∈ S`, `c` in the
  support of `O`; `norm_foldOn_le`: `|∑_S O ∘ g*| ≤ |S| |O|₁`.
* `layerIndex_mul`: the fine cell of `g h` is the image under `g` of the fine cell of `h`;
  `ediv_layerImage`: the coarse layer `⌊(l - d)/m⌋` of a fine layer `l` moves by a coarse layer
  map under a fine layer map with translation index `m μ + (1 - ε) d`.
* `torusCoarseIndex`: the coarse cell modulo the periods of a copy; `torusCoarseIndex_mul`: for a
  fine wall element `g` with translation indices `m μ + (1 - ε) d`, `[g] q` lies in the coarse cell
  `ε κ + layerImage ε μ 0` when `q` lies in `κ`. This covers the translations by `m` fine layers
  (`m` even) and the reflections in the coarse walls, which are not coarse wall elements of an
  even translation index; `map_mulLeft_coarseCopies`: they permute the coarse classes of copies.
* `mem_frameCell_layerIndex`, `mem_frameCell_coarse`: when `O` lives in the base cell, the copy
  `[g]` reads the field in the fine cell `layerIndex g` and in the coarse cell
  `⌊(layerIndex g - d)/m⌋`.
* `coarseTilt`: the coarse content `exp(t ∑_{[g] in κ} O ∘ g*)`; `prod_coarseTilt` (the tilt
  `e^{tV}` is the product of the coarse contents), `coarseTilt_torusAct`, `coarseTilt_torusPull`
  (the fine wall elements above move the contents), `conj_coarseTilt` (real for a real `O`),
  `norm_coarseTilt_le`, `continuous_coarseTilt`, `coarseTilt_congr` (locality).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays), §8.3 (eq:diag-coarse-widths, thm:diag-amplification).
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain AffineSignedPerm RandomField

namespace AffineSignedPerm

/-! ### Layer maps -/

/-- A layer map is affine: `layerImage e l κ = e κ + layerImage e l 0`. -/
theorem layerImage_eq_mul_add (e : ℤˣ) (l κ : ℤ) :
    layerImage e l κ = e * κ + layerImage e l 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [layerImage_one, layerImage_one, Units.val_one]; ring
  · rw [layerImage_neg_one, layerImage_neg_one, Units.val_neg, Units.val_one]; ring

/-- **The layer maps compose** like the wall elements (`IsWallElement.comp`). -/
theorem layerImage_layerImage (e e' : ℤˣ) (l l' κ : ℤ) :
    layerImage e l (layerImage e' l' κ) = layerImage (e * e') (e * l' + l) κ := by
  have h1 := two_mul_layerImage_add_one (e * e') (e * l' + l) κ
  have h2 := two_mul_layerImage_add_one e l (layerImage e' l' κ)
  have h3 := two_mul_layerImage_add_one e' l' κ
  rw [Units.val_mul] at h1
  have : 2 * layerImage e l (layerImage e' l' κ) = 2 * layerImage (e * e') (e * l' + l) κ := by
    linear_combination h2 - h1 + (e : ℤ) * h3
  omega

/-- **The coarse layer of a fine layer image**: under the fine layer map with sign `e` and
translation index `m μ + (1 - e) d`, the coarse layer `⌊(l - d)/m⌋` of the fine layer `l` moves by
the coarse layer map with sign `e` and translation index `μ`. -/
theorem ediv_layerImage {m : ℤ} (hm : 0 < m) (e : ℤˣ) (μ d l : ℤ) :
    (layerImage e (m * μ + (1 - e) * d) l - d) / m = layerImage e μ ((l - d) / m) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [layerImage_one, layerImage_one, Units.val_one, sub_self, zero_mul, add_zero,
      show l + m * μ - d = l - d + μ * m by ring, Int.add_mul_ediv_right _ _ hm.ne']
  · rw [layerImage_neg_one, layerImage_neg_one, Units.val_neg, Units.val_one]
    have hq := Int.emod_add_mul_ediv (l - d) m
    have h0 := Int.emod_nonneg (l - d) hm.ne'
    have h1 := Int.emod_lt_of_pos (l - d) hm
    refine ((Int.ediv_emod_unique (r := m - 1 - (l - d) % m) hm).2 ⟨?_, ?_, ?_⟩).1
    · linear_combination -hq
    · linarith
    · linarith

section Torus

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ}

/-- **The fine cell of a product** is the image of the fine cell of the second factor under the
layer maps of the first. -/
theorem layerIndex_mul (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) (g h : wallGroup n A W)
    {ε : α → ℤˣ} {lam : α → ℤ}
    (hg : IsWallElement n A W (dirs g.1) (signs g.1) (translationPart g.1) ε lam) :
    layerIndex (g * h) = fun a ↦ layerImage (ε a) (lam a) (layerIndex h a) := by
  obtain ⟨ε', lam', hh⟩ := h.2
  have hc := hg.comp hh
  rw [← dirs_mul, show (fun i ↦ signs h.1 i * signs g.1 (dirs h.1 i)) = signs (g.1 * h.1) from
    (signs_mul g.1 h.1).symm, ← translationPart_mul'] at hc
  rw [layerIndex_eq hn hW (g * h) hc, layerIndex_eq hn hW h hh]
  funext a
  rw [layerImage_layerImage, Pi.mul_apply]

/-- **A copy reads the field in its fine cell**: a wall element carries the base cell `0` into the
fine cell `layerIndex g`. -/
theorem mem_frameCell_layerIndex (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) (g : wallGroup n A W)
    {k : ℕ} {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W 0 k) :
    cellEquiv g.1 k c ∈ frameCell n A W (layerIndex g) k := by
  obtain ⟨ε, lam, h⟩ := g.2
  rw [layerIndex_eq hn hW g h]
  exact h.mapsTo_frameCell 0 k hc

/-- **A copy reads the field in the coarse cell of its fine cell**: for coarse origins `A'` aligned
with the fine ones, `W ∣ A' - A`, the fine cell `l` lies in the coarse cell `⌊(l - d)/m⌋`,
`d = (A' - A)/W`. -/
theorem mem_frameCell_coarse (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : 0 < W) {m : ℤ} (hm : 0 < m)
    {A' : α → ℤ} (hA : ∀ a, W ∣ A' a - A a) (g : wallGroup n A W) {k : ℕ}
    {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W 0 k) :
    cellEquiv g.1 k c ∈
      frameCell n A' (m * W) (fun a ↦ (layerIndex g a - (A' a - A a) / W) / m) k := by
  have h := frameCell_subset hW hm (A' := A') (fun a ↦ by rw [← neg_sub]; exact (hA a).neg_right)
    (layerIndex g) k (mem_frameCell_layerIndex hn hW.ne' g hc)
  convert h using 2
  funext a
  have hd := Int.mul_ediv_cancel' (hA a)
  rw [show A a + W * layerIndex g a - A' a = (layerIndex g a - (A' a - A a) / W) * W by
    linear_combination hd, Int.mul_ediv_mul_of_pos_left _ _ hW]

/-! ### The coarse cells modulo the periods -/

/-- **The coarse layer** `⌊(l - d)/m⌋ mod 2N` of a fine layer `l mod 2mN`. -/
def coarseLayerMod (m N : ℕ) (d : ℤ) (x : ZMod (2 * (m * N))) : ZMod (2 * N) :=
  (((x.val : ℤ) - d) / m : ℤ)

theorem coarseLayerMod_intCast {m N : ℕ} [NeZero (2 * (m * N))] (d l : ℤ) :
    coarseLayerMod m N d (l : ZMod (2 * (m * N))) = (((l - d) / m : ℤ) : ZMod (2 * N)) := by
  have hm0 : m ≠ 0 := fun h ↦ NeZero.ne (2 * (m * N)) (by rw [h, zero_mul, mul_zero])
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
  have ht : (((l : ZMod (2 * (m * N))).val : ℤ) : ℤ) =
      l + ((2 * (m * N) : ℕ) : ℤ) * (-(l / ((2 * (m * N) : ℕ) : ℤ))) := by
    rw [ZMod.val_intCast, Int.emod_def]; ring
  have h0 : ((2 * N * (-(l / ((2 * (m * N) : ℕ) : ℤ))) : ℤ) : ZMod (2 * N)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨-(l / ((2 * (m * N) : ℕ) : ℤ)), by push_cast; ring⟩
  rw [coarseLayerMod, ht, show l + ((2 * (m * N) : ℕ) : ℤ) * (-(l / ((2 * (m * N) : ℕ) : ℤ))) -
      d = l - d + (2 * N * (-(l / ((2 * (m * N) : ℕ) : ℤ)))) * m by push_cast; ring,
    Int.add_mul_ediv_right _ _ hm, Int.cast_add, h0, add_zero]

variable (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) {m : ℕ} {N : α → ℕ}
  (hp : ∀ a, p a = W * ((m * N a : ℕ) : ℤ)) (d : α → ℤ)

/-- **The coarse cell of a copy modulo the periods**: the coarse layers `⌊(l - d)/m⌋ mod 2N` of
the fine cell `l mod 2mN` of the copy (`torusCellIndex`). -/
def torusCoarseIndex (q : torusWallGroup n A W p) : ∀ a, ZMod (2 * N a) :=
  fun a ↦ coarseLayerMod m (N a) (d a) (torusCellIndex (c := fun a ↦ m * N a) hn hW hp q a)

theorem torusCoarseIndex_mk [∀ a, NeZero (N a)] (hm : 0 < m) (g : wallGroup n A W) :
    torusCoarseIndex hn hW hp d (QuotientGroup.mk g : torusWallGroup n A W p) =
      fun a ↦ (((layerIndex g a - d a) / m : ℤ) : ZMod (2 * N a)) := by
  funext a
  have : NeZero (2 * (m * N a)) := ⟨by have := NeZero.ne (N a); positivity⟩
  exact coarseLayerMod_intCast (d a) (layerIndex g a)

/-- **The fine wall elements with translation indices `m μ + (1 - ε) d` act on the coarse cells**:
`[g] q` lies in the coarse cell `ε κ + layerImage ε μ 0` when `q` lies in `κ`. -/
theorem torusCoarseIndex_mul [∀ a, NeZero (N a)] (hm : 0 < m) (g : wallGroup n A W)
    {ε : α → ℤˣ} {lam μ : α → ℤ}
    (hg : IsWallElement n A W (dirs g.1) (signs g.1) (translationPart g.1) ε lam)
    (hlam : ∀ a, lam a = m * μ a + (1 - ε a) * d a) (q : torusWallGroup n A W p) :
    torusCoarseIndex hn hW hp d (QuotientGroup.mk g * q) = fun a ↦
      ((ε a : ℤ) : ZMod (2 * N a)) * torusCoarseIndex hn hW hp d q a +
        ((layerImage (ε a) (μ a) 0 : ℤ) : ZMod (2 * N a)) := by
  induction q using QuotientGroup.induction_on with | H h => ?_
  rw [← QuotientGroup.mk_mul, torusCoarseIndex_mk hn hW hp d hm,
    torusCoarseIndex_mk hn hW hp d hm, layerIndex_mul hn hW g h hg]
  funext a
  dsimp only
  rw [hlam a, ediv_layerImage (by exact_mod_cast hm), layerImage_eq_mul_add]
  push_cast
  ring

variable [Fintype (torusWallGroup n A W p)]

/-- **The copies in the coarse cell `κ`** modulo the periods. -/
def coarseCopies (κ : ∀ a, ZMod (2 * N a)) : Finset (torusWallGroup n A W p) :=
  open Classical in univ.filter fun q ↦ torusCoarseIndex hn hW hp d q = κ

theorem mem_coarseCopies {κ : ∀ a, ZMod (2 * N a)} {q : torusWallGroup n A W p} :
    q ∈ coarseCopies hn hW hp d κ ↔ torusCoarseIndex hn hW hp d q = κ := by
  classical
  simp [coarseCopies]

/-- **The fine wall elements with translation indices `m μ + (1 - ε) d` permute the coarse classes
of copies**: `[g] · (copies in κ) = copies in ε κ + layerImage ε μ 0`. -/
theorem map_mulLeft_coarseCopies [∀ a, NeZero (N a)] (hm : 0 < m) (g : wallGroup n A W)
    {ε : α → ℤˣ} {lam μ : α → ℤ}
    (hg : IsWallElement n A W (dirs g.1) (signs g.1) (translationPart g.1) ε lam)
    (hlam : ∀ a, lam a = m * μ a + (1 - ε a) * d a) (κ : ∀ a, ZMod (2 * N a)) :
    (coarseCopies hn hW hp d κ).map
        (Equiv.mulLeft (QuotientGroup.mk g : torusWallGroup n A W p)).toEmbedding =
      coarseCopies hn hW hp d (fun a ↦ ((ε a : ℤ) : ZMod (2 * N a)) * κ a +
        ((layerImage (ε a) (μ a) 0 : ℤ) : ZMod (2 * N a))) := by
  have hε : ∀ a, ((ε a : ℤ) : ZMod (2 * N a)) * ((ε a : ℤ) : ZMod (2 * N a)) = 1 := fun a ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  ext q'
  simp only [mem_map, mem_coarseCopies, Equiv.coe_toEmbedding, Equiv.coe_mulLeft]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [torusCoarseIndex_mul hn hW hp d hm g hg hlam, hq]
  · intro hq'
    refine ⟨(QuotientGroup.mk g)⁻¹ * q', ?_, mul_inv_cancel_left _ _⟩
    have e := torusCoarseIndex_mul hn hW hp d hm g hg hlam ((QuotientGroup.mk g)⁻¹ * q')
    rw [mul_inv_cancel_left, hq'] at e
    funext a
    have ea := congrFun e a
    linear_combination (-((ε a : ℤ) : ZMod (2 * N a))) * ea -
      (torusCoarseIndex hn hW hp d ((QuotientGroup.mk g)⁻¹ * q') a - κ a) * hε a

end Torus

/-! ### The parts of the folded array -/

section FoldOn

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ}

/-- **The part of the folded array over a set `S` of copies**: `∑_{[g] ∈ S} O(g* ũ)`. -/
def foldOn (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (S : Finset (torusWallGroup n A W p))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) : ℂ :=
  ∑ q ∈ S, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO
    (periodicExtension QuotientAddGroup.mk k (torusAct k q u))

/-- **The array tilt is the sum of its parts** over the fibers of any map of the copies. -/
theorem lift_arrayTilt_eq_sum_foldOn [Fintype (torusWallGroup n A W p)] {β : Type*} [Fintype β]
    [DecidableEq β] (f : torusWallGroup n A W p → β) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt n A W p k cO) u =
      ∑ j, foldOn k cO (univ.filter fun q ↦ f q = j) u := by
  rw [lift_arrayTilt_apply]
  exact (Finset.sum_fiberwise univ f _).symm

/-- **A copy acting on the field moves the parts**: `∑_S O((g₀* u) ∘ g*) = ∑_{[g₀] S} O(u ∘ g*)`. -/
theorem foldOn_torusAct (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (S : Finset (torusWallGroup n A W p)) (q₀ : torusWallGroup n A W p)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    foldOn k cO S (torusAct k q₀ u) = foldOn k cO (S.map (Equiv.mulLeft q₀).toEmbedding) u := by
  simp only [foldOn, sum_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft, torusAct_mul]

/-- **The part over `S` reads the field only on the cells `g c`**, `[g] ∈ S`, `c` in the support
of an exponent of `O`. -/
theorem foldOn_congr (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (S : Finset (torusWallGroup n A W p))
    {u u' : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ}
    (h : ∀ g : wallGroup n A W, (QuotientGroup.mk g : torusWallGroup n A W p) ∈ S →
      ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        u (torusCell QuotientAddGroup.mk k (cellEquiv g.1 k c)) =
          u' (torusCell QuotientAddGroup.mk k (cellEquiv g.1 k c))) :
    foldOn k cO S u = foldOn k cO S u' := by
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [torusAct_mk, periodicExtension_torusPull, periodicExtension_torusPull,
    lift_charMonoidHom_apply, lift_charMonoidHom_apply]
  refine Finsupp.sum_congr fun β hβ ↦ ?_
  rw [char_apply, char_apply, pairing_apply, pairing_apply]
  congr 4
  refine sum_congr rfl fun c hc ↦ ?_
  rw [fieldPull_apply, fieldPull_apply, periodicExtension_apply, periodicExtension_apply]
  exact congrArg (fun x ↦ β c * (orientation (dirs g.1) (signs g.1) (c.dirs : Finset ι) * x))
    (h g hq β hβ c hc)

/-- **A part of the folded array is bounded by its number of copies times the coefficient sum**:
`|∑_S O ∘ g*| ≤ |S| |O|₁`. -/
theorem norm_foldOn_le (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (S : Finset (torusWallGroup n A W p))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    ‖foldOn k cO S u‖ ≤ S.card * AddMonoidAlgebra.l1Norm cO := by
  rw [foldOn, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  have h := AddMonoidAlgebra.norm_map_lift_le RandomField.charMonoidHom
    (BoundedContinuousFunction.evalCLM ℂ (periodicExtension QuotientAddGroup.mk k
      (torusAct k q u))) cO (M := 1) fun β _ ↦ (RandomField.norm_char_apply _ _).le
  rwa [mul_one] at h

theorem continuous_foldOn (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (S : Finset (torusWallGroup n A W p)) : Continuous (foldOn k cO S) :=
  continuous_finsetSum _ fun q _ ↦ (BoundedContinuousFunction.continuous _).comp
    ((continuous_periodicExtension _ k).comp (continuous_torusAct k q))

end FoldOn

/-! ### The coarse contents of the tilt -/

section CoarseTilt

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ} (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) {m : ℕ} {N : α → ℕ}
  (hp : ∀ a, p a = W * ((m * N a : ℕ) : ℤ)) (d : α → ℤ) [Fintype (torusWallGroup n A W p)]

variable (A) in
/-- **The coarse content of the tilt in the coarse cell `κ`**: `exp(t ∑_{[g] in κ} O ∘ g*)`, LP1's
`P = exp(t ∑_{Q_κ ⊂ Q'₀} O^{[κ]})` moved to the coarse cell `κ` ([LP1, thm:diag-amplification]). -/
def coarseTilt (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) (t : ℝ)
    (κ : ∀ a, ZMod (2 * N a)) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) : ℂ :=
  Complex.exp (t * foldOn k cO (coarseCopies (A := A) hn hW hp d κ) u)

/-- **The fine wall elements with translation indices `m μ + (1 - ε) d` move the coarse contents**
to the coarse cell `ε κ + layerImage ε μ 0`. -/
theorem coarseTilt_torusAct [∀ a, NeZero (N a)] (hm : 0 < m) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) (t : ℝ) (g : wallGroup n A W)
    {ε : α → ℤˣ} {lam μ : α → ℤ}
    (hg : IsWallElement n A W (dirs g.1) (signs g.1) (translationPart g.1) ε lam)
    (hlam : ∀ a, lam a = m * μ a + (1 - ε a) * d a) (κ : ∀ a, ZMod (2 * N a))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    coarseTilt A hn hW hp d k cO t κ (torusAct k (QuotientGroup.mk g) u) =
      coarseTilt A hn hW hp d k cO t (fun a ↦ ((ε a : ℤ) : ZMod (2 * N a)) * κ a +
        ((layerImage (ε a) (μ a) 0 : ℤ) : ZMod (2 * N a))) u := by
  rw [coarseTilt, coarseTilt, foldOn_torusAct, map_mulLeft_coarseCopies hn hW hp d hm g hg hlam]

/-- **The fine wall elements with translation indices `m μ + (1 - ε) d` move the coarse contents**,
read through the torus pullback of a representative. -/
theorem coarseTilt_torusPull [∀ a, NeZero (N a)] (hm : 0 < m) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) (t : ℝ) (g : AffineSignedPerm ι)
    {ε : α → ℤˣ} {lam μ : α → ℤ}
    (hg : IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam)
    (hlam : ∀ a, lam a = m * μ a + (1 - ε a) * d a)
    (hg' : ∀ v ∈ frameLattice n p, g.right • v ∈ frameLattice n p) (κ : ∀ a, ZMod (2 * N a))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    coarseTilt A hn hW hp d k cO t κ (torusPull (frameLattice n p) g hg' k u) =
      coarseTilt A hn hW hp d k cO t (fun a ↦ ((ε a : ℤ) : ZMod (2 * N a)) * κ a +
        ((layerImage (ε a) (μ a) 0 : ℤ) : ZMod (2 * N a))) u :=
  coarseTilt_torusAct hn hW hp d hm k cO t ⟨g, mem_wallGroup_iff.2 ⟨ε, lam, hg⟩⟩ hg hlam κ u

/-- **The tilt is the product of its coarse contents**:
`e^{tV} = ∏_κ exp(t ∑_{[g] in κ} O ∘ g*)`. -/
theorem prod_coarseTilt [Fintype α] [DecidableEq α] [∀ a, NeZero (N a)] (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) (t : ℝ)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    ∏ κ, coarseTilt A hn hW hp d k cO t κ u =
      Complex.exp (t * AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt n A W p k cO) u) := by
  classical
  rw [lift_arrayTilt_eq_sum_foldOn (torusCoarseIndex hn hW hp d), Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun κ _ ↦ ?_
  rw [coarseTilt, coarseCopies]
  congr

/-- **The coarse contents of a real array are real.** -/
theorem conj_coarseTilt (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ)
    (κ : ∀ a, ZMod (2 * N a)) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    starRingEnd ℂ (coarseTilt A hn hW hp d k cO t κ u) = coarseTilt A hn hW hp d k cO t κ u := by
  rw [coarseTilt, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, foldOn, map_sum]
  congr 2
  exact sum_congr rfl fun q _ ↦ by rw [hO, Complex.conj_ofReal]

theorem norm_coarseTilt_le (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (t : ℝ) (κ : ∀ a, ZMod (2 * N a)) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    ‖coarseTilt A hn hW hp d k cO t κ u‖ ≤ Real.exp (|t| *
      ((coarseCopies (A := A) hn hW hp d κ).card * AddMonoidAlgebra.l1Norm cO)) := by
  rw [coarseTilt, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_foldOn_le k cO _ u) (abs_nonneg t)

theorem continuous_coarseTilt (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (t : ℝ) (κ : ∀ a, ZMod (2 * N a)) : Continuous (coarseTilt A hn hW hp d k cO t κ) :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_foldOn k cO _))

/-- **The coarse content in `κ` reads the field only on the cells `g c`** of its copies. -/
theorem coarseTilt_congr (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (t : ℝ) (κ : ∀ a, ZMod (2 * N a)) {u u' : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ}
    (h : ∀ g : wallGroup n A W, torusCoarseIndex hn hW hp d (QuotientGroup.mk g) = κ →
      ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        u (torusCell QuotientAddGroup.mk k (cellEquiv g.1 k c)) =
          u' (torusCell QuotientAddGroup.mk k (cellEquiv g.1 k c))) :
    coarseTilt A hn hW hp d k cO t κ u = coarseTilt A hn hW hp d k cO t κ u' := by
  rw [coarseTilt, coarseTilt,
    foldOn_congr k cO _ fun g hg ↦ h g ((mem_coarseCopies hn hW hp d).1 hg)]

end CoarseTilt

end AffineSignedPerm
