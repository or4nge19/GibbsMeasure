/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.LatticeMirror

/-!
# Cell structures of the cubic lattice and their wall groups

A frame of integer normals `n a` (`a` in a finite index set), doubled origins `A a` and a doubled
width `W` cut `ℤⁱ` into open cells: the walls are the planes `n_a · y = (A a + W j)/2`, and a
cubical cell of the lattice lies in the open cell `κ` when its cube lies strictly between the walls
of index `κ a` and `κ a + 1` in every frame direction (`frameCell`). Positions are doubled so that
walls at half integers, such as the link planes, are integers.

The **wall group** consists of the lattice isometries `x ↦ r x + v` acting on every frame height by
a sign, `ℓ_a ↦ ε_a ℓ_a + n_a · v`, with translation heights `2 n_a · v = W λ_a + (1 - ε_a) A_a`
for even `λ_a` (`IsWallElement`): in each frame direction a translation by an even number of
layers or a reflection in a wall. On layer indices it acts by `layerImage`.

## Main results

* `cellMin`, `cellMax`: the least and greatest values of `w · y` on the cube of a cell;
  `slabCells`, `boxCells`, `frameCell`, `innerCell` (an open cell with margins);
  `disjoint_frameCell`: distinct open cells are disjoint.
* `isometry_comp`, `isometry_injective`: composition of lattice isometries; the signed permutation
  and the translation are determined by the map.
* `IsWallElement.mapsTo_innerCell`: a wall element carries the open cell `κ` into the open cell
  `layerImage ε λ κ`, with its margins.
* `IsWallElement.comp`, `isWallElement_refl`: the wall elements are closed under composition;
  `isWallElement_translate`: translations by even numbers of layers (torus periods) are wall
  elements.
* `IsWallElement.of_coarse`: **coarse walls are fine walls**: with origins aligned modulo the fine
  width, every wall element of the coarse structure of width `m W` is one of the fine structure.
* `layerImage_injective`, `exists_layerImage_eq`: on the layer indices the wall group acts simply
  transitively. `IsWallElement.eq_of_layerImage_eq`, `IsWallElement.eq_of_mem_frameCell`: for a
  frame separating points, two wall elements carrying a cell into the same open cell are equal.
* `frameCell_subset`: **coarse and fine cells**: with aligned origins, each fine open cell lies in
  the coarse open cell of `m` times the width containing it.
* `diagFrame`: the diagonal frame `x₀ - x₁`, `x₀ + x₁`, `x₂` of `ℤ³`;
  `exists_isWallElement_diagFrame`: **normal form**, every sign vector `ε` and even `λ` is realised
  by exactly one wall element, when `W` and the first two origins are even;
  `exists_isWallElement_mapsTo_diagFrame`: every open cell is the image of every other under a wall
  element; `isWallElement_diagonalPlane`, `isWallElement_antidiagonalPlane`,
  `isWallElement_coordinatePlane_diagFrame`: the wall reflections are wall elements.
* `coordFrame`: the coordinate frame, with the same results (`exists_isWallElement_coordFrame`,
  `exists_isWallElement_mapsTo_coordFrame`, `isWallElement_coordinatePlane`).

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: §8.4, §10.1
  and Lemma 10.3.
-/

@[expose] public section

open Finset Set

namespace CubicalCochain

open CubicalCell

variable {ι : Type*} [Fintype ι]

/-- The pairing `w · v = ∑ᵢ w i v i`, the height of `v` along `w`. -/
def dotInt (w v : ι → ℤ) : ℤ := ∑ i, w i * v i

theorem dotInt_add_right (w x y : ι → ℤ) : dotInt w (x + y) = dotInt w x + dotInt w y := by
  simp only [dotInt, Pi.add_apply, mul_add, sum_add_distrib]

theorem dotInt_sub_right (w x y : ι → ℤ) : dotInt w (x - y) = dotInt w x - dotInt w y := by
  simp only [dotInt, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-! ### The range of a linear form on a cube -/

/-- The least value `w · x + ∑_{i ∈ I} min 0 (w i)` of `w · y` on the cube `x + [0,1]^I`. -/
def cellMin (w : ι → ℤ) {k : ℕ} (c : CubicalCell (ι → ℤ) ι k) : ℤ :=
  ∑ i, w i * c.site i + ∑ i ∈ (c.dirs : Finset ι), min 0 (w i)

/-- The greatest value `w · x + ∑_{i ∈ I} max 0 (w i)` of `w · y` on the cube `x + [0,1]^I`. -/
def cellMax (w : ι → ℤ) {k : ℕ} (c : CubicalCell (ι → ℤ) ι k) : ℤ :=
  ∑ i, w i * c.site i + ∑ i ∈ (c.dirs : Finset ι), max 0 (w i)

variable {k : ℕ}

theorem mem_halfSpaceCells_iff_cellMin {w : ι → ℤ} {a : ℤ} {c : CubicalCell (ι → ℤ) ι k} :
    c ∈ halfSpaceCells w a k ↔ a < 2 * cellMin w c :=
  Iff.rfl

theorem cellMin_neg (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) : cellMin (-w) c = -cellMax w c := by
  simp only [cellMin, cellMax, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_add]
  congr 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by omega

theorem cellMin_le_cellMax (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin w c ≤ cellMax w c := by
  simp only [cellMin, cellMax, add_le_add_iff_left]
  exact sum_le_sum fun i _ ↦ min_le_max

theorem cellMin_add_le (w w' : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin w c + cellMin w' c ≤ cellMin (w + w') c := by
  simp only [cellMin, Pi.add_apply, add_mul, sum_add_distrib]
  have : ∑ i ∈ (c.dirs : Finset ι), min 0 (w i) + ∑ i ∈ (c.dirs : Finset ι), min 0 (w' i) ≤
      ∑ i ∈ (c.dirs : Finset ι), min 0 (w i + w' i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ le_min (by linarith [min_le_left 0 (w i), min_le_left 0 (w' i)])
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  linarith

theorem cellMax_add_le (w w' : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMax (w + w') c ≤ cellMax w c + cellMax w' c := by
  have h := cellMin_add_le (-w) (-w') c
  rw [cellMin_neg, cellMin_neg, show -w + -w' = -(w + w') by abel, cellMin_neg] at h
  linarith

theorem cellMin_le_dotInt_site (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin w c ≤ dotInt w c.site := by
  have : ∑ i ∈ (c.dirs : Finset ι), min 0 (w i) ≤ 0 := sum_nonpos fun i _ ↦ min_le_left _ _
  simp only [cellMin, dotInt]
  linarith

theorem dotInt_site_le_cellMax (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    dotInt w c.site ≤ cellMax w c := by
  have : 0 ≤ ∑ i ∈ (c.dirs : Finset ι), max 0 (w i) := sum_nonneg fun i _ ↦ le_max_left _ _
  simp only [cellMax, dotInt]
  linarith

/-! ### Slabs, boxes and the open cells of a frame -/

/-- The cells whose cube lies strictly between the planes `w · y = lo/2` and `w · y = hi/2`. -/
def slabCells (w : ι → ℤ) (lo hi : ℤ) (k : ℕ) : Set (CubicalCell (ι → ℤ) ι k) :=
  {c | lo < 2 * cellMin w c ∧ 2 * cellMax w c < hi}

theorem slabCells_eq_inter (w : ι → ℤ) (lo hi : ℤ) (k : ℕ) :
    slabCells w lo hi k = halfSpaceCells w lo k ∩ halfSpaceCells (-w) (-hi) k := by
  ext c
  simp only [slabCells, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_halfSpaceCells_iff_cellMin,
    cellMin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem slabCells_neg (w : ι → ℤ) (lo hi : ℤ) (k : ℕ) :
    slabCells (-w) lo hi k = slabCells w (-hi) (-lo) k := by
  ext c
  simp only [slabCells, Set.mem_ofPred_eq, cellMin_neg,
    show cellMax (-w) c = -cellMin w c by rw [← neg_neg (cellMax (-w) c), ← cellMin_neg, neg_neg]]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem slabCells_mono {w : ι → ℤ} {lo hi lo' hi' : ℤ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    slabCells w lo hi k ⊆ slabCells w lo' hi' k := fun _ hc ↦
  ⟨lt_of_le_of_lt hlo hc.1, lt_of_lt_of_le hc.2 hhi⟩

/-- Slabs at least a wall apart are disjoint. -/
theorem disjoint_slabCells {w : ι → ℤ} {lo hi lo' hi' : ℤ} (h : hi ≤ lo') :
    Disjoint (slabCells w lo hi k) (slabCells w lo' hi' k) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ ?_
  have := cellMin_le_cellMax w c
  have := hc.2
  have := hc'.1
  omega

/-- The cells whose cube lies strictly inside a box of the frame `n`: between `lo a / 2` and
`hi a / 2` in every frame direction. -/
def boxCells {α : Type*} (n : α → ι → ℤ) (lo hi : α → ℤ) (k : ℕ) :
    Set (CubicalCell (ι → ℤ) ι k) :=
  {c | ∀ a, c ∈ slabCells (n a) (lo a) (hi a) k}

/-- **The open cell `κ`** of the cell structure with frame `n`, doubled origins `A` and doubled
width `W`: the walls of index `κ a` and `κ a + 1` bound it in direction `a`. -/
def frameCell {α : Type*} (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) (κ : α → ℤ) (k : ℕ) :
    Set (CubicalCell (ι → ℤ) ι k) :=
  boxCells n (fun a ↦ A a + W * κ a) (fun a ↦ A a + W * (κ a + 1)) k

/-- **The open cell `κ` with margins `D`**: the cells whose cube keeps the doubled distance
`D a` from the walls of index `κ a` and `κ a + 1`. -/
def innerCell {α : Type*} (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) (D κ : α → ℤ) (k : ℕ) :
    Set (CubicalCell (ι → ℤ) ι k) :=
  boxCells n (fun a ↦ A a + W * κ a + D a) (fun a ↦ A a + W * (κ a + 1) - D a) k

variable {α : Type*}

theorem boxCells_mono {n : α → ι → ℤ} {lo hi lo' hi' : α → ℤ} (hlo : ∀ a, lo' a ≤ lo a)
    (hhi : ∀ a, hi a ≤ hi' a) : boxCells n lo hi k ⊆ boxCells n lo' hi' k := fun _ hc a ↦
  slabCells_mono (hlo a) (hhi a) (hc a)

theorem innerCell_zero (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) (κ : α → ℤ) (k : ℕ) :
    innerCell n A W 0 κ k = frameCell n A W κ k := by
  simp [innerCell, frameCell]

theorem innerCell_subset_frameCell {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {D : α → ℤ}
    (hD : ∀ a, 0 ≤ D a) (κ : α → ℤ) (k : ℕ) : innerCell n A W D κ k ⊆ frameCell n A W κ k :=
  boxCells_mono (fun a ↦ by linarith [hD a]) (fun a ↦ by linarith [hD a])

/-- **Distinct open cells are disjoint.** -/
theorem disjoint_frameCell {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} (hW : 0 < W) {κ κ' : α → ℤ}
    (h : κ ≠ κ') : Disjoint (frameCell n A W κ k) (frameCell n A W κ' k) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine Set.disjoint_left.2 fun c hc hc' ↦ ?_
  rcases lt_or_gt_of_ne ha with hlt | hlt
  · refine Set.disjoint_left.1 (disjoint_slabCells (w := n a) (lo := A a + W * κ a)
      (hi' := A a + W * (κ' a + 1)) ?_) (hc a) (hc' a)
    nlinarith
  · refine Set.disjoint_left.1 (disjoint_slabCells (w := n a) (lo := A a + W * κ' a)
      (hi' := A a + W * (κ a + 1)) ?_) (hc' a) (hc a)
    nlinarith

/-- A cell in two open cells of one structure: the two indices agree. -/
theorem eq_of_mem_frameCell {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} (hW : 0 < W) {κ κ' : α → ℤ}
    {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W κ k) (hc' : c ∈ frameCell n A W κ' k) :
    κ = κ' := by
  by_contra h
  exact Set.disjoint_left.1 (disjoint_frameCell hW h) hc hc'

/-! ### Coarse and fine cells -/

/-- **Each fine open cell lies in a coarse one**: with coarse origins `A'` aligned modulo the fine
width `W` and coarse width `m W`, the fine cell `κ` lies in the coarse cell
`⌊(A a + W κ a - A' a) / (m W)⌋`. -/
theorem frameCell_subset {n : α → ι → ℤ} {A A' : α → ℤ} {W : ℤ} (hW : 0 < W) {m : ℤ}
    (hm : 0 < m) (hA : ∀ a, W ∣ A a - A' a) (κ : α → ℤ) (k : ℕ) :
    frameCell n A W κ k ⊆
      frameCell n A' (m * W) (fun a ↦ (A a + W * κ a - A' a) / (m * W)) k := by
  have hmW : 0 < m * W := by positivity
  refine boxCells_mono (fun a ↦ ?_) (fun a ↦ ?_)
  · have h := Int.mul_ediv_self_le (x := A a + W * κ a - A' a) hmW.ne'
    linarith
  · obtain ⟨t, ht⟩ := hA a
    have hdiv := Int.mul_ediv_add_emod (A a + W * κ a - A' a) (m * W)
    have hr0 := Int.emod_nonneg (A a + W * κ a - A' a) hmW.ne'
    have hr1 := Int.emod_lt_of_pos (A a + W * κ a - A' a) hmW
    set q := (A a + W * κ a - A' a) / (m * W)
    set r := (A a + W * κ a - A' a) % (m * W)
    have hr : r = W * (t + κ a - m * q) := by linarith
    have hu : t + κ a - m * q < m := by
      by_contra h
      push Not at h
      nlinarith
    have := mul_le_mul_of_nonneg_left (show t + κ a - m * q + 1 ≤ m by omega) hW.le
    linarith

/-! ### Lattice isometries and heights -/

theorem dotInt_signedPerm (w : ι → ℤ) (σ : ι ≃ ι) (s : ι → ℤˣ) (x : ι → ℤ) :
    dotInt w (signedPerm σ s x) = dotInt (fun i ↦ w (σ i) * s i) x := by
  simp only [dotInt, signedPerm_apply]
  rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun i _ ↦ by simp only [Equiv.symm_apply_apply]; ring

/-- The height of the image of `x` under `x ↦ r x + v`. -/
theorem dotInt_isometry (w : ι → ℤ) (σ : ι ≃ ι) (s : ι → ℤˣ) (v x : ι → ℤ) :
    dotInt w (isometry σ s v x) = dotInt (fun i ↦ w (σ i) * s i) x + dotInt w v := by
  rw [isometry_apply, dotInt_add_right, dotInt_signedPerm]

omit [Fintype ι] in
/-- **Composition of lattice isometries.** -/
theorem isometry_comp (σ₁ σ₂ : ι ≃ ι) (s₁ s₂ : ι → ℤˣ) (v₁ v₂ x : ι → ℤ) :
    isometry σ₁ s₁ v₁ (isometry σ₂ s₂ v₂ x) =
      isometry (σ₂.trans σ₁) (fun i ↦ s₂ i * s₁ (σ₂ i)) (signedPerm σ₁ s₁ v₂ + v₁) x := by
  funext j
  simp only [isometry_apply, map_add, Pi.add_apply, signedPerm_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Units.val_mul]
  ring

section LinearOrder

variable [LinearOrder ι]

omit [Fintype ι] in
/-- **A lattice isometry determines its signed permutation and its translation.** -/
theorem isometry_injective {σ σ' : ι ≃ ι} {s s' : ι → ℤˣ} {v v' : ι → ℤ}
    (h : ∀ x, isometry σ s v x = isometry σ' s' v' x) : σ = σ' ∧ s = s' ∧ v = v' := by
  have hv : v = v' := by simpa [isometry_apply] using h 0
  subst hv
  have hlin : ∀ x, signedPerm σ s x = signedPerm σ' s' x := fun x ↦ by
    simpa [isometry_apply] using h x
  have key : ∀ i, σ i = σ' i ∧ s i = s' i := by
    intro i
    have h1 := congrFun (hlin (Pi.single i 1)) (σ i)
    rw [signedPerm_single, signedPerm_single] at h1
    by_cases hσ : σ i = σ' i
    · refine ⟨hσ, Units.ext ?_⟩
      simpa [Pi.single_apply, hσ] using h1
    · exfalso
      simp [hσ] at h1
  exact ⟨Equiv.ext fun i ↦ (key i).1, funext fun i ↦ (key i).2, rfl⟩

/-- **A lattice isometry carries slabs to slabs**: for `g = r + v` and the source normal
`w' i = w (σ i) s i`, the slab of `w'` between `lo - 2 w · v` and `hi - 2 w · v` goes into the slab
of `w` between `lo` and `hi`. -/
theorem mapsTo_slabCells {σ : ι ≃ ι} {s : ι → ℤˣ} {v : ι → ℤ} {w w' : ι → ℤ}
    (hw : ∀ i, w' i = w (σ i) * s i) (lo hi : ℤ) (k : ℕ) :
    MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k)
      (slabCells w' (lo - 2 * dotInt w v) (hi - 2 * dotInt w v) k) (slabCells w lo hi k) := by
  intro c hc
  rw [slabCells_eq_inter] at hc ⊢
  refine ⟨mapsTo_halfSpaceCells hw rfl hc.1, mapsTo_halfSpaceCells (w := -w) (w' := -w')
    (fun i ↦ by simp [hw]) ?_ hc.2⟩
  simp only [dotInt, Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

/-! ### The wall group of a cell structure -/

/-- A signed permutation **acting on the frame `n` by the signs `ε`**:
`n a (σ i) * s i = ε a * n a i`, so the heights transform as `ℓ_a (r x) = ε_a ℓ_a (x)`. -/
def IsFrameIsometry (n : α → ι → ℤ) (ε : α → ℤˣ) (σ : ι ≃ ι) (s : ι → ℤˣ) : Prop :=
  ∀ a i, n a (σ i) * s i = ε a * n a i

omit [LinearOrder ι] in
theorem IsFrameIsometry.dotInt_isometry {n : α → ι → ℤ} {ε : α → ℤˣ} {σ : ι ≃ ι} {s : ι → ℤˣ}
    (h : IsFrameIsometry n ε σ s) (a : α) (v x : ι → ℤ) :
    dotInt (n a) (isometry σ s v x) = ε a * dotInt (n a) x + dotInt (n a) v := by
  rw [CubicalCochain.dotInt_isometry, show (fun i ↦ n a (σ i) * s i) = fun i ↦ ε a * n a i from
    funext (h a)]
  simp only [dotInt, Finset.mul_sum, mul_assoc]

/-- The image of the layer `κ` under the layer map `j ↦ j + λ` (`e = 1`) or `j ↦ λ - 1 - j`
(`e = -1`, the reflection exchanging the layers `j` and `λ - 1 - j`). -/
def layerImage (e : ℤˣ) (l κ : ℤ) : ℤ := if e = 1 then κ + l else l - 1 - κ

theorem layerImage_one (l κ : ℤ) : layerImage 1 l κ = κ + l := by
  simp [layerImage]

theorem layerImage_neg_one (l κ : ℤ) : layerImage (-1) l κ = l - 1 - κ := by
  unfold layerImage
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem two_mul_layerImage_add_one (e : ℤˣ) (l κ : ℤ) :
    2 * layerImage e l κ + 1 = e * (2 * κ + 1) + 2 * l := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [layerImage_one, Units.val_one]; ring
  · rw [layerImage_neg_one, Units.val_neg, Units.val_one]; ring

/-- **On layer indices the wall group acts freely**: the sign and the even translation index are
determined by the image of one layer. -/
theorem layerImage_injective {e e' : ℤˣ} {l l' : ℤ} (hl : Even l) (hl' : Even l') (κ : ℤ)
    (h : layerImage e l κ = layerImage e' l' κ) : e = e' ∧ l = l' := by
  obtain ⟨r, rfl⟩ := hl
  obtain ⟨r', rfl⟩ := hl'
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  · rw [layerImage_one, layerImage_one] at h; exact ⟨rfl, by omega⟩
  · rw [layerImage_one, layerImage_neg_one] at h; omega
  · rw [layerImage_neg_one, layerImage_one] at h; omega
  · rw [layerImage_neg_one, layerImage_neg_one] at h; exact ⟨rfl, by omega⟩

/-- **On layer indices the wall group acts transitively**: every layer is the image of every other
under a sign and an even translation index. -/
theorem exists_layerImage_eq (κ₀ κ : ℤ) : ∃ (e : ℤˣ) (l : ℤ), Even l ∧ layerImage e l κ₀ = κ := by
  rcases Int.even_or_odd (κ - κ₀) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨1, κ - κ₀, ⟨r, hr⟩, by rw [layerImage_one]; ring⟩
  · exact ⟨-1, κ + κ₀ + 1, ⟨r + κ₀ + 1, by omega⟩, by rw [layerImage_neg_one]; ring⟩

/-- **A wall-group element** of the cell structure with frame `n`, doubled origins `A` and doubled
width `W`: the lattice isometry `x ↦ r x + v` acts on every frame height by a sign `ε a`, and its
translation heights are `2 n_a · v = W λ_a + (1 - ε_a) A_a` with `λ_a` even. In each frame direction
it is a translation by `λ_a` layers (`ε_a = 1`) or the reflection in the wall of index `λ_a / 2`
(`ε_a = -1`). -/
structure IsWallElement (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) (σ : ι ≃ ι) (s : ι → ℤˣ)
    (v : ι → ℤ) (ε : α → ℤˣ) (lam : α → ℤ) : Prop where
  isFrameIsometry : IsFrameIsometry n ε σ s
  height : ∀ a, 2 * dotInt (n a) v = W * lam a + (1 - ε a) * A a
  even : ∀ a, Even (lam a)

variable {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {σ : ι ≃ ι} {s : ι → ℤˣ} {v : ι → ℤ}
  {ε : α → ℤˣ} {lam : α → ℤ}

/-- **A wall element carries open cells to open cells, with their margins**: the open cell `κ`
goes into the open cell `layerImage ε λ κ`. -/
theorem IsWallElement.mapsTo_innerCell (h : IsWallElement n A W σ s v ε lam) (D κ : α → ℤ)
    (k : ℕ) :
    MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k) (innerCell n A W D κ k)
      (innerCell n A W D (fun a ↦ layerImage (ε a) (lam a) (κ a)) k) := by
  intro c hc a
  refine mapsTo_slabCells (σ := σ) (s := s) (v := v) (w := n a)
    (w' := fun i ↦ n a (σ i) * s i) (fun i ↦ rfl) _ _ k ?_
  have hw' : (fun i ↦ n a (σ i) * s i) = (ε a : ℤ) • n a := funext fun i ↦ by
    simp [h.isFrameIsometry a i]
  rw [hw']
  have hca := hc a
  have hva := h.height a
  dsimp only
  rcases Int.units_eq_one_or (ε a) with he | he
  · rw [he, Units.val_one, one_smul, layerImage_one]
    rw [he, Units.val_one] at hva
    convert hca using 2 <;> linarith
  · rw [he, Units.val_neg, Units.val_one, neg_one_smul, slabCells_neg, layerImage_neg_one]
    rw [he, Units.val_neg, Units.val_one] at hva
    convert hca using 2 <;> linarith

/-- **A wall element carries open cells to open cells.** -/
theorem IsWallElement.mapsTo_frameCell (h : IsWallElement n A W σ s v ε lam) (κ : α → ℤ)
    (k : ℕ) :
    MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k) (frameCell n A W κ k)
      (frameCell n A W (fun a ↦ layerImage (ε a) (lam a) (κ a)) k) := by
  simpa only [innerCell_zero] using h.mapsTo_innerCell 0 κ k

/-- A wall element carrying a cell of the open cell `κ₀` into the open cell `κ` acts on the indices
by `κ = layerImage ε λ κ₀`. -/
theorem IsWallElement.layerImage_eq (h : IsWallElement n A W σ s v ε lam) (hW : 0 < W)
    {κ₀ κ : α → ℤ} {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W κ₀ k)
    (hgc : cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k c ∈ frameCell n A W κ k) :
    (fun a ↦ layerImage (ε a) (lam a) (κ₀ a)) = κ :=
  eq_of_mem_frameCell hW (h.mapsTo_frameCell κ₀ k hc) hgc

omit [LinearOrder ι] in
theorem isWallElement_refl (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) :
    IsWallElement n A W (Equiv.refl ι) 1 0 1 0 where
  isFrameIsometry a i := by simp
  height a := by simp [dotInt]
  even a := ⟨0, rfl⟩

omit [LinearOrder ι] in
/-- **Translations by even numbers of layers are wall elements**: a translation whose frame heights
are multiples of the doubled width `W` (in undoubled terms, of twice the width), such as a period
of a torus carrying the cell structure. -/
theorem isWallElement_translate {v : ι → ℤ} {j : α → ℤ} (hv : ∀ a, dotInt (n a) v = W * j a) :
    IsWallElement n A W (Equiv.refl ι) 1 v 1 (fun a ↦ 2 * j a) where
  isFrameIsometry a i := by simp
  height a := by rw [hv a]; simp; ring
  even a := ⟨j a, by ring⟩

omit [LinearOrder ι] in
/-- **The wall elements are closed under composition.** -/
theorem IsWallElement.comp {σ₁ σ₂ : ι ≃ ι} {s₁ s₂ : ι → ℤˣ} {v₁ v₂ : ι → ℤ} {ε₁ ε₂ : α → ℤˣ}
    {lam₁ lam₂ : α → ℤ} (h₁ : IsWallElement n A W σ₁ s₁ v₁ ε₁ lam₁)
    (h₂ : IsWallElement n A W σ₂ s₂ v₂ ε₂ lam₂) :
    IsWallElement n A W (σ₂.trans σ₁) (fun i ↦ s₂ i * s₁ (σ₂ i)) (signedPerm σ₁ s₁ v₂ + v₁)
      (ε₁ * ε₂) (fun a ↦ ε₁ a * lam₂ a + lam₁ a) where
  isFrameIsometry a i := by
    have h1 := h₁.isFrameIsometry a (σ₂ i)
    have h2 := h₂.isFrameIsometry a i
    simp only [Equiv.trans_apply, Units.val_mul, Pi.mul_apply]
    calc n a (σ₁ (σ₂ i)) * (s₂ i * s₁ (σ₂ i)) = (n a (σ₁ (σ₂ i)) * s₁ (σ₂ i)) * s₂ i := by ring
      _ = ε₁ a * (n a (σ₂ i) * s₂ i) := by rw [h1]; ring
      _ = ε₁ a * ε₂ a * n a i := by rw [h2]; ring
  height a := by
    have hv₂ : dotInt (n a) (signedPerm σ₁ s₁ v₂) = ε₁ a * dotInt (n a) v₂ := by
      have := h₁.isFrameIsometry.dotInt_isometry a 0 v₂
      simpa [isometry_apply, dotInt] using this
    rw [dotInt_add_right, hv₂, Pi.mul_apply, Units.val_mul]
    have e1 := h₁.height a
    have e2 := h₂.height a
    linear_combination (ε₁ a : ℤ) * e2 + e1
  even a := by
    obtain ⟨r, hr⟩ := h₂.even a
    exact (Even.mul_left ⟨r, hr⟩ _).add (h₁.even a)

omit [LinearOrder ι] in
/-- **Coarse walls are fine walls**: if the coarse origins `A'` are aligned with the fine origins
modulo the fine width `W`, every wall element of the coarse structure of width `m W` is a wall
element of the fine structure. -/
theorem IsWallElement.of_coarse {A' : α → ℤ} {m : ℤ} (h : IsWallElement n A' (m * W) σ s v ε lam)
    (hA : ∀ a, W ∣ A' a - A a) :
    IsWallElement n A W σ s v ε (fun a ↦ m * lam a + (1 - ε a) * ((A' a - A a) / W)) where
  isFrameIsometry := h.isFrameIsometry
  height a := by
    rw [h.height a]
    have := Int.mul_ediv_cancel' (hA a)
    linear_combination ((ε a : ℤ) - 1) * this
  even a := by
    refine (Even.mul_left (h.even a) m).add ?_
    rcases Int.units_eq_one_or (ε a) with he | he
    · simp [he]
    · rw [he, Units.val_neg, Units.val_one, sub_neg_eq_add]
      exact ⟨(A' a - A a) / W, by ring⟩

/-- **Simple transitivity**: for a frame separating points, two wall elements acting in the same
way on one layer index are equal. -/
theorem IsWallElement.eq_of_layerImage_eq
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    {σ' : ι ≃ ι} {s' : ι → ℤˣ} {v' : ι → ℤ} {ε' : α → ℤˣ} {lam' : α → ℤ}
    (h : IsWallElement n A W σ s v ε lam) (h' : IsWallElement n A W σ' s' v' ε' lam')
    (κ₀ : α → ℤ) (hκ : ∀ a, layerImage (ε a) (lam a) (κ₀ a) = layerImage (ε' a) (lam' a) (κ₀ a)) :
    σ = σ' ∧ s = s' ∧ v = v' := by
  have he : ∀ a, ε a = ε' a ∧ lam a = lam' a := fun a ↦
    layerImage_injective (h.even a) (h'.even a) _ (hκ a)
  have hv : ∀ a, dotInt (n a) v = dotInt (n a) v' := fun a ↦ by
    have := h.height a
    have := h'.height a
    rw [(he a).1, (he a).2] at *
    linarith
  refine isometry_injective fun x ↦ hsep _ _ fun a ↦ ?_
  rw [h.isFrameIsometry.dotInt_isometry, h'.isFrameIsometry.dotInt_isometry, (he a).1, hv a]

/-- **The wall element carrying an open cell into another is unique**, for a frame separating
points. -/
theorem IsWallElement.eq_of_mem_frameCell
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y) (hW : 0 < W)
    {σ' : ι ≃ ι} {s' : ι → ℤˣ} {v' : ι → ℤ} {ε' : α → ℤˣ} {lam' : α → ℤ}
    (h : IsWallElement n A W σ s v ε lam) (h' : IsWallElement n A W σ' s' v' ε' lam')
    {κ₀ κ : α → ℤ} {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W κ₀ k)
    (hgc : cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k c ∈ frameCell n A W κ k)
    (hgc' : cubicalCellEquiv (isometry σ' s' v') σ' s' (unitStep ι) k c ∈ frameCell n A W κ k) :
    σ = σ' ∧ s = s' ∧ v = v' := by
  have e := h.layerImage_eq hW hc hgc
  have e' := h'.layerImage_eq hW hc hgc'
  exact h.eq_of_layerImage_eq hsep h' κ₀ fun a ↦ by
    rw [congrFun e a, congrFun e' a]

end LinearOrder

/-! ### The mirrors as lattice isometries -/

section Mirrors

variable {ι : Type*} [LinearOrder ι]

open LatticeReflection

/-- The diagonal mirror as a lattice isometry. -/
theorem diagonalPlane_toFun {τ σ : ι} (hτσ : τ ≠ σ) (a : ℤ) :
    (diagonalPlane hτσ a).toFun = isometry (Equiv.swap τ σ) 1 (Pi.single τ a - Pi.single σ a) := by
  funext x j
  rw [diagonalPlane_apply, isometry_apply]
  simp only [Pi.add_apply, Pi.sub_apply, signedPerm_apply, Equiv.symm_swap, Pi.one_apply,
    Units.val_one, one_mul]
  by_cases hjτ : j = τ
  · subst hjτ; simp [hτσ]
  · by_cases hjσ : j = σ
    · subst hjσ; simp [hjτ]; ring
    · simp [hjτ, hjσ, Equiv.swap_apply_of_ne_of_ne hjτ hjσ]

/-- The antidiagonal mirror as a lattice isometry. -/
theorem antidiagonalPlane_toFun {τ σ : ι} (hτσ : τ ≠ σ) (a : ℤ) :
    (antidiagonalPlane hτσ a).toFun = isometry (Equiv.swap τ σ)
      (fun i ↦ if i = τ ∨ i = σ then -1 else 1) (Pi.single τ a + Pi.single σ a) := by
  funext x j
  rw [antidiagonalPlane_apply, isometry_apply]
  simp only [Pi.add_apply, signedPerm_apply, Equiv.symm_swap]
  by_cases hjτ : j = τ
  · subst hjτ; simp [hτσ]; ring
  · by_cases hjσ : j = σ
    · subst hjσ; simp [hjτ]; ring
    · simp [hjτ, hjσ, Equiv.swap_apply_of_ne_of_ne hjτ hjσ]

/-- The coordinate mirror as a lattice isometry. -/
theorem coordinatePlane_toFun (μ : ι) (a : ℤ) :
    (coordinatePlane μ a).toFun = isometry (Equiv.refl ι) (fun i ↦ if i = μ then -1 else 1)
      (Pi.single μ a) := by
  funext x j
  rw [coordinatePlane_apply, isometry_apply, Pi.add_apply, signedPerm_apply]
  change Function.update x μ (a - x μ) j = ((if j = μ then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) * x j + _
  by_cases hj : j = μ
  · subst hj; simp; ring
  · simp [hj]

end Mirrors

/-! ### The diagonal frame of `ℤ³` -/

/-- **The diagonal frame** of `ℤ³`: the normals `e₀ - e₁`, `e₀ + e₁` and `e₂`. -/
def diagFrame : Fin 3 → Fin 3 → ℤ :=
  ![diagonalNormal 0 1, antidiagonalNormal 0 1, Pi.single 2 1]

theorem dotInt_diagFrame_zero (x : Fin 3 → ℤ) : dotInt (diagFrame 0) x = x 0 - x 1 := by
  simp [dotInt, diagFrame, diagonalNormal, Fin.sum_univ_three]
  ring

theorem dotInt_diagFrame_one (x : Fin 3 → ℤ) : dotInt (diagFrame 1) x = x 0 + x 1 := by
  simp [dotInt, diagFrame, antidiagonalNormal, Fin.sum_univ_three]

theorem dotInt_diagFrame_two (x : Fin 3 → ℤ) : dotInt (diagFrame 2) x = x 2 := by
  simp [dotInt, diagFrame, Fin.sum_univ_three]

/-- The diagonal frame separates the points of `ℤ³`. -/
theorem diagFrame_separates (x y : Fin 3 → ℤ) (h : ∀ a, dotInt (diagFrame a) x =
    dotInt (diagFrame a) y) : x = y := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [dotInt_diagFrame_zero, dotInt_diagFrame_zero] at h0
  rw [dotInt_diagFrame_one, dotInt_diagFrame_one] at h1
  rw [dotInt_diagFrame_two, dotInt_diagFrame_two] at h2
  funext i
  fin_cases i <;> simp <;> omega

/-- The directions of the signed permutation acting on the diagonal frame by the signs `ε`:
the identity when `ε 0 = ε 1`, the exchange of the first two coordinates otherwise. -/
def diagFrameDirs (ε : Fin 3 → ℤˣ) : Fin 3 ≃ Fin 3 :=
  if ε 0 = ε 1 then Equiv.refl _ else Equiv.swap 0 1

/-- The signs of the signed permutation acting on the diagonal frame by the signs `ε`. -/
def diagFrameSigns (ε : Fin 3 → ℤˣ) : Fin 3 → ℤˣ := fun i ↦ if i = 2 then ε 2 else ε 1

/-- **The signed permutations of the diagonal frame**: `diagFrameDirs ε`, `diagFrameSigns ε`
multiply the frame heights by the signs `ε`. -/
theorem isFrameIsometry_diagFrame (ε : Fin 3 → ℤˣ) :
    IsFrameIsometry diagFrame ε (diagFrameDirs ε) (diagFrameSigns ε) := by
  intro a i
  rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    fin_cases a <;> fin_cases i <;>
    simp [diagFrame, diagFrameDirs, diagFrameSigns, diagonalNormal, antidiagonalNormal, h0, h1,
      Equiv.swap_apply_def]

/-- **Normal form of the diagonal wall group**: when the doubled width and the first two doubled
origins are even, every sign vector `ε` and every even translation vector `λ` is realised by a
wall element; by `IsWallElement.eq_of_layerImage_eq` it is unique. -/
theorem exists_isWallElement_diagFrame {A : Fin 3 → ℤ} {W : ℤ} (hW : 2 ∣ W) (hA0 : 2 ∣ A 0)
    (hA1 : 2 ∣ A 1) (ε : Fin 3 → ℤˣ) {lam : Fin 3 → ℤ} (hlam : ∀ a, Even (lam a)) :
    ∃ v, IsWallElement diagFrame A W (diagFrameDirs ε) (diagFrameSigns ε) v ε lam := by
  have hR4 : ∀ a, a ≠ 2 → 4 ∣ W * lam a + (1 - ε a) * A a := by
    intro a ha
    have hA : 2 ∣ A a := by
      fin_cases a
      exacts [hA0, hA1, absurd rfl ha]
    obtain ⟨t, ht⟩ := hA
    obtain ⟨w, hw⟩ := hW
    obtain ⟨r, hr⟩ := hlam a
    refine dvd_add ⟨w * r, by rw [hw, hr]; ring⟩ ?_
    rcases Int.units_eq_one_or (ε a) with he | he
    · simp [he]
    · exact ⟨t, by rw [he, ht, Units.val_neg, Units.val_one]; ring⟩
  have hR2 : 2 ∣ W * lam 2 + (1 - ε 2) * A 2 := by
    refine dvd_add (dvd_mul_of_dvd_left hW _) ?_
    rcases Int.units_eq_one_or (ε 2) with he | he
    · simp [he]
    · exact ⟨A 2, by rw [he, Units.val_neg, Units.val_one]; ring⟩
  obtain ⟨t0, ht0⟩ := hR4 0 (by decide)
  obtain ⟨t1, ht1⟩ := hR4 1 (by decide)
  obtain ⟨t2, ht2⟩ := hR2
  have e0 : 2 * dotInt (diagFrame 0) ![t0 + t1, t1 - t0, t2] = W * lam 0 + (1 - ε 0) * A 0 := by
    rw [dotInt_diagFrame_zero, ht0]; simp; ring
  have e1 : 2 * dotInt (diagFrame 1) ![t0 + t1, t1 - t0, t2] = W * lam 1 + (1 - ε 1) * A 1 := by
    rw [dotInt_diagFrame_one, ht1]; simp; ring
  have e2 : 2 * dotInt (diagFrame 2) ![t0 + t1, t1 - t0, t2] = W * lam 2 + (1 - ε 2) * A 2 := by
    rw [dotInt_diagFrame_two, ht2]; simp
  refine ⟨![t0 + t1, t1 - t0, t2], isFrameIsometry_diagFrame ε, fun a ↦ ?_, hlam⟩
  fin_cases a
  exacts [e0, e1, e2]

/-- **Every open cell of a diagonal cell structure is the image of every other** under a wall
element. -/
theorem exists_isWallElement_mapsTo_diagFrame {A : Fin 3 → ℤ} {W : ℤ} (hW : 2 ∣ W)
    (hA0 : 2 ∣ A 0) (hA1 : 2 ∣ A 1) (κ₀ κ : Fin 3 → ℤ) (k : ℕ) :
    ∃ (ε : Fin 3 → ℤˣ) (lam v : Fin 3 → ℤ),
      IsWallElement diagFrame A W (diagFrameDirs ε) (diagFrameSigns ε) v ε lam ∧
      MapsTo (cubicalCellEquiv (isometry (diagFrameDirs ε) (diagFrameSigns ε) v)
        (diagFrameDirs ε) (diagFrameSigns ε) (unitStep (Fin 3)) k)
        (frameCell diagFrame A W κ₀ k) (frameCell diagFrame A W κ k) := by
  choose e l hl hel using fun a ↦ exists_layerImage_eq (κ₀ a) (κ a)
  obtain ⟨v, hv⟩ := exists_isWallElement_diagFrame hW hA0 hA1 e hl
  refine ⟨e, l, v, hv, ?_⟩
  have := hv.mapsTo_frameCell κ₀ k
  rwa [show (fun a ↦ layerImage (e a) (l a) (κ₀ a)) = κ from funext hel] at this

/-- **The reflection in a wall `x₀ - x₁ = a`** of a diagonal cell structure is a wall element. -/
theorem isWallElement_diagonalPlane {A : Fin 3 → ℤ} {W : ℤ} {a j : ℤ} (hj : 2 * a = A 0 + W * j) :
    IsWallElement diagFrame A W (Equiv.swap 0 1) 1 (Pi.single 0 a - Pi.single 1 a) ![-1, 1, 1]
      ![2 * j, 0, 0] where
  isFrameIsometry b i := by
    fin_cases b <;> fin_cases i <;>
      simp [diagFrame, diagonalNormal, antidiagonalNormal, Equiv.swap_apply_def]
  height b := by
    have e0 : 2 * dotInt (diagFrame 0) (Pi.single 0 a - Pi.single 1 a) =
        W * ![2 * j, 0, 0] 0 + (1 - (![-1, 1, 1] 0 : ℤˣ)) * A 0 := by
      rw [dotInt_diagFrame_zero]; simp; linarith
    have e1 : 2 * dotInt (diagFrame 1) (Pi.single 0 a - Pi.single 1 a) =
        W * ![2 * j, 0, 0] 1 + (1 - (![-1, 1, 1] 1 : ℤˣ)) * A 1 := by
      rw [dotInt_diagFrame_one]; simp
    have e2 : 2 * dotInt (diagFrame 2) (Pi.single 0 a - Pi.single 1 a) =
        W * ![2 * j, 0, 0] 2 + (1 - (![-1, 1, 1] 2 : ℤˣ)) * A 2 := by
      rw [dotInt_diagFrame_two]; simp
    fin_cases b
    exacts [e0, e1, e2]
  even b := by
    fin_cases b <;> simp

/-- **The reflection in a wall `x₀ + x₁ = a`** of a diagonal cell structure is a wall element. -/
theorem isWallElement_antidiagonalPlane {A : Fin 3 → ℤ} {W : ℤ} {a j : ℤ}
    (hj : 2 * a = A 1 + W * j) :
    IsWallElement diagFrame A W (Equiv.swap 0 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
      (Pi.single 0 a + Pi.single 1 a) ![1, -1, 1] ![0, 2 * j, 0] where
  isFrameIsometry b i := by
    fin_cases b <;> fin_cases i <;>
      simp [diagFrame, diagonalNormal, antidiagonalNormal, Equiv.swap_apply_def]
  height b := by
    have e0 : 2 * dotInt (diagFrame 0) (Pi.single 0 a + Pi.single 1 a) =
        W * ![0, 2 * j, 0] 0 + (1 - (![1, -1, 1] 0 : ℤˣ)) * A 0 := by
      rw [dotInt_diagFrame_zero]; simp
    have e1 : 2 * dotInt (diagFrame 1) (Pi.single 0 a + Pi.single 1 a) =
        W * ![0, 2 * j, 0] 1 + (1 - (![1, -1, 1] 1 : ℤˣ)) * A 1 := by
      rw [dotInt_diagFrame_one]; simp; linarith
    have e2 : 2 * dotInt (diagFrame 2) (Pi.single 0 a + Pi.single 1 a) =
        W * ![0, 2 * j, 0] 2 + (1 - (![1, -1, 1] 2 : ℤˣ)) * A 2 := by
      rw [dotInt_diagFrame_two]; simp
    fin_cases b
    exacts [e0, e1, e2]
  even b := by
    fin_cases b <;> simp

/-- **The reflection in a wall `x₂ = a/2`** of a diagonal cell structure is a wall element. -/
theorem isWallElement_coordinatePlane_diagFrame {A : Fin 3 → ℤ} {W : ℤ} {a j : ℤ}
    (hj : a = A 2 + W * j) :
    IsWallElement diagFrame A W (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1)
      (Pi.single 2 a) ![1, 1, -1] ![0, 0, 2 * j] where
  isFrameIsometry b i := by
    fin_cases b <;> fin_cases i <;> simp [diagFrame, diagonalNormal, antidiagonalNormal]
  height b := by
    have e0 : 2 * dotInt (diagFrame 0) (Pi.single 2 a) =
        W * ![0, 0, 2 * j] 0 + (1 - (![1, 1, -1] 0 : ℤˣ)) * A 0 := by
      rw [dotInt_diagFrame_zero]; simp
    have e1 : 2 * dotInt (diagFrame 1) (Pi.single 2 a) =
        W * ![0, 0, 2 * j] 1 + (1 - (![1, 1, -1] 1 : ℤˣ)) * A 1 := by
      rw [dotInt_diagFrame_one]; simp
    have e2 : 2 * dotInt (diagFrame 2) (Pi.single 2 a) =
        W * ![0, 0, 2 * j] 2 + (1 - (![1, 1, -1] 2 : ℤˣ)) * A 2 := by
      rw [dotInt_diagFrame_two]; simp; linarith
    fin_cases b
    exacts [e0, e1, e2]
  even b := by
    fin_cases b <;> simp

/-! ### Coordinate frames -/

section Coordinate

variable [LinearOrder ι]

/-- **The coordinate frame** of `ℤⁱ`: the unit normals `e_a`. -/
def coordFrame : ι → ι → ℤ := fun a ↦ Pi.single a 1

theorem dotInt_coordFrame (a : ι) (x : ι → ℤ) : dotInt (coordFrame a) x = x a := by
  simp [dotInt, coordFrame, Pi.single_apply]

theorem coordFrame_separates (x y : ι → ℤ) (h : ∀ a, dotInt (coordFrame a) x =
    dotInt (coordFrame a) y) : x = y :=
  funext fun a ↦ by simpa [dotInt_coordFrame] using h a

omit [Fintype ι] in
/-- The signs `ε` act on the coordinate frame by the signs `ε`. -/
theorem isFrameIsometry_coordFrame (ε : ι → ℤˣ) :
    IsFrameIsometry coordFrame ε (Equiv.refl ι) ε := by
  intro a i
  simp only [coordFrame, Equiv.refl_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · simp

/-- **Normal form of the coordinate wall group**: every sign vector `ε` and every even translation
vector `λ` is realised by a wall element, unique by `IsWallElement.eq_of_layerImage_eq`. -/
theorem exists_isWallElement_coordFrame (A : ι → ℤ) (W : ℤ) (ε : ι → ℤˣ) {lam : ι → ℤ}
    (hlam : ∀ a, Even (lam a)) :
    ∃ v, IsWallElement coordFrame A W (Equiv.refl ι) ε v ε lam := by
  have hR : ∀ a, 2 ∣ W * lam a + (1 - ε a) * A a := fun a ↦ by
    refine dvd_add (dvd_mul_of_dvd_right (hlam a).two_dvd _) ?_
    rcases Int.units_eq_one_or (ε a) with he | he
    · simp [he]
    · exact ⟨A a, by rw [he, Units.val_neg, Units.val_one]; ring⟩
  choose t ht using hR
  exact ⟨t, isFrameIsometry_coordFrame ε, fun a ↦ by rw [dotInt_coordFrame, ht a], hlam⟩

/-- **Every open cell of a coordinate cell structure is the image of every other** under a wall
element. -/
theorem exists_isWallElement_mapsTo_coordFrame (A : ι → ℤ) (W : ℤ) (κ₀ κ : ι → ℤ) (k : ℕ) :
    ∃ (ε : ι → ℤˣ) (lam v : ι → ℤ), IsWallElement coordFrame A W (Equiv.refl ι) ε v ε lam ∧
      MapsTo (cubicalCellEquiv (isometry (Equiv.refl ι) ε v) (Equiv.refl ι) ε (unitStep ι) k)
        (frameCell coordFrame A W κ₀ k) (frameCell coordFrame A W κ k) := by
  choose e l hl hel using fun a ↦ exists_layerImage_eq (κ₀ a) (κ a)
  obtain ⟨v, hv⟩ := exists_isWallElement_coordFrame A W e hl
  refine ⟨e, l, v, hv, ?_⟩
  have := hv.mapsTo_frameCell κ₀ k
  rwa [show (fun a ↦ layerImage (e a) (l a) (κ₀ a)) = κ from funext hel] at this

/-- **The reflection in a wall `x_μ = a/2`** of a coordinate cell structure is a wall element. -/
theorem isWallElement_coordinatePlane {A : ι → ℤ} {W : ℤ} (μ : ι) {a j : ℤ}
    (hj : a = A μ + W * j) :
    IsWallElement coordFrame A W (Equiv.refl ι) (fun i ↦ if i = μ then -1 else 1)
      (Pi.single μ a) (fun i ↦ if i = μ then -1 else 1) (Pi.single μ (2 * j)) where
  isFrameIsometry := isFrameIsometry_coordFrame _
  height b := by
    rw [dotInt_coordFrame]
    by_cases hb : b = μ
    · subst hb; simp; linarith
    · simp [hb]
  even b := by
    by_cases hb : b = μ
    · subst hb; simp
    · simp [hb]

end Coordinate

end CubicalCochain
