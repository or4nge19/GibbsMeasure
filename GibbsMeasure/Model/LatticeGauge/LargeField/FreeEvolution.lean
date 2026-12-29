/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DynamicThreshold
public import GibbsMeasure.Model.LatticeGauge.CorridorGauge

/-!
# The free evolution of a single created cell: YM4_500's dynamic class is not empty

`YM4_sketch_500.tex` (Yang--Mills-LLM-experiment `5d883a6`; cited `500:L…`), 500:L17583: "As
long as `k ≤ 𝖭_k` the class is empty, so `𝐑` does nothing at the first levels. For `k > 𝖭_k`
the class is non-empty: a single cell created at step `k - 𝖭_k`, with nothing else, belongs to
it." The free evolution is `Φ_t(Y) = bx(Ŷ^{∼10})` (500:L17328: "one coarsens, adds a margin and
boxes", 500:L17334). This file owns that sentence on the physical cell tower (`physicalCell`).

* **Boxes are components** (`chainIn_image_integerBox`, `regionComponent_image_integerBox`) and a
  box with sides below `s` fits in `s` cells (`fitsIn_image_integerBox`, the converse of
  `sub_lt_of_fitsIn_image_integerBox`).
* **The coarsening of a box** (`physicalCell_image_preimage_image_integerBox_of_eq_mul`): when a
  cell of level `i` is `ℓ` cells of level `j` per side, the cells of level `i` of a box `[α, β]`
  of level `j` are the box `[⌊α/ℓ⌋, ⌊β/ℓ⌋]`; `two_mul_ediv_sub_ediv_le` halves its sides.
* **The single-cell history** (`singleCellHistory`): step `b` creates the cell of one site (its
  hull `R′`), no other step creates anything, nothing is acted upon. Its regions:
  `largeFieldRegion_singleCellHistory` (the general step), empty below `b`
  (`postRegion_singleCellHistory_of_lt`), the three-cell cube at `b`
  (`largeFieldRegion_singleCellHistory_self`), the free evolution above `b`
  (`largeFieldRegion_singleCellHistory_of_lt'`), nested
  (`preimage_largeFieldRegion_singleCellHistory_subset`).
* **The boxes stay small** (`exists_largeFieldRegion_singleCellHistory_eq_image_integerBox`):
  with (R3) on the window (`R_i ∈ {R_{i+1}, L R_{i+1}}`), every region is a box whose sides are
  below `42 + 20 D`, `D` the number of drops of `R` since step `b`.
* `IsDynamicClass.congr`: the class of level `k` reads the regions and creation sets up to `k` and
  the actions below `k` only.
* **The class is not empty** (`exists_isDynamicHistory_isDynamicClass_singleCell`), for cell
  parameters `R` and waiting depths `𝖭` with (R3) on the window, `R_{k_♭+1} ≤ L R_k` and `𝖭`
  non-increasing; **at `R = 𝖭 = Ř`** along the printed flow, where those three are proved
  (`exists_isDynamicHistory_isDynamicClass_singleCell_lengthR`).
* **On the source torus** (the compatible family `ℓ = 2 L^m`, `M = L^{m′}`, 500:L32515–32518):
  admissibility `ℓ L^{K-j} ≥ 2 L^{11} M Ř_j` (500:L17259) gives the tiling of the fine torus by the
  cells (`pow_mul_pow_mul_pow_dvd_towerSize`), so the class is not empty on every admissible torus
  (`exists_isDynamicHistory_isDynamicClass_singleCell_admissible`); admissibility follows from
  `ℓ ∈ 𝔏(g)` at a first-passage datum (`BalabanParameters.lengthR_inf'_le_pow_mul`,
  `Ř_j ≤ L^{K-j} Ř_K`; `BalabanParameters.admissible_of_volumeFloor_le`;
  `exists_isDynamicHistory_isDynamicClass_singleCell_firstPassage`).
* **The `V_h` torus field** (`IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_torus`): the
  boxes of the prepared last annulus do not wrap (`mul_lt_towerSize_of_lt_cubeCount`), the integer
  chart maps the integer shell into the torus shell (`torusCast_mem_image_integerBox_sdiff`), and
  the last-annulus threshold holds for fields on the `V_h` torus itself.

**Scope.** YM4_500 boxed class; NOT CMP 122's original histories. Reduction of 500:L17583, NOT the
source statement: the history is the abstract host data (`HistoryStep`), not yet realised by a
field (Divergences YM4-NONEMPTY-CLASS (b)). The tiling of the window levels is proved on the
source torus; `exists_isDynamicHistory_isDynamicClass_singleCell_lengthR` keeps it as a hypothesis
for a general torus.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

section Boxes

variable {ι : Type*}

/-- **A box is chained**: two cells of the image of an integer box are joined by a chain in it,
through the cells `p + clamp_k (q - p)`, `k ≤ r`. -/
theorem chainIn_image_integerBox {N : ℕ} {a b p q : ι → ℤ} (hp : p ∈ integerBox a b)
    (hq : q ∈ integerBox a b) {r : ℕ} (hr : ∀ ν, |q ν - p ν| ≤ r) :
    ChainIn (ZMod.torusCast N '' integerBox a b) (ZMod.torusCast N p) (ZMod.torusCast N q) := by
  set s : ℕ → ι → ℤ := fun k ν ↦ max (-(k : ℤ)) (min k (q ν - p ν)) with hs
  have hmem : ∀ k, p + s k ∈ integerBox a b := fun k ν ↦ by
    obtain ⟨h1, h2⟩ := hp ν
    obtain ⟨h3, h4⟩ := hq ν
    simp only [hs, Pi.add_apply]
    constructor <;> omega
  have hsr : p + s r = q := funext fun ν ↦ by
    have := abs_le.1 (hr ν)
    simp only [hs, Pi.add_apply]
    omega
  have key : ∀ k, ChainIn (ZMod.torusCast N '' integerBox a b) (ZMod.torusCast N p)
      (ZMod.torusCast N (p + s k)) := by
    intro k
    induction k with
    | zero =>
      have e : p + s 0 = p := funext fun ν ↦ by simp only [hs, Pi.add_apply]; omega
      rw [e]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ⟨⟨_, hmem k, rfl⟩, ⟨_, hmem (k + 1), rfl⟩, fun ν ↦ ?_⟩
      have hd : s (k + 1) ν - s k ν = -1 ∨ s (k + 1) ν - s k ν = 0 ∨
          s (k + 1) ν - s k ν = 1 := by
        simp only [hs]
        push_cast
        omega
      simp only [ZMod.torusCast_apply, Pi.add_apply, ← Int.cast_sub, add_sub_add_left_eq_sub]
      rcases hd with h | h | h <;> rw [h] <;> simp
  rw [← hsr]
  exact key r

/-- **A box is one component**: the component of a cell of the image of an integer box is the
whole image. -/
theorem regionComponent_image_integerBox [Finite ι] {N : ℕ} {a b : ι → ℤ} {x : ι → ZMod N}
    (hx : x ∈ ZMod.torusCast N '' integerBox a b) :
    regionComponent (ZMod.torusCast N '' integerBox a b) x =
      ZMod.torusCast N '' integerBox a b := by
  refine (regionComponent_subset _ _).antisymm fun z hz ↦ ⟨hz, ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨r, hr⟩ := Finite.bddAbove_range fun ν ↦ |q ν - p ν|
  exact chainIn_image_integerBox hp hq (r := r.toNat) fun ν ↦
    (hr (mem_range_self ν)).trans (Int.self_le_toNat r)

/-- **A box with short sides fits**: the image of `integerBox a b` with `b ν - a ν < s` fits in
`s` cells per axis (the converse of `sub_lt_of_fitsIn_image_integerBox`). -/
theorem fitsIn_image_integerBox {N s : ℕ} {a b : ι → ℤ} (h : ∀ ν, b ν - a ν < s) :
    FitsIn s (ZMod.torusCast N '' integerBox a b) := by
  refine ⟨ZMod.torusCast N a, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ν
  obtain ⟨h1, h2⟩ := hp ν
  have h3 := h ν
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p ν - a ν = m := ⟨(p ν - a ν).toNat, by omega⟩
  rw [ZMod.torusCast_apply, ZMod.torusCast_apply, ← Int.cast_sub, hm, Int.cast_natCast,
    ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (by omega)

/-- **Halving the floor quotients**: for `ℓ ≥ 2` and `α ≤ β`,
`2 (⌊β/ℓ⌋ - ⌊α/ℓ⌋) ≤ β - α + 1`. -/
theorem two_mul_ediv_sub_ediv_le {ℓ α β : ℤ} (hℓ : 2 ≤ ℓ) (hab : α ≤ β) :
    2 * (β / ℓ - α / ℓ) ≤ β - α + 1 := by
  have hℓ0 : 0 < ℓ := by omega
  have h1 := Int.ediv_mul_le β hℓ0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self α hℓ0
  have hq : α / ℓ ≤ β / ℓ := Int.ediv_le_ediv hℓ0 hab
  have key : ℓ * (β / ℓ - α / ℓ - 1) ≤ β - α - 1 := by nlinarith
  rcases eq_or_lt_of_le hq with he | hlt
  · rw [he, sub_self]
    omega
  · nlinarith [mul_le_mul_of_nonneg_right hℓ (show (0 : ℤ) ≤ β / ℓ - α / ℓ - 1 by omega)]

/-- **The coarsening of a box of physical cells**: if a cell of level `i` is `ℓ` cells of level
`j` per side (`a_i = a_j ℓ`, `a_j = M R_j L^j`) and both levels tile the torus, the cells of level
`i` of the sites of a nonempty box `[α, β]` of level `j` form the box `[⌊α/ℓ⌋, ⌊β/ℓ⌋]`. -/
theorem physicalCell_image_preimage_image_integerBox_of_eq_mul {n M L i j ℓ : ℕ} {R : ℕ → ℕ}
    [NeZero n] (hi : M * R i * L ^ i ∣ n) (hj : M * R j * L ^ j ∣ n)
    (hℓ : M * R i * L ^ i = M * R j * L ^ j * ℓ) {α β : ι → ℤ} (hab : α ≤ β) :
    physicalCell n M L R i '' (physicalCell n M L R j ⁻¹' (ZMod.torusCast _ '' integerBox α β)) =
      ZMod.torusCast _ '' integerBox (fun ν ↦ α ν / ℓ) (fun ν ↦ β ν / ℓ) := by
  have hpos : (0 : ℤ) < (M * R j * L ^ j : ℕ) := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n ?_)
    obtain ⟨q, hq⟩ := hj
    rw [hq, h0, zero_mul]
  rw [physicalCell_image_preimage_image_integerBox hi hj hab, hℓ, Nat.cast_mul (M * R j * L ^ j) ℓ]
  generalize ((M * R j * L ^ j : ℕ) : ℤ) = A at hpos ⊢
  refine congrArg _ (congrArg₂ _ (funext fun ν ↦ ?_) (funext fun ν ↦ ?_))
  · exact Int.mul_ediv_mul_of_pos _ _ hpos
  · rw [← Int.ediv_ediv_of_nonneg hpos.le]
    congr 1
    rw [show A * β ν + A - 1 = A - 1 + A * β ν by ring, Int.add_mul_ediv_left _ _ hpos.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- **Boxing the empty region gives nothing.** -/
theorem boxing_empty {N : ℕ} (s : ℕ) : boxing s (∅ : Set (ι → ZMod N)) = ∅ :=
  Function.iterate_fixed (by simp [boxStep]) _

end Boxes

/-! ### The history of a single created cell -/

section SingleCell

variable {ι X : Type*} {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))

/-- **The history of a single created cell** (500:L17583, "a single cell created at step
`k - 𝖭_k`, with nothing else"): the step `b` creates the cell of level `b` of the site `x₀` (the
hull `R′` of its outcome); no other step creates anything, no stage finds cubes, and no operation
acts. -/
def singleCellHistory (b : ℕ) (x₀ : X) (j : ℕ) : HistoryStep (ι → ZMod (Nc j)) where
  hullP := ∅
  hullQ := ∅
  hullR := if j = b then {cell j x₀} else ∅
  tested _ := ∅
  stop := 0
  acted := ∅
  residual := id

/-- **The creation sets of the single-cell history**: the cell of `x₀` at step `b`, nothing
elsewhere. -/
theorem creationRegion_singleCellHistory (b : ℕ) (x₀ : X) (j : ℕ) :
    creationRegion (singleCellHistory cell b x₀) j = if j = b then {cell j x₀} else ∅ := by
  rw [creationRegion_eq]
  simp [singleCellHistory]

/-- **The region of a step of the single-cell history**: `Z_j = bx(Ŷ_j^{∼10} ∪ R′_j^{∼})`. -/
theorem largeFieldRegion_singleCellHistory (b : ℕ) (x₀ : X) (j : ℕ) :
    largeFieldRegion cell (singleCellHistory cell b x₀) j =
      boxing 100 (cubeNbhd 10 (incomingHull cell (singleCellHistory cell b x₀) j) ∪
        cubeNbhd 1 (if j = b then {cell j x₀} else ∅)) := by
  simp only [largeFieldRegion, HistoryStep.regionOf, HistoryStep.complementOf, singleCellHistory,
    creationStage, stageRegion, cubeNbhd_empty, empty_union, cubeNbhd_cubeNbhd]

/-- **Nothing before the creation**: below `b` the regions of the single-cell history are empty,
before and after the actions. -/
theorem postRegion_singleCellHistory_of_lt {b : ℕ} (x₀ : X) :
    ∀ j < b, postRegion cell (singleCellHistory cell b x₀) j = ∅ ∧
      largeFieldRegion cell (singleCellHistory cell b x₀) j = ∅ := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [largeFieldRegion_singleCellHistory, ite_eq_right (by omega)]
    simp [incomingHull, cubeNbhd_empty, boxing_empty]
  | succ j ih =>
    have hZ : largeFieldRegion cell (singleCellHistory cell b x₀) (j + 1) = ∅ := by
      rw [largeFieldRegion_singleCellHistory, ite_eq_right (by omega)]
      simp [incomingHull, (ih (by omega)).1, cubeNbhd_empty, boxing_empty]
    refine ⟨?_, hZ⟩
    rw [postRegion_succ, HistoryStep.afterActions_of_acted_eq_empty _ _ rfl, hZ]

/-- **The created cell's region** (500:L17317): at step `b ≥ 1` the region is the boxed
one-layer cube `bx({c}^{∼})` around the created cell `c`. -/
theorem largeFieldRegion_singleCellHistory_self {b : ℕ} (hb : 1 ≤ b) (x₀ : X) :
    largeFieldRegion cell (singleCellHistory cell b x₀) b =
      boxing 100 (cubeNbhd 1 {cell b x₀}) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [largeFieldRegion_singleCellHistory, ite_eq_left rfl]
  simp [incomingHull, (postRegion_singleCellHistory_of_lt cell (b := b' + 1) x₀ b' (by omega)).1]

/-- **The free evolution after the creation** (500:L17328, `Φ_t(Y) = bx(Ŷ^{∼10})`): above `b ≥ 1`
the region of the single-cell history is the boxed ten-layer enlargement of the cells of level
`i` of the previous region. -/
theorem largeFieldRegion_singleCellHistory_of_lt' {b i : ℕ} (hb : 1 ≤ b) (hbi : b < i) (x₀ : X) :
    largeFieldRegion cell (singleCellHistory cell b x₀) i = boxing 100 (cubeNbhd 10 (cell i ''
      (cell (i - 1) ⁻¹' largeFieldRegion cell (singleCellHistory cell b x₀) (i - 1)))) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 := ⟨i - 2, by omega⟩
  rw [largeFieldRegion_singleCellHistory, ite_eq_right (by omega), Nat.add_sub_cancel]
  simp only [incomingHull, postRegion_succ, cubeNbhd_empty, union_empty]
  rw [HistoryStep.afterActions_of_acted_eq_empty _ _ rfl]

/-- **The regions are nested** (500:L17583, "the boxes are nested"): from step `b ≥ 1` on, the
points of the region of a level lie in the region of every later level. -/
theorem preimage_largeFieldRegion_singleCellHistory_subset {b i j : ℕ} (hb : 1 ≤ b) (hbi : b ≤ i)
    (hij : i ≤ j) (x₀ : X) :
    cell i ⁻¹' largeFieldRegion cell (singleCellHistory cell b x₀) i ⊆
      cell j ⁻¹' largeFieldRegion cell (singleCellHistory cell b x₀) j := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
    refine ih.trans fun x hx ↦ ?_
    rw [mem_preimage, largeFieldRegion_singleCellHistory_of_lt' cell hb (by omega),
      Nat.add_sub_cancel]
    exact subset_boxing _ _ (subset_cubeNbhd _ _ ⟨x, hx, rfl⟩)

end SingleCell

/-! ### The boxes of the single-cell history on the physical tower -/

section Tower

variable {ι : Type*}

/-- **The regions of the single-cell history are small boxes** (500:L17583, "the number of cells
along a side of `X` is comparable to the fixed point of the free evolution"): on the physical
cells of side `M R_j L^j` tiling the torus at the levels `b ≤ j ≤ k`, with `L ≥ 2`, `b ≥ 1` and
(R3) on the window (`R_i ∈ {R_{i+1}, L R_{i+1}}`, `b ≤ i < k`), the region of every level
`b ≤ i ≤ k` is the image of an integer box `[α, β]`, `R_b = L^D R_i`, with sides
`β_ν - α_ν < 42 + 20 D`: a level without a drop halves the sides and adds `20`, a drop adds `20`.
-/
theorem exists_largeFieldRegion_singleCellHistory_eq_image_integerBox {n M L : ℕ} [NeZero n]
    {R : ℕ → ℕ} (hL : 2 ≤ L) {b k : ℕ} (hb : 1 ≤ b)
    (hR : ∀ i, b ≤ i → i < k → R i = R (i + 1) ∨ R i = L * R (i + 1))
    (hd : ∀ j, b ≤ j → j ≤ k → M * R j * L ^ j ∣ n) (x₀ : ι → ZMod n) {i : ℕ} (hbi : b ≤ i)
    (hik : i ≤ k) :
    ∃ α β : ι → ℤ, α ≤ β ∧
      largeFieldRegion (physicalCell n M L R) (singleCellHistory (physicalCell n M L R) b x₀) i =
        ZMod.torusCast _ '' integerBox α β ∧
      ∃ D : ℕ, R b = L ^ D * R i ∧ ∀ ν, β ν - α ν < 42 + 20 * D := by
  induction i, hbi using Nat.le_induction with
  | base =>
    have hdb := hd b le_rfl (by omega)
    have hpos : 0 < M * R b * L ^ b :=
      Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hdb))
    have : NeZero (cubeCount n (M * R b) L b) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdb) hpos).ne'⟩
    set p := ZMod.torusLift (physicalCell n M L R b x₀) with hp
    have e1 : ({physicalCell n M L R b x₀} : Set (ι → ZMod (cubeCount n (M * R b) L b))) =
        ZMod.torusCast _ '' integerBox p p := by
      rw [show integerBox p p = {p} from Set.ext fun q ↦ ⟨fun hq ↦ mem_singleton_iff.2
        (funext fun ν ↦ le_antisymm (hq ν).2 (hq ν).1), by rintro rfl ν; exact ⟨le_rfl, le_rfl⟩⟩,
        image_singleton, hp, ZMod.torusCast_torusLift]
    refine ⟨fun ν ↦ p ν - ((1 : ℕ) : ℤ), fun ν ↦ p ν + ((1 : ℕ) : ℤ), fun ν ↦ by dsimp only; omega,
      ?_, 0, by simp, fun ν ↦ by dsimp only; omega⟩
    rw [largeFieldRegion_singleCellHistory_self _ hb, e1, cubeNbhd_image_integerBox 1 le_rfl,
      boxing_image_integerBox]
  | succ i hbi ih =>
    obtain ⟨α, β, hab, hZ, D, hD, hw⟩ := ih (by omega)
    rw [largeFieldRegion_singleCellHistory_of_lt' (physicalCell n M L R) (i := i + 1) hb
      (by omega), Nat.add_sub_cancel, hZ]
    rcases hR i hbi (by omega) with h1 | h1
    · have hℓ : M * R (i + 1) * L ^ (i + 1) = M * R i * L ^ i * L :=
        mul_mul_pow_succ_eq (by rw [h1])
      have hab' : (fun ν ↦ α ν / (L : ℤ)) ≤ fun ν ↦ β ν / (L : ℤ) :=
        fun ν ↦ Int.ediv_le_ediv (by omega) (hab ν)
      rw [physicalCell_image_preimage_image_integerBox_of_eq_mul (hd (i + 1) (by omega) hik)
        (hd i hbi (by omega)) hℓ hab, cubeNbhd_image_integerBox 10 hab', boxing_image_integerBox]
      refine ⟨fun ν ↦ α ν / (L : ℤ) - ((10 : ℕ) : ℤ), fun ν ↦ β ν / (L : ℤ) + ((10 : ℕ) : ℤ),
        fun ν ↦ ?_, rfl, D, by rw [hD, h1], fun ν ↦ ?_⟩
      · have h2 : α ν / (L : ℤ) ≤ β ν / (L : ℤ) := hab' ν
        change α ν / (L : ℤ) - ((10 : ℕ) : ℤ) ≤ β ν / (L : ℤ) + ((10 : ℕ) : ℤ)
        push_cast
        linarith
      · have h2 := two_mul_ediv_sub_ediv_le (ℓ := L) (by exact_mod_cast hL) (hab ν)
        have h3 := hw ν
        change β ν / (L : ℤ) + ((10 : ℕ) : ℤ) - (α ν / (L : ℤ) - ((10 : ℕ) : ℤ)) <
          42 + 20 * (D : ℤ)
        push_cast
        linarith
    · have hℓ : M * R (i + 1) * L ^ (i + 1) = M * R i * L ^ i * 1 :=
        mul_mul_pow_succ_eq (by rw [h1, one_mul])
      rw [physicalCell_image_preimage_image_integerBox_of_eq_mul (hd (i + 1) (by omega) hik)
        (hd i hbi (by omega)) hℓ hab]
      simp only [Nat.cast_one, Int.ediv_one]
      rw [cubeNbhd_image_integerBox 10 hab, boxing_image_integerBox]
      refine ⟨fun ν ↦ α ν - ((10 : ℕ) : ℤ), fun ν ↦ β ν + ((10 : ℕ) : ℤ), fun ν ↦ ?_, rfl, D + 1,
        by rw [hD, h1, pow_succ]; ring, fun ν ↦ ?_⟩
      · have h2 : α ν ≤ β ν := hab ν
        change α ν - ((10 : ℕ) : ℤ) ≤ β ν + ((10 : ℕ) : ℤ)
        push_cast
        linarith
      · have h3 := hw ν
        change β ν + ((10 : ℕ) : ℤ) - (α ν - ((10 : ℕ) : ℤ)) < 42 + 20 * ((D + 1 : ℕ) : ℤ)
        push_cast
        linarith

end Tower

/-! ### The class of level `k` reads the history up to `k` -/

/-- **The class reads the history up to its level**: two histories with the same regions and
creation sets at the levels `≤ k` and the same actions below `k` have the same dynamic class of
level `k`. -/
theorem IsDynamicClass.congr {ι X : Type*} {Nc : ℕ → ℕ} {cell : (j : ℕ) → X → (ι → ZMod (Nc j))}
    {h h' : (j : ℕ) → HistoryStep (ι → ZMod (Nc j))} {Nwait : ℕ → ℕ} {k : ℕ}
    {C : Set (ι → ZMod (Nc k))}
    (hZ : ∀ i ≤ k, largeFieldRegion cell h i = largeFieldRegion cell h' i)
    (hW : ∀ i ≤ k, creationRegion h i = creationRegion h' i)
    (hA : ∀ s < k, (h s).acted = (h' s).acted) (hC : IsDynamicClass cell h Nwait k C) :
    IsDynamicClass cell h' Nwait k C := by
  obtain ⟨⟨x, hx, hCx⟩, hdep, hfit, hsingle, hquiet, hquar⟩ := hC
  refine ⟨⟨x, ?_, ?_⟩, hdep, hfit, fun i hi hik ↦ ?_, fun i hi hik ↦ ?_, fun s hs hsk ↦ ?_⟩
  · rwa [← hZ k le_rfl]
  · rwa [← hZ k le_rfl]
  · rw [← hZ i hik.le]
    exact hsingle i hi hik
  · rw [← hZ i hik, ← hZ (i - 1) (by omega), ← hW i hik]
    exact hquiet i hi hik
  · rw [← hA s hsk]
    exact hquar s hs hsk

/-! ### The dynamic class is not empty -/

section NonEmpty

variable {ι : Type*}

/-- **YM4_500's dynamic class is not empty** (500:L17583: "For `k > 𝖭_k` the class is
non-empty: a single cell created at step `k - 𝖭_k`, with nothing else, belongs to it").
Reduction of 500:L17583, NOT the source statement; YM4_500 boxed class, NOT CMP 122's original
histories. On the physical cells of side `M R_j L^j` tiling the torus at the window levels
`k_♭ ≤ j ≤ k` (`k_♭ = k - 𝖭_k ≥ 1`, the depth), with `L ≥ 2`, (R3) on the window, at most one
drop after `k_♭ + 1` (`R_{k_♭+1} ≤ L R_k`) and `𝖭_k ≤ 𝖭_j` on the window (so that `t - 𝖭_t`
increases, 500:L17334), for every site `x₀` there is a history of the dynamic class up to level
`k` (`IsDynamicHistory`: admissible, acting at every level exactly on the class) whose only
creation is the cell of `x₀` at step `k_♭`, and a component of the class of level `k` containing
the cell of `x₀`. At `R = 𝖭 = Ř` (500:L17334, L6035) the hypotheses on `R` and `𝖭` are proved
at the flow floors: `exists_isDynamicHistory_isDynamicClass_singleCell_lengthR`. -/
theorem exists_isDynamicHistory_isDynamicClass_singleCell [Finite ι] {n M L : ℕ} [NeZero n]
    {R Nwait : ℕ → ℕ} (hL : 2 ≤ L) {k : ℕ} (hk : Nwait k < k)
    (hR : ∀ i, k - Nwait k ≤ i → i < k → R i = R (i + 1) ∨ R i = L * R (i + 1))
    (hRk : R (k - Nwait k + 1) ≤ L * R k)
    (hNw : ∀ j, k - Nwait k ≤ j → j < k → Nwait k ≤ Nwait j)
    (hd : ∀ j, k - Nwait k ≤ j → j ≤ k → M * R j * L ^ j ∣ n) (x₀ : ι → ZMod n) :
    ∃ h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j)),
      IsDynamicHistory (physicalCell n M L R) h Nwait k ∧
      (∀ j, creationRegion h j =
        if j = k - Nwait k then {physicalCell n M L R j x₀} else ∅) ∧
      ∃ C, physicalCell n M L R k x₀ ∈ C ∧ IsDynamicClass (physicalCell n M L R) h Nwait k C := by
  set b := k - Nwait k with hb_def
  have hb : 1 ≤ b := by omega
  set h₀ := singleCellHistory (physicalCell n M L R) b x₀ with hh₀
  have hanti : ∀ i j, b ≤ i → i ≤ j → j ≤ k → R j ≤ R i := by
    intro i j hi hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine le_trans ?_ (ih (by omega))
      rcases hR j (by omega) (by omega) with h1 | h1 <;> rw [h1]
      exact Nat.le_mul_of_pos_left _ (by omega)
  have hRpos : ∀ i, b ≤ i → i ≤ k → 0 < R i := fun i hi hik ↦
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by simpa [h0] using hd i hi hik)
  have hsq : ∀ i, b ≤ i → i ≤ k → R b ≤ L ^ 2 * R i := by
    intro i hi hik
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · have h1 : R b ≤ L * R (b + 1) := by
        rcases hR b le_rfl (by omega) with h1 | h1 <;> rw [h1]
        exact Nat.le_mul_of_pos_left _ (by omega)
      calc R b ≤ L * R (b + 1) := h1
        _ ≤ L * (L * R k) := Nat.mul_le_mul_left _ hRk
        _ ≤ L * (L * R i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hanti i k (by omega) hik le_rfl))
        _ = L ^ 2 * R i := by ring
  have hbox : ∀ i, b ≤ i → i ≤ k → ∃ α β : ι → ℤ, α ≤ β ∧
      largeFieldRegion (physicalCell n M L R) h₀ i =
        ZMod.torusCast (cubeCount n (M * R i) L i) '' integerBox α β ∧ ∀ ν, β ν - α ν < 100 := by
    intro i hi hik
    obtain ⟨α, β, hab, hZ, D, hD, hw⟩ :=
      exists_largeFieldRegion_singleCellHistory_eq_image_integerBox hL hb hR hd x₀ hi hik
    have hD2 : D ≤ 2 := by
      have h1 : L ^ D * R i ≤ L ^ 2 * R i := hD ▸ hsq i hi hik
      exact (Nat.pow_le_pow_iff_right (by omega)).1
        (Nat.le_of_mul_le_mul_right h1 (hRpos i hi hik))
    exact ⟨α, β, hab, hZ, fun ν ↦ by have := hw ν; omega⟩
  have hnest : ∀ i j, b ≤ i → i ≤ j →
      physicalCell n M L R i ⁻¹' largeFieldRegion (physicalCell n M L R) h₀ i ⊆
        physicalCell n M L R j ⁻¹' largeFieldRegion (physicalCell n M L R) h₀ j :=
    fun i j hi hij ↦ preimage_largeFieldRegion_singleCellHistory_subset _ hb hi hij x₀
  have hlow : ∀ j < b, largeFieldRegion (physicalCell n M L R) h₀ j = ∅ :=
    fun j hj ↦ (postRegion_singleCellHistory_of_lt _ x₀ j hj).2
  have hnone : ∀ j < k, ∀ D, ¬ IsDynamicClass (physicalCell n M L R) h₀ Nwait j D := by
    intro j hj D hD
    obtain ⟨⟨x, hx, -⟩, hdep, -, hsingle, -⟩ := hD
    rcases lt_or_ge j b with hjb | hjb
    · rw [hlow j hjb] at hx
      exact hx
    · have := hNw j hjb hj
      obtain ⟨y, hy, -⟩ := hsingle (j - Nwait j) le_rfl (by omega)
      rw [hlow _ (by omega)] at hy
      exact hy
  have hcellk : physicalCell n M L R k x₀ ∈ largeFieldRegion (physicalCell n M L R) h₀ k := by
    have hxb : x₀ ∈ physicalCell n M L R b ⁻¹' largeFieldRegion (physicalCell n M L R) h₀ b := by
      rw [mem_preimage, largeFieldRegion_singleCellHistory_self _ hb]
      exact subset_boxing _ _ (subset_cubeNbhd _ _ rfl)
    exact hnest b k le_rfl (by omega) hxb
  have hclass : IsDynamicClass (physicalCell n M L R) h₀ Nwait k
      (largeFieldRegion (physicalCell n M L R) h₀ k) := by
    obtain ⟨α, β, hab, hZ, hw⟩ := hbox k (by omega) le_rfl
    refine ⟨⟨_, hcellk, ?_⟩, hk, ?_, fun i hi hik ↦ ?_, fun i hi hik ↦ ⟨?_, ?_⟩,
      fun s hs hsk D hD ↦ (notMem_empty D hD).elim⟩
    · rw [hZ] at hcellk ⊢
      exact (regionComponent_image_integerBox hcellk).symm
    · rw [hZ]
      exact fitsIn_image_integerBox fun ν ↦ (hw ν).trans_le (by norm_num)
    · obtain ⟨α', β', hab', hZ', hw'⟩ := hbox i hi hik.le
      have hy' : ZMod.torusCast (cubeCount n (M * R i) L i) α' ∈
          ZMod.torusCast (cubeCount n (M * R i) L i) '' integerBox α' β' :=
        ⟨α', fun ν ↦ ⟨le_rfl, hab' ν⟩, rfl⟩
      refine ⟨_, by rw [hZ']; exact hy', ?_, ?_⟩
      · rw [inter_eq_right.2 (hnest i k hi hik.le), hZ', regionComponent_image_integerBox hy']
      · rw [hZ', regionComponent_image_integerBox hy']
        exact fitsIn_image_integerBox fun ν ↦ (hw' ν).trans_le (by norm_num)
    · rw [creationRegion_singleCellHistory, ite_eq_right (by omega), preimage_empty]
      exact disjoint_empty _
    · rw [inter_eq_right.2 (hnest i k (by omega) hik),
        inter_eq_right.2 (hnest (i - 1) k (by omega) (by omega)),
        ← largeFieldRegion_singleCellHistory_of_lt' _ hb hi x₀]
  set h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j)) := fun j ↦
    { h₀ j with acted := {D | IsDynamicClass (physicalCell n M L R) h₀ Nwait j D} } with hh
  have hacted : ∀ j < k, (h j).acted = ∅ := fun j hj ↦
    eq_empty_of_forall_notMem fun D hD ↦ hnone j hj D hD
  have hpost : ∀ j < k,
      postRegion (physicalCell n M L R) h j = postRegion (physicalCell n M L R) h₀ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [postRegion_succ, postRegion_succ,
        HistoryStep.afterActions_of_acted_eq_empty _ _ (hacted _ hj),
        HistoryStep.afterActions_of_acted_eq_empty (h₀ (j + 1)) _ rfl]
      change (h (j + 1)).regionOf (physicalCell n M L R (j + 1) ''
          (physicalCell n M L R j ⁻¹' postRegion (physicalCell n M L R) h j)) =
        (h₀ (j + 1)).regionOf (physicalCell n M L R (j + 1) ''
          (physicalCell n M L R j ⁻¹' postRegion (physicalCell n M L R) h₀ j))
      rw [ih (by omega)]
      rfl
  have hZeq : ∀ j ≤ k, largeFieldRegion (physicalCell n M L R) h j =
      largeFieldRegion (physicalCell n M L R) h₀ j := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      change (h (j + 1)).regionOf (physicalCell n M L R (j + 1) ''
          (physicalCell n M L R j ⁻¹' postRegion (physicalCell n M L R) h j)) =
        (h₀ (j + 1)).regionOf (physicalCell n M L R (j + 1) ''
          (physicalCell n M L R j ⁻¹' postRegion (physicalCell n M L R) h₀ j))
      rw [hpost j (by omega)]
      rfl
  have hiff : ∀ j ≤ k, ∀ D, IsDynamicClass (physicalCell n M L R) h Nwait j D ↔
      IsDynamicClass (physicalCell n M L R) h₀ Nwait j D := fun j hj D ↦
    ⟨IsDynamicClass.congr (fun i hi ↦ hZeq i (hi.trans hj)) (fun _ _ ↦ rfl)
        (fun s hs ↦ hacted s (by omega)),
      IsDynamicClass.congr (fun i hi ↦ (hZeq i (hi.trans hj)).symm) (fun _ _ ↦ rfl)
        (fun s hs ↦ (hacted s (by omega)).symm)⟩
  refine ⟨h, ⟨fun j hj hjk ↦ ⟨rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m),
      fun C hC ↦ ⟨?_, subset_rfl⟩⟩, fun j hj hjk C ↦ (hiff j hjk C).symm⟩,
    fun j ↦ creationRegion_singleCellHistory (physicalCell n M L R) b x₀ j,
    largeFieldRegion (physicalCell n M L R) h k, by rw [hZeq k le_rfl]; exact hcellk, ?_⟩
  · by_cases hjk' : j < k
    · exact (hnone j hjk' C hC).elim
    · have e : j = k := by omega
      refine ((hiff j hjk C).2 hC).acceptsAction fun t ht htk ↦ ?_
      rw [e] at ht htk
      exact cubeIndex_surjective (ι := ι) (s := M * R t * L ^ t)
        (Nc := cubeCount n (M * R t) L t) (Nat.mul_div_cancel' (hd t (by omega) htk.le)).symm
  · rw [hiff k le_rfl, hZeq k le_rfl]
    exact hclass

/-- **YM4_500's dynamic class is not empty, at `Ř`** (500:L17583, with `Ř_j` the least power of
`L` not below `(log min_{i ≤ j} x_i)^r` and `𝖭_j = Ř_j`, 500:L17334, L6035, along the printed flow
`λ♯(j - i) - c₅ ≤ x_i - x_j ≤ B♯(j - i)`, 500:L7514). Reduction of 500:L17583, NOT the source
statement: the cells of side `M Ř_j L^j` are assumed to tile the torus at the window levels
(the nested partitions of 500:L17334; proved on the admissible source torus,
`exists_isDynamicHistory_isDynamicClass_singleCell_admissible`); YM4_500 boxed class, NOT CMP
122's original histories.
At the floors of `BalabanParameters.lengthR_inf'_le_mul` at `k` and depth `𝖭_k < k`, for every
site `x₀` there is a history of the dynamic class up to level `k` whose only creation is the cell
of `x₀` at step `k - 𝖭_k`, and a component of the class of level `k` containing the cell of `x₀`.
(R3) (`BalabanParameters.lengthR_inf'_eq_or_eq_mul`), `Ř_{k_♭+1} ≤ L Ř_k`
(`BalabanParameters.lengthR_inf'_le_mul`) and the monotonicity of `𝖭 = Ř`
(`BalabanParameters.lengthR_le_lengthR`) are proved. -/
theorem exists_isDynamicHistory_isDynamicClass_singleCell_lengthR [Finite ι]
    (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ} {lam c₅ B : ℝ} {n M K k : ℕ}
    [NeZero n] (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j) (hk : Nwait k < k)
    (hd : ∀ j, k - Nwait k ≤ j → j ≤ k → M * R j * L ^ j ∣ n) (x₀ : ι → ZMod n) :
    ∃ h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j)),
      IsDynamicHistory (physicalCell n M L R) h Nwait k ∧
      (∀ j, creationRegion h j =
        if j = k - Nwait k then {physicalCell n M L R j x₀} else ∅) ∧
      ∃ C, physicalCell n M L R k x₀ ∈ C ∧ IsDynamicClass (physicalCell n M L R) h Nwait k C := by
  obtain ⟨-, hy1, -, -⟩ := 𝔭.floors_inf' hL hkK hflow hlam hB hc₅ h2 hBu
  have hdepth : 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ≤ k := by
    rw [← hR k, ← hW k]
    exact hk.le
  refine exists_isDynamicHistory_isDynamicClass_singleCell hL hk (fun i _ hik ↦ ?_) ?_
    (fun j _ hjk ↦ ?_) hd x₀
  · rw [hR i, hR (i + 1)]
    exact 𝔭.lengthR_inf'_eq_or_eq_mul hL hik hkK hflow hlam hB hc₅ h2 hBu hlog
  · rw [hR (k - Nwait k + 1), hW k, hR k]
    exact 𝔭.lengthR_inf'_le_mul hL hkK hflow hlam hB hdepth hc₅ h2 hBu hlog
  · rw [hW k, hW j, hR k, hR j]
    exact 𝔭.lengthR_le_lengthR (by omega) hy1.le (Finset.inf'_mono u
      (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one)

end NonEmpty

end LatticeGauge.LargeField

namespace LatticeGauge

/-! ### The source torus: admissibility and the cell partitions -/

/-- **Admissibility gives the cell partitions** (500:L17334, "Because it is a power of `L`, all
partitions are nested"): on the fine torus of the compatible family `ℓ = 2 L^m` (500:L32517,
L4102, L28243; `ℓ L^K` sites per axis, 500:L32526), with cubes `M = L^{m₀}` (500:L32515), a
level `j ≤ K` at which a power `R = L^e` meets the admissibility `ℓ L^{K-j} ≥ 2 L^{11} M R`
(500:L17259) has cells of side `M R L^j` tiling the fine torus. -/
theorem pow_mul_pow_mul_pow_dvd_towerSize {L m m₀ e j K : ℕ} (hL : 2 ≤ L) (hjK : j ≤ K)
    (h : 2 * L ^ 11 * L ^ m₀ * L ^ e ≤ towerSize L (2 * L ^ m) (K - j)) :
    L ^ m₀ * L ^ e * L ^ j ∣ towerSize L (2 * L ^ m) K := by
  rw [towerSize_eq] at h ⊢
  have h1 : 2 * L ^ (11 + m₀ + e) ≤ 2 * L ^ (K - j + m) :=
    calc 2 * L ^ (11 + m₀ + e) = 2 * L ^ 11 * L ^ m₀ * L ^ e := by ring
      _ ≤ L ^ (K - j) * (2 * L ^ m) := h
      _ = 2 * L ^ (K - j + m) := by ring
  have h2 := (Nat.pow_le_pow_iff_right (by omega)).1 (Nat.le_of_mul_le_mul_left h1 two_pos)
  calc L ^ m₀ * L ^ e * L ^ j = L ^ (m₀ + e + j) := by ring
    _ ∣ L ^ (K + m) := pow_dvd_pow L (by omega)
    _ ∣ L ^ K * (2 * L ^ m) := ⟨2, by ring⟩

namespace BalabanParameters

/-- **`Ř_j ≤ L^{K-j} Ř_K` from the upper flow bound** (500:L17583, "by way of
`Ř_i ≤ L^{K-i} Ř_K`, a consequence of the upper flow bound"; `Ř_j = R(y_j)`,
`y_j = min_{a ≤ j} u_a`, 500:L17334): if `u_a - u_b ≤ B (b - a)` for `a ≤ b ≤ K` with `B ≥ 0`,
`L ≥ 2^r`, and `B ≤ y_K`, `e ≤ y_K`, then `Ř_j ≤ L^{K-j} Ř_K` for `j ≤ K`: the running minimum
drops by at most `B (K - j)` from `j` to `K`, and `volumeFloor_add_le`. -/
theorem lengthR_inf'_le_pow_mul (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L)
    (hrL : 2 ^ 𝔭.r ≤ L) {u : ℕ → ℝ} {B : ℝ} {j K : ℕ} (hjK : j ≤ K)
    (hup : ∀ a b, a ≤ b → b ≤ K → u a - u b ≤ B * ((b : ℝ) - a)) (hB : 0 ≤ B)
    (hBy : B ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u)
    (he : Real.exp 1 ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u) :
    𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) ≤
      L ^ (K - j) * 𝔭.lengthR L ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u) := by
  set yK := (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u with hyK
  set yj := (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u with hyj
  have hKj : yK ≤ yj :=
    Finset.inf'_mono u (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one
  have hBt : 0 ≤ B * ((K - j : ℕ) : ℝ) := mul_nonneg hB (Nat.cast_nonneg _)
  have hjB : yj ≤ yK + B * ((K - j : ℕ) : ℝ) := by
    obtain ⟨a, ha, hya⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one u
    have ha' : a ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rcases le_or_gt a j with haj | haj
    · have : yj ≤ u a := Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      linarith
    · have h1 : yj ≤ u j := Finset.inf'_le _ (Finset.self_mem_range_succ j)
      have h2 := hup j a haj.le ha'
      have h3 : B * ((a : ℝ) - j) ≤ B * ((K - j : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        rw [Nat.cast_sub hjK]
        have : (a : ℝ) ≤ K := by exact_mod_cast ha'
        linarith
      linarith
  have he1 : (1 : ℝ) ≤ yK := (Real.one_le_exp zero_le_one).trans he
  have hmono := 𝔭.lengthR_le_lengthR (L := L) (by omega) (he1.trans hKj) hjB
  have hstep := 𝔭.volumeFloor_add_le hL hrL hB hBy he (K - j)
  unfold volumeFloor at hstep
  refine hmono.trans ?_
  unfold lengthR
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **A torus side above the floor is admissible** (500:L17583: "For a first-passage datum,
`x_K ≤ g^{-2} + B♯`, this condition follows from `ℓ ∈ 𝔏(g)` by way of `Ř_i ≤ L^{K-i} Ř_K`";
the floor (RF35) `ℓ ≥ ℓ_⋆ = 2 L^{11} M R(y)`, 500:L21524–21529, at `ℓ = 2 L^m`, `M = L^{m′}` is
`m ≥ m_𝕋(y)`, `volumeFloor_eq_log_lengthR`): at the floors of `lengthR_inf'_le_pow_mul`, if
`u_K ≤ y` and `m_𝕋(y) ≤ m`, then the torus is admissible at every level `j ≤ K`,
`ℓ L^{K-j} ≥ 2 L^{11} M Ř_j` (500:L17259). -/
theorem admissible_of_volumeFloor_le (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L)
    (hrL : 2 ^ 𝔭.r ≤ L) {u : ℕ → ℝ} {B y : ℝ} {j K m : ℕ} (hjK : j ≤ K)
    (hup : ∀ a b, a ≤ b → b ≤ K → u a - u b ≤ B * ((b : ℝ) - a)) (hB : 0 ≤ B)
    (hBy : B ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u)
    (he : Real.exp 1 ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u)
    (hKy : u K ≤ y) (hm : 𝔭.volumeFloor L y ≤ m) :
    2 * L ^ 11 * L ^ 𝔭.m' *
        𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) ≤
      towerSize L (2 * L ^ m) (K - j) := by
  have h1 := 𝔭.lengthR_inf'_le_pow_mul hL hrL hjK hup hB hBy he
  have he1 : (1 : ℝ) ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u :=
    (Real.one_le_exp zero_le_one).trans he
  have h2 := 𝔭.lengthR_le_lengthR (L := L) (by omega) he1
    ((Finset.inf'_le _ (Finset.self_mem_range_succ K)).trans hKy)
  have h3 : L ^ (11 + 𝔭.m' + Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊) ≤ L ^ m :=
    Nat.pow_le_pow_right (by omega) hm
  rw [towerSize_eq]
  calc 2 * L ^ 11 * L ^ 𝔭.m' *
        𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) ≤
      2 * L ^ 11 * L ^ 𝔭.m' * (L ^ (K - j) * 𝔭.lengthR L y) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = L ^ (K - j) * (2 * L ^ (11 + 𝔭.m' + Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊)) := by
        unfold lengthR
        ring
    _ ≤ L ^ (K - j) * (2 * L ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)

end BalabanParameters

namespace LargeField

variable {ι : Type*}

/-- **YM4_500's dynamic class is not empty, on the admissible source torus** (500:L17583, at the
opening of Theorem 2.1, 500:L17259: "the torus is admissible up to level `k`, that is,
`ℓ L^{K-j} ≥ 2 L^{11} M Ř_j` for `j ≤ k`"). Reduction of 500:L17583, NOT the source statement:
the history is the host data (`HistoryStep`), not realised by a field (Divergences
YM4-NONEMPTY-CLASS (b)); YM4_500 boxed class, NOT CMP 122's original histories. On the fine
torus `towerSize L ℓ K` of the compatible family `ℓ = 2 L^m` with cubes `M = L^{m′}`
(500:L32515–32518), along the printed flow (500:L7514) at the floors of
`BalabanParameters.lengthR_inf'_le_mul` at `k ≤ K`, with `R = 𝖭 = Ř` (500:L17334, L6035) and
depth `𝖭_k < k`, for every site `x₀` there is a history of the dynamic class up to level `k`
whose only creation is the cell of `x₀` at step `k - 𝖭_k`, and a component of the class of
level `k` containing the cell of `x₀`. The tiling of the window levels by the cells
(500:L17334, nested partitions) is proved from admissibility
(`pow_mul_pow_mul_pow_dvd_towerSize`). -/
theorem exists_isDynamicHistory_isDynamicClass_singleCell_admissible [Finite ι]
    (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ} {lam c₅ B : ℝ} {m K k : ℕ}
    (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j) (hk : Nwait k < k)
    (hadm : ∀ j ≤ k, 2 * L ^ 11 * L ^ 𝔭.m' * R j ≤ towerSize L (2 * L ^ m) (K - j))
    (x₀ : ι → ZMod (towerSize L (2 * L ^ m) K)) :
    ∃ h : (j : ℕ) → HistoryStep
        (ι → ZMod (cubeCount (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m' * R j) L j)),
      IsDynamicHistory (physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R) h Nwait k ∧
      (∀ j, creationRegion h j = if j = k - Nwait k then
        {physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R j x₀} else ∅) ∧
      ∃ C, physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R k x₀ ∈ C ∧
        IsDynamicClass (physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R) h Nwait k C := by
  have : NeZero L := ⟨by omega⟩
  refine exists_isDynamicHistory_isDynamicClass_singleCell_lengthR 𝔭 hL hkK hflow hlam hB hc₅ h2
    hBu hlog hR hW hk (fun j _ hjk ↦ ?_) x₀
  have hj := hadm j hjk
  rw [hR j] at hj ⊢
  unfold BalabanParameters.lengthR at hj ⊢
  exact pow_mul_pow_mul_pow_dvd_towerSize hL (hjk.trans hkK) hj

/-- **YM4_500's dynamic class is not empty, on a torus of `𝔏(g)` at a first-passage datum**
(500:L17583: "Up to level `k` the torus is admissible … For a first-passage datum,
`x_K ≤ g^{-2} + B♯`, this condition follows from `ℓ ∈ 𝔏(g)`"; the floor (RF35),
500:L21524–21529, `ℓ = 2 L^m ≥ 2 L^{11} M R(g^{-2} + B♯)`, is `m_𝕋(g^{-2} + B♯) ≤ m`, the torus
floor of `IsFirstPassageSequence`). Reduction of 500:L17583, NOT the source statement: the
history is the host data (`HistoryStep`), not realised by a field (Divergences
YM4-NONEMPTY-CLASS (b)); YM4_500 boxed class, NOT CMP 122's original histories. The hypotheses of
`exists_isDynamicHistory_isDynamicClass_singleCell_admissible` with the admissibility replaced by
`x_K ≤ g^{-2} + B♯`, `m_𝕋(g^{-2} + B♯) ≤ m` (the printed `B♯ = C_β + ς̄(γ)`, `bSharp γ`) and
the floors `L ≥ 2^r`, `B ≤ y_K`, `e ≤ y_K` of `BalabanParameters.admissible_of_volumeFloor_le`
(`y_K = min_{a ≤ K} x_a`). -/
theorem exists_isDynamicHistory_isDynamicClass_singleCell_firstPassage [Finite ι]
    (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) (hrL : 2 ^ 𝔭.r ≤ L) {u : ℕ → ℝ}
    {lam c₅ B g γ : ℝ} {m K k : ℕ} (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    (hBK : B ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u)
    (heK : Real.exp 1 ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one u)
    (hKg : u K ≤ (g ^ 2)⁻¹ + 𝔭.bSharp γ) (hm : 𝔭.volumeFloor L ((g ^ 2)⁻¹ + 𝔭.bSharp γ) ≤ m)
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j) (hk : Nwait k < k)
    (x₀ : ι → ZMod (towerSize L (2 * L ^ m) K)) :
    ∃ h : (j : ℕ) → HistoryStep
        (ι → ZMod (cubeCount (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m' * R j) L j)),
      IsDynamicHistory (physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R) h Nwait k ∧
      (∀ j, creationRegion h j = if j = k - Nwait k then
        {physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R j x₀} else ∅) ∧
      ∃ C, physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R k x₀ ∈ C ∧
        IsDynamicClass (physicalCell (towerSize L (2 * L ^ m) K) (L ^ 𝔭.m') L R) h Nwait k C :=
  exists_isDynamicHistory_isDynamicClass_singleCell_admissible 𝔭 hL hkK hflow hlam hB hc₅ h2 hBu
    hlog hR hW hk (fun j hjk ↦ (hR j).symm ▸ 𝔭.admissible_of_volumeFloor_le (by omega) hrL
      (hjk.trans hkK) (fun a b hab hb ↦ (hflow a b hab hb).2) hB hBK heK hKg hm) x₀

/-! ### The `V_h` torus field on the integer chart of the prepared annulus -/

/-- **No box of `100 L M R` bonds of the lattice of level `j` wraps** (500:L17583, "no cell, no
box and no neighbourhood of a box wraps around the torus"): if the cells of side `M R L^{j+1}` tile
the fine torus `towerSize L N K` with more than `100` of them per axis, the lattice of level `j`
has more than `100 L M R` sites per axis. -/
theorem mul_lt_towerSize_of_lt_cubeCount {L N K M R j : ℕ} [NeZero L] [NeZero N] (hjK : j ≤ K)
    (hd : M * R * L ^ (j + 1) ∣ towerSize L N K)
    (hN : 100 < cubeCount (towerSize L N K) (M * R) L (j + 1)) :
    100 * (L * M * R) < towerSize L N (K - j) := by
  obtain ⟨c, hc⟩ := hd
  have hpos : 0 < M * R * L ^ (j + 1) := Nat.pos_of_dvd_of_pos ⟨c, hc⟩ (NeZero.pos _)
  have hcc : cubeCount (towerSize L N K) (M * R) L (j + 1) = c := by
    unfold cubeCount
    rw [hc]
    exact Nat.mul_div_cancel_left c hpos
  have hTK : towerSize L N K = L ^ j * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have heq : towerSize L N (K - j) = L * M * R * c := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) j) ?_
    rw [← hTK, hc]
    ring
  have hMR : 0 < M * R := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  have hLMR : 0 < L * M * R := by
    rw [mul_assoc]
    exact Nat.mul_pos (NeZero.pos L) hMR
  rw [heq, mul_comm 100]
  rw [hcc] at hN
  exact Nat.mul_lt_mul_of_pos_left hN hLMR

/-- **The integer chart of a non-wrapping shell**: for boxes `[a′, b′] ⊆ [a, b]` with sides `< N`,
reduction mod `N` maps the shell `[a, b] ∖ [a′, b′]` into the torus shell
`π[a, b] ∖ π[a′, b′]` (`ZMod.injOn_torusCast_Icc`). -/
theorem torusCast_mem_image_integerBox_sdiff {ι : Type*} {N : ℕ} {a b a' b' : ι → ℤ}
    (h : ∀ ν, b ν - a ν < N) (ha : ∀ ν, a ν ≤ a' ν) (hb : ∀ ν, b' ν ≤ b ν) {x : ι → ℤ}
    (hx : x ∈ integerBox a b \ integerBox a' b') :
    ZMod.torusCast N x ∈
      ZMod.torusCast N '' integerBox a b \ ZMod.torusCast N '' integerBox a' b' := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro ⟨y, hy, hxy⟩
  have hyE : y ∈ Set.Icc a b := by
    rw [← integerBox_eq_Icc]
    exact fun ν ↦ ⟨(ha ν).trans (hy ν).1, (hy ν).2.trans (hb ν)⟩
  have hxE : x ∈ Set.Icc a b := by
    rw [← integerBox_eq_Icc]
    exact hx.1
  exact hx.2 (ZMod.injOn_torusCast_Icc h hyE hxE hxy ▸ hy)

/-- **The last-annulus threshold for the `V_h` torus field** (CMP 122 (1989) 355, pp. 381–382,
B:807; Codex rs92 (2.2)–(2.6)). Reduction, NOT the source statement; YM4_500 boxed class, NOT
CMP 122's original histories. `LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus`
for fields `V₀`, `V′` on the `V_h` torus `towerSize L N (K - h)` (`h = k_♭`) itself: the boxes of
the prepared last annulus are nested, `[a_H, b_H] ⊂ [a_E, b_E]`, and do not wrap (500:L17583,
"no box … wraps around the torus": the `100` cells per axis of level `h + 1` give
`b_E - a_E < towerSize L N (K - h)`, `mul_lt_towerSize_of_lt_cubeCount`), so the integer chart
`ℤ⁴ → (ℤ/towerSize L N (K - h))⁴` maps the shell `[a_E, b_E] ∖ [a_H, b_H]` into the torus shell
`π[a_E, b_E] ∖ π[a_H, b_H]` (`torusCast_mem_image_integerBox_sdiff`). The faces are those of the
torus shell, the gauge-fixed paths are the torus paths of `annulusWord` from `π a_E`, and the
conclusion is at the torus link `(π x, μ)`. The remainder `(10 D + 1) η ≤ δ′/8` is a hypothesis
(discharged from the background estimate by
`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background`; owed,
Divergences RS44-FILLING); which boundary bonds the source reads (CMP 122a A:656) is not
identified. -/
theorem IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_torus
    (𝔭 : BalabanParameters) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hr : 0 < 𝔭.r) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {N K M k : ℕ} [NeZero N] (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    (hy : max 1 (((100 : ℝ) * L ^ 2 * M) ^ (1 / (𝔭.r : ℝ))) ≤
      Real.log ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j)
    {h : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {C : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hh : IsAdmissibleHistory (physicalCell (towerSize L N K) M L R) h Nwait k)
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hN : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k)) L (k - Nwait k))
    (hN' : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k + 1)) L (k - Nwait k + 1))
    (hd : M * R (k - Nwait k + 1) * L ^ (k - Nwait k + 1) ∣ towerSize L N K)
    (hd' : M * R (k - Nwait k) * L ^ (k - Nwait k) ∣ towerSize L N K)
    {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : ∀ x, x ∈ Ω (k - Nwait k + 1) ↔
      physicalCell (towerSize L N K) M L R (k - Nwait k + 1) x ∉
        smallFieldComplement (physicalCell (towerSize L N K) M L R) h (k - Nwait k + 1))
    {Z : Finset (Fin 4 → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ aE bE aH bH : Fin 4 → ℤ, (∀ ν, aE ν < aH ν) ∧ (∀ ν, aH ν ≤ bH ν) ∧ (∀ ν, bH ν < bE ν) ∧
      (∀ ν, bE ν - aE ν < (towerSize L N (K - (k - Nwait k)) : ℤ)) ∧
      ((Z \ preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aE bE) ∧
      ((Z \ cubeGrow (M * L ^ (k - Nwait k + 1))
          (cubeCount (towerSize L N K) M L (k - Nwait k + 1)) 2
          (preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1)) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aH bH) ∧
      ∀ {A : Type*} [CStarAlgebra A]
        (V₀ V' : LatticeLink (Fin 4 → ZMod (towerSize L N (K - (k - Nwait k)))) (Fin 4) → unitary A)
        (η : ℝ) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4), 0 ≤ η → aH 0 - 1 ≤ c → c ≤ bH 0 →
        x ∈ integerBox aE bE \ integerBox aH bH →
        x + Pi.single μ 1 ∈ integerBox aE bE \ integerBox aH bH →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c x), V' l = 1) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)), V' l = 1) →
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (K - (k - Nwait k)))) (Fin 4),
          q.site ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir1 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir2 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) q : unitary A) : A) - 1‖ ≤
            δ / (24 * (𝔭.lengthR L
              ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ^ 4)) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c x), ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        ‖((V₀ ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩ : unitary A) : A) - 1‖ ≤ η →
        (10 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ) + 1) * η ≤ δ / 8 →
        ‖((V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩ : unitary A) : A) - 1‖ ≤
            δ / 4 ∧
          ‖Unitary.argSelfAdjoint (V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩)‖ <
            δ := by
  have hk := hC.2.1
  have hpos : 0 < Nwait k := by
    rw [hW k, hR k]
    exact_mod_cast 𝔭.lengthR_pos (by omega) _
  obtain ⟨aE, bE, aH, bH, h1, h2', h3, h4, hE, hH⟩ :=
    hC.exists_preparedAnnulus_eq_box hh (j := k - Nwait k) le_rfl (by omega) (by omega) hN hN'
      hd hd' hΩ hZ le_rfl
  have hRj : R (k - Nwait k + 1) = 𝔭.lengthR L ((Finset.range (k - 𝔭.lengthR L
      ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
        Finset.nonempty_range_add_one u) := by
    rw [hR (k - Nwait k + 1), hW k, hR k]
  have hdepth : 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ≤ k := by
    rw [← hR k, ← hW k]
    exact hk.le
  have hT := mul_lt_towerSize_of_lt_cubeCount (j := k - Nwait k) (by omega) hd hN'
  have hwrap : ∀ ν, bE ν - aE ν < (towerSize L N (K - (k - Nwait k)) : ℤ) := fun ν ↦
    (h4 ν).trans_lt (by exact_mod_cast hT)
  have hsh : ∀ y, y ∈ integerBox aE bE \ integerBox aH bH →
      ZMod.torusCast (towerSize L N (K - (k - Nwait k))) y ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH := fun y hy ↦
    torusCast_mem_image_integerBox_sdiff hwrap (fun ν ↦ (h1 ν).le) (fun ν ↦ (h3 ν).le) hy
  refine ⟨aE, bE, aH, bH, h1, h2', h3, hwrap, hE, hH, fun {A} _ V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz
    hV'x hV'z hε hηx hηz hη hκ ↦ ?_⟩
  have hpath : ∀ w, ∀ l ∈ pathLinks (Pi.single · 1) aE w,
      (⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) l.site, l.dir⟩ :
          LatticeLink (Fin 4 → ZMod (towerSize L N (K - (k - Nwait k)))) (Fin 4)) ∈
        pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE) w := by
    intro w l hl
    have e := pathLinks_add_map (Pi.single · 1) (Pi.single · 1)
      (ZMod.torusCast (towerSize L N (K - (k - Nwait k))))
      (ZMod.torusCast_single _) 0 aE w
    rw [zero_add] at e
    rw [e]
    exact List.mem_map.2 ⟨l, hl, by rw [zero_add]⟩
  refine norm_argSelfAdjoint_lt_of_annulusWord_inf' 𝔭 hL hr hkK hflow hlam hB hdepth hc₅ h2 hBu
    hlog (Cb := 100) (M := M) (by norm_num) (Nat.cast_nonneg M) hy hδ
    (V₀ := fun l ↦ V₀ ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) l.site, l.dir⟩)
    (V' := fun l ↦ V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) l.site, l.dir⟩)
    hη₀ h1 h2' h3 hc₁ hc₂
    (D := 100 * (L * M * R (k - Nwait k + 1))) h4 ?_ hx hz (fun l hl ↦ hV'x _ (hpath _ l hl))
    (fun l hl ↦ hV'z _ (hpath _ l hl)) (fun p hp0 hp1 hp2 hp3 ↦ ?_)
    (fun l hl ↦ hηx _ (hpath _ l hl)) (fun l hl ↦ hηz _ (hpath _ l hl)) hη hκ
  · rw [hRj]
    push_cast
    exact le_of_eq (by ring)
  · have hpl : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) l.site, l.dir⟩ *
          V₀ ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) l.site, l.dir⟩) p =
        plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l)
          ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ :=
      plaquetteHolonomy_comp_map _ (ZMod.torusCast_single _) (fun l ↦ V' l * V₀ l) p
    refine (congrArg (fun g ↦ ‖((g : unitary A) : A) - 1‖) hpl).le.trans
      (hε ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) p.site, p.dir1, p.dir2,
        p.dir1_lt_dir2⟩ (hsh _ hp0) ?_ ?_ ?_)
    · have := hsh _ hp1
      rw [map_add, ZMod.torusCast_single] at this
      exact this
    · have := hsh _ hp2
      rw [map_add, ZMod.torusCast_single] at this
      exact this
    · have := hsh _ hp3
      rw [map_add, map_add, ZMod.torusCast_single, ZMod.torusCast_single] at this
      exact this

/-- **The last-annulus threshold for the `V_h` torus field, from the background estimate**
(CMP 122 (1989) 355, pp. 381–382, B:795–807). Reduction, NOT the source statement; YM4_500 boxed
class, NOT CMP 122's original histories.
`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background` for fields on
the `V_h` torus itself (`IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_torus`): the
background remainder is discharged by `background_remainder_le` at the same constants, and the one
analytic input left is the background estimate `η ≤ c L^{-Ř_k} ε_j` on the torus root paths and
the torus link, owed (Divergences RS44-FILLING; CMP 122a (1.80), A:646, printed `M⁵` read `M⁷`;
B:797). -/
theorem IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background_torus
    (𝔭 : BalabanParameters) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hr : 0 < 𝔭.r) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {N K M k : ℕ} [NeZero N] (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    (hy : max 1 (((100 : ℝ) * L ^ 2 * M) ^ (1 / (𝔭.r : ℝ))) ≤
      Real.log ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j)
    {h : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {C : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hh : IsAdmissibleHistory (physicalCell (towerSize L N K) M L R) h Nwait k)
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hN : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k)) L (k - Nwait k))
    (hN' : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k + 1)) L (k - Nwait k + 1))
    (hd : M * R (k - Nwait k + 1) * L ^ (k - Nwait k + 1) ∣ towerSize L N K)
    (hd' : M * R (k - Nwait k) * L ^ (k - Nwait k) ∣ towerSize L N K)
    {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : ∀ x, x ∈ Ω (k - Nwait k + 1) ↔
      physicalCell (towerSize L N K) M L R (k - Nwait k + 1) x ∉
        smallFieldComplement (physicalCell (towerSize L N K) M L R) h (k - Nwait k + 1))
    {Z : Finset (Fin 4 → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C)
    {t q ν p₀ p₁ A₀ A₁ g cb : ℝ} (ht : 1 ≤ t)
    (hRt : (𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ≤
      L * t ^ q)
    (hcb : 0 ≤ cb) (hA₀ : 0 ≤ A₀) (hA₁ : 0 < A₁) (hg : 0 < g)
    (hwait : (L : ℝ) ^ (-(Nwait k : ℝ)) ≤ t ^ (-ν)) (hν : 0 < ν - (q + p₀ - p₁))
    (hT : (8 * (11 * (100 * (L : ℝ) ^ 2 * M) * cb * (A₀ / A₁) * L)) ^ (1 / (ν - (q + p₀ - p₁)))
      ≤ t) :
    ∃ aE bE aH bH : Fin 4 → ℤ, (∀ ν, aE ν < aH ν) ∧ (∀ ν, aH ν ≤ bH ν) ∧ (∀ ν, bH ν < bE ν) ∧
      (∀ ν, bE ν - aE ν < (towerSize L N (K - (k - Nwait k)) : ℤ)) ∧
      ((Z \ preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aE bE) ∧
      ((Z \ cubeGrow (M * L ^ (k - Nwait k + 1))
          (cubeCount (towerSize L N K) M L (k - Nwait k + 1)) 2
          (preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1)) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aH bH) ∧
      ∀ {A : Type*} [CStarAlgebra A]
        (V₀ V' : LatticeLink (Fin 4 → ZMod (towerSize L N (K - (k - Nwait k)))) (Fin 4) → unitary A)
        (η : ℝ) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4), 0 ≤ η → aH 0 - 1 ≤ c → c ≤ bH 0 →
        x ∈ integerBox aE bE \ integerBox aH bH →
        x + Pi.single μ 1 ∈ integerBox aE bE \ integerBox aH bH →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c x), V' l = 1) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)), V' l = 1) →
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (K - (k - Nwait k)))) (Fin 4),
          q.site ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir1 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir2 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 ∈
            ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aE bE \
              ZMod.torusCast (towerSize L N (K - (k - Nwait k))) '' integerBox aH bH →
          ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) q : unitary A) : A) - 1‖ ≤
            A₁ * g * t ^ p₁ / (24 * (𝔭.lengthR L
              ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ^ 4)) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c x), ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        (∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast (towerSize L N (K - (k - Nwait k))) aE)
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        ‖((V₀ ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩ : unitary A) : A) - 1‖ ≤ η →
        η ≤ cb * (L : ℝ) ^ (-(Nwait k : ℝ)) * (A₀ * g * t ^ p₀) →
        ‖((V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩ : unitary A) : A) - 1‖ ≤
            A₁ * g * t ^ p₁ / 4 ∧
          ‖Unitary.argSelfAdjoint (V' ⟨ZMod.torusCast (towerSize L N (K - (k - Nwait k))) x, μ⟩)‖ <
            A₁ * g * t ^ p₁ := by
  have ht0 : 0 < t := by linarith
  have hδ : 0 < A₁ * g * t ^ p₁ := by
    have := Real.rpow_pos_of_pos ht0 p₁
    positivity
  obtain ⟨aE, bE, aH, bH, h1, h2', h3, hwrap, hE, hH, key⟩ :=
    IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_torus 𝔭 hL hr hkK hflow hlam
      hB hc₅ h2 hBu hlog hy hR hW hh hC hN hN' hd hd' hΩ hZ hδ
  refine ⟨aE, bE, aH, bH, h1, h2', h3, hwrap, hE, hH, fun {A} _ V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz
    hV'x hV'z hε hηx hηz hη ha ↦ key V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz hV'x hV'z hε hηx hηz hη ?_⟩
  have hk := hC.2.1
  have hRk : R k = 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) :=
    hR k
  have hpos : 0 < Nwait k := by
    rw [hW k, hRk]
    exact_mod_cast 𝔭.lengthR_pos (by omega) _
  have hdepth : 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ≤ k := by
    rw [← hRk, ← hW k]
    exact hk.le
  have hRR : R (k - Nwait k + 1) ≤ L * R k := by
    rw [hR (k - Nwait k + 1), hW k, hRk]
    exact 𝔭.lengthR_inf'_le_mul hL hkK hflow hlam hB hdepth hc₅ h2 hBu hlog
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne (towerSize L N K)
    (by simpa [h0] using hd)
  have hRR' : (R (k - Nwait k + 1) : ℝ) ≤ L * (R k : ℝ) := by exact_mod_cast hRR
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLM : (0 : ℝ) ≤ 500 * L * M := by positivity
  have key2 := background_remainder_le (L := (L : ℝ)) (t := t)
    (R := (𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ))
    (C := 100 * (L : ℝ) ^ 2 * M) (c := cb) (A₀ := A₀) (A₁ := A₁) (g := g) (β₀ := 0) (ν := ν)
    (r := q) (p₀ := p₀) (p₁ := p₁) (K := 5 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ))
    (a := η) (N := Nwait k) (by positivity) ht
    (by rw [← hRk]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [← hW k]; omega)) hRt
    (by nlinarith) hcb hA₀ hA₁ hg le_rfl hpos
    (by rw [← hRk, ← hW k]) (by positivity)
    (by rw [Real.rpow_zero, ← hRk]; push_cast; nlinarith [mul_le_mul_of_nonneg_left hRR' hLM])
    ha hwait (by rw [add_zero, mul_one]; exact hν)
    (by rw [add_zero, Real.rpow_one, mul_one]; exact hT)
  calc (10 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ) + 1) * η =
        (2 * (5 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ)) + 1) * η := by ring
    _ ≤ A₁ * g * t ^ p₁ / 8 := key2

end LargeField

end LatticeGauge
