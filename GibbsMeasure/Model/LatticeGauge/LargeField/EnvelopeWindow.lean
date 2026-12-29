/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorridorGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.Islands

/-!
# The envelope gauge in a window of the torus

The envelope gauge `LatticeGauge.exists_integral_eq_integral_envelopeGauge` (Codex rs44
§6.5–§7) is stated for integer boxes `P = [a, b]`, envelopes `[lo i, hi i]` and holes
`[lo' i, hi' i]` of `ℤ^ι`. The large-field regions are sets of cells of the torus `(ℤ/N)^ι`:
components of `Z_t` (boxes, chain-connected, pairwise not touching) and the hulls inside them.
This file is the bridge between the two.

The window of a cell `y` with `m < N` cells per axis is the set of cells `c` with offsets
`(c μ - y μ).val < m` (the shape of `FitsIn m`); over it lies the integer box
`P = [ȳ, ȳ + m - 1]`, `ȳ = ZMod.torusLift y`, on which the reduction `π = ZMod.torusCast N` is
injective (`ZMod.injOn_torusCast_Icc`), with offsets `(π v μ - y μ).val = v μ - ȳ μ`
(`val_torusCast_sub_lt_of_mem_Icc`).

* **Lift of a box** (`exists_Icc_eq_inter_preimage_torusCast`): a nonempty chain-connected box
  of cells (`S = regionBox S`) inside the window lifts to an integer box,
  `P ∩ π⁻¹ S = [lo, hi]`, `lo ≤ hi`.
* **Margin** (`Icc_sub_one_add_one_subset_of_cubeNbhd`): if `N₁(S)` lies in the window, then
  `[lo - 1, hi + 1] ⊆ P`.
* **Holes** (`inter_preimage_subset_Icc_add_one_sub_one`): the lift of `T ⊆ E₁(S)` lies in
  `[lo + 1, hi - 1]`.
* **Separation** (`two_le_dist_of_not_cellsTouch`): integer sites whose cells do not touch are
  at sup distance `≥ 2`.

**Theorem** (`exists_integral_eq_integral_envelopeGauge_of_window`): for envelopes `B i`
(nonempty chain-connected boxes of cells, pairwise not touching, `N₁(B i)` in the window) and
holes `H i` (nonempty chain-connected boxes, `H i ⊆ E₁(B i)`), one rooted tree on
`P ∖ π⁻¹ ⋃ H i` with root paths of length `≤ (d + 1) (m - 1)` and `≤ (d + 1) (2 d n + 1) + d + 2`
straight pieces (stronger than (6.7)) fixes the gauge on `P ∖ π⁻¹ ⋃ H' i` for every family of
chain-connected boxes `H i ⊆ H' i ⊆ E₁(B i)` (rs44 (6.6)). This is the torus form of the
envelope gauge, a reduction: its instance at the components of `Z_t` and their hulls is
`AcceptsAction.exists_integral_eq_integral_envelopeGauge_hullForest` (`IslandWindow`; Divergences
m16-par, ruling 3). The holes must be chain-connected boxes (rectangular
parallelepipeds); `componentHull`, the smallest chain-connected box between `E₅(Ω_tᶜ) ∩ D` and
`D`, is one in a window (`exists_componentHull_eq_image_Icc`).
-/

@[expose] public section

open MeasureTheory SimpleGraph Set

namespace LatticeGauge.LargeField

variable {ι : Type*} {N : ℕ}

/-! ### Offsets of integer sites -/

/-- **The offset of a reduced site is its integer offset** when the two differ by less than
`N`: `(π v μ - y μ).val = v μ - ȳ μ`. -/
theorem val_torusCast_sub_eq_of_abs_lt [NeZero N] {y : ι → ZMod N} {v : ι → ℤ} {μ : ι}
    (h : |v μ - (y μ).val - (ZMod.torusCast N v μ - y μ).val| < N) :
    ((ZMod.torusCast N v μ - y μ).val : ℤ) = v μ - (y μ).val := by
  have hdvd : (N : ℤ) ∣ v μ - (y μ).val - (ZMod.torusCast N v μ - y μ).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.torusCast_apply]
    ring
  have := Int.eq_zero_of_abs_lt_dvd hdvd h
  omega

/-- **The window box lies over the window**: a site `v` of `[ȳ, ȳ + m - 1]`, `m ≤ N`, reduces to
a cell of offsets `(π v μ - y μ).val = v μ - ȳ μ < m`. -/
theorem val_torusCast_sub_lt_of_mem_Icc [NeZero N] {m : ℕ} (hmN : m ≤ N) {y : ι → ZMod N}
    {v : ι → ℤ} (hv : v ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1))
    (μ : ι) :
    ((ZMod.torusCast N v μ - y μ).val : ℤ) = v μ - (y μ).val ∧
      (ZMod.torusCast N v μ - y μ).val < m := by
  have h₁ : ((y μ).val : ℤ) ≤ v μ := hv.1 μ
  have h₂ : v μ ≤ (y μ).val + ((m : ℤ) - 1) := hv.2 μ
  have hlt := ZMod.val_lt (ZMod.torusCast N v μ - y μ)
  have key := val_torusCast_sub_eq_of_abs_lt (y := y) (v := v) (μ := μ)
    (abs_lt.2 ⟨by omega, by omega⟩)
  exact ⟨key, by omega⟩

/-! ### Boxes of cells in a window -/

/-- **A box of cells in a window lifts to an integer box**: a nonempty chain-connected box `S`
(`S = regionBox S`) whose cells have offsets `< m < N` from `y` meets the window box
`P = [ȳ, ȳ + m - 1]` in the integer box `P ∩ π⁻¹ S = [lo, hi]`, `lo ≤ hi`. -/
theorem exists_Icc_eq_inter_preimage_torusCast [NeZero N] {m : ℕ} (hmN : m < N)
    {y : ι → ZMod N} {S : Set (ι → ZMod N)} (hS : S = regionBox S)
    (hSc : ∀ c ∈ S, ∀ c' ∈ S, ChainIn S c c') (hSy : ∀ c ∈ S, ∀ μ, (c μ - y μ).val < m)
    (hne : S.Nonempty) :
    ∃ lo hi : ι → ℤ, lo ≤ hi ∧
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
        ZMod.torusCast N ⁻¹' S = Icc lo hi := by
  have hbdd : ∀ μ, BddAbove ((fun c ↦ (c μ - y μ).val) '' S) := fun μ ↦
    ⟨m, by rintro _ ⟨c, hc, rfl⟩; exact (hSy c hc μ).le⟩
  have hne' : ∀ μ, ((fun c ↦ (c μ - y μ).val) '' S).Nonempty := fun μ ↦ hne.image _
  have hmin : ∀ μ, ∃ k : ℕ, (∃ c ∈ S, (c μ - y μ).val = k) ∧
      ∀ c ∈ S, k ≤ (c μ - y μ).val := fun μ ↦ by
    obtain ⟨c, hc, hcv⟩ := Nat.sInf_mem (hne' μ)
    exact ⟨_, ⟨c, hc, hcv⟩, fun c' hc' ↦ Nat.sInf_le ⟨c', hc', rfl⟩⟩
  have hmax : ∀ μ, ∃ k : ℕ, (∃ c ∈ S, (c μ - y μ).val = k) ∧
      ∀ c ∈ S, (c μ - y μ).val ≤ k := fun μ ↦ by
    obtain ⟨c, hc, hcv⟩ := Nat.sSup_mem (hne' μ) (hbdd μ)
    exact ⟨_, ⟨c, hc, hcv⟩, fun c' hc' ↦ le_csSup (hbdd μ) ⟨c', hc', rfl⟩⟩
  choose k₀ hk₀ hk₀_le using hmin
  choose k₁ hk₁ hle_k₁ using hmax
  have hk : ∀ μ, k₀ μ ≤ k₁ μ ∧ k₁ μ < m := fun μ ↦ by
    obtain ⟨c, hc, hcv⟩ := hk₁ μ
    exact ⟨hcv ▸ hk₀_le μ c hc, hcv ▸ hSy c hc μ⟩
  refine ⟨fun μ ↦ (y μ).val + k₀ μ, fun μ ↦ (y μ).val + k₁ μ, fun μ ↦ ?_, ?_⟩
  · have := (hk μ).1
    dsimp only
    omega
  ext v
  constructor
  · rintro ⟨hv, hvS⟩
    have key := val_torusCast_sub_lt_of_mem_Icc hmN.le hv
    refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
    · have h₁ := (key μ).1
      have h₂ := hk₀_le μ _ hvS
      dsimp only
      omega
    · have h₁ := (key μ).1
      have h₂ := hle_k₁ μ _ hvS
      dsimp only
      omega
  · rintro ⟨hv₁, hv₂⟩
    have hb : ∀ μ, ((y μ).val : ℤ) + k₀ μ ≤ v μ ∧ v μ ≤ (y μ).val + k₁ μ := fun μ ↦
      ⟨hv₁ μ, hv₂ μ⟩
    refine ⟨⟨fun μ ↦ ?_, fun μ ↦ ?_⟩, ?_⟩
    · have := hb μ
      change ((y μ).val : ℤ) ≤ v μ
      omega
    · have := hb μ
      have := (hk μ).2
      change v μ ≤ (y μ).val + ((m : ℤ) - 1)
      omega
    rw [mem_preimage, hS]
    intro μ
    obtain ⟨cl, hcl, hclv⟩ := hk₀ μ
    obtain ⟨ch, hch, hchv⟩ := hk₁ μ
    have hb' := hb μ
    have hnn : (((v μ - (y μ).val).toNat : ℕ) : ℤ) = v μ - (y μ).val :=
      Int.toNat_of_nonneg (by omega)
    obtain ⟨c, hc, hcv⟩ := exists_val_eq_of_chainIn hmN hSy (hSc cl hcl ch hch) hcl μ
      (v μ - (y μ).val).toNat (Or.inl ⟨by omega, by omega⟩)
    refine ⟨c, hc, ?_⟩
    have hcast : (((v μ - (y μ).val).toNat : ℕ) : ZMod N) =
        ((v μ - (y μ).val : ℤ) : ZMod N) := by
      rw [← Int.cast_natCast (R := ZMod N), hnn]
    have hcμ : c μ = y μ + (((c μ - y μ).val : ℕ) : ZMod N) := by
      rw [ZMod.natCast_zmod_val]
      ring
    rw [ZMod.torusCast_apply, hcμ, hcv, hcast]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

/-- **The one-cell margin of a lifted box**: if `S` lifts to `[lo, hi]`, `lo ≤ hi`, in the window
box `P` and the cells of `N₁(S)` lie in the window (offsets `< m < N`), then
`[lo - 1, hi + 1] ⊆ P`. -/
theorem Icc_sub_one_add_one_subset_of_cubeNbhd [NeZero N] {m : ℕ} (hmN : m < N)
    {y : ι → ZMod N} {S : Set (ι → ZMod N)} (hSy : ∀ c ∈ cubeNbhd 1 S, ∀ μ, (c μ - y μ).val < m)
    {lo hi : ι → ℤ} (hlohi : lo ≤ hi)
    (hS : Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
      ZMod.torusCast N ⁻¹' S = Icc lo hi) :
    Icc (lo - 1) (hi + 1) ⊆
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) := by
  intro v hv
  have hlo := (hS.symm.subset ⟨le_rfl, hlohi⟩).1
  have hhi := (hS.symm.subset ⟨hlohi, le_rfl⟩).1
  have hv' : (fun μ ↦ max (lo μ) (min (hi μ) (v μ))) ∈
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
        ZMod.torusCast N ⁻¹' S :=
    hS.symm.subset ⟨fun μ ↦ le_max_left _ _, fun μ ↦ max_le (hlohi μ) (min_le_left _ _)⟩
  have hvN : ZMod.torusCast N v ∈ cubeNbhd 1 S := by
    refine ⟨(fun μ ↦ max (lo μ) (min (hi μ) (v μ))) - v, fun μ ↦ ?_, ?_⟩
    · have h₁ : lo μ - 1 ≤ v μ := hv.1 μ
      have h₂ : v μ ≤ hi μ + 1 := hv.2 μ
      have h₃ := hlohi μ
      rw [Pi.sub_apply, abs_le]
      constructor <;> omega
    · change ZMod.torusCast N v + ZMod.torusCast N (_ - v) ∈ S
      rw [← map_add, add_sub_cancel]
      exact hv'.2
  have hlt : ∀ μ, (ZMod.torusCast N v μ - y μ).val < m := hSy _ hvN
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩ <;>
  · have h₁ : lo μ - 1 ≤ v μ := hv.1 μ
    have h₂ : v μ ≤ hi μ + 1 := hv.2 μ
    have h₃ : ((y μ).val : ℤ) ≤ lo μ := hlo.1 μ
    have h₄ : hi μ ≤ (y μ).val + ((m : ℤ) - 1) := hhi.2 μ
    have h₅ := hlt μ
    have key := val_torusCast_sub_eq_of_abs_lt (y := y) (v := v) (μ := μ)
      (abs_lt.2 ⟨by omega, by omega⟩)
    first
    | change ((y μ).val : ℤ) ≤ v μ; omega
    | change v μ ≤ (y μ).val + ((m : ℤ) - 1); omega

/-- **Holes inside the eroded envelope**: if `S` lifts to `[lo, hi]` with `[lo - 1, hi + 1]` in
the integer box `P` and `T ⊆ E₁(S)`, the lift of `T` lies in `[lo + 1, hi - 1]`. -/
theorem inter_preimage_subset_Icc_add_one_sub_one {a b lo hi : ι → ℤ}
    {S T : Set (ι → ZMod N)} (hS : Icc a b ∩ ZMod.torusCast N ⁻¹' S = Icc lo hi)
    (hP : Icc (lo - 1) (hi + 1) ⊆ Icc a b) (hT : T ⊆ cubeInterior 1 S) :
    Icc a b ∩ ZMod.torusCast N ⁻¹' T ⊆ Icc (lo + 1) (hi - 1) := by
  classical
  rintro v ⟨hvP, hvT⟩
  have hvS : v ∈ Icc lo hi := hS ▸ ⟨hvP, cubeInterior_subset 1 S (hT hvT)⟩
  have hshift : ∀ t : ι → ℤ, (∀ μ, |t μ| ≤ 1) → v + t ∈ Icc lo hi := fun t ht ↦ by
    rw [← hS]
    refine ⟨hP ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩, ?_⟩
    · have h₁ : lo μ ≤ v μ := hvS.1 μ
      have h₂ := (abs_le.1 (ht μ)).1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
      omega
    · have h₁ : v μ ≤ hi μ := hvS.2 μ
      have h₂ := (abs_le.1 (ht μ)).2
      simp only [Pi.add_apply, Pi.one_apply]
      omega
    · rw [mem_preimage, map_add]
      exact hT hvT t ht
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h := (hshift (-Pi.single μ 1) fun ν ↦ ?_).1 μ
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, Pi.one_apply] at h ⊢
      omega
    · by_cases hν : ν = μ
      · subst hν
        simp
      · simp [hν]
  · have h := (hshift (Pi.single μ 1) fun ν ↦ ?_).2 μ
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply, Pi.one_apply] at h ⊢
      omega
    · by_cases hν : ν = μ
      · subst hν
        simp
      · simp [hν]

/-- **Sites of non-touching cells are separated**: if the reductions of `x`, `x'` do not touch,
then `dist_∞(x, x') ≥ 2`. -/
theorem two_le_dist_of_not_cellsTouch [Fintype ι] {x x' : ι → ℤ}
    (h : ¬ CellsTouch (ZMod.torusCast N x) (ZMod.torusCast N x')) : 2 ≤ Dist.dist x x' := by
  by_contra hlt
  refine h fun μ ↦ ?_
  have hμ : Dist.dist (x μ) (x' μ) < 2 := (dist_pi_lt_iff two_pos).1 (not_le.1 hlt) μ
  rw [Int.dist_eq'] at hμ
  have h₁ : |x μ - x' μ| < 2 := by exact_mod_cast hμ
  have h₂ := abs_lt.1 h₁
  have hcast : ZMod.torusCast N x' μ - ZMod.torusCast N x μ = ((x' μ - x μ : ℤ) : ZMod N) := by
    simp
  rw [hcast]
  rcases (by omega : x' μ - x μ = -1 ∨ x' μ - x μ = 0 ∨ x' μ - x μ = 1) with h | h | h <;>
    rw [h] <;> simp

/-! ### The envelope gauge in a window -/

section Gauge

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The envelope gauge in a window of the torus** (torus form of
`LatticeGauge.exists_integral_eq_integral_envelopeGauge`, Codex rs44 §6.5–§7; a single-mesh
reduction, NOT the source statement; its instance at the components of `Z_t` and their hulls,
`AcceptsAction.exists_integral_eq_integral_envelopeGauge_hullForest`, is a reconstruction with a
CHANGED preparation, Codex rs78). Let the cells
of `N₁(B i)` have offsets `< m < N` from `y`, where the envelopes `B i` are chain-connected boxes
of cells, pairwise not touching, and the holes `H i ⊆ E₁(B i)` are nonempty chain-connected
boxes. Over the window lies `P = [ȳ, ȳ + m - 1]`, `ȳ = ZMod.torusLift y`. There is one rooted
tree (parent and rank, root `ȳ`) on `P ∖ π⁻¹ ⋃ H i` whose root paths have length at most
`(d + 1) (m - 1)` and at most `(d + 1) (2 d n + 1) + d + 2` straight pieces (rs66; stronger than
(6.7) with `D = m - 1`), such that for every family of chain-connected boxes `H i ⊆ H' i ⊆ E₁(B i)`
and every strongly measurable `F` invariant under the gauge transformations equal to `1` at `y` and
at every cell outside the window or in some `H' i`, integrating `F` against the product prior equals
integrating it with the torus links of the tree on `P ∖ π⁻¹ ⋃ H' i` set to `1`. -/
theorem exists_integral_eq_integral_envelopeGauge_of_window [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [NeZero N] {κ : Type*} [Fintype κ] {m : ℕ} (hmN : m < N) (y : ι → ZMod N)
    {B H : κ → Set (ι → ZMod N)} (hB : ∀ i, B i = regionBox (B i))
    (hBc : ∀ i, ∀ c ∈ B i, ∀ c' ∈ B i, ChainIn (B i) c c')
    (hBy : ∀ i, ∀ c ∈ cubeNbhd 1 (B i), ∀ μ, (c μ - y μ).val < m)
    (hsep : ∀ i l, i ≠ l → ∀ c ∈ B i, ∀ c' ∈ B l, ¬ CellsTouch c c')
    (hH : ∀ i, H i = regionBox (H i)) (hHc : ∀ i, ∀ c ∈ H i, ∀ c' ∈ H i, ChainIn (H i) c c')
    (hHne : ∀ i, (H i).Nonempty) (hHB : ∀ i, H i ⊆ cubeInterior 1 (B i)) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ),
      (∀ x ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast N ⁻¹' ⋃ i, H i, x ≠ ZMod.torusLift y →
        parent x ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast N ⁻¹' ⋃ i, H i ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ x ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast N ⁻¹' ⋃ i, H i,
        ∃ p : (hasse (ι → ℤ)).Walk x (ZMod.torusLift y), p.IsPath ∧
          (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Icc (ZMod.torusLift y)
            (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \ ZMod.torusCast N ⁻¹' ⋃ i, H i) ∧
          p.length ≤ (Fintype.card ι + 1) * (m - 1) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) +
              Fintype.card ι + 2) ∧
      ∀ H' : κ → Set (ι → ZMod N), (∀ i, H' i = regionBox (H' i)) →
        (∀ i, ∀ c ∈ H' i, ∀ c' ∈ H' i, ChainIn (H' i) c c') → (∀ i, H i ⊆ H' i) →
        (∀ i, H' i ⊆ cubeInterior 1 (B i)) →
        ∀ {F : (LatticeLink (ι → ZMod N) ι → G) → E}, StronglyMeasurable F →
        (∀ u : (ι → ZMod N) → G, u y = 1 →
          (∀ t, ((∀ μ, (t μ - y μ).val < m) → t ∈ ⋃ i, H' i) → u t = 1) →
          ∀ U, F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            F U) →
        ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
          ∫ U, F (fun l ↦ if ∃ x ∈ Icc (ZMod.torusLift y)
              (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \ ZMod.torusCast N ⁻¹' ⋃ i, H' i,
              x ≠ ZMod.torusLift y ∧ ∃ s, stepTarget (Pi.single · 1) x s = parent x ∧
                l = stepLink (Pi.single · 1) (ZMod.torusCast N x) s then 1 else U l)
            ∂(Measure.pi fun _ ↦ ν) := by
  have hBne : ∀ i, (B i).Nonempty := fun i ↦
    (hHne i).mono ((hHB i).trans (cubeInterior_subset 1 _))
  have hBw : ∀ i, ∀ c ∈ B i, ∀ μ, (c μ - y μ).val < m := fun i c hc ↦
    hBy i c (subset_cubeNbhd 1 _ hc)
  choose lo hi hlohi hBl using fun i ↦
    exists_Icc_eq_inter_preimage_torusCast hmN (hB i) (hBc i) (hBw i) (hBne i)
  have hP : ∀ i, Icc (lo i - 1) (hi i + 1) ⊆
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) := fun i ↦
    Icc_sub_one_add_one_subset_of_cubeNbhd hmN (hBy i) (hlohi i) (hBl i)
  -- the lift of a box between `H i` and `E₁(B i)` is an integer box in `[lo + 1, hi - 1]`
  have hlift : ∀ T : κ → Set (ι → ZMod N), (∀ i, T i = regionBox (T i)) →
      (∀ i, ∀ c ∈ T i, ∀ c' ∈ T i, ChainIn (T i) c c') → (∀ i, H i ⊆ T i) →
      (∀ i, T i ⊆ cubeInterior 1 (B i)) → ∀ i, ∃ l h : ι → ℤ, l ≤ h ∧
        Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
          ZMod.torusCast N ⁻¹' T i = Icc l h ∧ Icc l h ⊆ Icc (lo i + 1) (hi i - 1) :=
    fun T hT hTc hHT hTB i ↦ by
      obtain ⟨l, h, hlh, hTl⟩ := exists_Icc_eq_inter_preimage_torusCast hmN (hT i) (hTc i)
        (fun c hc ↦ hBw i c (cubeInterior_subset 1 _ (hTB i hc))) ((hHne i).mono (hHT i))
      refine ⟨l, h, hlh, hTl, ?_⟩
      rw [← hTl]
      exact inter_preimage_subset_Icc_add_one_sub_one (hBl i) (hP i) (hTB i)
  choose lo' hi' hlohi' hHl hHsub using hlift H hH hHc (fun _ ↦ subset_rfl) hHB
  have hmemB : ∀ i, ∀ x ∈ Icc (lo i) (hi i), ZMod.torusCast N x ∈ B i := fun i x hx ↦
    ((hBl i).symm.subset hx).2
  have hsep' : ∀ i l, i ≠ l → ∀ x ∈ Icc (lo i) (hi i), ∀ x' ∈ Icc (lo l) (hi l),
      2 ≤ Dist.dist x x' := fun i l hil x hx x' hx' ↦
    two_le_dist_of_not_cellsTouch (hsep i l hil _ (hmemB i x hx) _ (hmemB l x' hx'))
  have hD : ∀ μ, (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1 : ι → ℤ) μ - ZMod.torusLift y μ ≤
      ((m - 1 : ℕ) : ℤ) := fun μ ↦ by
    simp only [Pi.add_apply]
    omega
  obtain ⟨parent, rank, htree, hx, hcons⟩ := exists_integral_eq_integral_envelopeGauge
    (E := E) ν hD (by omega : m - 1 < N) hlohi hP hsep' hlohi' hHsub
  -- the integer domain of a family of lifted boxes is the window box off their cells
  have hset : ∀ T : κ → Set (ι → ZMod N), ∀ L : κ → Set (ι → ℤ),
      (∀ i, Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
        ZMod.torusCast N ⁻¹' T i = L i) →
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \ ⋃ i, L i =
        Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast N ⁻¹' ⋃ i, T i := fun T L hL ↦ by
    ext v
    simp only [← hL, mem_sdiff, mem_iUnion, mem_inter_iff, mem_preimage]
    exact and_congr_right fun h ↦
      not_congr ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, h, hi⟩⟩
  rw [hset H _ hHl] at htree hx
  refine ⟨parent, rank, htree, hx, fun H' hH' hH'c hHH' hH'B {F} hF hFu ↦ ?_⟩
  choose ll hh hlh hH'l hH'sub using hlift H' hH' hH'c hHH' hH'B
  clear hlh
  have key := hcons (fun i ↦ Icc (ll i) (hh i)) (fun i ↦ ⟨ll i, hh i, rfl⟩)
    (fun i ↦ by
      rw [← hHl i, ← hH'l i]
      exact inter_subset_inter_right _ (preimage_mono (hHH' i)))
    hH'sub hF (fun u hu₀ hu U ↦ hFu u (by rwa [ZMod.torusCast_torusLift] at hu₀)
      (fun t ht ↦ hu t (by
        rintro ⟨v, hv, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (ht fun μ ↦
          (val_torusCast_sub_lt_of_mem_Icc hmN.le hv.1 μ).2)
        exact hv.2 (mem_iUnion.2 ⟨i, by rw [← hH'l i]; exact ⟨hv.1, hi⟩⟩))) U)
  rwa [hset H' _ hH'l] at key

end Gauge

end LatticeGauge.LargeField
