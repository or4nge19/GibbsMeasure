/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus

/-!
# Periods of a plaquette cochain in the time slices of a coordinate direction

On the rectangular torus `X = ∏ᵢ ℤ/mᵢ` with the coordinate direction `μ` as the time direction,
`X ≅ ℤ/m_μ × Y`, `Y = ∏ⱼ ℤ/m_{μ.succAbove j}` (`sliceIsometry`), every pair of directions either
contains `μ`, `{μ, μ.succAbove j}` (`temporalPair`), or is the image of a pair `I` of directions
of `Y` (`spatialPair`) (`powersetCard_two_cases`). The periods of a two-cochain `u` of `X` read in
the slices of the pullback `slicePullback m μ u`, up to an orientation sign:

* the period through the temporal pair `{μ, μ.succAbove j}` is the sum over all times of the
  temporal slice along the cycle `S_j` of the links of direction `j` through `0`
  (`temporalLine`, `periods_temporalPair`);
* the period through the spatial pair `μ.succAbove '' I` based at `(t, 0)` is the period through
  `I` of the spatial slice at `t` (`periods_spatialPair`).

Hence the periods of `u` vanish if and only if the time sums of the temporal slices along the
cycles `S_j` and the periods of the spatial slice at `0` vanish (`periods_eq_zero_iff`).

## References

* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2: the fluxes `k_{12}, k_{13}` as
  the electric windings and `k_{23}` as the magnetic flux of the slices in the derivation of
  `eq:interacting-zero-flux-Bloch`.
-/

@[expose] public section

open Finset CubicalCochain CubicalCell

namespace AbelianGauge

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- The pair of directions `{μ, μ.succAbove j}`: the time direction `μ` and the spatial
direction `j`. -/
def temporalPair (j : Fin n) : Set.powersetCard (Fin (n + 1)) 2 :=
  Set.powersetCard.ofCard (card_pair (Fin.succAbove_ne μ j).symm)

/-- A pair of spatial directions of the time direction `μ` as a pair of directions of `X`. -/
def spatialPair (I : Set.powersetCard (Fin n) 2) : Set.powersetCard (Fin (n + 1)) 2 :=
  Set.powersetCard.map 2 μ.succAboveEmb I

@[simp]
theorem coe_temporalPair (j : Fin n) :
    (temporalPair μ j : Finset (Fin (n + 1))) = {μ, μ.succAbove j} :=
  rfl

@[simp]
theorem coe_spatialPair (I : Set.powersetCard (Fin n) 2) :
    (spatialPair μ I : Finset (Fin (n + 1))) = (I : Finset (Fin n)).map μ.succAboveEmb :=
  rfl

theorem notMem_spatialPair (I : Set.powersetCard (Fin n) 2) :
    μ ∉ (spatialPair μ I : Finset (Fin (n + 1))) := by
  simp [Fin.succAbove_ne]

/-- **Every pair of directions** contains the time direction `μ` or is a pair of spatial
directions. -/
theorem powersetCard_two_cases (I : Set.powersetCard (Fin (n + 1)) 2) :
    (∃ j, I = temporalPair μ j) ∨ ∃ I', I = spatialPair μ I' := by
  by_cases hμ : μ ∈ (I : Finset (Fin (n + 1)))
  · obtain ⟨a, ha⟩ := card_eq_one.1 (by rw [card_erase_of_mem hμ, Set.powersetCard.card_eq] :
      #((I : Finset (Fin (n + 1))).erase μ) = 1)
    have haμ : a ≠ μ := ne_of_mem_erase (ha ▸ mem_singleton_self a)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq haμ
    refine .inl ⟨j, Subtype.ext ?_⟩
    change (I : Finset (Fin (n + 1))) = {μ, μ.succAbove j}
    rw [← insert_erase hμ, ha]
  · obtain ⟨I', -, hI⟩ := (subset_map_iff (t := univ) (f := μ.succAboveEmb)
      (s := (I : Finset (Fin (n + 1))))).1 fun a ha ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem ha hμ)
        exact mem_map_of_mem μ.succAboveEmb (mem_univ j)
    refine .inr ⟨Set.powersetCard.ofCard (s := I') (by rw [← card_map μ.succAboveEmb, ← hI,
      Set.powersetCard.card_eq]), Subtype.ext hI⟩

/-- The orientation signs of the slice isometry are `±1`. -/
theorem orientation_sliceIsometry_eq_one_or (J : Finset (Fin (n + 1))) :
    orientation (R := ℝ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign J = 1 ∨
      orientation (R := ℝ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign J = -1 :=
  mul_self_eq_one_iff.1 (orientation_mul_orientation _ _ _)

theorem map_sliceDirs_consDirs (j : Fin n) :
    Set.powersetCard.map 2 (sliceDirs μ).toEmbedding
      (consDirs (Set.powersetCard.ofCard (card_singleton j))) = temporalPair μ j :=
  Subtype.ext (by simp [consDirs, map_insert])

theorem map_sliceDirs_succDirs (I : Set.powersetCard (Fin n) 2) :
    Set.powersetCard.map 2 (sliceDirs μ).toEmbedding (succDirs I) = spatialPair μ I := by
  refine Subtype.ext ?_
  change ((I : Finset (Fin n)).map (Fin.succEmb n)).map (sliceDirs μ).toEmbedding =
    (I : Finset (Fin n)).map μ.succAboveEmb
  rw [map_map]
  exact congrArg (fun f ↦ (I : Finset (Fin n)).map f)
    (Function.Embedding.ext (sliceDirs_succ μ))

/-- **Reindexing a sum over `X` along the time direction `μ`**:
`X ≃ ℤ/m_μ × Y`, `(t, y) ↦ Fin.insertNth μ t y`. -/
theorem sum_filter_insertNth [∀ i, NeZero (m i)] {M : Type*} [AddCommMonoid M]
    (P : (∀ i, ZMod (m i)) → Prop) [DecidablePred P] (f : (∀ i, ZMod (m i)) → M) :
    ∑ y ∈ univ.filter P, f y = ∑ t, ∑ y ∈ univ.filter (fun y : SliceSpace m μ ↦
      P (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y)),
        f (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y) := by
  simp only [sum_filter]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun i ↦ ZMod (m i)) μ) _ _ fun _ ↦ rfl).symm

/-! ### Temporal pairs -/

/-- **The cycle `S_j`** of the slice torus: the links of the direction `j` whose site has all
other coordinates `0`. -/
def temporalLine [∀ i, NeZero (m i)] (j : Fin n) :
    Finset (CubicalCell (SliceSpace m μ) (Fin n) 1) :=
  (univ.filter fun y : SliceSpace m μ ↦ ∀ j' ≠ j, y j' = 0).map
    ⟨fun y ↦ ⟨y, Set.powersetCard.ofCard (card_singleton j)⟩, fun _ _ h ↦ congrArg site h⟩

theorem mem_temporalLine [∀ i, NeZero (m i)] (j : Fin n)
    (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    b ∈ temporalLine m μ j ↔ (b.dirs : Finset (Fin n)) = {j} ∧ ∀ j' ≠ j, b.site j' = 0 := by
  refine ⟨?_, fun ⟨hd, hs⟩ ↦ mem_map.2 ⟨b.site, mem_filter.2 ⟨mem_univ _, hs⟩,
    CubicalCell.ext rfl (Subtype.ext hd.symm)⟩⟩
  intro hb
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hb
  exact ⟨rfl, (mem_filter.1 hy).2⟩

theorem sum_temporalLine [∀ i, NeZero (m i)] {M : Type*} [AddCommMonoid M] (j : Fin n)
    (f : CubicalCell (SliceSpace m μ) (Fin n) 1 → M) :
    ∑ b ∈ temporalLine m μ j, f b =
      ∑ y ∈ univ.filter (fun y : SliceSpace m μ ↦ ∀ j' ≠ j, y j' = 0),
        f ⟨y, Set.powersetCard.ofCard (card_singleton j)⟩ :=
  sum_map _ _ _

/-- **The periods through the temporal pairs** are, up to sign, the time sums of the temporal
slices along the cycles `S_j`. -/
theorem periods_temporalPair [∀ i, NeZero (m i)] (j : Fin n) :
    ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ ∀ u : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ,
      periods 0 u (temporalPair μ j) =
        o * ∑ t, ∑ b ∈ temporalLine m μ j, temporalSlice t (slicePullback m μ u) b := by
  set o := orientation (R := ℝ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    ((consDirs (Set.powersetCard.ofCard (card_singleton j)) :
      Set.powersetCard (Fin (n + 1)) (1 + 1)) : Finset (Fin (n + 1))) with ho
  refine ⟨o, orientation_sliceIsometry_eq_one_or m μ _, fun u ↦ ?_⟩
  have h (t : ZMod (m μ)) (y : SliceSpace m μ) :
      temporalSlice t (slicePullback m μ u) ⟨y, Set.powersetCard.ofCard (card_singleton j)⟩ =
        o * u ⟨Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y, temporalPair μ j⟩ := by
    rw [temporalSlice, slicePullback_temporalCell]
    exact congrArg (o * u ⟨_, ·⟩) (map_sliceDirs_consDirs μ j)
  simp only [sum_temporalLine, h, ← mul_sum, ← mul_assoc, ho, orientation_mul_orientation,
    one_mul]
  rw [periods_apply, sum_filter_insertNth m μ]
  refine sum_congr rfl fun t _ ↦ sum_congr (Finset.ext fun y ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_univ, true_and]
  rw [Fin.forall_iff_succAbove μ]
  simp only [coe_temporalPair, mem_insert, mem_singleton, true_or, not_true_eq_false,
    false_implies, true_and, Fin.succAbove_ne, Fin.succAbove_right_inj, false_or,
    Fin.insertNth_apply_succAbove, Pi.zero_apply]

/-! ### Spatial pairs -/

/-- **The periods through the spatial pairs** based at the time `t` are, up to sign, the periods
of the spatial slice at `t`. -/
theorem periods_spatialPair [∀ i, NeZero (m i)] (t : ZMod (m μ))
    (I : Set.powersetCard (Fin n) 2) :
    ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ ∀ u : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ,
      periods (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t 0) u (spatialPair μ I) =
        o * periods 0 (spatialSlice t (slicePullback m μ u)) I := by
  set o := orientation (R := ℝ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    ((succDirs I : Set.powersetCard (Fin (n + 1)) 2) : Finset (Fin (n + 1))) with ho
  refine ⟨o, orientation_sliceIsometry_eq_one_or m μ _, fun u ↦ ?_⟩
  have h (y : SliceSpace m μ) :
      spatialSlice t (slicePullback m μ u) ⟨y, I⟩ =
        o * u ⟨Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y, spatialPair μ I⟩ := by
    rw [spatialSlice, slicePullback_spatialCell]
    exact congrArg (o * u ⟨_, ·⟩) (map_sliceDirs_succDirs μ I)
  simp only [periods_apply, h, ← mul_sum, ← mul_assoc, ho, orientation_mul_orientation,
    one_mul]
  rw [sum_filter_insertNth m μ, sum_eq_single t]
  · refine sum_congr (Finset.ext fun y ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, mem_univ, true_and]
    rw [Fin.forall_iff_succAbove μ]
    simp only [coe_spatialPair, mem_map, Fin.succAboveEmb_apply, Fin.succAbove_ne, and_false,
      exists_false, not_false_eq_true, Fin.insertNth_apply_same, imp_self, Fin.succAbove_inj,
      exists_eq_right, Fin.insertNth_apply_succAbove, Pi.zero_apply, true_and]
  · intro t' _ ht'
    refine sum_eq_zero fun y hy ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hy
    exact absurd (hy μ (notMem_spatialPair μ I)) (by simpa using ht')
  · exact fun h ↦ absurd (mem_univ t) h

/-! ### Vanishing periods -/

/-- **The periods of a two-cochain vanish** if and only if the time sums of its temporal slices
along the cycles `S_j` and the periods of its spatial slice at the time `0` vanish. -/
theorem periods_eq_zero_iff [∀ i, NeZero (m i)]
    (u : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    periods 0 u = 0 ↔
      (∀ j, ∑ t, ∑ b ∈ temporalLine m μ j, temporalSlice t (slicePullback m μ u) b = 0) ∧
        ∀ I, periods 0 (spatialSlice 0 (slicePullback m μ u)) I = 0 := by
  have h0 : Fin.insertNth (α := fun i ↦ ZMod (m i)) μ 0 0 = 0 := by
    rw [Fin.insertNth_zero_right, Pi.single_zero]
  have hne {o : ℝ} (ho : o = 1 ∨ o = -1) : o ≠ 0 := by rcases ho with rfl | rfl <;> norm_num
  refine ⟨fun hu ↦ ⟨fun j ↦ ?_, fun I ↦ ?_⟩, fun ⟨ht, hs⟩ ↦ funext fun I ↦ ?_⟩
  · obtain ⟨o, ho, h⟩ := periods_temporalPair m μ j
    have := (h u).symm.trans (congrFun hu _)
    exact (mul_eq_zero.1 this).resolve_left (hne ho)
  · obtain ⟨o, ho, h⟩ := periods_spatialPair m μ 0 I
    have := (h u).symm
    rw [h0, hu] at this
    exact (mul_eq_zero.1 this).resolve_left (hne ho)
  · rcases powersetCard_two_cases μ I with ⟨j, rfl⟩ | ⟨I', rfl⟩
    · obtain ⟨o, -, h⟩ := periods_temporalPair m μ j
      rw [h, ht j, mul_zero, Pi.zero_apply]
    · obtain ⟨o, -, h⟩ := periods_spatialPair m μ 0 I'
      have := h u
      rw [h0] at this
      rw [this, hs I', mul_zero, Pi.zero_apply]

end AbelianGauge
