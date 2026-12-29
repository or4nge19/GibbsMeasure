/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellSlab

/-!
# Reading the half-cell copies from the data of a time slab

The data of a time slab of `L + 1` steps (`SlabData`: its `L + 2` slices, the temporal phases and
the electric fields of its steps) determine a plaquette field on the cells of `ℤ × Y` at the times
`0, …, L + 1` (`slabRead`): the field strength of the slice `t` on the spatial plaquettes at the
time `t`, the electric field of the step `t` on the temporal plaquettes from `t` to `t + 1`, and `0`
elsewhere. It does not depend on the time side of a torus.

* **The time map reads the slab** (`pullback_halfSliceTime_eq_slabRead_of_even`,
  `pullback_halfSliceTime_eq_slabRead_of_odd`): on the window of the slab, the pullback of a torus
  field along the time map of the cells `κ_μ = 2i` is the field read from the slab starting at
  `ip`, and along the time map of `κ_μ = 2i + 1` the field read from the reflected slab ending at
  `(i + 1)p` (`reflectSlabData`: slices backwards, electric fields backwards and negated).
* **The base cell reads the window** (`pullback_halfSliceCover_eq_of_window`): for `p = 2L + 3`,
  the pullback along the covering map of a row of cells reads a field on the base-cell plaquettes
  only through the window of a slab of `L + 1` steps.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, L482–486, `eq:transfer-fold-trace`.
* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 (`eq:slab-kernel`, the slab data).
-/

@[expose] public section

open Finset CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

/-! ### The field read from the data of a slab -/

section Read

variable {Y : Type*} [AddCommGroup Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

/-- **The plaquette field of the data of a slab** on the cells of `ℤ × Y`: the field strength of
the slice `t` on the spatial plaquettes at the time `t ∈ [0, L + 1]`, the electric field of the step
`t ∈ [0, L]` on the temporal plaquettes from `t`, and `0` elsewhere. -/
noncomputable def slabRead (D : SlabData e' r L) (c : CubicalCell (ℤ × Y) (Fin (n + 1)) (1 + 1)) :
    ℝ :=
  Sum.elim
    (fun q : ℤ × CubicalCell Y (Fin n) (1 + 1) ↦ if h : 0 ≤ q.1 ∧ q.1 < L + 2 then
      fieldStrength e' r 1 (D.1 ⟨q.1.toNat, by omega⟩) q.2 else 0)
    (fun q : ℤ × CubicalCell Y (Fin n) 1 ↦ if h : 0 ≤ q.1 ∧ q.1 < L + 1 then
      D.2.2 ⟨q.1.toNat, by omega⟩ q.2 else 0)
    (CubicalCochain.cellEquiv.symm c)

theorem slabRead_spatialCell (D : SlabData e' r L) (t : ℤ) (b : CubicalCell Y (Fin n) (1 + 1)) :
    slabRead D (spatialCell t b) = if h : 0 ≤ t ∧ t < L + 2 then
      fieldStrength e' r 1 (D.1 ⟨t.toNat, by omega⟩) b else 0 := by
  rw [slabRead, show CubicalCochain.cellEquiv.symm (spatialCell t b) = .inl (t, b) from
    (Equiv.symm_apply_eq _).2 (cellEquiv_inl t b).symm]
  rfl

theorem slabRead_temporalCell (D : SlabData e' r L) (t : ℤ) (b : CubicalCell Y (Fin n) 1) :
    slabRead D (temporalCell t b) = if h : 0 ≤ t ∧ t < L + 1 then
      D.2.2 ⟨t.toNat, by omega⟩ b else 0 := by
  rw [slabRead, show CubicalCochain.cellEquiv.symm (temporalCell t b) = .inr (t, b) from
    (Equiv.symm_apply_eq _).2 (cellEquiv_inr t b).symm]
  rfl

theorem measurable_slabRead [Finite Y] (c : CubicalCell (ℤ × Y) (Fin (n + 1)) (1 + 1)) :
    Measurable fun D : SlabData e' r L ↦ slabRead D c := by
  unfold slabRead
  rcases CubicalCochain.cellEquiv.symm c with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [Sum.elim_inl]
    split_ifs with h
    · exact (measurable_pi_apply b).comp (measurable_fieldStrength.comp
        ((measurable_pi_apply _).comp measurable_fst))
    · exact measurable_const
  · simp only [Sum.elim_inr]
    split_ifs with h
    · exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_snd.snd)
    · exact measurable_const

end Read

/-! ### The time map reads the slab -/

section Time

variable (p : ℕ) (K : Fin 3 → ℕ) (μ : Fin 3) {r : ℝ}

/-- The orientation sign along the identity is the product of the signs. -/
theorem orientation_refl_eq_prod {ι R : Type*} [LinearOrder ι] [CommRing R] (s : ι → ℤˣ)
    (I : Finset ι) : orientation (R := R) (Equiv.refl ι) s I = ∏ i ∈ I, ((s i : ℤ) : R) := by
  simp only [orientation, Equiv.refl_apply]
  convert mul_one _
  exact prod_eq_one fun a _ ↦ prod_eq_one fun b _ ↦ ite_eq_right fun h ↦ lt_asymm h.1 h.2

theorem powersetCard_map_refl {ι : Type*} {k : ℕ} (d : Set.powersetCard ι k) :
    Set.powersetCard.map k (Equiv.refl ι).toEmbedding d = d :=
  Subtype.ext (by simp [Set.powersetCard.val_map])

/-- **The time map on a spatial plaquette**: `T* F ({t} × b) = F ({w(t)} × b)`. -/
theorem pullback_halfSliceTime_spatialCell (J : ℕ)
    (F : CubicalCell (ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2 → ℝ) (t : ℤ)
    (b : CubicalCell (SliceSpace (fun ν ↦ K ν * p) μ) (Fin 2) (1 + 1)) :
    pullback (halfSliceTime p K μ J) (Equiv.refl _) (halfSliceTimeSign J)
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) 2 F (spatialCell t b) =
      spatialSlice (halfWallCoord p K μ J (t : ZMod (K μ * p))) F b := by
  have hs : ∀ i ∈ ((spatialCell t b).dirs : Finset (Fin 3)), halfSliceTimeSign J i = 1 := by
    intro i hi
    change i ∈ (b.dirs : Finset (Fin 2)).map (Fin.succEmb 2) at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    rfl
  rw [pullback_apply, orientation_refl_eq_prod, prod_eq_one fun i hi ↦ by rw [hs i hi]; simp,
    one_mul, Finset.filter_false_of_mem fun i hi ↦ by rw [hs i hi]; decide, sum_empty,
    sub_zero, powersetCard_map_refl]
  rfl

/-- **The time map on a temporal plaquette**:
`T* F ([t, t + 1] × b) = ±F ([w(t) - [J odd], w(t) - [J odd] + 1] × b)`. -/
theorem pullback_halfSliceTime_temporalCell (J : ℕ)
    (F : CubicalCell (ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2 → ℝ) (t : ℤ)
    (b : CubicalCell (SliceSpace (fun ν ↦ K ν * p) μ) (Fin 2) 1) :
    pullback (halfSliceTime p K μ J) (Equiv.refl _) (halfSliceTimeSign J)
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) 2 F (temporalCell t b) =
      (if Even J then 1 else -1) * temporalSlice (halfWallCoord p K μ J (t : ZMod (K μ * p)) -
        if Even J then 0 else 1) F b := by
  have hdirs : ((temporalCell t b).dirs : Finset (Fin 3)) =
      insert 0 ((b.dirs : Finset (Fin 2)).map (Fin.succEmb 2)) := rfl
  have h0 : (0 : Fin 3) ∉ (b.dirs : Finset (Fin 2)).map (Fin.succEmb 2) :=
    zero_notMem_map_succEmb _
  have hs : ∀ i ∈ (b.dirs : Finset (Fin 2)).map (Fin.succEmb 2), halfSliceTimeSign J i = 1 := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    rfl
  rw [pullback_apply, orientation_refl_eq_prod, hdirs, prod_insert h0,
    prod_eq_one fun i hi ↦ by rw [hs i hi]; simp, mul_one, Finset.filter_insert,
    Finset.filter_false_of_mem fun i hi ↦ by rw [hs i hi]; decide]
  by_cases hJ : Even J
  · have h1 : halfSliceTimeSign J 0 = 1 := by simp [halfSliceTimeSign, hJ]
    rw [h1, if_neg (by decide), sum_empty, sub_zero, if_pos hJ, if_pos hJ, sub_zero,
      powersetCard_map_refl]
    simp only [Units.val_one, Int.cast_one, one_mul]
    rfl
  · have h1 : halfSliceTimeSign J 0 = -1 := by simp [halfSliceTimeSign, hJ]
    rw [h1, if_pos rfl, insert_empty, sum_singleton, if_neg hJ, if_neg hJ,
      powersetCard_map_refl]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.refl_apply,
      timeHom_single, timeSteps_zero]
    congr 2
    refine CubicalCell.ext ?_ rfl
    exact Prod.ext rfl (sub_zero _)

/-- **The time map of the cells `κ_μ = 2i` reads the slab starting at `ip`**: on the cells of the
window (temporal ones at the times `0, …, L`, spatial ones at the times `0, …, L + 1`),
`T* F = slabRead D` for the slab data `D` of the times `ip, …, ip + L + 1` of `F`. -/
theorem pullback_halfSliceTime_eq_slabRead_of_even {J : ℕ} (hJ : Even J) {L : ℕ}
    (D : SlabData (sliceSteps (fun ν ↦ K ν * p) μ) r L)
    (F : CubicalCell (ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2 → ℝ)
    (hD1 : ∀ l : Fin (L + 2), fieldStrength _ r 1 (D.1 l) =
      spatialSlice (((J / 2 * p : ℕ) : ZMod (K μ * p)) + (l : ℕ)) F)
    (hD2 : ∀ l : Fin (L + 1), D.2.2 l =
      temporalSlice (((J / 2 * p : ℕ) : ZMod (K μ * p)) + (l : ℕ)) F)
    (c : CubicalCell (ℤ × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2)
    (hc0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L)
    (hc1 : (0 : Fin 3) ∉ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L + 1) :
    pullback (halfSliceTime p K μ J) (Equiv.refl _) (halfSliceTimeSign J)
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) 2 F c = slabRead D c := by
  have hcast : ∀ t : ℤ, 0 ≤ t → ((t.toNat : ℕ) : ZMod (K μ * p)) = (t : ZMod (K μ * p)) :=
    fun t ht ↦ by rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
  have hw : ∀ x : ZMod (K μ * p), halfWallCoord p K μ J x = ((J / 2 * p : ℕ) : ZMod _) + x :=
    fun x ↦ by rw [halfWallCoord, if_pos hJ, add_comm]
  obtain ⟨q, rfl⟩ := (CubicalCochain.cellEquiv (T := ℤ)).surjective c
  rcases q with ⟨t, b⟩ | ⟨t, b⟩
  · rw [cellEquiv_inl] at hc1 ⊢
    obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ L + 1 := hc1 (zero_notMem_map_succEmb _)
    rw [pullback_halfSliceTime_spatialCell, slabRead_spatialCell, dif_pos ⟨h0, by omega⟩,
      hD1, hw, hcast t h0]
  · rw [cellEquiv_inr] at hc0 ⊢
    obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ L := hc0 (mem_insert_self _ _)
    rw [pullback_halfSliceTime_temporalCell, slabRead_temporalCell, dif_pos ⟨h0, by omega⟩,
      hD2, if_pos hJ, if_pos hJ, one_mul, sub_zero, hw, hcast t h0]

/-- **The time map of the cells `κ_μ = 2i + 1` reads the reflected slab ending at `(i + 1)p`**: on
the cells of the window, `T* F = slabRead (Θ D)` for the slab data `D` of the times
`t_B, …, t_B + L + 1 = (i + 1)p` of `F` and the reflection `Θ = reflectSlabData`. -/
theorem pullback_halfSliceTime_eq_slabRead_of_odd {J : ℕ} (hJ : ¬Even J) {L : ℕ}
    (D : SlabData (sliceSteps (fun ν ↦ K ν * p) μ) r L)
    (F : CubicalCell (ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2 → ℝ)
    (tB : ZMod (K μ * p)) (htB : tB + ((L + 1 : ℕ) : ZMod (K μ * p)) = ((J / 2 + 1) * p : ℕ))
    (hD1 : ∀ l : Fin (L + 2), fieldStrength _ r 1 (D.1 l) = spatialSlice (tB + (l : ℕ)) F)
    (hD2 : ∀ l : Fin (L + 1), D.2.2 l = temporalSlice (tB + (l : ℕ)) F)
    (c : CubicalCell (ℤ × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2)
    (hc0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L)
    (hc1 : (0 : Fin 3) ∉ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L + 1) :
    pullback (halfSliceTime p K μ J) (Equiv.refl _) (halfSliceTimeSign J)
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) 2 F c = slabRead (reflectSlabData D) c := by
  have hcast : ∀ t : ℤ, 0 ≤ t → ((t.toNat : ℕ) : ZMod (K μ * p)) = (t : ZMod (K μ * p)) :=
    fun t ht ↦ by rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
  have hw : ∀ x : ZMod (K μ * p), halfWallCoord p K μ J x = ((J / 2 + 1) * p : ℕ) - x :=
    fun x ↦ by rw [halfWallCoord, if_neg hJ]
  obtain ⟨q, rfl⟩ := (CubicalCochain.cellEquiv (T := ℤ)).surjective c
  rcases q with ⟨t, b⟩ | ⟨t, b⟩
  · rw [cellEquiv_inl] at hc1 ⊢
    obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ L + 1 := hc1 (zero_notMem_map_succEmb _)
    rw [pullback_halfSliceTime_spatialCell, slabRead_spatialCell, dif_pos ⟨h0, by omega⟩]
    change _ = fieldStrength _ r 1 (D.1 (Fin.rev _)) b
    rw [hD1, hw, Fin.val_rev, ← htB]
    have hn : ((L + 2 - (t.toNat + 1) : ℕ) : ZMod (K μ * p)) =
        ((L + 1 : ℕ) : ZMod (K μ * p)) - ((t.toNat : ℕ) : ZMod (K μ * p)) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add]
      congr 1
      omega
    rw [hn, hcast t h0]
    congr 2
    ring
  · rw [cellEquiv_inr] at hc0 ⊢
    obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ L := hc0 (mem_insert_self _ _)
    rw [pullback_halfSliceTime_temporalCell, slabRead_temporalCell, dif_pos ⟨h0, by omega⟩,
      if_neg hJ, if_neg hJ]
    change _ = (-D.2.2 (Fin.rev _)) b
    rw [hD2, hw, Fin.val_rev, ← htB, Pi.neg_apply, neg_one_mul]
    have hn : ((L + 1 - (t.toNat + 1) : ℕ) : ZMod (K μ * p)) =
        ((L + 1 : ℕ) : ZMod (K μ * p)) - ((t.toNat : ℕ) : ZMod (K μ * p)) - 1 := by
      have he : L + 1 - (t.toNat + 1) + (t.toNat + 1) = L + 1 := by omega
      rw [sub_sub, eq_sub_iff_add_eq]
      exact_mod_cast congrArg (fun m : ℕ ↦ (m : ZMod (K μ * p))) he
    rw [hn, hcast t h0]
    congr 3
    ring

end Time

/-! ### The base cell reads the window of a slab -/

section Window

variable (p : ℕ) (μ : Fin 3) {Kt : Fin 2 → ℕ}

/-- **The pullback along the covering map reads only the window on the base cell**: for
`p = 2L + 3` and fields `u₁ = u₂` on the temporal cells of `ℤ × Y` at the times `0, …, L` and the
spatial ones at the times `0, …, L + 1`, the pullbacks agree on the base-cell plaquettes. -/
theorem pullback_halfSliceCover_eq_of_window {L : ℕ} (hp : p = 2 * L + 3)
    (κt : ∀ j, Fin (2 * Kt j))
    {u₁ u₂ : CubicalCell (ℤ × ∀ j : Fin 2, ZMod (Kt j * p)) (Fin 3) 2 → ℝ}
    (hu : ∀ c : CubicalCell (ℤ × ∀ j : Fin 2, ZMod (Kt j * p)) (Fin 3) 2,
      ((0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L) →
      ((0 : Fin 3) ∉ (c.dirs : Finset (Fin 3)) → 0 ≤ c.site.1 ∧ c.site.1 ≤ L + 1) →
        u₁ c = u₂ c)
    {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2} (hσ : σ ∈ baseCellPlaquettes p) :
    pullback (halfSliceCover p μ κt) (sliceDirs μ).symm (halfSliceSign μ κt)
        (halfSliceSteps p Kt) 2 u₁ σ =
      pullback (halfSliceCover p μ κt) (sliceDirs μ).symm (halfSliceSign μ κt)
        (halfSliceSteps p Kt) 2 u₂ σ := by
  rw [pullback_apply, pullback_apply]
  congr 1
  have hfst : (∑ i ∈ (σ.dirs : Finset (Fin 3)) with halfSliceSign μ κt i = -1,
      halfSliceSteps p Kt ((sliceDirs μ).symm i)).1 = 0 := by
    rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := (sliceDirs μ).surjective i
    rw [Finset.mem_filter, halfSliceSign, Equiv.symm_apply_apply] at hi
    rw [Equiv.symm_apply_apply]
    induction k using Fin.cases with
    | zero =>
      rw [Fin.cases_zero] at hi
      exact absurd hi.2 (by decide)
    | succ j => rfl
  have hmem : (0 : Fin 3) ∈ ((Set.powersetCard.map 2 (sliceDirs μ).symm.toEmbedding σ.dirs :
      Set.powersetCard (Fin 3) 2) : Finset (Fin 3)) ↔ μ ∈ (σ.dirs : Finset (Fin 3)) := by
    have hμ : (sliceDirs μ).symm μ = 0 := by rw [Equiv.symm_apply_eq, sliceDirs_zero]
    rw [Set.powersetCard.val_map, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩
      rw [Equiv.coe_toEmbedding, Equiv.symm_apply_eq, sliceDirs_zero] at h
      exact h ▸ ha
    · intro h
      exact ⟨μ, h, by rw [Equiv.coe_toEmbedding, hμ]⟩
  have hsite : (halfSliceCover p μ κt σ.site - ∑ i ∈ (σ.dirs : Finset (Fin 3)) with
      halfSliceSign μ κt i = -1, halfSliceSteps p Kt ((sliceDirs μ).symm i)).1 = σ.site μ := by
    rw [Prod.fst_sub, hfst, sub_zero]
    rfl
  have h := (hσ μ)
  refine hu _ (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · rw [hsite]
    have := h.1 ((hmem.1 h0))
    omega
  · rw [hsite]
    have := h.2 (fun h' ↦ h0 (hmem.2 h'))
    omega

end Window

end AbelianGauge
