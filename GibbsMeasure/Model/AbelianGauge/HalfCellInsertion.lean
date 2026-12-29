/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellSlabRead
public import GibbsMeasure.Model.AbelianGauge.HalfCellPeriod

/-!
# The insertions of the thick slabs of the half-cell periods

The copies of a base-cell observable `O` in the cells of one row `κ_μ` of the torus are a function
of the data of the time slab of the row, independent of the time side of the torus
(`halfRowInsertion`: the product over the transverse cell indices of `O` read through the covering
map of the row from the field of the slab data, `slabRead`). Over the `3 K_μ` thick slabs of the
periods (`HalfCellPeriod`) the insertions are the reflected row insertion on the cells
`κ_μ = 2i + 1`, `1` on the link steps and the row insertion on the cells `κ_μ = 2i`
(`halfPeriodInsertion`). Their product is the product of the copies
(`prod_halfCellCopy_eq_prod_halfPeriodInsertion`), the factorization of the observable over the
thick slabs required by the slab trace formula (`chamberFunctional_heights_eq_tsum_inner_slabOp`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
-/

@[expose] public section

open Finset CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

/-! ### The insertions -/

section Insertion

variable (p : ℕ) (μ : Fin 3) (Kt : Fin 2 → ℕ) {r : ℝ}

/-- **The insertion of a row of cells**: the product over the transverse cell indices `κ⊥` of the
base-cell observable `O` read through the covering map of the row from the field of the slab
data. -/
noncomputable def halfRowInsertion (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (Kt j * p)} {L : ℕ} (D : SlabData e' r L) : ℂ :=
  ∏ κt : (∀ j, Fin (2 * Kt j)), ((O (pullback (halfSliceCover p μ κt) (sliceDirs μ).symm
    (halfSliceSign μ κt) (halfSliceSteps p Kt) 2 (slabRead D)) : ℝ) : ℂ)

/-- **The insertions of the thick slabs of the periods**: the reflected row insertion on the cells
`κ_μ = 2i + 1` (`J % 3 = 0`), `1` on the link steps (`J % 3 = 1`), the row insertion on the cells
`κ_μ = 2i` (`J % 3 = 2`). -/
noncomputable def halfPeriodInsertion (L : ℕ) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (Kt j * p)} {K : ℕ} (J : Fin (K + 2))
    (D : SlabData e' r (halfPeriodHeight L J)) : ℂ :=
  if (J : ℕ) % 3 = 0 then halfRowInsertion p μ Kt O (reflectSlabData D)
  else if (J : ℕ) % 3 = 1 then 1 else halfRowInsertion p μ Kt O D

end Insertion

/-! ### Regrouping products over rows and periods -/

section Regroup

variable {M : Type*} [CommMonoid M]

/-- A product over `3 m` indices as a product over `m` triples. -/
theorem prod_fin_eq_prod_three {m K : ℕ} (h : K + 2 = 3 * m) (f : Fin (K + 2) → M) :
    ∏ J, f J = ∏ a : Fin m, (f ⟨3 * a, by omega⟩ * f ⟨3 * a + 1, by omega⟩ *
      f ⟨3 * a + 2, by omega⟩) := by
  rw [← Fintype.prod_equiv ((finProdFinEquiv (m := m) (n := 3)).trans (finCongr (by omega)))
    (fun q ↦ f (((finProdFinEquiv (m := m) (n := 3)).trans (finCongr (by omega))) q)) f
    (fun _ ↦ rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fin.prod_univ_three]
  congr 1
  · congr 1
    · congr 1
      ext
      simp [finProdFinEquiv]
    · congr 1
      ext
      simp [finProdFinEquiv]
      ring
  · congr 1
    ext
    simp [finProdFinEquiv]
    ring

/-- A product over `2 m` indices as a product over `m` pairs. -/
theorem prod_fin_eq_prod_two {m : ℕ} (f : Fin (2 * m) → M) :
    ∏ J, f J = ∏ a : Fin m, (f ⟨2 * a, by omega⟩ * f ⟨2 * a + 1, by omega⟩) := by
  rw [← Fintype.prod_equiv ((finProdFinEquiv (m := m) (n := 2)).trans (finCongr (by omega)))
    (fun q ↦ f (((finProdFinEquiv (m := m) (n := 2)).trans (finCongr (by omega))) q)) f
    (fun _ ↦ rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fin.prod_univ_two]
  congr 1
  · congr 1
    ext
    simp [finProdFinEquiv]
  · congr 1
    ext
    simp [finProdFinEquiv]
    ring

end Regroup

/-! ### The copies as a product of the insertions of the thick slabs -/

section Product

variable (p L : ℕ) (K : Fin 3 → ℕ) [∀ ν, NeZero (K ν * p)] (μ : Fin 3) {r : ℝ}

/-- **The slab data of a time slab read from a configuration**: the slices are the slices of the
field strength, the electric fields its temporal slices. -/
theorem fieldStrength_restrictSlabSigma_sliceData {K' k : ℕ} {Lh : Fin (K' + 2) → ℕ}
    (hk : k + 2 = ∑ J, (Lh J + 1)) (hkN : k + 2 = K μ * p)
    (c : Configuration (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ))
      (sliceSteps (fun ν ↦ K ν * p) μ) (Pi.single i 1)) r 1) (J : Fin (K' + 2)) :
    (∀ l : Fin (Lh J + 2), fieldStrength _ r 1 ((restrictSlabSigma (1 : ZMod (K μ * p))
        (sliceSteps (fun ν ↦ K ν * p) μ) r (thickTimesSigma hk (halfPeriodTimesOf hkN)) J
        (sliceData 1 (sliceSteps (fun ν ↦ K ν * p) μ) r
          (configurationCongr r 1 (fun_timeHom_single 1 _) c))).1 l) =
      spatialSlice (thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨J, 0⟩ + ((l : ℕ) : ZMod _))
        (fieldStrength _ r 1 c)) ∧
    ∀ l : Fin (Lh J + 1), (restrictSlabSigma (1 : ZMod (K μ * p))
        (sliceSteps (fun ν ↦ K ν * p) μ) r (thickTimesSigma hk (halfPeriodTimesOf hkN)) J
        (sliceData 1 (sliceSteps (fun ν ↦ K ν * p) μ) r
          (configurationCongr r 1 (fun_timeHom_single 1 _) c))).2.2 l =
      temporalSlice (thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨J, 0⟩ + ((l : ℕ) : ZMod _))
        (fieldStrength _ r 1 c) := by
  refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
  · change fieldStrength _ r 1 (configurationSlice _ _ r 1 _ _) = _
    rw [fieldStrength_configurationSlice, fieldStrength_configurationCongr,
      slabTimeSigma_eq_add hk (halfPeriodTimesOf_finRotate hkN)]
  · change temporalSlice _ (fieldStrength _ r 1 (configurationCongr r 1 _ c)) = _
    rw [fieldStrength_configurationCongr, thickTimesSigma_eq_add hk
      (halfPeriodTimesOf_finRotate hkN)]

/-- **The first time of the thick slab `3a + 2`** (the cells `κ_μ = 2i`, `i = K_μ - 1 - a`) is
`ip`. -/
theorem thickTimesSigma_halfPeriod_even (hp : p = 2 * L + 3) {Km k : ℕ}
    (hKm : Km + 2 = 3 * K μ) (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1))
    (hkN : k + 2 = K μ * p) (a : Fin (K μ)) :
    thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨⟨3 * a + 2, by omega⟩, 0⟩ =
      (((K μ - 1 - a) * p : ℕ) : ZMod (K μ * p)) := by
  rw [thickTimesSigma_halfPeriodTimesOf_zero, Fin.val_mk,
    blockStart_thickLen_halfPeriodHeight L (by omega)]
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a : ℕ) = a' := ⟨_, rfl⟩
  have hlt : a' < K μ := ha' ▸ a.2
  rw [ha']
  have h1 : (3 * a' + 2) / 3 = a' := by omega
  have h2 : (3 * a' + 2) % 3 = 2 := by omega
  have hH : halfPeriodHeight L (3 * a' + 2) = L := by
    rw [halfPeriodHeight, if_neg (by omega)]
  rw [h1, h2, hH, if_neg (by norm_num), if_neg (by norm_num)]
  obtain ⟨q, hq⟩ : ∃ q, K μ - 1 - a' = q := ⟨_, rfl⟩
  have ha : q + a' + 1 = K μ := by omega
  rw [hq]
  have hsum : q * p + (a' * (2 * L + 3) + (L + 2) + L + 1) = K μ * p := by
    rw [← ha, hp]
    ring
  have hz : ((K μ : ℕ) : ZMod (K μ * p)) * ((p : ℕ) : ZMod (K μ * p)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hs := congrArg (Nat.cast : ℕ → ZMod (K μ * p)) hsum
  push_cast at hs hz ⊢
  linear_combination -hs - hz

/-- **The first time of the thick slab `3a`** (the cells `κ_μ = 2i + 1`, `i = K_μ - 1 - a`), with
`L + 1` steps up to `(i + 1)p`. -/
theorem thickTimesSigma_halfPeriod_odd (hp : p = 2 * L + 3) {Km k : ℕ}
    (hKm : Km + 2 = 3 * K μ) (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1))
    (hkN : k + 2 = K μ * p) (a : Fin (K μ)) :
    thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨⟨3 * a, by omega⟩, 0⟩ + ((L + 1 : ℕ) : ZMod _) =
      ((((2 * (K μ - 1 - a) + 1) / 2 + 1) * p : ℕ) : ZMod (K μ * p)) := by
  rw [thickTimesSigma_halfPeriodTimesOf_zero, Fin.val_mk,
    blockStart_thickLen_halfPeriodHeight L (by omega)]
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a : ℕ) = a' := ⟨_, rfl⟩
  have hlt : a' < K μ := ha' ▸ a.2
  rw [ha']
  have h1 : 3 * a' / 3 = a' := by omega
  have h2 : 3 * a' % 3 = 0 := by omega
  have hH : halfPeriodHeight L (3 * a') = L := by
    rw [halfPeriodHeight, if_neg (by omega)]
  rw [h1, h2, hH, if_pos rfl]
  obtain ⟨q, hq⟩ : ∃ q, K μ - 1 - a' = q := ⟨_, rfl⟩
  have ha : q + a' + 1 = K μ := by omega
  rw [hq, show (2 * q + 1) / 2 + 1 = q + 1 by omega]
  have hsum : (q + 1) * p + (a' * (2 * L + 3) + 0 + L + 1) = K μ * p + (L + 1) := by
    rw [← ha, hp]
    ring
  have hz : ((K μ : ℕ) : ZMod (K μ * p)) * ((p : ℕ) : ZMod (K μ * p)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hs := congrArg (Nat.cast : ℕ → ZMod (K μ * p)) hsum
  push_cast at hs hz ⊢
  linear_combination -hs - hz

variable {p L K μ} in
/-- **The row of cells `κ_μ` read from the data of its thick slab** (`κ_μ = 2i`, the slab starting
at `ip`): the copies of the row are the row insertion of the slab data. -/
theorem prod_halfCellCopy_row_even (hp : p = 2 * L + 3) {Km k : ℕ}
    (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1)) (hkN : k + 2 = K μ * p)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : IsHalfCellObservable p O)
    (c : Configuration (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ))
      (sliceSteps (fun ν ↦ K ν * p) μ) (Pi.single i 1)) r 1) (κμ : Fin (2 * K μ))
    (hκμ : Even (κμ : ℕ)) (J : Fin (Km + 2)) (hJ : (J : ℕ) % 3 ≠ 1)
    (hstart : thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨J, 0⟩ =
      (((κμ : ℕ) / 2 * p : ℕ) : ZMod (K μ * p))) :
    ∏ κt : (∀ j, Fin (2 * K (μ.succAbove j))), ((halfCellCopy p K (Fin.insertNth μ κμ κt) O
        (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
          (fieldStrength _ r 1 c)) : ℝ) : ℂ) =
      halfRowInsertion p μ (fun j ↦ K (μ.succAbove j)) O
        (restrictSlabSigma (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) r
          (thickTimesSigma hk (halfPeriodTimesOf hkN)) J (sliceData 1
            (sliceSteps (fun ν ↦ K ν * p) μ) r
            (configurationCongr r 1 (fun_timeHom_single 1 _) c))) := by
  have hL : halfPeriodHeight L J = L := by rw [halfPeriodHeight, if_neg hJ]
  obtain ⟨hD1, hD2⟩ := fieldStrength_restrictSlabSigma_sliceData p K μ hk hkN c J
  rw [hstart] at hD1 hD2
  refine Finset.prod_congr rfl fun κt _ ↦ ?_
  rw [halfCellCopy_symm_eq]
  congr 1
  refine hO.eq_of_eqOn _ _ fun σ hσ ↦ ?_
  refine pullback_halfSliceCover_eq_of_window p μ (L := halfPeriodHeight L J)
    (by rw [hL]; exact hp) κt (fun c' hc0 hc1 ↦ ?_) hσ
  exact pullback_halfSliceTime_eq_slabRead_of_even p K μ hκμ _ _ hD1 hD2 c' hc0 hc1

variable {p L K μ} in
/-- **The row of cells `κ_μ = 2i + 1` read from the reflected data of its thick slab** (the slab
ending at `(i + 1)p`). -/
theorem prod_halfCellCopy_row_odd (hp : p = 2 * L + 3) {Km k : ℕ}
    (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1)) (hkN : k + 2 = K μ * p)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : IsHalfCellObservable p O)
    (c : Configuration (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ))
      (sliceSteps (fun ν ↦ K ν * p) μ) (Pi.single i 1)) r 1) (κμ : Fin (2 * K μ))
    (hκμ : ¬Even (κμ : ℕ)) (J : Fin (Km + 2)) (hJ : (J : ℕ) % 3 ≠ 1)
    (hstart : thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨J, 0⟩ + ((L + 1 : ℕ) : ZMod _) =
      ((((κμ : ℕ) / 2 + 1) * p : ℕ) : ZMod (K μ * p))) :
    ∏ κt : (∀ j, Fin (2 * K (μ.succAbove j))), ((halfCellCopy p K (Fin.insertNth μ κμ κt) O
        (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
          (fieldStrength _ r 1 c)) : ℝ) : ℂ) =
      halfRowInsertion p μ (fun j ↦ K (μ.succAbove j)) O (reflectSlabData
        (restrictSlabSigma (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) r
          (thickTimesSigma hk (halfPeriodTimesOf hkN)) J (sliceData 1
            (sliceSteps (fun ν ↦ K ν * p) μ) r
            (configurationCongr r 1 (fun_timeHom_single 1 _) c)))) := by
  have hL : halfPeriodHeight L J = L := by rw [halfPeriodHeight, if_neg hJ]
  obtain ⟨hD1, hD2⟩ := fieldStrength_restrictSlabSigma_sliceData p K μ hk hkN c J
  refine Finset.prod_congr rfl fun κt _ ↦ ?_
  rw [halfCellCopy_symm_eq]
  congr 1
  refine hO.eq_of_eqOn _ _ fun σ hσ ↦ ?_
  refine pullback_halfSliceCover_eq_of_window p μ (L := halfPeriodHeight L J)
    (by rw [hL]; exact hp) κt (fun c' hc0 hc1 ↦ ?_) hσ
  exact pullback_halfSliceTime_eq_slabRead_of_odd p K μ hκμ _ _ _ (by
    rw [show ((halfPeriodHeight L J + 1 : ℕ) : ZMod (K μ * p)) = ((L + 1 : ℕ) : ZMod (K μ * p)) by
      rw [hL]]
    exact hstart) hD1 hD2 c' hc0 hc1

variable {p L K μ} in
/-- **The copies of a base-cell observable as the product of the insertions of the thick slabs**:
with the `3 K_μ` thick slabs of the periods (`halfPeriodHeight`) and the decreasing enumeration of
the times from `-1` (`halfPeriodTimesOf`),
`∏_κ O^{(κ)}((φ*)⁻¹ F(c)) = ∏_J G_J(D_J(c))`, `G_J = halfPeriodInsertion`. -/
theorem prod_halfCellCopy_eq_prod_halfPeriodInsertion (hp : p = 2 * L + 3) {Km k : ℕ}
    (hKm : Km + 2 = 3 * K μ) (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1))
    (hkN : k + 2 = K μ * p) {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : IsHalfCellObservable p O)
    (c : Configuration (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ))
      (sliceSteps (fun ν ↦ K ν * p) μ) (Pi.single i 1)) r 1) :
    ((∏ κ, halfCellCopy p K κ O (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
        (fieldStrength _ r 1 c)) : ℝ) : ℂ) =
      ∏ J : Fin (Km + 2), halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O J
        (restrictSlabSigma (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) r
          (thickTimesSigma hk (halfPeriodTimesOf hkN)) J (sliceData 1
            (sliceSteps (fun ν ↦ K ν * p) μ) r
            (configurationCongr r 1 (fun_timeHom_single 1 _) c))) := by
  set H : Fin (2 * K μ) → ℂ := fun κμ ↦ ∏ κt : (∀ j, Fin (2 * K (μ.succAbove j))),
    ((halfCellCopy p K (Fin.insertNth μ κμ κt) O
      (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
        (fieldStrength _ r 1 c)) : ℝ) : ℂ) with hH
  rw [Complex.ofReal_prod, ← Fintype.prod_equiv (Fin.insertNthEquiv (fun ν ↦ Fin (2 * K ν)) μ)
    (fun q ↦ ((halfCellCopy p K (Fin.insertNth μ q.1 q.2) O
      (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
        (fieldStrength _ r 1 c)) : ℝ) : ℂ)) _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  change ∏ κμ, H κμ = _
  rw [prod_fin_eq_prod_two H, prod_fin_eq_prod_three hKm,
    ← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (K μ)))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hrev : ((Fin.revPerm a : Fin (K μ)) : ℕ) = K μ - 1 - a := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have h0 : (3 * (a : ℕ)) % 3 = 0 := by omega
  have h1 : (3 * (a : ℕ) + 1) % 3 = 1 := by omega
  have h2 : (3 * (a : ℕ) + 2) % 3 = 2 := by omega
  simp only [halfPeriodInsertion, Fin.val_mk, h0, h1, h2, if_true, if_false,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide, mul_one]
  rw [mul_comm]
  congr 1
  · refine prod_halfCellCopy_row_odd hp hk hkN hO c _ ?_ _ ?_ ?_
    · simp only [hrev]
      exact Nat.not_even_iff_odd.2 ⟨_, rfl⟩
    · change (3 * (a : ℕ)) % 3 ≠ 1
      omega
    · rw [thickTimesSigma_halfPeriod_odd p L K μ hp hKm hk hkN a]
      simp only [hrev]
  · refine prod_halfCellCopy_row_even hp hk hkN hO c _ ?_ _ ?_ ?_
    · simp only [hrev]
      exact even_two_mul _
    · change (3 * (a : ℕ) + 2) % 3 ≠ 1
      omega
    · rw [thickTimesSigma_halfPeriod_even p L K μ hp hKm hk hkN a]
      simp only [hrev, Nat.mul_div_cancel_left _ two_pos]

end Product

end AbelianGauge
