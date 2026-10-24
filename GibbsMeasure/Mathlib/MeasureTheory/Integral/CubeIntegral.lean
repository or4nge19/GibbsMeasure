/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Finset.Update
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integrals over coordinate cubes

For a finite set `D` of coordinates of `ι → ℝ`, `MeasureTheory.cubeIntegral D u ψ x` integrates `ψ`
over the cube `[0, u]^D` of the coordinates in `D`, the other coordinates being those of `x`: the
Bochner analogue of Mathlib's `MeasureTheory.lmarginal` for the measures `Leb|[0, u]`.

* `cubeIntegral_empty`, `cubeIntegral_singleton`, `cubeIntegral_union` (Fubini, for disjoint
  coordinate sets), `cubeIntegral_insert` (splitting off one coordinate) and
  `integrableOn_cubeIntegral_update` (the section is integrable);
* `cubeIntegral_indicator_le`: cutting `[0, u]^D` down to `[0, w]^D`, `w ≤ u`;
* `pi_restrict_Icc_ties_null`: the ties `y a = y b`, `a ≠ b`, are null.

## Searches

Mathlib `d13f23b7` has the marginal `lmarginal` for `ℝ≥0∞`-valued functions only
(`Mathlib/MeasureTheory/Integral/Marginal.lean`, with `lmarginal_union`, `lmarginal_insert`), and
`measurePreserving_piFinsetUnion`, `measurePreserving_piUnique`, `Measure.restrict_pi_pi`,
`Measure.addHaar_submodule`; no Bochner marginal. The carrier's `Integral/Marginal.lean` is a
resampling identity for `lmarginal`.
-/

@[expose] public section

open Set Function Finset

namespace MeasureTheory

variable {ι F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of `ψ` over the cube `[0, u]^D` of the coordinates in `D`, the other coordinates
being those of `x`. -/
noncomputable def cubeIntegral (D : Finset ι) (u : ℝ) (ψ : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  ∫ y, ψ (updateFinset x D y) ∂Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u)

@[simp] theorem cubeIntegral_empty [CompleteSpace F] (u : ℝ) (ψ : (ι → ℝ) → F) (x : ι → ℝ) :
    cubeIntegral ∅ u ψ x = ψ x := by
  rw [cubeIntegral, Measure.pi_of_empty]
  simp only [updateFinset_empty]
  rw [integral_const]
  simp

theorem cubeIntegral_singleton (i : ι) (u : ℝ) (ψ : (ι → ℝ) → F) (x : ι → ℝ) :
    cubeIntegral {i} u ψ x = ∫ w in Icc (0 : ℝ) u, ψ (update x i w) := by
  let α : Type _ := ({i} : Finset ι)
  rw [cubeIntegral, ← (measurePreserving_piUnique
    (fun j : α ↦ volume.restrict (Icc (0 : ℝ) u))).symm.integral_comp']
  congr 1
  ext w
  simp [update_eq_updateFinset]

omit [DecidableEq ι] in
/-- The product measure `∏_D Leb|[0,u]` is Lebesgue measure restricted to the cube. -/
theorem pi_restrict_Icc (D : Finset ι) (u : ℝ) :
    (Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u)) =
      (volume : Measure (D → ℝ)).restrict (Icc 0 (fun _ ↦ u)) := by
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

omit [DecidableEq ι] [NormedSpace ℝ F] in
theorem integrable_cube_of_continuous {D : Finset ι} {φ : (D → ℝ) → F} (hφ : Continuous φ)
    (u : ℝ) : Integrable φ (Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u)) := by
  rw [pi_restrict_Icc]
  exact hφ.continuousOn.integrableOn_compact isCompact_Icc

theorem continuous_updateFinset (D : Finset ι) (x : ι → ℝ) :
    Continuous fun y : D → ℝ ↦ updateFinset x D y := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ D
  · simp only [updateFinset, hi, dite_true]
    exact continuous_apply _
  · simp only [updateFinset, hi, dite_false]
    exact continuous_const

theorem cubeIntegral_union {s t : Finset ι} (hst : Disjoint s t) (u : ℝ) (ψ : (ι → ℝ) → F)
    (x : ι → ℝ)
    (hψ : Integrable (fun y ↦ ψ (updateFinset x (s ∪ t) y))
      (Measure.pi fun _ : ↥(s ∪ t) ↦ volume.restrict (Icc (0 : ℝ) u))) :
    cubeIntegral (s ∪ t) u ψ x = cubeIntegral s u (cubeIntegral t u ψ) x := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) u)
  have mp := measurePreserving_piFinsetUnion hst (fun _ : ι ↦ ν)
  rw [cubeIntegral, ← mp.integral_comp']
  have hint : Integrable (fun p ↦ ψ (updateFinset x (s ∪ t) (MeasurableEquiv.piFinsetUnion
      (fun _ : ι ↦ ℝ) hst p))) ((Measure.pi fun _ : s ↦ ν).prod (Measure.pi fun _ : t ↦ ν)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hψ
  rw [integral_prod _ hint]
  simp only [cubeIntegral, updateFinset_updateFinset hst]
  rfl

theorem integrable_cubeIntegral_union {s t : Finset ι} (hst : Disjoint s t) (u : ℝ)
    (ψ : (ι → ℝ) → F) (x : ι → ℝ)
    (hψ : Integrable (fun y ↦ ψ (updateFinset x (s ∪ t) y))
      (Measure.pi fun _ : ↥(s ∪ t) ↦ volume.restrict (Icc (0 : ℝ) u))) :
    Integrable (fun y ↦ cubeIntegral t u ψ (updateFinset x s y))
      (Measure.pi fun _ : s ↦ volume.restrict (Icc (0 : ℝ) u)) := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) u)
  have mp := measurePreserving_piFinsetUnion hst (fun _ : ι ↦ ν)
  have hint : Integrable (fun p ↦ ψ (updateFinset x (s ∪ t) (MeasurableEquiv.piFinsetUnion
      (fun _ : ι ↦ ℝ) hst p))) ((Measure.pi fun _ : s ↦ ν).prod (Measure.pi fun _ : t ↦ ν)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hψ
  refine hint.integral_prod_left.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [cubeIntegral, updateFinset_updateFinset hst]
  rfl

theorem cubeIntegral_congr {D : Finset ι} {u : ℝ} {φ₁ φ₂ : (ι → ℝ) → F} {x : ι → ℝ}
    (h : ∀ y, φ₁ (updateFinset x D y) = φ₂ (updateFinset x D y)) :
    cubeIntegral D u φ₁ x = cubeIntegral D u φ₂ x := by
  simp only [cubeIntegral, h]

/-- **Fubini on the cube**, splitting off one coordinate. -/
theorem cubeIntegral_insert {D : Finset ι} {i : ι} (hi : i ∉ D) (u : ℝ) (ψ : (ι → ℝ) → F)
    (x : ι → ℝ)
    (hψ : Integrable (fun y ↦ ψ (updateFinset x (insert i D) y))
      (Measure.pi fun _ : ↥(insert i D) ↦ volume.restrict (Icc (0 : ℝ) u))) :
    cubeIntegral (insert i D) u ψ x = ∫ w in Icc (0 : ℝ) u, cubeIntegral D u ψ (update x i w) := by
  rw [Finset.insert_eq] at hψ ⊢
  rw [cubeIntegral_union (disjoint_singleton_left.2 hi) u ψ x hψ, cubeIntegral_singleton]

theorem integrableOn_cubeIntegral_update {D : Finset ι} {i : ι} (hi : i ∉ D) (u : ℝ)
    (ψ : (ι → ℝ) → F) (x : ι → ℝ)
    (hψ : Integrable (fun y ↦ ψ (updateFinset x (insert i D) y))
      (Measure.pi fun _ : ↥(insert i D) ↦ volume.restrict (Icc (0 : ℝ) u))) :
    IntegrableOn (fun w ↦ cubeIntegral D u ψ (update x i w)) (Icc (0 : ℝ) u) := by
  rw [Finset.insert_eq] at hψ
  have h := integrable_cubeIntegral_union (disjoint_singleton_left.2 hi) u ψ x hψ
  let α : Type _ := ({i} : Finset ι)
  have mp := (measurePreserving_piUnique (fun _ : α ↦ volume.restrict (Icc (0 : ℝ) u))).symm
  have h' := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  refine h'.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [update_eq_updateFinset]

/-- Cutting the cube `[0, u]^D` down to `[0, w]^D`. -/
theorem cubeIntegral_indicator_le {D : Finset ι} {u w : ℝ} (hwu : w ≤ u) (ψ : (ι → ℝ) → F)
    (x : ι → ℝ) :
    cubeIntegral D u ({z | ∀ m ∈ D, z m ≤ w}.indicator ψ) x = cubeIntegral D w ψ x := by
  set T : Set (D → ℝ) := Set.univ.pi fun _ ↦ Iic w
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hind : (fun y ↦ ({z : ι → ℝ | ∀ m ∈ D, z m ≤ w}.indicator ψ) (updateFinset x D y)) =
      T.indicator fun y ↦ ψ (updateFinset x D y) := by
    ext y
    by_cases hy : y ∈ T
    · have : updateFinset x D y ∈ {z : ι → ℝ | ∀ m ∈ D, z m ≤ w} := fun m hm ↦ by
        simpa [updateFinset, hm] using hy ⟨m, hm⟩ (Set.mem_univ _)
      rw [Set.indicator_of_mem this, Set.indicator_of_mem hy]
    · have : updateFinset x D y ∉ {z : ι → ℝ | ∀ m ∈ D, z m ≤ w} := fun h ↦ hy fun m _ ↦ by
        simpa [updateFinset, m.2] using h m m.2
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hy]
  rw [cubeIntegral, hind, integral_indicator hT, Measure.restrict_pi_pi, cubeIntegral]
  congr 2
  ext1 _
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1, h2.trans hwu⟩

omit [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Ties `y a = y b`, `a ≠ b`, are null for Lebesgue measure on the cube. -/
theorem pi_restrict_Icc_ties_null (D : Finset ι) (u : ℝ) :
    (Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u))
      {y : D → ℝ | ∃ a b, a ≠ b ∧ y a = y b} = 0 := by
  classical
  have hset : {y : D → ℝ | ∃ a b, a ≠ b ∧ y a = y b} =
      ⋃ a : D, ⋃ b : D, ⋃ (_ : a ≠ b), {y : D → ℝ | y a = y b} := by
    ext y
    simp
  rw [hset, measure_iUnion_null_iff]
  intro a
  rw [measure_iUnion_null_iff]
  intro b
  rw [measure_iUnion_null_iff]
  intro hab
  rw [pi_restrict_Icc]
  refine le_antisymm ((Measure.restrict_le_self _).trans_eq ?_) (zero_le)
  · let L : (D → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj a : (D → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj b : (D → ℝ) →ₗ[ℝ] ℝ)
    have hL : LinearMap.ker L ≠ ⊤ := by
      intro h
      have : Pi.single a (1 : ℝ) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
      simp [L, hab.symm] at this
    have := Measure.addHaar_submodule (volume : Measure (D → ℝ)) _ hL
    convert this using 2
    ext y
    simp [L, sub_eq_zero]

omit [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isClosed_setOf_forall_le (D : Finset ι) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    IsClosed {z : ι → ℝ | ∀ m ∈ D, z m ≤ f z} := by
  have : {z : ι → ℝ | ∀ m ∈ D, z m ≤ f z} = ⋂ m ∈ D, {z | z m ≤ f z} := by
    ext
    simp
  rw [this]
  exact isClosed_biInter fun m _ ↦ isClosed_le (continuous_apply m) hf

omit [NormedSpace ℝ F] in
theorem integrable_comp_updateFinset {ψ : (ι → ℝ) → F} (hψ : Continuous ψ) (D : Finset ι)
    (u : ℝ) (x : ι → ℝ) :
    Integrable (fun y ↦ ψ (updateFinset x D y))
      (Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u)) :=
  integrable_cube_of_continuous (hψ.comp (continuous_updateFinset D x)) u

/-- **Splitting the cube by the largest coordinate**: the indicators of `{z | z m ≤ z ℓ, m ∈ D}`,
`ℓ ∈ D`, sum to `1` off the null set of ties. -/
theorem cubeIntegral_eq_sum_indicator {D : Finset ι} (hD : D.Nonempty) (u : ℝ)
    {ψ : (ι → ℝ) → F} (hψ : Continuous ψ) (x : ι → ℝ) :
    cubeIntegral D u ψ x =
      ∑ ℓ ∈ D, cubeIntegral D u ({z | ∀ m ∈ D, z m ≤ z ℓ}.indicator ψ) x := by
  have hmeas : ∀ ℓ ∈ D, MeasurableSet ((fun y : D → ℝ ↦ updateFinset x D y) ⁻¹'
      {z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ}) := fun ℓ _ ↦ by
    exact IsClosed.measurableSet (IsClosed.preimage (continuous_updateFinset D x)
      (isClosed_setOf_forall_le D (continuous_apply ℓ)))
  have hint : ∀ ℓ ∈ D, Integrable (fun y ↦ ({z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ}.indicator ψ)
      (updateFinset x D y)) (Measure.pi fun _ : D ↦ volume.restrict (Icc (0 : ℝ) u)) :=
    fun ℓ hℓ ↦ by
      simp_rw [← Set.indicator_comp_right]
      exact (integrable_comp_updateFinset hψ D u x).indicator (hmeas ℓ hℓ)
  simp only [cubeIntegral]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae ?_
  have hnull := pi_restrict_Icc_ties_null D u
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
  simp only [not_exists, not_and] at hy
  obtain ⟨ℓ, hℓ, hmax⟩ := D.exists_max_image (fun i ↦ updateFinset x D y i) hD
  rw [Finset.sum_eq_single ℓ]
  · rw [Set.indicator_of_mem (show updateFinset x D y ∈ {z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ} from
      fun m hm ↦ hmax m hm)]
  · intro ℓ' hℓ' hne
    refine Set.indicator_of_notMem (fun h ↦ hne ?_) _
    have h1 := h ℓ hℓ
    have h2 := hmax ℓ' hℓ'
    have heq : y ⟨ℓ', hℓ'⟩ = y ⟨ℓ, hℓ⟩ := by
      simp only [updateFinset, hℓ, hℓ', dite_true] at h1 h2
      exact le_antisymm h2 h1
    by_contra hne'
    exact hy ⟨ℓ', hℓ'⟩ ⟨ℓ, hℓ⟩ (fun h ↦ hne' (congrArg Subtype.val h)) heq
  · intro h
    exact absurd hℓ h

/-- **The cube as a union of ordered pieces**: for `D` nonempty and `u ≥ 0`,
`∫_{[0,u]^D} ψ = ∑_{ℓ ∈ D} ∫_0^u ∫_{[0,w]^{D \ ℓ}} ψ(·, w at ℓ) dw`. -/
theorem cubeIntegral_eq_sum_setIntegral {D : Finset ι} (hD : D.Nonempty) {u : ℝ}
    {ψ : (ι → ℝ) → F} (hψ : Continuous ψ) (x : ι → ℝ) :
    cubeIntegral D u ψ x =
      ∑ ℓ ∈ D, ∫ w in Icc (0 : ℝ) u, cubeIntegral (D.erase ℓ) w ψ (update x ℓ w) := by
  rw [cubeIntegral_eq_sum_indicator hD u hψ x]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hD' : D = insert ℓ (D.erase ℓ) := (Finset.insert_erase hℓ).symm
  have hint : Integrable (fun y ↦ ({z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ}.indicator ψ)
      (updateFinset x (insert ℓ (D.erase ℓ)) y))
      (Measure.pi fun _ : ↥(insert ℓ (D.erase ℓ)) ↦ volume.restrict (Icc (0 : ℝ) u)) := by
    simp_rw [← Set.indicator_comp_right]
    refine (integrable_comp_updateFinset hψ _ u x).indicator ?_
    exact IsClosed.measurableSet (IsClosed.preimage (continuous_updateFinset _ x)
      (isClosed_setOf_forall_le _ (continuous_apply ℓ)))
  set φ := {z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ}.indicator ψ with hφ
  rw [show cubeIntegral D u φ x = cubeIntegral (insert ℓ (D.erase ℓ)) u φ x by rw [← hD'],
    cubeIntegral_insert (Finset.notMem_erase ℓ D) u _ x hint]
  refine setIntegral_congr_fun measurableSet_Icc fun w hw ↦ ?_
  rw [← cubeIntegral_indicator_le hw.2 ψ (update x ℓ w)]
  refine cubeIntegral_congr fun y ↦ ?_
  have hz : ∀ m, updateFinset (update x ℓ w) (D.erase ℓ) y m =
      if hm : m ∈ D.erase ℓ then y ⟨m, hm⟩ else update x ℓ w m := fun m ↦ rfl
  have hiff : updateFinset (update x ℓ w) (D.erase ℓ) y ∈ {z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ} ↔
      updateFinset (update x ℓ w) (D.erase ℓ) y ∈ {z : ι → ℝ | ∀ m ∈ D.erase ℓ, z m ≤ w} := by
    have hℓv : updateFinset (update x ℓ w) (D.erase ℓ) y ℓ = w := by
      rw [hz, dite_eq_right (Finset.notMem_erase ℓ D), update_self]
    simp only [Set.mem_ofPred_eq, hℓv]
    constructor
    · exact fun h m hm ↦ h m (Finset.mem_of_mem_erase hm)
    · intro h m hm
      by_cases hmℓ : m = ℓ
      · rw [hmℓ, hℓv]
      · exact h m (Finset.mem_erase.2 ⟨hmℓ, hm⟩)
  by_cases hmem : updateFinset (update x ℓ w) (D.erase ℓ) y ∈ {z : ι → ℝ | ∀ m ∈ D, z m ≤ z ℓ}
  · rw [hφ, Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem)]
  · rw [hφ, Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h ↦ hmem (hiff.2 h))]

theorem integrableOn_cubeIntegral_erase (D : Finset ι) (ℓ : ι) {u : ℝ}
    {ψ : (ι → ℝ) → F} (hψ : Continuous ψ) (x : ι → ℝ) :
    IntegrableOn (fun w ↦ cubeIntegral (D.erase ℓ) w ψ (update x ℓ w)) (Icc (0 : ℝ) u) := by
  have hint : Integrable (fun y ↦ ({z : ι → ℝ | ∀ m ∈ D.erase ℓ, z m ≤ z ℓ}.indicator ψ)
      (updateFinset x (insert ℓ (D.erase ℓ)) y))
      (Measure.pi fun _ : ↥(insert ℓ (D.erase ℓ)) ↦ volume.restrict (Icc (0 : ℝ) u)) := by
    simp_rw [← Set.indicator_comp_right]
    refine (integrable_comp_updateFinset hψ _ u x).indicator ?_
    exact IsClosed.measurableSet (IsClosed.preimage (continuous_updateFinset _ x)
      (isClosed_setOf_forall_le _ (continuous_apply ℓ)))
  refine (integrableOn_cubeIntegral_update (Finset.notMem_erase ℓ D) u _ x hint).congr_fun
    (fun w hw ↦ ?_) measurableSet_Icc
  rw [← cubeIntegral_indicator_le hw.2 ψ (update x ℓ w)]
  refine cubeIntegral_congr fun y ↦ ?_
  have hℓv : updateFinset (update x ℓ w) (D.erase ℓ) y ℓ = w := by
    simp [updateFinset, Finset.notMem_erase ℓ D]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hℓv]

end MeasureTheory
