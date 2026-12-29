/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlicePartitionHeatSqrt

/-!
# Complete local and complementary electric heat

The ordered local heat product and the complementary heat are one all-link Gaussian.
Its diagonal parameter is constructed from the given link partition.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain

universe u

namespace AbelianGauge

open scoped Classical in
/-- Complementary heat completes an ordered family of local heat integrals to the
all-link Gaussian with the original block parameters and Fourier character. -/
theorem list_prod_twistedOp_linkExtension_gaussianKernel_smul_one_comp
    {X ι I α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I] [Fintype α]
    {e : ι → X} {r : ℝ} {k : ℕ} {S : α → Type u} [fs : ∀ i, Fintype (S i)]
    [ds : ∀ i, DecidableEq (S i)] {S' : Type u} [fs' : Fintype S'] [ds' : DecidableEq S']
    (hr : 0 < r) (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (s' : S' → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ i, 0 < t i) {t' : ℝ} (ht' : 0 < t')
    (ξ : EuclideanSpace ℝ (CubicalCell X ι k)) :
    let g := Equiv.ofBijective _ hg
    let b := fun c ↦ Sum.elim (fun σ : Sigma S ↦ t σ.1) (fun _ : S' ↦ t') (g.symm c)
    (l.map fun i ↦ Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ (S i) ↦ Matrix.gaussianKernel (t i • 1) 0 v.ofLp)
      (sliceElectric e I hr (linkExtension φ (s i)))
      (linkRead k (s i) fun c ↦ ξ ⟨φ c.site, c.dirs⟩)).prod *
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel (t' • 1) 0 v.ofLp)
        (sliceElectric e I hr (linkExtension φ s'))
        (linkRead k s' fun c ↦ ξ ⟨φ c.site, c.dirs⟩) =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι k) ↦
        Matrix.gaussianKernel (Matrix.diagonal b) 0 v.ofLp)
        (sliceElectric e I hr
          (WithLp.linearEquiv 2 ℝ (CubicalCell X ι k → ℝ)).toLinearMap) ξ := by
  classical
  intro g b
  let Sall : Option α → Type u := fun i ↦ i.elim S' S
  let sall : ∀ i, Sall i → CubicalCell (ι → ℤ) ι k := fun i ↦ match i with
    | none => s'
    | some i => s i
  let : ∀ i, Fintype (Sall i) := fun i ↦ match i with
    | none => fs'
    | some i => fs i
  let : ∀ i, DecidableEq (Sall i) := fun i ↦ match i with
    | none => ds'
    | some i => ds i
  let E : Sigma Sall ≃ (Sigma S) ⊕ S' := {
    toFun := fun a ↦ match a with
      | ⟨none, z⟩ => Sum.inr z
      | ⟨some i, z⟩ => Sum.inl ⟨i, z⟩
    invFun := fun a ↦ match a with
      | Sum.inl ⟨i, z⟩ => ⟨some i, z⟩
      | Sum.inr z => ⟨none, z⟩
    left_inv := by rintro ⟨i, z⟩; cases i <;> rfl
    right_inv := by intro a; cases a <;> rfl }
  have hgall : Function.Bijective fun σ : Sigma Sall ↦
      (⟨φ (sall σ.1 σ.2).site, (sall σ.1 σ.2).dirs⟩ : CubicalCell X ι k) := by
    convert hg.comp E.bijective using 1
    funext a
    rcases a with ⟨i, z⟩
    cases i <;> rfl
  let lall := l.map some ++ [none]
  have hnd : l.Nodup := hl.nodup_iff.mpr (Finset.nodup_toList _)
  have hndall : lall.Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd.map (Option.some_injective α), by simp, by simp⟩
  have hll : lall.Perm Finset.univ.toList := by
    apply (List.perm_ext_iff_of_nodup hndall (Finset.nodup_toList _)).2
    intro i
    cases i <;> simp [lall, hl.mem_iff]
  have hb (c) : 0 < b c := by
    dsimp [b]
    cases g.symm c with
    | inl σ => exact ht σ.1
    | inr σ => exact ht'
  let tall : Option α → ℝ := fun i ↦ i.elim t' t
  have hbcell (i : Option α) (z : Sall i) :
      b ⟨φ (sall i z).site, (sall i z).dirs⟩ = tall i := by
    have he : (⟨φ (sall i z).site, (sall i z).dirs⟩ : CubicalCell X ι k) =
        g (E ⟨i, z⟩) := by cases i <;> rfl
    rw [he]
    change Sum.elim _ _ (g.symm (g (E ⟨i, z⟩))) = _
    rw [g.symm_apply_apply]
    cases i <;> rfl
  have hm (i : Option α) : Matrix.diagonal (fun z ↦
      b ⟨φ (sall i z).site, (sall i z).dirs⟩) = tall i • (1 : Matrix (Sall i) _ ℝ) := by
    ext z w
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hbcell]
  have hp := list_prod_twistedOp_linkExtension_gaussianKernel_diagonal (e := e) (I := I)
    hr φ sall hgall lall hll b hb ξ
  simp only [hm] at hp
  simp only [lall, List.map_append, List.map_map, List.prod_append, List.map_singleton,
    List.prod_singleton, Function.comp_def, sall, tall, Option.elim_some,
    Option.elim_none] at hp
  convert hp using 1
  congr 1

end AbelianGauge
