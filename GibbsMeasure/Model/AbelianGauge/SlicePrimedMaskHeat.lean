/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceRealisationHeatPartition
public import GibbsMeasure.Model.AbelianGauge.SliceActivePartition
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianReindex

/-!
# The electric Gaussian selected by primed insertions

The actual active link partition gives parameter one quarter on primed links and
one half elsewhere, with the prescribed Fourier character on every link.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain RandomField

universe u

namespace AbelianGauge

open scoped Classical in
/-- Disjoint active local heats and their constructed complement give the primed-mask
Gaussian. The identity includes empty active families and arbitrary electric characters. -/
theorem list_prod_sliceRealisation_primed_heat_comp_twistedOp
    {T α K : Type*} [DecidableEq T] [Fintype α] [Fintype K] [LinearOrder K]
    {Λ : α → Type*} [∀ a, Fintype (Λ a)] [∀ a, LinearOrder (Λ a)]
    [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    {n : ℕ} (m : Fin n → ℕ) [∀ i, NeZero (m i)]
    {S : α → Type u} [∀ a, Fintype (S a)]
    (emb : ∀ a, Λ a ↪ K) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (timeOf : α → T) (primed : α → Prop) [DecidablePred primed]
    (L : ∀ a, S a → (Fin n → ℤ) × Fin n)
    (hL : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin n) 1))
    (hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2))
    (time : T) (β : CubicalCell (∀ i, ZMod (m i)) (Fin n) (0 + 1) → ℝ) :
    let Y := ∀ i, ZMod (m i)
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
      CubicalCell Y (Fin n) (0 + 1))
    let l := (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let Sprim := Finset.univ.filter fun b ↦
      ∃ a, timeOf a = time ∧ primed a ∧ ∃ σ, links a σ = b
    let Compl := {b : CubicalCell Y (Fin n) (0 + 1) |
      ¬ ∃ a, timeOf a = time ∧ ∃ σ, links a σ = b}
    let sCompl : Compl → CubicalCell (Fin n → ℤ) (Fin n) (0 + 1) :=
      fun b ↦ ⟨fun i ↦ (b.val.site i).val, b.val.dirs⟩
    let βlocal := fun a ↦ linkRead 1 (fun σ ↦ linkEquiv (L a σ))
      fun b ↦ β ⟨φ b.site, b.dirs⟩
    (l.map fun a ↦ sliceRealisation (torusSteps m) K hr φ
      (fun σ ↦ linkEquiv (L a σ)) (emb a) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (Λ a))) (βlocal a) *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ a)))
          (Lp.heatSymbol (V := EuclideanSpace ℝ (S a))
            (EuclideanSpace ℂ (Finset (Λ a))) (2 * t a)
            (by dsimp only [t]; split_ifs <;> norm_num : 0 ≤ 2 * t a)) *
        Lp.weyl (EuclideanSpace ℂ (Finset (Λ a))) (-βlocal a))).prod *
      Lp.twistedOp volume (fun z : EuclideanSpace ℝ Compl ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • 1) 0 (-z).ofLp)
        (sliceElectric (k := 0 + 1) (torusSteps m) (Finset K) hr (linkExtension φ sCompl))
        (-(2 * Real.pi)⁻¹ • linkRead 1 sCompl fun b ↦ β ⟨φ b.site, b.dirs⟩) =
      Lp.twistedOp volume
        (fun z : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
          Matrix.gaussianKernel (Matrix.diagonal fun b ↦
            if b ∈ Sprim then (1 / 4 : ℝ) else 1 / 2) 0 z.ofLp)
        (sliceElectric (k := 0 + 1) (torusSteps m) (Finset K) hr
          (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap)
        (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b) := by
  classical
  intro Y φ links l t Sprim Compl sCompl βlocal
  let active := {a // timeOf a = time}
  let la := (Finset.univ : Finset active).toList
  let LiftCompl := ULift.{u} Compl
  let f : LiftCompl ≃ Compl := Equiv.ulift
  let sLift := sCompl ∘ f
  have hg := bijective_sum_elim_activeLinkCompl m timeOf L hL hdL time
  let s : ∀ a : active, S a.val → CubicalCell (Fin n → ℤ) (Fin n) (0 + 1) :=
    fun a σ ↦ linkEquiv (L a.val σ)
  have hgLift : Function.Bijective (Sum.elim
      (fun σ : Sigma (fun a : active ↦ S a.val) ↦
        (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell Y (Fin n) (0 + 1)))
      fun b : LiftCompl ↦ ⟨φ (sLift b).site, (sLift b).dirs⟩) := by
    convert hg.comp (Equiv.sumCongr (Equiv.refl _) f).bijective using 1
    funext z
    cases z <;> rfl
  let g := Equiv.ofBijective _ hgLift
  have hrep (b : Compl) :
      (⟨φ (sCompl b).site, (sCompl b).dirs⟩ : CubicalCell Y (Fin n) (0 + 1)) = b.val := by
    congr 1
    ext i
    change (∑ j, ((b.val.site j).val : ℤ) • Pi.single j (1 : ZMod (m j))) i = b.val.site i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
    · simp
  have hprim (a : active) (σ : S a.val) : links a.val σ ∈ Sprim ↔ primed a.val := by
    constructor
    · intro h
      obtain ⟨b, hb, hpb, υ, heq⟩ := (Finset.mem_filter.mp h).2
      have hab : b = a.val := by
        by_contra hne
        exact hdL b a.val (hb.trans a.property.symm) hne υ σ heq
      simpa only [hab] using hpb
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val, a.property, h, σ, rfl⟩
  have hnotprim (b : LiftCompl) : g (Sum.inr b) ∉ Sprim := by
    intro h
    obtain ⟨a, ha, _, σ, heq⟩ := (Finset.mem_filter.mp h).2
    exact (f b).property ⟨a, ha, σ, heq.trans (hrep (f b))⟩
  let param := fun c ↦ Sum.elim
    (fun σ : Sigma (fun a : active ↦ S a.val) ↦ 2 * t σ.1.val)
    (fun _ : LiftCompl ↦ (1 / 2 : ℝ)) (g.symm c)
  have hparam : param = fun b ↦ if b ∈ Sprim then (1 / 4 : ℝ) else 1 / 2 := by
    funext c
    obtain ⟨z, rfl⟩ := g.surjective c
    rcases z with ⟨a, σ⟩ | b
    · change Sum.elim _ _ (g.symm (g (Sum.inl ⟨a, σ⟩))) = _
      rw [g.symm_apply_apply]
      change 2 * t a.val = if links a.val σ ∈ Sprim then (1 / 4 : ℝ) else 1 / 2
      simp only [hprim, t]
      split_ifs <;> norm_num
    · change Sum.elim _ _ (g.symm (g (Sum.inr b))) = _
      rw [g.symm_apply_apply, ite_eq_right_iff.mpr (fun h ↦ (hnotprim b h).elim)]
      rfl
  let ξ := WithLp.toLp 2 fun c ↦ -(2 * Real.pi)⁻¹ *
    Sum.elim (fun σ : Sigma (fun a : active ↦ S a.val) ↦ βlocal σ.1.val σ.2)
      (fun b : LiftCompl ↦ linkRead 1 sLift (fun c ↦ β ⟨φ c.site, c.dirs⟩) b) (g.symm c)
  have hξ : ξ = WithLp.toLp 2 (fun b ↦ -(2 * Real.pi)⁻¹ * β b) := by
    ext c
    obtain ⟨z, rfl⟩ := g.surjective c
    change -(2 * Real.pi)⁻¹ * Sum.elim _ _ (g.symm (g z)) = _
    rw [g.symm_apply_apply]
    cases z <;> rfl
  have ht (a : active) : 0 < 2 * t a.val := by
    dsimp only [t]
    split_ifs <;> norm_num
  have hφ : ∀ z i, φ (z + Pi.single i 1) = φ z + torusSteps m i := by
    intro z i
    simp only [φ, map_add, Fintype.linearCombination_apply_single, one_smul]
  have key := list_prod_sliceRealisation_conj_heat_comp_twistedOp
    (e := torusSteps m) (k := 0) (α := active) (S := fun a : active ↦ S a.val)
    (S' := LiftCompl) (fun a : active ↦ emb a.val) hr φ hφ hrq s sLift hgLift
    la (List.Perm.refl _) (fun a : active ↦ 2 * t a.val) ht
    (by norm_num : (0 : ℝ) < 1 / 2) (fun a : active ↦ βlocal a.val)
    (linkRead 1 sLift fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hcompl := twistedOp_gaussianKernel_linkExtension_equiv
    (X := Y) (ι := Fin n) (S := LiftCompl) (S' := Compl)
    (k := 0 + 1) (r := r) (e := torusSteps m) (I := Finset K)
    hr φ sCompl f (by norm_num : (0 : ℝ) < 1 / 2)
    (-(2 * Real.pi)⁻¹ • linkRead 1 sCompl fun b ↦ β ⟨φ b.site, b.dirs⟩)
  with_reducible_and_instances
    convert key using 1
  · let H := Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) (Finset K))
    refine congrArg₂ (fun A B : H →L[ℂ] H ↦ A * B) ?_ hcompl
    simp only [l, List.map_map, Function.comp_def, la]
    rfl
  · with_reducible_and_instances
      refine congrArg₂ (fun (h : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) → ℂ)
          (ζ : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1))) ↦
        Lp.twistedOp volume h
          (sliceElectric (k := 0 + 1) (torusSteps m) (Finset K) hr
            (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap) ζ)
        ?_ ?_
    · funext z
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simpa only [Matrix.diagonal_apply, ite_true] using (congrFun hparam i).symm
      · simp only [Matrix.diagonal_apply, hij, ite_false]
    · exact hξ.symm

end AbelianGauge
