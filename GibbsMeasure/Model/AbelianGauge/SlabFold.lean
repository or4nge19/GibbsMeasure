/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabTrace
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.VertexIndicator
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Gram
public import GibbsMeasure.Specification.ReflectionPositivity.TraceHolder
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication

/-!
# Reflected slabs, the fold identity and the slab Hölder inequality

The **reflection of a slab** in its upper mirror reverses the time: the slices of the slab are
read backwards, and the temporal phases and the electric fields of its steps change sign
(`reflectSlabData`). On the interior variables it is the involution `reflectSlabVar`: the steps
in reverse order with the temporal potentials `a ↦ r - a` and the electric integers `k ↦ -k`, and
the interior slices in reverse order. It preserves the measure of the interior variables
(`measurePreserving_reflectSlabVar`) and carries the closed slabs between the mirrors `x` and `x'`
to the closed slabs between `x'` and `x`, with the reflected data
(`slabData_reflectSlabVar`, `isClosedSlab_reflectSlabVar_iff`).

Hence the slab operator of the reflected integrand `Θ G = (G ∘ reflect)ᴴ` is the adjoint of the
slab operator of `G` ([LP] `eq:slab-operator-rules`, the reflection rule, coordinate case:
`slabOp_reflectIntegrand`), and the fold of `G` over `2M + 2` slabs, carrying `Θ G` and `G` on
alternate slabs (`foldIntegrand`), has the partition function
`Tr (𝔖[G]⋆ 𝔖[G])^{M+1} = ‖𝔖[G]‖_{2M+2}^{2M+2}` ([LP] `eq:slab-fold-holder`, first identity:
`integral_trace_fold_eq`). With the trace Hölder inequality this gives the slab Hölder
inequality `|Z[G₀ ⋯ G_{2M+1}]|^{2M+2} ≤ ∏ᵢ |Z[fold Gᵢ]|` ([LP] `eq:slab-fold-holder`, second
identity: `norm_integral_trace_pow_le_prod_fold`).

A measure-preserving relabeling of the mirror slices and of the interior variables which carries
closed slabs to closed slabs conjugates the slab operators (`slabOp_covariant`); for the spatial
translations of the slices this is the translation rule `𝔖[τ_v G] = V_v 𝔖[G] V_v⁻¹` of
[LP] `eq:slab-operator-rules` (`slabOp_translate`). With unimodular mode phases `σ` — the
reordering signs `s_v(I)` of the relabeled fermion modes
(`ExteriorAlgebra.slabFermionMatrix_map_relabel`, `ExteriorAlgebra.relabelSign`) or a character —
the rule is `𝔖[σ (G ∘ ψ)_{π π} σ̄] = M_σ V 𝔖[G] V⁻¹ M_σ̄` (`slabOp_covariant_phase`, with the
multiplication operators `modePhaseOp`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4: `eq:slab-operator-rules`, Proposition `prop:slab-fold-holder`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-! ### The reflection of a slab -/

section Reflection

variable {Y : Type*} [AddCommGroup Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

variable (r) in
/-- **The reflection of the variables of a step**: `(a, k) ↦ (r - a, -k)`. -/
def reflectStep (u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) :
    (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) :=
  (fun v ↦ r - u.1 v, -u.2)

/-- **The step variables of a slab**: the temporal potentials and electric integers of its
steps. -/
def stepVars (w : SlabVar e' r L) :
    Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) :=
  Fin.cons w.1 fun l ↦ (w.2 l).2

/-- **The reflection of the interior variables of a slab**: the steps in reverse order, reflected
(`reflectStep`), and the interior slices in reverse order. -/
def reflectSlabVar (w : SlabVar e' r L) : SlabVar e' r L :=
  (reflectStep r (stepVars w (Fin.last L)),
    fun l ↦ ((w.2 l.rev).1, reflectStep r (stepVars w l.rev.castSucc)))

/-- **The reflection of the data of a slab**: the slices backwards, the temporal phases and the
electric fields of the steps backwards and with the opposite sign. -/
def reflectSlabData (D : SlabData e' r L) : SlabData e' r L :=
  (fun m ↦ D.1 m.rev, fun l ↦ -D.2.1 l.rev, fun l ↦ -D.2.2 l.rev)

omit [AddCommGroup Y] in
theorem reflectStep_reflectStep
    (u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) :
    reflectStep r (reflectStep r u) = u := by
  simp [reflectStep]

theorem stepVars_zero (w : SlabVar e' r L) : stepVars w 0 = w.1 :=
  rfl

theorem stepVars_succ (w : SlabVar e' r L) (l : Fin L) : stepVars w l.succ = (w.2 l).2 :=
  rfl

theorem snd_slabPath (x : Configuration e' r 1) (w : SlabVar e' r L) (l : Fin (L + 1)) :
    (slabPath x w l).2 = stepVars w l := by
  induction l using Fin.cases with
  | zero => rfl
  | succ l => rfl

theorem fst_slabPath (x x' : Configuration e' r 1) (w : SlabVar e' r L) (l : Fin (L + 1)) :
    (slabPath x w l).1 = slabSlices x w x' l.castSucc := by
  simp [slabSlices]

theorem stepVars_reflectSlabVar (w : SlabVar e' r L) (l : Fin (L + 1)) :
    stepVars (reflectSlabVar w) l = reflectStep r (stepVars w l.rev) := by
  induction l using Fin.cases with
  | zero => simp [stepVars_zero, reflectSlabVar]
  | succ l => simp [stepVars_succ, reflectSlabVar, Fin.rev_succ]

theorem reflectSlabVar_reflectSlabVar (w : SlabVar e' r L) :
    reflectSlabVar (reflectSlabVar w) = w := by
  obtain ⟨w₁, w₂⟩ := w
  refine Prod.ext ?_ (funext fun l ↦ Prod.ext ?_ ?_)
  · change reflectStep r (stepVars (reflectSlabVar (w₁, w₂)) (Fin.last L)) = w₁
    rw [stepVars_reflectSlabVar, Fin.rev_last, reflectStep_reflectStep]
    rfl
  · simp [reflectSlabVar]
  · change reflectStep r (stepVars (reflectSlabVar (w₁, w₂)) l.rev.castSucc) = (w₂ l).2
    rw [stepVars_reflectSlabVar, Fin.rev_castSucc, Fin.rev_rev, reflectStep_reflectStep]
    rfl

/-- **The slices of the reflected slab** are the slices of the slab read backwards. -/
theorem slabSlices_reflectSlabVar (x x' : Configuration e' r 1) (w : SlabVar e' r L)
    (m : Fin (L + 2)) :
    slabSlices x' (reflectSlabVar w) x m = slabSlices x w x' m.rev := by
  induction m using Fin.lastCases with
  | last => simp [slabSlices, slabPath]
  | cast l =>
    induction l using Fin.cases with
    | zero => simp [slabSlices, slabPath]
    | succ l =>
      rw [Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc]
      simp only [slabSlices, Fin.snoc_castSucc, slabPath, Fin.cons_succ, reflectSlabVar]

theorem isStep_reflect_iff (s s' : Configuration e' r 1) (k : CubicalCell Y (Fin n) 1 → ℤ) :
    IsStep e' r s' s (-k) ↔ IsStep e' r s s' k := by
  simp only [IsStep, map_neg]
  rw [← neg_sub, neg_inj]

/-- **The reflected slab is closed if and only if the slab is.** -/
theorem isClosedSlab_reflectSlabVar_iff (x x' : Configuration e' r 1) (w : SlabVar e' r L) :
    IsClosedSlab e' r x' (reflectSlabVar w) x ↔ IsClosedSlab e' r x w x' := by
  have key : ∀ l : Fin (L + 1), IsStep e' r (slabSlices x' (reflectSlabVar w) x l.castSucc)
      (slabSlices x' (reflectSlabVar w) x l.succ) (slabPath x' (reflectSlabVar w) l).2.2 ↔
      IsStep e' r (slabSlices x w x' l.rev.castSucc) (slabSlices x w x' l.rev.succ)
        (slabPath x w l.rev).2.2 := fun l ↦ by
    rw [slabSlices_reflectSlabVar, slabSlices_reflectSlabVar, snd_slabPath, snd_slabPath,
      stepVars_reflectSlabVar, Fin.rev_castSucc, Fin.rev_succ]
    exact isStep_reflect_iff _ _ _
  constructor
  · intro h l
    have := (key l.rev).1 (h l.rev)
    rwa [Fin.rev_rev] at this
  · intro h l
    exact (key l).2 (h l.rev)

/-- **The data of the reflected slab** are the reflected data of the slab. -/
theorem slabData_reflectSlabVar (x x' : Configuration e' r 1) (w : SlabVar e' r L) :
    slabData x' (reflectSlabVar w) x = reflectSlabData (slabData x w x') := by
  refine Prod.ext (funext fun m ↦ slabSlices_reflectSlabVar x x' w m)
    (Prod.ext (funext fun l ↦ funext fun v ↦ ?_) (funext fun l ↦ ?_))
  · change ((slabPath x' (reflectSlabVar w) l).2.1 v : AddCircle r) =
      -((slabPath x w l.rev).2.1 v : AddCircle r)
    rw [snd_slabPath, snd_slabPath, stepVars_reflectSlabVar]
    simp only [reflectStep, QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
  · change stepField e' r (slabSlices x' (reflectSlabVar w) x l.castSucc)
        (slabSlices x' (reflectSlabVar w) x l.succ) (slabPath x' (reflectSlabVar w) l).2.1
        (slabPath x' (reflectSlabVar w) l).2.2 =
      -stepField e' r (slabSlices x w x' l.rev.castSucc) (slabSlices x w x' l.rev.succ)
        (slabPath x w l.rev).2.1 (slabPath x w l.rev).2.2
    rw [slabSlices_reflectSlabVar, slabSlices_reflectSlabVar, snd_slabPath, snd_slabPath,
      stepVars_reflectSlabVar, Fin.rev_castSucc, Fin.rev_succ]
    have hd : coboundary e' 0 (fun v ↦ r - (stepVars w l.rev).1 v) =
        -coboundary e' 0 (stepVars w l.rev).1 := by
      have h : (fun v ↦ r - (stepVars w l.rev).1 v) = (fun _ ↦ r) - (stepVars w l.rev).1 := rfl
      rw [h, map_sub, coboundary_zero_const, zero_sub]
    funext b
    simp only [stepField, reflectStep, Pi.neg_apply, Int.cast_neg]
    rw [hd, Pi.neg_apply]
    ring

end Reflection

/-! ### The reflection preserves the measure of the interior variables -/

section Measure

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

/-- `a ↦ r - a` preserves Lebesgue measure on `[0, r)`. -/
theorem measurePreserving_sub_boxMeasure₁ (r : ℝ) :
    MeasurePreserving (fun a : ℝ ↦ r - a) (boxMeasure₁ r) (boxMeasure₁ r) := by
  have h := (Measure.measurePreserving_sub_left volume r).restrict_preimage
    (measurableSet_Ico (a := (0 : ℝ)) (b := r))
  have hpre : (fun a : ℝ ↦ r - a) ⁻¹' Ico 0 r = Ioc 0 r := by
    ext a
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact h

/-- Negation preserves counting measure. -/
theorem measurePreserving_neg_count {α : Type*} [AddGroup α] [MeasurableSpace α]
    [MeasurableNeg α] :
    MeasurePreserving (fun k : α ↦ -k) Measure.count Measure.count := by
  have hm : Measurable fun k : α ↦ -k := measurable_neg
  have hle := neg_injective.map_count_le hm
  refine ⟨hm, le_antisymm hle ?_⟩
  calc (Measure.count : Measure α) = (Measure.count.map fun k : α ↦ -k).map fun k ↦ -k := by
        rw [Measure.map_map hm hm]
        simp
    _ ≤ Measure.count.map fun k : α ↦ -k := Measure.map_mono hle hm

variable (Y n r) in
/-- The measure of the variables of a step: Lebesgue measure on `[0, r)^{Y⁰}` and counting
measure on the electric integers. -/
noncomputable abbrev stepMeasure :
    Measure ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) :=
  (Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count

omit [AddCommGroup Y] in
theorem measurePreserving_reflectStep :
    MeasurePreserving (reflectStep (Y := Y) (n := n) r) (stepMeasure Y n r) (stepMeasure Y n r) :=
  (measurePreserving_pi (fun _ ↦ boxMeasure₁ r) (fun _ ↦ boxMeasure₁ r)
    fun _ ↦ measurePreserving_sub_boxMeasure₁ r).prod measurePreserving_neg_count

variable (e' r L) in
/-- **The interior variables of a slab split into its step variables and its interior
slices** (`slabVarSplit_apply`). -/
def slabVarSplit : SlabVar e' r L ≃ᵐ
    (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ×
      (Fin L → Configuration e' r 1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)).trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ (CubicalCell Y (Fin n) 0 → ℝ) ×
          (CubicalCell Y (Fin n) 1 → ℤ)) 0).symm.prodCongr (MeasurableEquiv.refl _))))

omit [Fintype Y] in
theorem slabVarSplit_apply (w : SlabVar e' r L) :
    slabVarSplit e' r L w = (stepVars w, fun l ↦ (w.2 l).1) := by
  obtain ⟨w₁, w₂⟩ := w
  refine Prod.ext (funext fun l ↦ ?_) rfl
  induction l using Fin.cases with
  | zero => simp [slabVarSplit, stepVars, MeasurableEquiv.piFinSuccAbove]; rfl
  | succ l => simp [slabVarSplit, stepVars, MeasurableEquiv.piFinSuccAbove]; rfl

theorem measurePreserving_slabVarSplit (hr : 0 < r) :
    MeasurePreserving (slabVarSplit e' r L) (slabMeasure e' r L)
      ((Measure.pi fun _ ↦ stepMeasure Y n r).prod
        (Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1)))) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hs : SigmaFinite (stepMeasure Y n r) := inferInstance
  have h1 := (MeasurePreserving.id (stepMeasure Y n r)).prod
    (measurePreserving_arrowProdEquivProdArrow (Configuration e' r 1)
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) (Fin L)
      (fun _ ↦ volume) (fun _ ↦ stepMeasure Y n r))
  have h2 := (MeasurePreserving.id (stepMeasure Y n r)).prod
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin L ↦
      (volume : Measure (Configuration e' r 1))) (ν := Measure.pi fun _ : Fin L ↦
        stepMeasure Y n r))
  have h3 := (measurePreserving_prodAssoc (stepMeasure Y n r)
    (Measure.pi fun _ : Fin L ↦ stepMeasure Y n r)
    (Measure.pi fun _ : Fin L ↦ (volume : Measure (Configuration e' r 1)))).symm
  have h4 := (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ stepMeasure Y n r)
    0).symm.prod (MeasurePreserving.id (Measure.pi fun _ : Fin L ↦
      (volume : Measure (Configuration e' r 1))))
  exact h4.comp (h3.comp (h2.comp h1))

/-- Reversing the factors of a power of a measure preserves it. -/
theorem measurePreserving_comp_rev {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (N : ℕ) :
    MeasurePreserving (fun f : Fin N → α ↦ fun l : Fin N ↦ f l.rev) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) Fin.revPerm
  convert h using 1
  funext f l
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp [Fin.revPerm]

omit [Fintype Y] in
theorem reflectSlabVar_eq_comp :
    (reflectSlabVar (e' := e') (r := r) (L := L)) = (slabVarSplit e' r L).symm ∘
      (Prod.map ((fun a i ↦ reflectStep r (a i)) ∘ fun f l ↦ f (Fin.rev l)) fun f l ↦ f l.rev) ∘
        slabVarSplit e' r L := by
  funext w
  refine ((slabVarSplit e' r L).symm_apply_eq.2 ?_).symm
  rw [Function.comp_apply, slabVarSplit_apply, slabVarSplit_apply]
  exact Prod.ext (funext fun l ↦ (stepVars_reflectSlabVar w l).symm) rfl

omit [Fintype Y] in
theorem measurable_reflectSlabVar [Finite Y] :
    Measurable (reflectSlabVar (e' := e') (r := r) (L := L)) := by
  have := Fintype.ofFinite Y
  rw [reflectSlabVar_eq_comp]
  have hstep : Measurable (reflectStep (Y := Y) (n := n) r) := by
    unfold reflectStep
    fun_prop
  refine (slabVarSplit e' r L).symm.measurable.comp (Measurable.comp ?_
    (slabVarSplit e' r L).measurable)
  exact Measurable.prodMap ((Measurable.of_eval fun i ↦ hstep.comp
    (measurable_pi_apply i)).comp (Measurable.of_eval fun l : Fin (L + 1) ↦
      measurable_pi_apply l.rev))
    (Measurable.of_eval fun l : Fin L ↦ measurable_pi_apply l.rev)

variable (e' r L) in
/-- **The reflection of the interior variables of a slab** as a measurable involution. -/
def reflectSlabVarEquiv : SlabVar e' r L ≃ᵐ SlabVar e' r L where
  toFun := reflectSlabVar
  invFun := reflectSlabVar
  left_inv := reflectSlabVar_reflectSlabVar
  right_inv := reflectSlabVar_reflectSlabVar
  measurable_toFun := measurable_reflectSlabVar
  measurable_invFun := measurable_reflectSlabVar

/-- **The reflection preserves the measure of the interior variables of a slab.** -/
theorem measurePreserving_reflectSlabVar (hr : 0 < r) :
    MeasurePreserving (reflectSlabVar (e' := e') (r := r) (L := L)) (slabMeasure e' r L)
      (slabMeasure e' r L) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hs : SigmaFinite (stepMeasure Y n r) := inferInstance
  have hE := measurePreserving_slabVarSplit (e' := e') (L := L) hr
  have hR := ((measurePreserving_pi (fun _ : Fin (L + 1) ↦ stepMeasure Y n r)
    (fun _ ↦ stepMeasure Y n r) fun _ ↦ measurePreserving_reflectStep).comp
      (measurePreserving_comp_rev (μ := stepMeasure Y n r) (L + 1))).prod
    (measurePreserving_comp_rev (μ := (volume : Measure (Configuration e' r 1))) L)
  rw [reflectSlabVar_eq_comp]
  exact hE.symm.comp (hR.comp hE)

end Measure

/-! ### The reflection rule -/

section Rule

open scoped ComplexConjugate

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}
  {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The reflected slab integrand** `Θ G = (G ∘ reflect)ᴴ`: the integrand at the reflected data,
conjugate transposed (the reflection exchanges the two mirrors and conjugates the coefficients). -/
def reflectIntegrand (G : SlabData e' r L → Matrix J J ℂ) : SlabData e' r L → Matrix J J ℂ :=
  fun D ↦ (G (reflectSlabData D)).conjTranspose

omit [Fintype Y] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_reflectSlabData :
    Measurable (reflectSlabData (e' := e') (r := r) (L := L)) := by
  unfold reflectSlabData
  refine (Measurable.of_eval fun m ↦ (measurable_pi_apply m.rev).comp measurable_fst).prodMk
    ((Measurable.of_eval fun l ↦ ((measurable_pi_apply l.rev).comp measurable_snd.fst).neg).prodMk
      (Measurable.of_eval fun l ↦ ((measurable_pi_apply l.rev).comp measurable_snd.snd).neg))

omit [Fintype Y] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_reflectIntegrand {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j) (i j : J) :
    Measurable fun D ↦ reflectIntegrand G D i j :=
  Complex.continuous_conj.measurable.comp ((hG j i).comp measurable_reflectSlabData)

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **The slab kernel of the reflected integrand is the adjoint kernel**:
`𝔖[Θ G]((x', I'), (x, I)) = conj 𝔖[G]((x, I), (x', I'))`. -/
theorem slabKernel_reflectIntegrand (hr : 0 < r) (G : SlabData e' r L → Matrix J J ℂ)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabKernel (reflectIntegrand G) p = conj (slabKernel G (p.2, p.1)) := by
  have h := (measurePreserving_reflectSlabVar (e' := e') (L := L) hr).integral_comp
    (reflectSlabVarEquiv e' r L).measurableEmbedding (fun w ↦
      {w | IsClosedSlab e' r p.1.1 w p.2.1}.indicator
        (fun w ↦ G (slabData p.1.1 w p.2.1) p.2.2 p.1.2) w)
  rw [slabKernel, slabKernel]
  dsimp only
  rw [← h, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  by_cases hw : IsClosedSlab e' r p.2.1 w p.1.1
  · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_mem (show reflectSlabVar w ∈ {w | IsClosedSlab e' r p.1.1 w p.2.1} from
        (isClosedSlab_reflectSlabVar_iff _ _ _).2 hw), slabData_reflectSlabVar]
    simp [reflectIntegrand, Matrix.conjTranspose_apply]
  · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_notMem (show reflectSlabVar w ∉ {w | IsClosedSlab e' r p.1.1 w p.2.1} from
        fun h ↦ hw ((isClosedSlab_reflectSlabVar_iff _ _ _).1 h)), map_zero]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **The absolute slab kernel of the reflected integrand** is the swapped absolute kernel. -/
theorem slabAbsKernel_reflectIntegrand (hr : 0 < r) (G : SlabData e' r L → Matrix J J ℂ)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel (reflectIntegrand G) p = slabAbsKernel G (p.2, p.1) := by
  have h := (measurePreserving_reflectSlabVar (e' := e') (L := L) hr).lintegral_comp_emb
    (reflectSlabVarEquiv e' r L).measurableEmbedding (fun w ↦
      {w | IsClosedSlab e' r p.1.1 w p.2.1}.indicator
        (fun w ↦ ‖G (slabData p.1.1 w p.2.1) p.2.2 p.1.2‖ₑ) w)
  rw [slabAbsKernel, slabAbsKernel]
  dsimp only
  rw [← h]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : IsClosedSlab e' r p.2.1 w p.1.1
  · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_mem (show reflectSlabVar w ∈ {w | IsClosedSlab e' r p.1.1 w p.2.1} from
        (isClosedSlab_reflectSlabVar_iff _ _ _).2 hw), slabData_reflectSlabVar]
    simp [reflectIntegrand, Matrix.conjTranspose_apply]
  · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_notMem (show reflectSlabVar w ∉ {w | IsClosedSlab e' r p.1.1 w p.2.1} from
        fun h ↦ hw ((isClosedSlab_reflectSlabVar_iff _ _ _).1 h))]

/-- The square-integrability of the absolute kernel passes to the reflected integrand. -/
theorem lintegral_slabAbsKernel_reflectIntegrand_sq [Finite J] (hr : 0 < r)
    (G : SlabData e' r L → Matrix J J ℂ) :
    ∫⁻ p, slabAbsKernel (reflectIntegrand G) p ^ 2
        ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) =
      ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  simp only [slabAbsKernel_reflectIntegrand hr]
  exact (Measure.measurePreserving_swap (μ := sliceMeasure e' r 1 J)
    (ν := sliceMeasure e' r 1 J)).lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun p ↦ slabAbsKernel G p ^ 2)

/-- **The reflection rule** ([LP] `eq:slab-operator-rules`, coordinate case):
`𝔖[Θ G] = 𝔖[G]⋆`. -/
theorem slabOp_reflectIntegrand [Finite J] (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ∞) :
    slabOp (reflectIntegrand G) = ContinuousLinearMap.adjoint (slabOp G) := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  have h2' : ∫⁻ p, slabAbsKernel (reflectIntegrand G) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞ := by
    rwa [lintegral_slabAbsKernel_reflectIntegrand_sq hr]
  have hS := hasL2Kernel_slabOp hr (measurable_reflectIntegrand hG) h2'
  have hk : slabKernel (reflectIntegrand G) = fun p ↦ conj (slabKernel G (p.2, p.1)) :=
    funext (slabKernel_reflectIntegrand hr G)
  rw [hk] at hS
  exact HasL2Kernel.eq_adjoint (hasL2Kernel_slabOp hr hG h2) hS (memLp_slabKernel hr hG h2)

end Rule

/-! ### Products in pairs -/

/-- **An ordered product of `2M + 2` factors in consecutive pairs.** -/
theorem list_prod_ofFn_pairs {α : Type*} [Monoid α] :
    ∀ (M : ℕ) (f : Fin (2 * M + 2) → α), (List.ofFn f).prod =
      (List.ofFn fun j : Fin (M + 1) ↦ f ⟨2 * j, by omega⟩ * f ⟨2 * j + 1, by omega⟩).prod
  | 0, f => by simp [List.ofFn_succ]
  | M + 1, f => by
    have ih := list_prod_ofFn_pairs M fun i ↦ f i.succ.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (n := M + 1), List.prod_cons,
      List.prod_cons, List.prod_cons, ← mul_assoc]
    exact congrArg (f 0 * f 1 * ·) ih

/-- **An alternating product** `a b a b ⋯ a b` of `2M + 2` factors is `(a b)^(M + 1)`. -/
theorem list_prod_ofFn_alternate {α : Type*} [Monoid α] (a b : α) (M : ℕ) :
    (List.ofFn fun j : Fin (2 * M + 2) ↦ if (j : ℕ) % 2 = 0 then a else b).prod =
      (a * b) ^ (M + 1) := by
  rw [list_prod_ofFn_pairs]
  have h : ∀ j : Fin (M + 1), (if (2 * (j : ℕ)) % 2 = 0 then a else b) *
      (if (2 * (j : ℕ) + 1) % 2 = 0 then a else b) = a * b := fun j ↦ by
    rw [ite_eq_left (by omega : (2 * (j : ℕ)) % 2 = 0),
      ite_eq_right (by omega : ¬(2 * (j : ℕ) + 1) % 2 = 0)]
  simp only [h, List.ofFn_const, List.prod_replicate]

/-! ### The fold identity and the slab Hölder inequality -/

section Fold

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {L M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The fold of a slab integrand** over `2M + 2` slabs: the reflected integrand `Θ G` on the
even slabs and `G` on the odd slabs ([LP] `prop:slab-fold-holder`). -/
def foldIntegrand (G : SlabData e' r L → Matrix J J ℂ) (j : Fin (2 * M + 2)) :
    SlabData e' r L → Matrix J J ℂ :=
  if (j : ℕ) % 2 = 0 then reflectIntegrand G else G

omit [Fintype Y] [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_foldIntegrand {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j) (j : Fin (2 * M + 2)) (i i' : J) :
    Measurable fun D ↦ foldIntegrand G j D i i' := by
  unfold foldIntegrand
  split_ifs
  · exact measurable_reflectIntegrand hG i i'
  · exact hG i i'

omit [Fintype J] [DecidableEq J] in
theorem lintegral_slabAbsKernel_foldIntegrand_sq [Finite J] (hr : 0 < r)
    (G : SlabData e' r L → Matrix J J ℂ) (j : Fin (2 * M + 2)) :
    ∫⁻ p, slabAbsKernel (foldIntegrand G j) p ^ 2
        ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) =
      ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) := by
  unfold foldIntegrand
  split_ifs
  · exact lintegral_slabAbsKernel_reflectIntegrand_sq hr G
  · rfl

omit [Fintype T] [Fintype J] [DecidableEq J] in
/-- **The slab operators of a fold**: `𝔖[Θ G] 𝔖[G] ⋯ 𝔖[Θ G] 𝔖[G] = (𝔖[G]⋆ 𝔖[G])^{M+1}`. -/
theorem list_prod_ofFn_slabOp_foldIntegrand [Finite J] (hr : 0 < r)
    {G : SlabData e' r L → Matrix J J ℂ} (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ∞) :
    (List.ofFn fun j : Fin (2 * M + 2) ↦ slabOp (foldIntegrand G j)).prod =
      (ContinuousLinearMap.adjoint (slabOp G) ∘L slabOp G) ^ (M + 1) := by
  have hops : (fun j : Fin (2 * M + 2) ↦ slabOp (foldIntegrand G j)) = fun j : Fin (2 * M + 2) ↦
      if (j : ℕ) % 2 = 0 then ContinuousLinearMap.adjoint (slabOp G) else slabOp G := by
    funext j
    unfold foldIntegrand
    split_ifs
    · exact slabOp_reflectIntegrand hr hG h2
    · rfl
  refine (congrArg (fun f : Fin (2 * M + 2) → _ ↦ (List.ofFn f).prod) hops).trans ?_
  exact (list_prod_ofFn_alternate _ _ M).trans
    (congrArg (· ^ (M + 1)) (ContinuousLinearMap.mul_def _ _))

/-- **The fold identity** ([LP] `eq:slab-fold-holder`, first identity, coordinate case): the
partition function of the fold of `G` over `2M + 2` slabs is `Tr (𝔖[G]⋆ 𝔖[G])^{M+1}`, i.e.
`‖𝔖[G]‖_{2M+2}^{2M+2}`. -/
theorem integral_trace_fold_eq (hr : 0 < r) {e : Fin (2 * M + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (2 * M + 2) j, Fin.last L) + τ = e (j, 0))
    {G : SlabData e' r L → Matrix J J ℂ} (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ∞)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 J))) :
    ∫ c, Matrix.trace (List.ofFn fun j ↦
        foldIntegrand G j (restrictSlab τ e' r e j (sliceData τ e' r c))).prod =
      ∑' k, ⟪b k, ((ContinuousLinearMap.adjoint (slabOp G) ∘L slabOp G) ^ (M + 1)) (b k)⟫_ℂ := by
  have h2' : ∀ j : Fin (2 * M + 2), ∫⁻ p, slabAbsKernel (foldIntegrand G j) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞ := fun j ↦ by
    rw [lintegral_slabAbsKernel_foldIntegrand_sq hr]
    exact h2
  have htr := integral_trace_eq_tsum_inner_slabOp (m := 2 * M) (G := foldIntegrand G) hr he₁ he₂
    (measurable_foldIntegrand hG) h2' b
  refine htr.trans ?_
  exact congrArg (fun X ↦ ∑' k, ⟪b k, X (b k)⟫_ℂ)
    (list_prod_ofFn_slabOp_foldIntegrand hr hG h2)

/-- **The slab Hölder inequality** ([LP] `eq:slab-fold-holder`, second identity, coordinate case):
for slab integrands `G₀, …, G_{2M+1}` with square-integrable absolute kernels,
`|Z[G₀ ⋯ G_{2M+1}]|^{2M+2} ≤ ∏ᵢ |Z[fold Gᵢ]|`: the slab trace formula
(`integral_trace_eq_tsum_inner_slabOp`), the trace Hölder inequality
(`ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_comp_pow_le`) and the fold
identity (`integral_trace_fold_eq`). -/
theorem norm_integral_trace_pow_le_prod_fold (hr : 0 < r)
    {e : Fin (2 * M + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (2 * M + 2) j, Fin.last L) + τ = e (j, 0))
    {G : Fin (2 * M + 2) → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i')
    (h2 : ∀ j, ∫⁻ p, slabAbsKernel (G j) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) :
    ‖∫ c, Matrix.trace (List.ofFn fun j ↦
        G j (restrictSlab τ e' r e j (sliceData τ e' r c))).prod‖ ^ (2 * (M + 1)) ≤
      ∏ i, ‖∫ c, Matrix.trace (List.ofFn fun j ↦
        foldIntegrand (G i) j (restrictSlab τ e' r e j (sliceData τ e' r c))).prod‖ := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  obtain ⟨v, hv, hb⟩ := exists_countable_hilbertBasis_slice (e := e') (k := 1) (I := J) hr
  obtain ⟨b⟩ := hb
  have htr := integral_trace_eq_tsum_inner_slabOp (m := 2 * M) (G := G) hr he₁ he₂ hG h2 b
  have hfold := fun i ↦ integral_trace_fold_eq hr he₁ he₂ (hG i) (h2 i) b
  obtain ⟨F, hF⟩ : ∃ F : Fin (2 * M + 2) → ℝ, F = fun i ↦ ‖∑' k, ⟪b k,
      ((ContinuousLinearMap.adjoint (slabOp (G i)) ∘L slabOp (G i)) ^ (M + 1)) (b k)⟫_ℂ‖ :=
    ⟨_, rfl⟩
  have hR : (∏ i, ‖∫ c, Matrix.trace (List.ofFn fun j ↦
      foldIntegrand (G i) j (restrictSlab τ e' r e j (sliceData τ e' r c))).prod‖) = ∏ i, F i :=
    Finset.prod_congr rfl fun i _ ↦ (congrArg norm (hfold i)).trans (congrFun hF i).symm
  have hHS : ∀ i, ∑' k, ‖slabOp (G i) (b k)‖ₑ ^ 2 ≠ ∞ := fun i ↦
    tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_slabOp hr (hG i) (h2 i))
      (memLp_slabKernel hr (hG i) (h2 i)) b
  have key := ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_comp_pow_le b b 1
    (M + 1) (fun j ↦ slabOp (G ⟨2 * j + 1, by omega⟩)) (fun j ↦ slabOp (G ⟨2 * j, by omega⟩))
    (fun j ↦ hHS _) (fun j ↦ hHS _)
  have hprod : (List.ofFn fun j ↦ slabOp (G j)).prod =
      ((1 : unitary (Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J))) :
        Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J)) *
        (List.ofFn fun j : Fin (M + 1) ↦ slabOp (G ⟨2 * j, by omega⟩) ∘L
          slabOp (G ⟨2 * j + 1, by omega⟩)).prod := by
    rw [OneMemClass.coe_one, one_mul]
    exact (list_prod_ofFn_pairs M fun j ↦ slabOp (G j)).trans (congrArg List.prod
      (congrArg List.ofFn (funext fun j ↦ ContinuousLinearMap.mul_def _ _)))
  have hpairs : ∏ i, F i = ∏ j : Fin (M + 1), F ⟨2 * j + 1, by omega⟩ * F ⟨2 * j, by omega⟩ := by
    rw [← List.prod_ofFn, ← List.prod_ofFn, list_prod_ofFn_pairs M F]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ mul_comm _ _))
  rw [hR, hpairs, congrArg norm htr, congrArg (fun X ↦ ‖∑' k, ⟪b k, X (b k)⟫_ℂ‖) hprod]
  refine key.trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_))
  rw [hF]

end Fold

/-! ### Covariance: the translation rule -/

section Covariance

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}
  {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Counting measure is invariant under every measurable equivalence. -/
theorem measurePreserving_count_measurableEquiv {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (g : α ≃ᵐ α) :
    MeasurePreserving g Measure.count Measure.count := by
  have hle : ∀ h : α ≃ᵐ α, (Measure.count : Measure α).map h ≤ Measure.count := fun h ↦
    h.injective.map_count_le h.measurable
  refine ⟨g.measurable, le_antisymm (hle g) ?_⟩
  calc (Measure.count : Measure α) = (Measure.count.map g.symm).map g := by
        rw [Measure.map_map g.measurable g.symm.measurable, g.self_comp_symm, Measure.map_id]
    _ ≤ Measure.count.map g := Measure.map_mono (hle g.symm) g.measurable

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **Covariance of the slab kernel**: if a measure-preserving relabeling `Φ` of the interior
variables and a relabeling `φ` of the mirror slices carry the closed slabs to the closed slabs,
with the slab data transformed by `ψ`, then the slab kernel of `G ∘ ψ` with the modes relabeled by
`π` is the relabeled slab kernel of `G`. -/
theorem slabKernel_covariant (φ : Configuration e' r 1 → Configuration e' r 1)
    (Φ : SlabVar e' r L ≃ᵐ SlabVar e' r L) (hΦ : MeasurePreserving Φ (slabMeasure e' r L)
      (slabMeasure e' r L)) (ψ : SlabData e' r L → SlabData e' r L)
    (hcl : ∀ x w x', IsClosedSlab e' r (φ x) (Φ w) (φ x') ↔ IsClosedSlab e' r x w x')
    (hdata : ∀ x w x', slabData (φ x) (Φ w) (φ x') = ψ (slabData x w x')) (π : J → J)
    (G : SlabData e' r L → Matrix J J ℂ)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabKernel (fun D ↦ (G (ψ D)).submatrix π π) p =
      slabKernel G ((φ p.1.1, π p.1.2), (φ p.2.1, π p.2.2)) := by
  rw [slabKernel, slabKernel]
  conv_rhs => rw [← hΦ.integral_comp Φ.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  by_cases hw : IsClosedSlab e' r p.2.1 w p.1.1
  · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_mem (show Φ w ∈ {w | IsClosedSlab e' r (φ p.2.1) w (φ p.1.1)} from
        (hcl _ _ _).2 hw), hdata]
    rfl
  · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_notMem (show Φ w ∉ {w | IsClosedSlab e' r (φ p.2.1) w (φ p.1.1)} from
        fun h ↦ hw ((hcl _ _ _).1 h))]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The absolute slab kernel transforms in the same way. -/
theorem slabAbsKernel_covariant (φ : Configuration e' r 1 → Configuration e' r 1)
    (Φ : SlabVar e' r L ≃ᵐ SlabVar e' r L) (hΦ : MeasurePreserving Φ (slabMeasure e' r L)
      (slabMeasure e' r L)) (ψ : SlabData e' r L → SlabData e' r L)
    (hcl : ∀ x w x', IsClosedSlab e' r (φ x) (Φ w) (φ x') ↔ IsClosedSlab e' r x w x')
    (hdata : ∀ x w x', slabData (φ x) (Φ w) (φ x') = ψ (slabData x w x')) (π : J → J)
    (G : SlabData e' r L → Matrix J J ℂ)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel (fun D ↦ (G (ψ D)).submatrix π π) p =
      slabAbsKernel G ((φ p.1.1, π p.1.2), (φ p.2.1, π p.2.2)) := by
  rw [slabAbsKernel, slabAbsKernel]
  conv_rhs => rw [← hΦ.lintegral_comp_emb Φ.measurableEmbedding]
  refine lintegral_congr fun w ↦ ?_
  dsimp only
  by_cases hw : IsClosedSlab e' r p.2.1 w p.1.1
  · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_mem (show Φ w ∈ {w | IsClosedSlab e' r (φ p.2.1) w (φ p.1.1)} from
        (hcl _ _ _).2 hw), hdata]
    rfl
  · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r p.2.1 w p.1.1} from hw),
      indicator_of_notMem (show Φ w ∉ {w | IsClosedSlab e' r (φ p.2.1) w (φ p.1.1)} from
        fun h ↦ hw ((hcl _ _ _).1 h))]

/-- A permutation of a finite measurable space with measurable singletons is measurable. -/
def measurableEquivOfFinite [Finite J] (π : J ≃ J) : J ≃ᵐ J where
  toEquiv := π
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- **The relabeling of the mirror space** `(x, I) ↦ (φ x, π I)`. -/
def mirrorEquiv [Finite J] (φ : Configuration e' r 1 ≃ᵐ Configuration e' r 1) (π : J ≃ J) :
    Configuration e' r 1 × J ≃ᵐ Configuration e' r 1 × J :=
  φ.prodCongr (measurableEquivOfFinite π)

theorem measurePreserving_mirrorEquiv [Finite J] (hr : 0 < r)
    (φ : Configuration e' r 1 ≃ᵐ Configuration e' r 1) (hφ : MeasurePreserving φ volume volume)
    (π : J ≃ J) :
    MeasurePreserving (mirrorEquiv φ π) (sliceMeasure e' r 1 J) (sliceMeasure e' r 1 J) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  exact hφ.prod (measurePreserving_count_measurableEquiv (measurableEquivOfFinite π))

/-- **The translation rule** ([LP] `eq:slab-operator-rules`, coordinate case, in the form of a
general covariance): if a measure-preserving relabeling `φ` of the slices and `Φ` of the interior
variables carry the closed slabs to the closed slabs with the slab data transformed by `ψ`, then
`𝔖[(G ∘ ψ)_{π π}] = V 𝔖[G] V⁻¹`, `V f = f ∘ (φ × π)` the unitary relabeling of the mirror space. -/
theorem slabOp_covariant [Finite J] (hr : 0 < r)
    (φ : Configuration e' r 1 ≃ᵐ Configuration e' r 1) (hφ : MeasurePreserving φ volume volume)
    (Φ : SlabVar e' r L ≃ᵐ SlabVar e' r L) (hΦ : MeasurePreserving Φ (slabMeasure e' r L)
      (slabMeasure e' r L)) {ψ : SlabData e' r L → SlabData e' r L} (hψ : Measurable ψ)
    (hcl : ∀ x w x', IsClosedSlab e' r (φ x) (Φ w) (φ x') ↔ IsClosedSlab e' r x w x')
    (hdata : ∀ x w x', slabData (φ x) (Φ w) (φ x') = ψ (slabData x w x')) (π : J ≃ J)
    {G : SlabData e' r L → Matrix J J ℂ} (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ⊤) :
    slabOp (fun D ↦ (G (ψ D)).submatrix π π) =
      (Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv φ π)
        (measurePreserving_mirrorEquiv hr φ hφ π)).toContinuousLinearMap ∘L slabOp G ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv φ π).symm
        (measurePreserving_mirrorEquiv hr φ hφ π).symm).toContinuousLinearMap := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  have hg := measurePreserving_mirrorEquiv hr φ hφ π
  have hG' : ∀ i j, Measurable fun D ↦ (G (ψ D)).submatrix π π i j := fun i j ↦
    (hG (π i) (π j)).comp hψ
  have h2' : ∫⁻ p, slabAbsKernel (fun D ↦ (G (ψ D)).submatrix π π) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
    simp only [slabAbsKernel_covariant φ Φ hΦ ψ hcl hdata π G]
    have h := (hg.prod hg).lintegral_comp_emb
      ((mirrorEquiv φ π).prodCongr (mirrorEquiv φ π)).measurableEmbedding
      (fun p ↦ slabAbsKernel G p ^ 2)
    change ∫⁻ p, slabAbsKernel G (Prod.map (mirrorEquiv φ π) (mirrorEquiv φ π) p) ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤
    rw [h]
    exact h2
  refine HasL2Kernel.unique (hasL2Kernel_slabOp hr hG' h2') ?_
  have hk := (hasL2Kernel_slabOp hr hG h2).conj_measurePreserving (mirrorEquiv φ π) hg
  convert hk using 1
  funext p
  exact slabKernel_covariant φ Φ hΦ ψ hcl hdata π G p

/-- **The phases of the modes** as a multiplication operator `Φ(x, I) ↦ σ(I) Φ(x, I)` on the
mirror space, for unimodular `σ` (the signs `s_v(I)` of [LP] `eq:slab-operator-rules`, or a
character). -/
noncomputable def modePhaseOp [Finite J] (σ : J → ℂ) (hσ : ∀ I, ‖σ I‖ = 1) :
    Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J) :=
  Lp.mulOfMemLpTop 2 _ (fun p : Configuration e' r 1 × J ↦ σ p.2)
    (Lp.memLp_top_of_norm_le ((measurable_of_finite σ).comp measurable_snd).aestronglyMeasurable
      (C := 1) fun p ↦ (hσ p.2).le)

/-- **The translation rule with the mode signs** ([LP] `eq:slab-operator-rules`, coordinate case,
general form): with unimodular mode phases `σ` (the reordering signs `s_v(I)` of the translated
modes), `𝔖[σ (G ∘ ψ)_{π π} σ̄] = M_σ V 𝔖[G] V⁻¹ M_σ̄`. -/
theorem slabOp_covariant_phase [Finite J] (hr : 0 < r)
    (φ : Configuration e' r 1 ≃ᵐ Configuration e' r 1) (hφ : MeasurePreserving φ volume volume)
    (Φ : SlabVar e' r L ≃ᵐ SlabVar e' r L) (hΦ : MeasurePreserving Φ (slabMeasure e' r L)
      (slabMeasure e' r L)) {ψ : SlabData e' r L → SlabData e' r L} (hψ : Measurable ψ)
    (hcl : ∀ x w x', IsClosedSlab e' r (φ x) (Φ w) (φ x') ↔ IsClosedSlab e' r x w x')
    (hdata : ∀ x w x', slabData (φ x) (Φ w) (φ x') = ψ (slabData x w x')) (π : J ≃ J)
    (σ : J → ℂ) (hσ : ∀ I, ‖σ I‖ = 1)
    {G : SlabData e' r L → Matrix J J ℂ} (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ⊤) :
    slabOp (fun D ↦ fun I' I ↦ σ I' * G (ψ D) (π I') (π I) * star (σ I)) =
      modePhaseOp σ hσ ∘L ((Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv φ π)
        (measurePreserving_mirrorEquiv hr φ hφ π)).toContinuousLinearMap ∘L slabOp G ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv φ π).symm
        (measurePreserving_mirrorEquiv hr φ hφ π).symm).toContinuousLinearMap) ∘L
      modePhaseOp (fun I ↦ star (σ I)) (fun I ↦ by rw [norm_star, hσ]) := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  have hg := measurePreserving_mirrorEquiv hr φ hφ π
  set G' : SlabData e' r L → Matrix J J ℂ := fun D ↦ fun I' I ↦
    σ I' * G (ψ D) (π I') (π I) * star (σ I) with hG'def
  have hG' : ∀ i j, Measurable fun D ↦ G' D i j := fun i j ↦
    (measurable_const.mul ((hG (π i) (π j)).comp hψ)).mul measurable_const
  have habs : ∀ p, slabAbsKernel G' p =
      slabAbsKernel (fun D ↦ (G (ψ D)).submatrix π π) p := fun p ↦ by
    refine lintegral_congr fun w ↦ ?_
    simp only [hG'def]
    congr 1
    funext w
    rw [enorm_mul, enorm_mul, ← ofReal_norm (σ _), ← ofReal_norm (star (σ _)), norm_star, hσ, hσ,
      ENNReal.ofReal_one, one_mul, mul_one]
    rfl
  have h2' : ∫⁻ p, slabAbsKernel G' p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
    simp only [habs, slabAbsKernel_covariant φ Φ hΦ ψ hcl hdata π G]
    have h := (hg.prod hg).lintegral_comp_emb
      ((mirrorEquiv φ π).prodCongr (mirrorEquiv φ π)).measurableEmbedding
      (fun p ↦ slabAbsKernel G p ^ 2)
    change ∫⁻ p, slabAbsKernel G (Prod.map (mirrorEquiv φ π) (mirrorEquiv φ π) p) ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤
    rw [h]
    exact h2
  have hk : ∀ p, slabKernel G' p = σ p.1.2 *
      slabKernel G ((φ p.1.1, π p.1.2), (φ p.2.1, π p.2.2)) * star (σ p.2.2) := fun p ↦ by
    rw [← slabKernel_covariant φ Φ hΦ ψ hcl hdata π G p, slabKernel, slabKernel,
      ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ {w | IsClosedSlab e' r p.2.1 w p.1.1}
    · simp only [indicator_of_mem hw, hG'def, Matrix.submatrix_apply]
    · simp only [indicator_of_notMem hw, mul_zero, zero_mul]
  refine HasL2Kernel.unique (hasL2Kernel_slabOp hr hG' h2') ?_
  have hV := (hasL2Kernel_slabOp hr hG h2).conj_measurePreserving (mirrorEquiv φ π) hg
  have hR := hV.comp_mul_right (M := modePhaseOp (fun I ↦ star (σ I))
    (fun I ↦ by rw [norm_star, hσ])) (m := fun p ↦ star (σ p.2))
    fun f ↦ Lp.coeFn_mulOfMemLpTop _ _ f
  have hL := hR.mul_left (M := modePhaseOp σ hσ) (m := fun p ↦ σ p.2)
    fun f ↦ Lp.coeFn_mulOfMemLpTop _ _ f
  convert hL using 1
  funext p
  rw [hk]
  simp only [mul_assoc]
  rfl

end Covariance

/-! ### Spatial translations of slabs -/

section Translation

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

omit [Fintype Y] in
/-- The box representative lies in the box `[0, r)^{cells}`. -/
theorem boxRep_fst_mem (hr : 0 < r) {k : ℕ} (c : Configuration e' r k)
    (b : CubicalCell Y (Fin n) k) :
    (boxRep e' r k c).1 b ∈ Ico 0 r := by
  rw [boxRep, Prod.fst_add, integerShift_apply, Pi.add_apply]
  simp only [boxShift, Int.cast_neg, mul_neg]
  have h := Int.fract_nonneg (c.out.1 b / r)
  have h' := Int.fract_lt_one (c.out.1 b / r)
  have hf : c.out.1 b + -(r * (⌊c.out.1 b / r⌋ : ℝ)) = r * Int.fract (c.out.1 b / r) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ hr.ne']
    ring
  rw [hf]
  exact ⟨mul_nonneg hr.le h, by nlinarith⟩

omit [Fintype Y] in
/-- **The box representative of a translate is the translated box representative.** -/
theorem boxRep_translate (hr : 0 < r) {k : ℕ} (a : Y) (c : Configuration e' r k) :
    boxRep e' r k (translate e' r k a c) = translateRep e' k a (boxRep e' r k c) := by
  conv_lhs => rw [← mk_boxRep c, translate_mk]
  exact boxRep_mk_of_mem hr (fun b _ ↦ boxRep_fst_mem hr c _) _

/-- The translate `u ∘ τ_a` of a function on the cells of `Y`. -/
def cellShift (a : Y) {k : ℕ} {β : Type*} (u : CubicalCell Y (Fin n) k → β) :
    CubicalCell Y (Fin n) k → β :=
  fun c ↦ u ⟨c.site + a, c.dirs⟩

omit [Fintype Y] in
theorem cellShift_cellShift_neg (a : Y) {k : ℕ} {β : Type*} (u : CubicalCell Y (Fin n) k → β) :
    cellShift a (cellShift (-a) u) = u := by
  funext c
  simp [cellShift]

omit [Fintype Y] in
theorem cellShift_neg_cellShift (a : Y) {k : ℕ} {β : Type*} (u : CubicalCell Y (Fin n) k → β) :
    cellShift (-a) (cellShift a u) = u := by
  funext c
  simp [cellShift]

omit [Fintype Y] in
theorem coboundary_cellShift {R : Type*} [CommRing R] (a : Y) {k : ℕ}
    (u : CubicalCell Y (Fin n) k → R) :
    coboundary e' k (cellShift a u) = cellShift a (coboundary e' k u) :=
  coboundary_translate a u

omit [Fintype Y] in
theorem translate_neg_translate (a : Y) {k : ℕ} (c : Configuration e' r k) :
    translate e' r k (-a) (translate e' r k a c) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [translate_mk, translate_mk, ← translateRep_symm, AddEquiv.symm_apply_apply]

omit [Fintype Y] in
theorem translate_translate_neg (a : Y) {k : ℕ} (c : Configuration e' r k) :
    translate e' r k a (translate e' r k (-a) c) = c := by
  simpa using translate_neg_translate (-a) c

omit [Fintype Y] in
/-- **The electric field of a translated step is the translated electric field.** -/
theorem stepField_translate (hr : 0 < r) (a : Y) (x x' : Configuration e' r 1)
    (a₀ : CubicalCell Y (Fin n) 0 → ℝ) (k : CubicalCell Y (Fin n) 1 → ℤ) :
    stepField e' r (translate e' r 1 a x) (translate e' r 1 a x') (cellShift a a₀)
        (cellShift a k) = cellShift a (stepField e' r x x' a₀ k) := by
  funext b
  simp only [stepField, coboundary_cellShift, boxRep_translate hr, translateRep_apply]
  rfl

omit [Fintype Y] in
/-- **A translated step is closed if and only if the step is.** -/
theorem isStep_translate_iff (hr : 0 < r) (a : Y) (x x' : Configuration e' r 1)
    (k : CubicalCell Y (Fin n) 1 → ℤ) :
    IsStep e' r (translate e' r 1 a x) (translate e' r 1 a x') (cellShift a k) ↔
      IsStep e' r x x' k := by
  simp only [IsStep, boxRep_translate hr, translateRep_apply, coboundary_cellShift]
  constructor
  · intro h
    funext c
    have := congrFun h ⟨c.site + -a, c.dirs⟩
    simpa [cellShift] using this
  · intro h
    funext c
    have := congrFun h ⟨c.site + a, c.dirs⟩
    simpa [cellShift] using this

/-- **The translation of the variables of a step.** -/
def stepShift (a : Y) (u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) :
    (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) :=
  (cellShift a u.1, cellShift a u.2)

/-- **The translation of the interior variables of a slab.** -/
def translateSlabVar (a : Y) (w : SlabVar e' r L) : SlabVar e' r L :=
  (stepShift a w.1, fun l ↦ (translate e' r 1 a (w.2 l).1, stepShift a (w.2 l).2))

/-- **The translation of the data of a slab.** -/
def translateSlabData (a : Y) (D : SlabData e' r L) : SlabData e' r L :=
  (fun m ↦ translate e' r 1 a (D.1 m), fun l ↦ cellShift a (D.2.1 l),
    fun l ↦ cellShift a (D.2.2 l))

omit [Fintype Y] in
theorem slabPath_translate (a : Y) (x : Configuration e' r 1) (w : SlabVar e' r L)
    (l : Fin (L + 1)) :
    slabPath (translate e' r 1 a x) (translateSlabVar a w) l =
      (translate e' r 1 a (slabPath x w l).1, stepShift a (slabPath x w l).2) := by
  induction l using Fin.cases with
  | zero => rfl
  | succ l => rfl

omit [Fintype Y] in
theorem slabSlices_translate (a : Y) (x x' : Configuration e' r 1) (w : SlabVar e' r L)
    (m : Fin (L + 2)) :
    slabSlices (translate e' r 1 a x) (translateSlabVar a w) (translate e' r 1 a x') m =
      translate e' r 1 a (slabSlices x w x' m) := by
  induction m using Fin.lastCases with
  | last => simp [slabSlices]
  | cast l =>
    simp only [slabSlices, Fin.snoc_castSucc]
    rw [slabPath_translate]

omit [Fintype Y] in
/-- **A translated slab is closed if and only if the slab is.** -/
theorem isClosedSlab_translate_iff (hr : 0 < r) (a : Y) (x x' : Configuration e' r 1)
    (w : SlabVar e' r L) :
    IsClosedSlab e' r (translate e' r 1 a x) (translateSlabVar a w) (translate e' r 1 a x') ↔
      IsClosedSlab e' r x w x' := by
  refine forall_congr' fun l ↦ ?_
  rw [slabSlices_translate, slabSlices_translate, slabPath_translate]
  exact isStep_translate_iff hr a _ _ _

omit [Fintype Y] in
/-- **The data of a translated slab are the translated data.** -/
theorem slabData_translate (hr : 0 < r) (a : Y) (x x' : Configuration e' r 1)
    (w : SlabVar e' r L) :
    slabData (translate e' r 1 a x) (translateSlabVar a w) (translate e' r 1 a x') =
      translateSlabData a (slabData x w x') := by
  refine Prod.ext (funext fun m ↦ slabSlices_translate a x x' w m)
    (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · change (fun v ↦ ((slabPath (translate e' r 1 a x) (translateSlabVar a w) l).2.1 v :
      AddCircle r)) = _
    rw [slabPath_translate]
    rfl
  · change stepField e' r (slabSlices (translate e' r 1 a x) (translateSlabVar a w)
        (translate e' r 1 a x') l.castSucc) (slabSlices (translate e' r 1 a x)
        (translateSlabVar a w) (translate e' r 1 a x') l.succ)
        (slabPath (translate e' r 1 a x) (translateSlabVar a w) l).2.1
        (slabPath (translate e' r 1 a x) (translateSlabVar a w) l).2.2 = _
    rw [slabSlices_translate, slabSlices_translate, slabPath_translate]
    exact stepField_translate hr a _ _ _ _

omit [Fintype Y] in
theorem measurable_cellShift (a : Y) {k : ℕ} {β : Type*} [MeasurableSpace β] :
    Measurable (cellShift (n := n) a : (CubicalCell Y (Fin n) k → β) → _) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- **The translations of a cubical lattice preserve a power measure on its cells.** -/
theorem measurePreserving_cellShift (a : Y) {k : ℕ} {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [SigmaFinite μ] :
    MeasurePreserving (cellShift (n := n) a : (CubicalCell Y (Fin n) k → β) → _)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  let σ : CubicalCell Y (Fin n) k ≃ CubicalCell Y (Fin n) k :=
    ⟨fun c ↦ ⟨c.site + -a, c.dirs⟩, fun c ↦ ⟨c.site + a, c.dirs⟩, fun c ↦ by simp,
      fun c ↦ by simp⟩
  refine (measurePreserving_piCongrLeft (fun _ ↦ μ) σ).congr (measurable_cellShift a)
    (ae_of_all _ fun u ↦ funext fun c ↦ ?_)
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, σ, cellShift]

/-- **The translation of the configurations** as a measurable equivalence. -/
noncomputable def translateEquiv (hr : 0 < r) (a : Y) :
    Configuration e' r 1 ≃ᵐ Configuration e' r 1 where
  toFun := translate e' r 1 a
  invFun := translate e' r 1 (-a)
  left_inv := translate_neg_translate a
  right_inv := translate_translate_neg a
  measurable_toFun := (measurePreserving_translate hr a).measurable
  measurable_invFun := (measurePreserving_translate hr (-a)).measurable

/-- **The translation of the variables of a step** as a measurable equivalence. -/
noncomputable def stepShiftEquiv (a : Y) :
    (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ≃ᵐ
      (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) where
  toFun := stepShift a
  invFun := stepShift (-a)
  left_inv u := Prod.ext (cellShift_neg_cellShift a u.1) (cellShift_neg_cellShift a u.2)
  right_inv u := Prod.ext (cellShift_cellShift_neg a u.1) (cellShift_cellShift_neg a u.2)
  measurable_toFun := ((measurable_cellShift a).comp measurable_fst).prodMk
    ((measurable_cellShift a).comp measurable_snd)
  measurable_invFun := ((measurable_cellShift (-a)).comp measurable_fst).prodMk
    ((measurable_cellShift (-a)).comp measurable_snd)

theorem measurePreserving_stepShift (a : Y) :
    MeasurePreserving (stepShift (n := n) a) (stepMeasure Y n r) (stepMeasure Y n r) := by
  have h2 : MeasurePreserving (cellShift (n := n) a : (CubicalCell Y (Fin n) 1 → ℤ) → _)
      Measure.count Measure.count :=
    measurePreserving_count_measurableEquiv
      ⟨⟨cellShift a, cellShift (-a), cellShift_neg_cellShift a, cellShift_cellShift_neg a⟩,
        Measurable.of_discrete, Measurable.of_discrete⟩
  exact (measurePreserving_cellShift a (boxMeasure₁ r)).prod h2

/-- **The translation of the interior variables of a slab** as a measurable equivalence. -/
noncomputable def translateSlabVarEquiv (hr : 0 < r) (a : Y) : SlabVar e' r L ≃ᵐ SlabVar e' r L :=
  (stepShiftEquiv a).prodCongr (MeasurableEquiv.piCongrRight fun _ ↦
    (translateEquiv hr a).prodCongr (stepShiftEquiv a))

theorem coe_translateSlabVarEquiv (hr : 0 < r) (a : Y) :
    ⇑(translateSlabVarEquiv (e' := e') (L := L) hr a) = translateSlabVar a :=
  rfl

theorem measurePreserving_translateSlabVar (hr : 0 < r) (a : Y) :
    MeasurePreserving (translateSlabVar (e' := e') (r := r) (L := L) a) (slabMeasure e' r L)
      (slabMeasure e' r L) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hs : SigmaFinite (stepMeasure Y n r) := inferInstance
  exact (measurePreserving_stepShift a).prod (measurePreserving_pi _ _ fun _ ↦
    (measurePreserving_translate hr a).prod (measurePreserving_stepShift a))

omit [Fintype Y] in
theorem measurable_translateSlabData [Finite Y] (hr : 0 < r) (a : Y) :
    Measurable (translateSlabData (e' := e') (r := r) (L := L) a) := by
  have := Fintype.ofFinite Y
  have ht := (measurePreserving_translate (e := e') (k := 1) hr a).measurable
  exact (Measurable.of_eval fun m ↦ ht.comp ((measurable_pi_apply m).comp measurable_fst)).prodMk
    ((Measurable.of_eval fun l ↦ (measurable_cellShift a).comp
      ((measurable_pi_apply l).comp measurable_snd.fst)).prodMk
    (Measurable.of_eval fun l ↦ (measurable_cellShift a).comp
      ((measurable_pi_apply l).comp measurable_snd.snd)))

/-- **The translation rule** ([LP] `eq:slab-operator-rules`, `𝔖[τ_v G] = V_v 𝔖[G] V_v⁻¹`,
coordinate case, spatial translations): the slab operator of the translated slab integrand
`G ∘ τ_a` is the slab operator of `G` conjugated by the unitary translation `V_a` of the slice
configurations. -/
theorem slabOp_translate {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Finite J]
    (hr : 0 < r) (a : Y) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ⊤) :
    slabOp (fun D ↦ G (translateSlabData a D)) =
      (Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv (translateEquiv hr a) (Equiv.refl J))
        (measurePreserving_mirrorEquiv hr _ (measurePreserving_translate hr a) _)
          ).toContinuousLinearMap ∘L slabOp G ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ (mirrorEquiv (translateEquiv hr a) (Equiv.refl J)).symm
        (measurePreserving_mirrorEquiv hr _ (measurePreserving_translate hr a) _).symm
          ).toContinuousLinearMap := by
  have h := slabOp_covariant hr (translateEquiv hr a) (measurePreserving_translate hr a)
    (translateSlabVarEquiv hr a) (measurePreserving_translateSlabVar hr a)
    (measurable_translateSlabData hr a) (fun x w x' ↦ isClosedSlab_translate_iff hr a x x' w)
    (fun x w x' ↦ slabData_translate hr a x x' w) (Equiv.refl J) hG h2
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using h

end Translation

end AbelianGauge
