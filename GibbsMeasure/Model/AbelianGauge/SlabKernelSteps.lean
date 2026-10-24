/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabKernelBound
public import GibbsMeasure.Model.AbelianGauge.SlabFold

/-!
# The Hilbert–Schmidt bound of the slab kernels of several steps

For a slab of `L + 1` steps the interior variables are the step variables `(aₗ, kₗ)` and the `L`
interior slices `yₗ` (`slabVarSplit`). If a slab integrand is dominated by a weight `ω` of its
lower slice, weights `g` of its interior slices and weights `h` of its electric fields (the
Maxwell weight `e^{-‖v‖²/2}`, or a weaker Gaussian `gaussWeight`),

`‖G(D)_{I' I}‖ ≤ C ω(x) ∏ₗ g(yₗ) ∏ₗ h(F^el_l)`,

then, integrating the step variables at fixed slices, its absolute slab kernel is at most
`C ω(x) Φ(x, x')` with the **heat chain** `Φ(x, x') = ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)` through the
slices `z = (x, y, x')` (`slabAbsKernel_le_steps`, the step heats `h^♯ = stepHeat h` as the
integrals of the electric weights of the closed steps, `lintegral_stepGauss`). The heat chain is
bounded and of finite mass in `x'` (`heatChain_le`, `lintegral_heatChain_le`), so the absolute
kernel is square integrable (`lintegral_slabAbsKernel_sq_ne_top_of_le_steps`; for the Maxwell weight
`lintegral_slabAbsKernel_sq_ne_top_of_le_steps_maxwell`; through
`lintegral_sq_ne_top_of_le_heat`): [LP] `eq:slab-kernel-bound` for slabs of several steps, the
composition bound of the absolute kernels of the steps. The slab operator is then
Hilbert–Schmidt (`hasL2Kernel_slabOp`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 Proposition `thm:slab-operators`, `eq:slab-kernel-bound`,
  `eq:slab-integrand-growth`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

variable {h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}

variable (h) in
open Classical in
/-- **The weight `h` of the electric field of a step**, on the closed steps. -/
noncomputable def stepGauss (x x' : Configuration e' r 1)
    (u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) : ℝ≥0∞ :=
  if IsStep e' r x x' u.2 then h (stepField e' r x x' u.1 u.2) else 0

omit [Fintype Y] in
theorem measurable_stepGauss [Finite Y] (hr : 0 < r) (hh : Measurable h) :
    Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
      stepGauss h q.1.1 q.1.2 q.2 := by
  classical
  have := Fintype.ofFinite Y
  refine Measurable.ite ?_ (hh.comp (measurable_stepField (e' := e') hr.ne')) measurable_const
  exact (measurableSet_isStep (e' := e') hr.ne').preimage
    (f := fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦ (q.1, q.2.2))
    (by fun_prop)

/-- **The step heat as the integral of the electric weight of the closed steps.** -/
theorem lintegral_stepGauss (hr : 0 < r) (hh : Measurable h) (x x' : Configuration e' r 1) :
    ∫⁻ u, stepGauss h x x' u ∂stepMeasure Y n r = stepHeat h x x' := by
  classical
  have hm : Measurable fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
      stepGauss h x x' u :=
    (measurable_stepGauss (e' := e') hr hh).comp
      (f := fun u ↦ ((x, x'), u)) (by fun_prop)
  rw [lintegral_prod _ hm.aemeasurable, stepHeat]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_count, ← tsum_isStep_eq_fibreDensity hr.ne' _ x x' a]
  rfl

/-- **The slices of a slab** from its lower mirror, its interior slices and its upper mirror. -/
def slabSlicesOf (x : Configuration e' r 1) (y : Fin L → Configuration e' r 1)
    (x' : Configuration e' r 1) : Fin (L + 2) → Configuration e' r 1 :=
  Fin.snoc (α := fun _ ↦ Configuration e' r 1) (Fin.cons x y) x'

omit [Fintype Y] in
theorem slabSlices_eq_slabSlicesOf (x : Configuration e' r 1) (w : SlabVar e' r L)
    (x' : Configuration e' r 1) :
    slabSlices x w x' = slabSlicesOf x (fun l ↦ (w.2 l).1) x' := by
  rw [slabSlices, slabSlicesOf]
  congr 1
  funext l
  induction l using Fin.cases with
  | zero => rfl
  | succ l => rfl

omit [Fintype Y] in
theorem measurable_slabSlicesOf :
    Measurable fun q : (Configuration e' r 1 × (Fin L → Configuration e' r 1)) ×
        Configuration e' r 1 ↦ slabSlicesOf q.1.1 q.1.2 q.2 := by
  refine Measurable.of_eval fun m ↦ ?_
  induction m using Fin.lastCases with
  | last => simpa [slabSlicesOf] using measurable_snd
  | cast m =>
    have h : (fun q : (Configuration e' r 1 × (Fin L → Configuration e' r 1)) ×
        Configuration e' r 1 ↦ slabSlicesOf q.1.1 q.1.2 q.2 m.castSucc) =
        fun q ↦ (Fin.cons q.1.1 q.1.2 : Fin (L + 1) → Configuration e' r 1) m :=
      funext fun q ↦ by simp [slabSlicesOf, Fin.snoc_castSucc]
    rw [h]
    induction m using Fin.cases with
    | zero => simpa using measurable_fst.fst
    | succ m =>
      simp only [Fin.cons_succ]
      exact (measurable_pi_apply (X := fun _ : Fin L ↦ Configuration e' r 1) m).comp
        measurable_fst.snd

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **The absolute slab kernel of a slab of `L + 1` steps** dominated by a weight `ω` of its lower
slice, weights `g` of its interior slices and weights `h` of its electric fields:
`∫_{w closed} ‖G_{I' I}‖ ≤ C ω(x) ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)`, the integral over the interior
slices `y` of the product of the step heats `h^♯` (`stepHeat`) along the slices `z = (x, y, x')`. -/
theorem slabAbsKernel_le_steps (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ} {C : ℝ≥0∞}
    {ω g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * (∏ l : Fin L, g (D.1 l.succ.castSucc)) *
      ∏ l : Fin (L + 1), h (D.2.2 l))
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel G p ≤ C * ω p.2.1 * ∫⁻ y : Fin L → Configuration e' r 1,
      (∏ l, g (y l)) * ∏ l : Fin (L + 1),
        stepHeat h (slabSlicesOf p.2.1 y p.1.1 l.castSucc) (slabSlicesOf p.2.1 y p.1.1 l.succ) := by
  classical
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := sigmaFinite_timeMeasure (e' := e') hr
  obtain ⟨⟨x', I'⟩, ⟨x, I⟩⟩ := p
  set B : (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ×
      (Fin L → Configuration e' r 1) → ℝ≥0∞ := fun q ↦ (∏ l, g (q.2 l)) *
    ∏ l : Fin (L + 1), stepGauss h (slabSlicesOf x q.2 x' l.castSucc) (slabSlicesOf x q.2 x' l.succ)
      (q.1 l) with hB
  have hz (m : Fin (L + 2)) : Measurable fun y : Fin L → Configuration e' r 1 ↦
      slabSlicesOf x y x' m :=
    (measurable_pi_apply m).comp ((measurable_slabSlicesOf (e' := e') (r := r)).comp
      (f := fun y ↦ ((x, y), x')) (by fun_prop))
  have hBm : Measurable B := by
    have hsnd : Measurable (Prod.snd : (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) ×
        (CubicalCell Y (Fin n) 1 → ℤ)) × (Fin L → Configuration e' r 1) → _) := measurable_snd
    have hfst : Measurable (Prod.fst : (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) ×
        (CubicalCell Y (Fin n) 1 → ℤ)) × (Fin L → Configuration e' r 1) → _) := measurable_fst
    refine (Finset.measurable_prod _ fun l _ ↦ hg.comp ((measurable_pi_apply l).comp
      hsnd)).mul (Finset.measurable_prod _ fun l _ ↦ ?_)
    have hf : Measurable fun q : (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) ×
        (CubicalCell Y (Fin n) 1 → ℤ)) × (Fin L → Configuration e' r 1) ↦
        ((slabSlicesOf x q.2 x' l.castSucc, slabSlicesOf x q.2 x' l.succ), q.1 l) :=
      (((hz l.castSucc).comp hsnd).prodMk ((hz l.succ).comp hsnd)).prodMk
        ((measurable_pi_apply l).comp hfst)
    have := (measurable_stepGauss (e' := e') hr hh).comp hf
    exact this
  calc slabAbsKernel G ((x', I'), (x, I))
      ≤ ∫⁻ w, C * ω x * B (slabVarSplit e' r L w) ∂slabMeasure e' r L := lintegral_mono fun w ↦ by
        by_cases hw : IsClosedSlab e' r x w x'
        · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r x w x'} from hw)]
          refine (hle (slabData x w x') I' I).trans (le_of_eq ?_)
          have h1 : (slabData x w x').1 0 = x := slabSlices_zero x w x'
          have h2 (l : Fin L) : (slabData x w x').1 l.succ.castSucc = (w.2 l).1 := by
            change slabSlices x w x' l.succ.castSucc = _
            rw [slabSlices_eq_slabSlicesOf, slabSlicesOf, Fin.snoc_castSucc, Fin.cons_succ]
          have h3 (l : Fin (L + 1)) :
              h ((slabData x w x').2.2 l) =
                stepGauss h (slabSlicesOf x (fun l ↦ (w.2 l).1) x' l.castSucc)
                  (slabSlicesOf x (fun l ↦ (w.2 l).1) x' l.succ) (stepVars w l) := by
            have hs := hw l
            rw [slabSlices_eq_slabSlicesOf, snd_slabPath] at hs
            rw [stepGauss, ite_eq_left hs]
            simp only [slabData, slabSlices_eq_slabSlicesOf, snd_slabPath]
          rw [h1]
          simp only [h2, h3, hB, slabVarSplit_apply, mul_assoc]
        · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r x w x'} from hw)]
          exact zero_le
    _ = C * ω x * ∫⁻ q, B q ∂((Measure.pi fun _ ↦ stepMeasure Y n r).prod
          (Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1)))) := by
        rw [lintegral_const_mul (C * ω x) (f := fun w ↦ B (slabVarSplit e' r L w))
            (hBm.comp (slabVarSplit e' r L).measurable),
          (measurePreserving_slabVarSplit hr).lintegral_comp_emb
            (slabVarSplit e' r L).measurableEmbedding]
    _ = C * ω x * ∫⁻ y, ∫⁻ σ, B (σ, y) ∂(Measure.pi fun _ ↦ stepMeasure Y n r)
          ∂(Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1))) := by
        rw [lintegral_prod_symm _ hBm.aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun y ↦ ?_
        simp only [hB]
        have hm (l : Fin (L + 1)) : Measurable fun u ↦ stepGauss h (slabSlicesOf x y x' l.castSucc)
            (slabSlicesOf x y x' l.succ) u := by
          have := (measurable_stepGauss (e' := e') hr hh).comp
            (f := fun u ↦ ((slabSlicesOf x y x' l.castSucc, slabSlicesOf x y x' l.succ), u))
            (by fun_prop)
          exact this
        have hmeas : Measurable fun σ : Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) ×
            (CubicalCell Y (Fin n) 1 → ℤ) ↦ ∏ l, stepGauss h (slabSlicesOf x y x' l.castSucc)
              (slabSlicesOf x y x' l.succ) (σ l) :=
          Finset.measurable_prod _ fun l _ ↦ (hm l).comp (measurable_pi_apply l)
        rw [lintegral_const_mul _ hmeas, lintegral_pi_prod (fun _ ↦ stepMeasure Y n r) hm]
        simp only [lintegral_stepGauss hr hh]

/-- **The heat chain through the interior slices** of a slab of `L + 1` steps:
`Φ(x, x') = ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)`, `z = (x, y, x')`. -/
noncomputable def heatChain (h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞)
    (g : Configuration e' r 1 → ℝ≥0∞) (x x' : Configuration e' r 1) : ℝ≥0∞ :=
  ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * ∏ l : Fin (L + 1),
    stepHeat h (slabSlicesOf x y x' l.castSucc) (slabSlicesOf x y x' l.succ)

theorem measurable_heatChain (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    (hh : Measurable h) :
    Measurable (Function.uncurry (heatChain (L := L) h g)) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hz (m : Fin (L + 2)) : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (Fin L → Configuration e' r 1) ↦ slabSlicesOf q.1.1 q.2 q.1.2 m :=
    (measurable_pi_apply m).comp ((measurable_slabSlicesOf (e' := e') (r := r)).comp
      (f := fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        (Fin L → Configuration e' r 1) ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop))
  have hF : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (Fin L → Configuration e' r 1) ↦ (∏ l, g (q.2 l)) * ∏ l : Fin (L + 1),
        stepHeat h (slabSlicesOf q.1.1 q.2 q.1.2 l.castSucc)
          (slabSlicesOf q.1.1 q.2 q.1.2 l.succ) := by
    refine (Finset.measurable_prod _ fun l _ ↦ hg.comp ((measurable_pi_apply l).comp
      measurable_snd)).mul (Finset.measurable_prod _ fun l _ ↦ ?_)
    have := (measurable_stepHeat (e' := e') hr hh).comp ((hz l.castSucc).prodMk (hz l.succ))
    exact this
  exact hF.lintegral_prod_right'

theorem heatChain_le (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    {A : ℝ≥0∞} (hA : ∀ c, fibreDensity e' r 1 h c ≤ A) (x x' : Configuration e' r 1) :
    heatChain (L := L) h g x x' ≤
      (A * (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ) ^ (L + 1) *
        (∫⁻ x, g x) ^ L := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set Mh := A * (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ
  calc heatChain h g x x' ≤ ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * Mh ^ (L + 1) :=
        lintegral_mono fun y ↦ by
          gcongr
          calc ∏ l : Fin (L + 1), stepHeat h (slabSlicesOf x y x' l.castSucc)
                (slabSlicesOf x y x' l.succ) ≤ ∏ _l : Fin (L + 1), Mh :=
                Finset.prod_le_prod fun l _ ↦ stepHeat_le hA _ _
            _ = Mh ^ (L + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Mh ^ (L + 1) * (∫⁻ x, g x) ^ L := by
        rw [lintegral_mul_const _ (f := fun y : Fin L → Configuration e' r 1 ↦ ∏ l, g (y l))
          (Finset.measurable_prod _ fun l _ ↦ hg.comp (measurable_pi_apply l)), mul_comm]
        congr 1
        rw [volume_pi, lintegral_pi_prod (fun _ ↦ volume) fun _ ↦ hg, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]

theorem lintegral_heatChain_le (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    (hh : Measurable h) {A : ℝ≥0∞} (hA : ∀ c, fibreDensity e' r 1 h c ≤ A)
    (x : Configuration e' r 1) :
    ∫⁻ x', heatChain (L := L) h g x x' ≤
      (A * (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ) ^ L *
        ((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
          ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, h v) * (∫⁻ x, g x) ^ L := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set Mh := A * (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ
  set S := (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
    ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, h v
  set c : (Fin L → Configuration e' r 1) → Configuration e' r 1 := fun y ↦
    (Fin.cons x y : Fin (L + 1) → Configuration e' r 1) (Fin.last L)
  have hc : Measurable c := by
    have h := (measurable_slabSlicesOf (e' := e') (r := r) (L := L)).comp
      (f := fun y : Fin L → Configuration e' r 1 ↦ ((x, y), x)) (by fun_prop)
    have h2 := (measurable_pi_apply (Fin.last L).castSucc).comp h
    convert h2 using 1
    funext y
    simp [c, slabSlicesOf, Fin.snoc_castSucc]
  have hprod (y : Fin L → Configuration e' r 1) (x' : Configuration e' r 1) :
      ∏ l : Fin (L + 1), stepHeat h (slabSlicesOf x y x' l.castSucc)
          (slabSlicesOf x y x' l.succ) ≤ Mh ^ L * stepHeat h (c y) x' := by
    rw [Fin.prod_univ_castSucc]
    gcongr
    · calc ∏ l : Fin L, stepHeat h (slabSlicesOf x y x' l.castSucc.castSucc)
            (slabSlicesOf x y x' l.castSucc.succ) ≤ ∏ _l : Fin L, Mh :=
            Finset.prod_le_prod fun l _ ↦ stepHeat_le hA _ _
        _ = Mh ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp [c, slabSlicesOf, Fin.snoc_castSucc]
  have hG : Measurable fun q : Configuration e' r 1 × (Fin L → Configuration e' r 1) ↦
      (∏ l, g (q.2 l)) * (Mh ^ L * stepHeat h (c q.2) q.1) := by
    refine (Finset.measurable_prod _ fun l _ ↦ hg.comp ((measurable_pi_apply l).comp
      measurable_snd)).mul (measurable_const.mul ?_)
    have := (measurable_stepHeat (e' := e') hr hh).comp ((hc.comp measurable_snd).prodMk
      measurable_fst)
    exact this
  calc ∫⁻ x', heatChain h g x x'
      ≤ ∫⁻ x', ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) *
          (Mh ^ L * stepHeat h (c y) x') :=
        lintegral_mono fun x' ↦ lintegral_mono fun y ↦ by gcongr; exact hprod y x'
    _ = ∫⁻ y : Fin L → Configuration e' r 1, ∫⁻ x', (∏ l, g (y l)) *
          (Mh ^ L * stepHeat h (c y) x') :=
        lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * (Mh ^ L * S) := by
        refine lintegral_congr fun y ↦ ?_
        have hm : Measurable fun x' : Configuration e' r 1 ↦ stepHeat h (c y) x' :=
          (measurable_stepHeat (e' := e') hr hh).comp
            (f := fun x' : Configuration e' r 1 ↦ (c y, x')) (by fun_prop)
        rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_stepHeat hr hh]
    _ = _ := by
        rw [lintegral_mul_const _ (f := fun y : Fin L → Configuration e' r 1 ↦ ∏ l, g (y l))
          (Finset.measurable_prod _ fun l _ ↦ hg.comp (measurable_pi_apply l)), volume_pi,
          lintegral_pi_prod (fun _ ↦ volume) fun _ ↦ hg, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring

variable [Finite J]

/-- **The slab operator of a dominated slab integrand of `L + 1` steps is Hilbert–Schmidt**
([LP] `eq:slab-kernel-bound` for slabs of several steps): if
`‖G(D)_{I' I}‖ ≤ C ω(x) ∏ₗ g(yₗ) ∏ₗ h(F^el_l)` with `C < ∞`, `x` the lower slice, `yₗ` the
interior slices, `ω` square integrable, `g` integrable and the electric weight `h` integrable
with bounded fibre density (the Maxwell weight `e^{-‖v‖²/2}`, or a Gaussian `gaussWeight` with
smaller coefficients for integrands of polynomial growth), the absolute slab kernel is square
integrable: the step heats are bounded and of finite mass, and the interior slices carry their
weights. -/
theorem lintegral_slabAbsKernel_sq_ne_top_of_le_steps (hr : 0 < r)
    {G : SlabData e' r L → Matrix J J ℂ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ω g : Configuration e' r 1 → ℝ≥0∞} (hω : Measurable ω) (hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤)
    (hg : Measurable g) (hgi : ∫⁻ x, g x ≠ ⊤) (hh : Measurable h) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hA : ∀ c, fibreDensity e' r 1 h c ≤ A) (hhi : ∫⁻ v, h v ≠ ⊤)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * (∏ l : Fin L, g (D.1 l.succ.castSucc)) *
      ∏ l : Fin (L + 1), h (D.2.2 l)) :
    ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have hvol : (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ ≠ ⊤ := by
    rw [Measure.pi_univ]
    exact ENNReal.prod_ne_top fun _ _ ↦ by simp [boxMeasure₁]
  have hMh := ENNReal.mul_ne_top hAt hvol
  exact lintegral_sq_ne_top_of_le_heat hr hC hω hωi (measurable_heatChain hr hg hh)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hMh) (ENNReal.pow_ne_top hgi))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hMh)
      (ENNReal.mul_ne_top hvol hhi)) (ENNReal.pow_ne_top hgi))
    (heatChain_le hr hg hA) (lintegral_heatChain_le hr hg hh hA)
    (slabAbsKernel_le_steps hr hg hh hle)

/-- **The slab operator of a Gaussian-dominated slab integrand of `L + 1` steps is
Hilbert–Schmidt**: `lintegral_slabAbsKernel_sq_ne_top_of_le_steps` for the Maxwell weight
`e^{-‖F^el_l‖²/2}` of the electric fields. -/
theorem lintegral_slabAbsKernel_sq_ne_top_of_le_steps_maxwell (hr : 0 < r)
    {G : SlabData e' r L → Matrix J J ℂ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ω g : Configuration e' r 1 → ℝ≥0∞} (hω : Measurable ω) (hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤)
    (hg : Measurable g) (hgi : ∫⁻ x, g x ≠ ⊤)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * (∏ l : Fin L, g (D.1 l.succ.castSucc)) *
      ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))) :
    ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ :=
  lintegral_slabAbsKernel_sq_ne_top_of_le_steps hr hC hω hωi hg hgi
    (h := fun v ↦ ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ (measurable_pi_apply b).pow_const 2).neg.div_const 2)))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (fibreDensity_gaussian_le hr)
    (lintegral_ofReal_exp_neg_sum_sq_lt_top (X := Y) (ι := Fin n) (k := 1)).ne hle

end AbelianGauge
