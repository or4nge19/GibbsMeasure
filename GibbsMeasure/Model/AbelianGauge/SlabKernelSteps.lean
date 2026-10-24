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
lower slice, weights `g` of its interior slices and the Maxwell weights of its electric fields,

`‖G(D)_{I' I}‖ ≤ C ω(x) ∏ₗ g(yₗ) ∏ₗ e^{-‖F^el_l‖²/2}`,

then, integrating the step variables at fixed slices, its absolute slab kernel is at most
`C ω(x) Φ(x, x')` with the **heat chain** `Φ(x, x') = ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)` through the
slices `z = (x, y, x')` (`slabAbsKernel_le_steps`, the step heats `h^♯ = stepHeat` as the integrals
of the Gaussians of the closed steps, `lintegral_stepGauss`). The heat chain is bounded and of
finite mass in `x'` (`heatChain_le`, `lintegral_heatChain_le`), so the absolute kernel is square
integrable (`lintegral_slabAbsKernel_sq_ne_top_of_le_steps`, through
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

open Classical in
/-- **The Gaussian weight of the electric field of a step**, on the closed steps. -/
noncomputable def stepGauss (x x' : Configuration e' r 1)
    (u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) : ℝ≥0∞ :=
  if IsStep e' r x x' u.2 then
    ENNReal.ofReal (Real.exp (-(∑ b, stepField e' r x x' u.1 u.2 b ^ 2) / 2)) else 0

theorem measurable_stepGauss (hr : 0 < r) :
    Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
      stepGauss q.1.1 q.1.2 q.2 := by
  classical
  have hh : Measurable fun v : CubicalCell Y (Fin n) 1 → ℝ ↦
      ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun b _ ↦ (measurable_pi_apply b).pow_const 2).neg.div_const 2))
  refine Measurable.ite ?_ (hh.comp (measurable_stepField (e' := e') hr.ne')) measurable_const
  exact (measurableSet_isStep (e' := e') hr.ne').preimage
    (f := fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦ (q.1, q.2.2))
    (by fun_prop)

/-- **The step heat as the integral of the Gaussian of the closed steps.** -/
theorem lintegral_stepGauss (hr : 0 < r) (x x' : Configuration e' r 1) :
    ∫⁻ u, stepGauss x x' u ∂stepMeasure Y n r = stepHeat x x' := by
  classical
  have hm : Measurable fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
      stepGauss x x' u :=
    (measurable_stepGauss (e' := e') hr).comp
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
slice, weights `g` of its interior slices and the Maxwell weights of its electric fields:
`∫_{w closed} ‖G_{I' I}‖ ≤ C ω(x) ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)`, the integral over the interior
slices `y` of the product of the step heats `h^♯` (`stepHeat`) along the slices `z = (x, y, x')`. -/
theorem slabAbsKernel_le_steps (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ} {C : ℝ≥0∞}
    {ω g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * (∏ l : Fin L, g (D.1 l.succ.castSucc)) *
      ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)))
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel G p ≤ C * ω p.2.1 * ∫⁻ y : Fin L → Configuration e' r 1,
      (∏ l, g (y l)) * ∏ l : Fin (L + 1),
        stepHeat (slabSlicesOf p.2.1 y p.1.1 l.castSucc) (slabSlicesOf p.2.1 y p.1.1 l.succ) := by
  classical
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := sigmaFinite_timeMeasure (e' := e') hr
  obtain ⟨⟨x', I'⟩, ⟨x, I⟩⟩ := p
  set B : (Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ×
      (Fin L → Configuration e' r 1) → ℝ≥0∞ := fun q ↦ (∏ l, g (q.2 l)) *
    ∏ l : Fin (L + 1), stepGauss (slabSlicesOf x q.2 x' l.castSucc) (slabSlicesOf x q.2 x' l.succ)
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
    have := (measurable_stepGauss (e' := e') hr).comp hf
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
              ENNReal.ofReal (Real.exp (-(∑ b, (slabData x w x').2.2 l b ^ 2) / 2)) =
                stepGauss (slabSlicesOf x (fun l ↦ (w.2 l).1) x' l.castSucc)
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
        have hm (l : Fin (L + 1)) : Measurable fun u ↦ stepGauss (slabSlicesOf x y x' l.castSucc)
            (slabSlicesOf x y x' l.succ) u := by
          have := (measurable_stepGauss (e' := e') hr).comp
            (f := fun u ↦ ((slabSlicesOf x y x' l.castSucc, slabSlicesOf x y x' l.succ), u))
            (by fun_prop)
          exact this
        have hmeas : Measurable fun σ : Fin (L + 1) → (CubicalCell Y (Fin n) 0 → ℝ) ×
            (CubicalCell Y (Fin n) 1 → ℤ) ↦ ∏ l, stepGauss (slabSlicesOf x y x' l.castSucc)
              (slabSlicesOf x y x' l.succ) (σ l) :=
          Finset.measurable_prod _ fun l _ ↦ (hm l).comp (measurable_pi_apply l)
        rw [lintegral_const_mul _ hmeas, lintegral_pi_prod (fun _ ↦ stepMeasure Y n r) hm]
        simp only [lintegral_stepGauss hr]

/-- **The heat chain through the interior slices** of a slab of `L + 1` steps:
`Φ(x, x') = ∫_y ∏ₗ g(yₗ) ∏ₗ h^♯(zₗ, zₗ₊₁)`, `z = (x, y, x')`. -/
noncomputable def heatChain (g : Configuration e' r 1 → ℝ≥0∞) (x x' : Configuration e' r 1) :
    ℝ≥0∞ :=
  ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * ∏ l : Fin (L + 1),
    stepHeat (slabSlicesOf x y x' l.castSucc) (slabSlicesOf x y x' l.succ)

theorem measurable_heatChain (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.uncurry (heatChain (L := L) g)) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hz (m : Fin (L + 2)) : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (Fin L → Configuration e' r 1) ↦ slabSlicesOf q.1.1 q.2 q.1.2 m :=
    (measurable_pi_apply m).comp ((measurable_slabSlicesOf (e' := e') (r := r)).comp
      (f := fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        (Fin L → Configuration e' r 1) ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop))
  have hF : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (Fin L → Configuration e' r 1) ↦ (∏ l, g (q.2 l)) * ∏ l : Fin (L + 1),
        stepHeat (slabSlicesOf q.1.1 q.2 q.1.2 l.castSucc)
          (slabSlicesOf q.1.1 q.2 q.1.2 l.succ) := by
    refine (Finset.measurable_prod _ fun l _ ↦ hg.comp ((measurable_pi_apply l).comp
      measurable_snd)).mul (Finset.measurable_prod _ fun l _ ↦ ?_)
    have := (measurable_stepHeat (e' := e') hr).comp ((hz l.castSucc).prodMk (hz l.succ))
    exact this
  exact hF.lintegral_prod_right'

theorem heatChain_le (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    (x x' : Configuration e' r 1) :
    heatChain (L := L) g x x' ≤ (ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^
        Fintype.card (CubicalCell Y (Fin n) 1) *
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ) ^ (L + 1) *
        (∫⁻ x, g x) ^ L := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set Mh := ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^
      Fintype.card (CubicalCell Y (Fin n) 1) *
    (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ
  calc heatChain g x x' ≤ ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * Mh ^ (L + 1) :=
        lintegral_mono fun y ↦ by
          gcongr
          calc ∏ l : Fin (L + 1), stepHeat (slabSlicesOf x y x' l.castSucc)
                (slabSlicesOf x y x' l.succ) ≤ ∏ _l : Fin (L + 1), Mh :=
                Finset.prod_le_prod fun l _ ↦ stepHeat_le hr _ _
            _ = Mh ^ (L + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Mh ^ (L + 1) * (∫⁻ x, g x) ^ L := by
        rw [lintegral_mul_const _ (f := fun y : Fin L → Configuration e' r 1 ↦ ∏ l, g (y l))
          (Finset.measurable_prod _ fun l _ ↦ hg.comp (measurable_pi_apply l)), mul_comm]
        congr 1
        rw [volume_pi, lintegral_pi_prod (fun _ ↦ volume) fun _ ↦ hg, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]

theorem lintegral_heatChain_le (hr : 0 < r) {g : Configuration e' r 1 → ℝ≥0∞} (hg : Measurable g)
    (x : Configuration e' r 1) :
    ∫⁻ x', heatChain (L := L) g x x' ≤ (ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^
        Fintype.card (CubicalCell Y (Fin n) 1) *
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ) ^ L *
        ((Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
          ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2))) *
        (∫⁻ x, g x) ^ L := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set Mh := ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^
      Fintype.card (CubicalCell Y (Fin n) 1) *
    (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ
  set S := (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
    ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2))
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
      ∏ l : Fin (L + 1), stepHeat (slabSlicesOf x y x' l.castSucc) (slabSlicesOf x y x' l.succ) ≤
        Mh ^ L * stepHeat (c y) x' := by
    rw [Fin.prod_univ_castSucc]
    gcongr
    · calc ∏ l : Fin L, stepHeat (slabSlicesOf x y x' l.castSucc.castSucc)
            (slabSlicesOf x y x' l.castSucc.succ) ≤ ∏ _l : Fin L, Mh :=
            Finset.prod_le_prod fun l _ ↦ stepHeat_le hr _ _
        _ = Mh ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp [c, slabSlicesOf, Fin.snoc_castSucc]
  have hG : Measurable fun q : Configuration e' r 1 × (Fin L → Configuration e' r 1) ↦
      (∏ l, g (q.2 l)) * (Mh ^ L * stepHeat (c q.2) q.1) := by
    refine (Finset.measurable_prod _ fun l _ ↦ hg.comp ((measurable_pi_apply l).comp
      measurable_snd)).mul (measurable_const.mul ?_)
    have := (measurable_stepHeat (e' := e') hr).comp ((hc.comp measurable_snd).prodMk
      measurable_fst)
    exact this
  calc ∫⁻ x', heatChain g x x'
      ≤ ∫⁻ x', ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) *
          (Mh ^ L * stepHeat (c y) x') :=
        lintegral_mono fun x' ↦ lintegral_mono fun y ↦ by gcongr; exact hprod y x'
    _ = ∫⁻ y : Fin L → Configuration e' r 1, ∫⁻ x', (∏ l, g (y l)) *
          (Mh ^ L * stepHeat (c y) x') :=
        lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ y : Fin L → Configuration e' r 1, (∏ l, g (y l)) * (Mh ^ L * S) := by
        refine lintegral_congr fun y ↦ ?_
        have hm : Measurable fun x' : Configuration e' r 1 ↦ stepHeat (c y) x' :=
          (measurable_stepHeat (e' := e') hr).comp
            (f := fun x' : Configuration e' r 1 ↦ (c y, x')) (by fun_prop)
        rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_stepHeat hr]
    _ = _ := by
        rw [lintegral_mul_const _ (f := fun y : Fin L → Configuration e' r 1 ↦ ∏ l, g (y l))
          (Finset.measurable_prod _ fun l _ ↦ hg.comp (measurable_pi_apply l)), volume_pi,
          lintegral_pi_prod (fun _ ↦ volume) fun _ ↦ hg, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring

variable [Finite J]

/-- **The slab operator of a dominated slab integrand of `L + 1` steps is Hilbert–Schmidt**
([LP] `eq:slab-kernel-bound` for slabs of several steps): if
`‖G(D)_{I' I}‖ ≤ C ω(x) ∏ₗ g(yₗ) ∏ₗ e^{-‖F^el_l‖²/2}` with `C < ∞`, `x` the lower slice, `yₗ` the
interior slices, `ω` square integrable and `g` integrable, the absolute slab kernel is square
integrable: the step heats are bounded and of finite mass, and the interior slices carry their
weights. -/
theorem lintegral_slabAbsKernel_sq_ne_top_of_le_steps (hr : 0 < r)
    {G : SlabData e' r L → Matrix J J ℂ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ω g : Configuration e' r 1 → ℝ≥0∞} (hω : Measurable ω) (hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤)
    (hg : Measurable g) (hgi : ∫⁻ x, g x ≠ ⊤)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * (∏ l : Fin L, g (D.1 l.succ.castSucc)) *
      ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))) :
    ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have hMh : ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^
      Fintype.card (CubicalCell Y (Fin n) 1) *
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (by rw [Measure.pi_univ]; exact ENNReal.prod_ne_top fun _ _ ↦ by simp [boxMeasure₁])
  have hS : (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
      ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by
      rw [Measure.pi_univ]
      exact ENNReal.prod_ne_top fun _ _ ↦ by simp [boxMeasure₁])
      (lintegral_ofReal_exp_neg_sum_sq_lt_top (X := Y) (ι := Fin n) (k := 1)).ne
  exact lintegral_sq_ne_top_of_le_heat hr hC hω hωi (measurable_heatChain hr hg)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hMh) (ENNReal.pow_ne_top hgi))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hMh) hS)
      (ENNReal.pow_ne_top hgi))
    (heatChain_le hr hg) (lintegral_heatChain_le hr hg) (slabAbsKernel_le_steps hr hg hle)

end AbelianGauge
