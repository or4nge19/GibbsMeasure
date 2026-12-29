/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberFold
public import GibbsMeasure.Mathlib.Data.List.OfFnBlocks
public import GibbsMeasure.Model.AbelianGauge.SlabKernelSteps

/-!
# Thick slabs of different heights of the chamber functional

The `k + 2` slabs of one step at the times `e i` group into `K + 2` thick slabs of different
heights, the thick slab `J` of `L J + 1` steps, `k + 2 = ∑_J (L J + 1)`: the step `p` (from the
top) of the thick slab `J` is the slab of one step `thickSlabSigma hk J p` (`∑_{J' < J} (L J' + 1)
+ p`), and its times are `thickTimesSigma hk e : (Σ J, Fin (L J + 1)) ≃ T`, the steps going up
in each thick slab (`thickTimesSigma_castSucc_add`, `thickTimesSigma_last_add`). The data of a
step are those of the slab of one step (`slabStep`, `restrictSlab_oneStepTimes_thickSlabSigma`),
and an ordered product over the slabs of one step is the ordered product over the thick slabs of
the ordered products over their steps (`list_prod_ofFn_thickSlabSigma`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-trace`, §10 `prop:unequal-slabs` (slabs of different heights).
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### The steps of thick slabs of different heights -/

section Steps

variable {K k : ℕ} {L : Fin (K + 2) → ℕ}

/-- The number of steps of the thick slab `j`, `0` past the last. -/
def thickLen (L : Fin (K + 2) → ℕ) (j : ℕ) : ℕ := if h : j < K + 2 then L ⟨j, h⟩ + 1 else 0

theorem thickLen_fin (J : Fin (K + 2)) : thickLen L J = L J + 1 := by
  rw [thickLen, dite_eq_left J.2]

theorem sum_eq_blockStart_thickLen : ∑ J, (L J + 1) = blockStart (thickLen L) (K + 2) :=
  sum_eq_blockStart _ _ fun J ↦ thickLen_fin J

theorem blockStart_thickLen_add_lt (hk : k + 2 = ∑ J, (L J + 1)) (J : Fin (K + 2))
    (p : Fin (L J + 1)) : blockStart (thickLen L) J + p < k + 2 := by
  have h := blockStart_add_le (thickLen L) J.2
  rw [thickLen_fin, ← sum_eq_blockStart_thickLen, ← hk] at h
  have := p.2
  omega

/-- **The slab of one step of the step `p` (from the top) of the thick slab `J`**:
`∑_{J' < J} (L J' + 1) + p`. -/
def thickSlabSigma (hk : k + 2 = ∑ J, (L J + 1)) (J : Fin (K + 2)) (p : Fin (L J + 1)) :
    Fin (k + 2) :=
  ⟨blockStart (thickLen L) J + p, blockStart_thickLen_add_lt hk J p⟩

theorem val_thickSlabSigma (hk : k + 2 = ∑ J, (L J + 1)) (J : Fin (K + 2)) (p : Fin (L J + 1)) :
    (thickSlabSigma hk J p : ℕ) = blockStart (thickLen L) J + p :=
  rfl

/-- Consecutive steps of a thick slab are consecutive slabs of one step. -/
theorem finRotate_thickSlabSigma (hk : k + 2 = ∑ J, (L J + 1)) (J : Fin (K + 2))
    (p : Fin (L J)) :
    finRotate (k + 2) (thickSlabSigma hk J p.castSucc) = thickSlabSigma hk J p.succ := by
  have hlt := blockStart_thickLen_add_lt hk J p.succ
  ext
  rw [finRotate_apply, Fin.val_add_one, ite_eq_right (by
    intro h'
    rw [Fin.ext_iff, Fin.val_last, val_thickSlabSigma, Fin.val_castSucc] at h'
    rw [Fin.val_succ] at hlt
    omega), val_thickSlabSigma, val_thickSlabSigma, Fin.val_castSucc, Fin.val_succ]
  ring

/-- The last step of a thick slab is followed by the first step of the next thick slab. -/
theorem finRotate_thickSlabSigma_last (hk : k + 2 = ∑ J, (L J + 1)) (J : Fin (K + 2)) :
    finRotate (k + 2) (thickSlabSigma hk J (Fin.last (L J))) =
      thickSlabSigma hk (finRotate (K + 2) J) 0 := by
  have htot : blockStart (thickLen L) (K + 2) = k + 2 := by
    rw [← sum_eq_blockStart_thickLen, ← hk]
  by_cases hJ : J = Fin.last (K + 1)
  · subst hJ
    have h1 : thickSlabSigma hk (Fin.last (K + 1)) (Fin.last (L (Fin.last (K + 1)))) =
        Fin.last (k + 1) := by
      have hlen := thickLen_fin (L := L) (Fin.last (K + 1))
      simp only [Fin.val_last] at hlen
      have h := blockStart_succ (thickLen L) (K + 1)
      rw [htot, hlen] at h
      ext
      simp only [val_thickSlabSigma, Fin.val_last]
      omega
    rw [h1, finRotate_last, finRotate_last]
    ext
    rw [val_thickSlabSigma, Fin.val_zero, Fin.val_zero, Fin.val_zero, blockStart_zero]
  · have hJl : (J : ℕ) + 1 < K + 2 := by
      rw [Fin.ext_iff, Fin.val_last] at hJ
      omega
    have hfr : finRotate (K + 2) J = ⟨J + 1, hJl⟩ := by
      ext
      rw [finRotate_apply, Fin.val_add_one, ite_eq_right hJ]
    have hstart : blockStart (thickLen L) (J + 1) = blockStart (thickLen L) J + (L J + 1) := by
      rw [blockStart_succ, thickLen_fin]
    have hlt : blockStart (thickLen L) J + L J + 1 < k + 2 := by
      have h := blockStart_thickLen_add_lt hk ⟨J + 1, hJl⟩ 0
      simp only [Fin.val_zero, add_zero] at h
      omega
    ext
    rw [finRotate_apply, Fin.val_add_one, ite_eq_right (by
      intro h'
      rw [Fin.ext_iff, Fin.val_last, val_thickSlabSigma, Fin.val_last] at h'
      omega), hfr, val_thickSlabSigma, val_thickSlabSigma, Fin.val_last, Fin.val_zero, add_zero,
      hstart]
    ring

/-- **An ordered product over the slabs of one step is the ordered product over the thick slabs
of the ordered products over their steps** (from the top). -/
theorem list_prod_ofFn_thickSlabSigma {M : Type*} [Monoid M] (hk : k + 2 = ∑ J, (L J + 1))
    (f : Fin (k + 2) → M) :
    (List.ofFn f).prod =
      (List.ofFn fun J ↦ (List.ofFn fun p : Fin (L J + 1) ↦ f (thickSlabSigma hk J p)).prod).prod
    := by
  have htot : k + 2 = blockStart (thickLen L) (K + 2) := by
    rw [← sum_eq_blockStart_thickLen, ← hk]
  set g : ℕ → M := fun i ↦ if h : i < k + 2 then f ⟨i, h⟩ else 1
  have hf : f = fun i : Fin (k + 2) ↦ g i := funext fun i ↦ by simp [g, i.2]
  rw [hf, List.ofFn_congr htot]
  simp only [Fin.val_cast]
  rw [List.prod_ofFn_eq_prod_blocks (thickLen L) g (K + 2)]
  refine congrArg List.prod (congrArg List.ofFn (funext fun J ↦ ?_))
  rw [List.ofFn_congr (thickLen_fin J)]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p ↦ ?_))
  simp only [Fin.val_cast]
  rfl

variable {T : Type*} [AddCommGroup T]

/-- **The times of thick slabs of different heights**: the step `l` (from the bottom) of the thick
slab `J` is the slab of one step `thickSlabSigma hk J l.rev`. -/
def thickTimesSigma (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T) :
    (Σ J : Fin (K + 2), Fin (L J + 1)) ≃ T :=
  ((Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm).trans
    (finSigmaFinEquiv.trans (finCongr hk.symm))).trans e

omit [AddCommGroup T] in
theorem thickTimesSigma_apply (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    (J : Fin (K + 2)) (l : Fin (L J + 1)) :
    thickTimesSigma hk e ⟨J, l⟩ = e (thickSlabSigma hk J l.rev) := by
  change e (finCongr hk.symm (finSigmaFinEquiv ⟨J, Fin.revPerm l⟩)) = _
  congr 1
  ext
  rw [finCongr_apply, Fin.val_cast, val_thickSlabSigma, Fin.revPerm_apply]
  exact val_finSigmaFinEquiv (fun J ↦ L J + 1) (thickLen L) thickLen_fin J l.rev

theorem thickTimesSigma_castSucc_add {τ : T} (hk : k + 2 = ∑ J, (L J + 1)) {e : Fin (k + 2) ≃ T}
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (J : Fin (K + 2)) (l : Fin (L J)) :
    thickTimesSigma hk e ⟨J, l.castSucc⟩ + τ = thickTimesSigma hk e ⟨J, l.succ⟩ := by
  rw [thickTimesSigma_apply, thickTimesSigma_apply, Fin.rev_castSucc, Fin.rev_succ,
    ← finRotate_thickSlabSigma hk J l.rev, he]

theorem thickTimesSigma_last_add {τ : T} (hk : k + 2 = ∑ J, (L J + 1)) {e : Fin (k + 2) ≃ T}
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (J : Fin (K + 2)) :
    thickTimesSigma hk e ⟨J, Fin.last (L J)⟩ + τ =
      thickTimesSigma hk e ⟨(finRotate (K + 2)).symm J, 0⟩ := by
  rw [thickTimesSigma_apply, thickTimesSigma_apply, Fin.rev_last, Fin.rev_zero]
  have h := he (thickSlabSigma hk ((finRotate (K + 2)).symm J)
    (Fin.last (L ((finRotate (K + 2)).symm J))))
  rw [finRotate_thickSlabSigma_last, Equiv.apply_symm_apply] at h
  exact h

end Steps

/-! ### The data of a step -/

section StepData

variable {Y : Type*} [AddCommGroup Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

/-- **The data of the step `l`** (from the bottom) of a slab of `L + 1` steps, as a slab of one
step. -/
def slabStep (D : SlabData e' r L) (l : Fin (L + 1)) : SlabData e' r 0 :=
  (![D.1 l.castSucc, D.1 l.succ], fun _ ↦ D.2.1 l, fun _ ↦ D.2.2 l)

theorem slabStep_reflectSlabData (D : SlabData e' r L) (l : Fin (L + 1)) :
    slabStep (reflectSlabData D) l = reflectSlabData (slabStep D l.rev) := by
  refine Prod.ext (funext fun m ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_))
  · fin_cases m
    · simp [slabStep, reflectSlabData, Fin.rev_castSucc]
    · simp [slabStep, reflectSlabData, Fin.rev_succ]
  · simp [slabStep, reflectSlabData]
  · simp [slabStep, reflectSlabData]

theorem measurable_slabStep (l : Fin (L + 1)) :
    Measurable fun D : SlabData e' r L ↦ slabStep D l := by
  refine (Measurable.of_eval fun m ↦ ?_).prodMk
    ((Measurable.of_eval fun _ ↦ (measurable_pi_apply l).comp measurable_snd.fst).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply l).comp measurable_snd.snd))
  fin_cases m
  · change Measurable fun D : SlabData e' r L ↦ D.1 l.castSucc
    exact (measurable_pi_apply _).comp measurable_fst
  · change Measurable fun D : SlabData e' r L ↦ D.1 l.succ
    exact (measurable_pi_apply _).comp measurable_fst

variable {T : Type*} [AddCommGroup T] {τ : T} {K k : ℕ} {L : Fin (K + 2) → ℕ}

/-- **The slab of one step of a step of a thick slab** has the data of the step. -/
theorem restrictSlab_oneStepTimes_thickSlabSigma (hk : k + 2 = ∑ J, (L J + 1))
    {e : Fin (k + 2) ≃ T} (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (J : Fin (K + 2))
    (l : Fin (L J + 1)) (x : Configuration (timeSteps τ e') r 1) :
    restrictSlab τ e' r (oneStepTimes e) (thickSlabSigma hk J l.rev) (sliceData τ e' r x) =
      slabStep (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r x)) l := by
  rw [restrictSlab_oneStepTimes, ← thickTimesSigma_apply]
  refine Prod.ext (funext fun m ↦ ?_) (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_))
  · fin_cases m
    · simp [slabStep, restrictSlabSigma, sliceData, slabTimeSigma_castSucc]
    · simp only [slabStep, restrictSlabSigma, sliceData, Fin.isValue, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [slabTimeSigma_succ (thickTimesSigma_castSucc_add hk he)]
  · rfl
  · rfl

end StepData

/-! ### The chamber functional over thick slabs of different heights -/

section Chamber

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

variable (s) in
/-- **The step-product integrand of a thick slab** of `L + 1` steps: a scalar `G` of its data
times the ordered product, from the top step to the bottom one, of the symmetric slab integrands
of its steps with their half-slab insertions `Yu p`, `Yl p` (`p` counted from the top). -/
noncomputable def stepChamberIntegrand {L : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (G : SlabData e' r L → ℂ)
    (Yu Yl : Fin (L + 1) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r L) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  G D • (List.ofFn fun p ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (Yu p) (Yl p)
    (slabStep D p.rev)).prod

variable {K k : ℕ} {L : Fin (K + 2) → ℕ}

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The trace of the symmetric slab integrands of one step regrouped by thick slabs**, with a
scalar `G J` of the data of each thick slab. -/
theorem mul_trace_prod_chamberSymSlabIntegrand_eq_heights (hk : k + 2 = ∑ J, (L J + 1))
    {e : Fin (k + 2) ≃ T} (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (G : (J : Fin (K + 2)) → SlabData e' r (L J) → ℂ) (x : Configuration (timeSteps τ e') r 1) :
    (∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r x))) *
      trace (List.ofFn fun i ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (Yu i) (Yl i)
        (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x))).prod =
      trace (List.ofFn fun J ↦ stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
        (fun p ↦ Yu (thickSlabSigma hk J p)) (fun p ↦ Yl (thickSlabSigma hk J p))
        (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r x))).prod := by
  rw [list_prod_ofFn_thickSlabSigma hk]
  simp only [stepChamberIntegrand, List.prod_ofFn_smul, trace_smul, smul_eq_mul]
  congr 3
  refine List.ofFn_inj.2 (funext fun J ↦ ?_)
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun p ↦ ?_))
  have h := restrictSlab_oneStepTimes_thickSlabSigma (τ := τ) hk he J p.rev x
  rw [Fin.rev_rev] at h
  rw [h]

open MeasureTheory in
/-- **The chamber functional with scalar insertions of thick slabs of different heights**: with
half-slab insertions `Yu i`, `Yl i` of the slabs of one step and scalars `G J` of the data of the
thick slabs, the chamber functional is the integral of the trace of the step-product integrands
of the thick slabs ([LP] `eq:slab-trace` for slabs of different heights, before the slab
operators). -/
theorem chamberFunctional_heights_eq_integral_trace (hk : k + 2 = ∑ J, (L J + 1))
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i D,
      Yu i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i D,
      Yl i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (G : (J : Fin (K + 2)) → SlabData e' r (L J) → ℂ) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) •
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks
          (fun i ↦ Yu i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c))))
          (fun i ↦ Yl i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c)))) j)).prod) =
      ∫ x : Configuration (timeSteps τ e') r 1, trace (List.ofFn fun J ↦
        stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
          (fun p ↦ Yu (thickSlabSigma hk J p)) (fun p ↦ Yl (thickSlabSigma hk J p))
          (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r x))).prod := by
  rw [chamberFunctional_eq_integral, ← integral_configurationCongr (fun_timeHom_single τ e')]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  rw [← mul_trace_prod_chamberSymSlabIntegrand_eq_heights τ e' hk he]
  set g := ∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
    (configurationCongr r 1 (fun_timeHom_single τ e') c)))
  rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]
  congr 1
  refine Eq.trans ?_ ((exp_mul_berezin_exp_chamberDirac_mul_eq_trace τ e' e he hγ hγγ hγ0 hev w
    ρ M bgs t₀ Yu Yl hYu hYl (configurationCongr r 1 (fun_timeHom_single τ e') c)).trans
      ((trace_prod_chamberSlabIntegrand_seam τ e' γ w ρ M ev bgs (e.symm t₀) Yu Yl
        (fun i ↦ restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c))) (fun i ↦ hYu i _)
        fun i ↦ hYl i _).trans
        (trace_prod_chamberSlabIntegrand_eq_sym τ e' hw0 hwl hρ hev γ M bgs Yu Yl _
          (restrictSlab_oneStepTimes_finRotate τ e' he
            (configurationCongr r 1 (fun_timeHom_single τ e') c)))))
  rw [fieldStrength_configurationCongr, linkField_configurationCongr]

end Chamber

/-! ### Products of matrices: measurability and entry bounds -/

section MatrixProd

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_list_prod_ofFn_apply [MeasurableSpace α] {N : ℕ} {A : Fin N → α → Matrix ι ι ℂ}
    (hA : ∀ p i j, Measurable fun a ↦ A p a i j) (i j : ι) :
    Measurable fun a ↦ (List.ofFn fun p ↦ A p a).prod i j := by
  induction N generalizing i j with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact measurable_const
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (hA 0 i k).mul (ih (fun p ↦ hA p.succ) k j)

/-- **The entries of a product of `N` matrices** are at most `|ι|^N` times the product of bounds
of the entries of the factors. -/
theorem enorm_list_prod_ofFn_apply_le {N : ℕ} (A : Fin N → Matrix ι ι ℂ) {a : Fin N → ENNReal}
    (hA : ∀ p i j, ‖A p i j‖ₑ ≤ a p) (i j : ι) :
    ‖(List.ofFn A).prod i j‖ₑ ≤ (Fintype.card ι : ENNReal) ^ N * ∏ p, a p := by
  induction N generalizing i j with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, pow_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, Matrix.one_apply]
    split_ifs <;> simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.prod_univ_succ, pow_succ]
    calc ‖∑ k, A 0 i k * (List.ofFn fun p ↦ A p.succ).prod k j‖ₑ
        ≤ ∑ k, ‖A 0 i k * (List.ofFn fun p ↦ A p.succ).prod k j‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ _k : ι, a 0 * ((Fintype.card ι : ENNReal) ^ N * ∏ p : Fin N, a p.succ) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [enorm_mul]
            exact mul_le_mul' (hA 0 i k) (ih (fun p ↦ A p.succ) (fun p ↦ hA p.succ) k j)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

end MatrixProd

/-! ### The step-product integrand: measurability and the Hilbert–Schmidt bound -/

section Bound

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {L : ℕ}

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The step-product integrand with fixed insertions has measurable entries.** -/
theorem measurable_stepChamberIntegrand_const (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    {G : SlabData e' r L → ℂ} (hG : Measurable G)
    (Yu Yl : Fin (L + 1) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun D : SlabData e' r L ↦ stepChamberIntegrand τ e' s γ w ρ M ev bgs G
      (fun p _ ↦ Yu p) (fun p _ ↦ Yl p) D I I' := by
  simp only [stepChamberIntegrand, Matrix.smul_apply, smul_eq_mul]
  exact hG.mul (measurable_list_prod_ofFn_apply (fun p i j ↦
    (measurable_chamberSymSlabIntegrand_const τ e' γ w ρ M ev bgs (Yu p) (Yl p) i j).comp
      (measurable_slabStep p.rev)) I I')

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric slab integrand with fixed insertions is Gaussian dominated at both mirrors**:
`‖G♯(D)_{I I'}‖ ≤ K e^{-‖F(x')‖²/4} e^{-‖F(x)‖²/4} e^{-‖F^el‖²/2}`. -/
theorem enorm_chamberSymSlabIntegrand_const_le' (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) {K : ℝ}
    (hK : ∀ z I I', ‖chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl z I I'‖ ≤ K)
    (D : SlabData e' r 0) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu) (fun _ ↦ Yl) D I I'‖ₑ ≤
      ENNReal.ofReal K *
        (ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 1) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2))) := by
  change ‖(((Real.exp _ * Real.exp _ * Real.exp _ : ℝ) : ℂ) • chamberSymSlabMatrix τ e' s γ w ρ M
    ev Yu Yl (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0)) I I'‖ₑ ≤ _
  rw [Matrix.smul_apply, smul_eq_mul, enorm_mul, enorm_complex_ofReal,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le), ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le), ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK _ _ _)

/-- The Gaussian weights of the mirrors of the steps of a thick slab recombine: the interior
slices carry `e^{-‖F‖²/2}`, the lower mirror `e^{-‖F‖²/4}` and the upper mirror at most `1`. -/
theorem prod_steps_gauss_le (a : Fin (L + 2) → ENNReal) (ha : ∀ m, a m ≤ 1) :
    ∏ l : Fin (L + 1), a l.succ * a l.castSucc ≤
      a 0 * ∏ m : Fin L, (a m.succ.castSucc * a m.succ.castSucc) := by
  rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc (f := fun l : Fin (L + 1) ↦ a l.succ),
    Fin.prod_univ_succ (f := fun l : Fin (L + 1) ↦ a l.castSucc), Finset.prod_mul_distrib]
  simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc]
  calc (∏ i : Fin L, a i.succ.castSucc) * a (Fin.last (L + 1)) *
        (a 0 * ∏ i : Fin L, a i.succ.castSucc)
      ≤ (∏ i : Fin L, a i.succ.castSucc) * 1 * (a 0 * ∏ i : Fin L, a i.succ.castSucc) := by
        gcongr
        exact ha _
    _ = _ := by ring

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The step-product integrand with fixed insertions and a bounded scalar is Gaussian
dominated**: `‖G(D)_{I I'}‖ ≤ C e^{-‖F(x)‖²/4} ∏ₘ e^{-‖F(yₘ)‖²/2} ∏ₗ e^{-‖F^el_l‖²/2}`, `x` the
lower mirror and `yₘ` the interior slices. -/
theorem enorm_stepChamberIntegrand_const_le (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    {G : SlabData e' r L → ℂ} {CG : ℝ} (hG : ∀ D, ‖G D‖ ≤ CG)
    (Yu Yl : Fin (L + 1) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    {K : Fin (L + 1) → ℝ}
    (hK : ∀ p z I I', ‖chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev (Yu p) (Yl p) z I I'‖ ≤
      K p)
    (D : SlabData e' r L) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖stepChamberIntegrand τ e' s γ w ρ M ev bgs G (fun p _ ↦ Yu p) (fun p _ ↦ Yl p) D I I'‖ₑ ≤
      ENNReal.ofReal CG * ((Fintype.card (Finset (SlabIndex s n Y ×ₗ Fin 2)) : ENNReal) ^
          (L + 1) * ∏ p, ENNReal.ofReal (K p)) *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        (∏ m : Fin L,
          ENNReal.ofReal (Real.exp
            (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
        ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)) := by
  set A : Fin (L + 2) → ENNReal := fun m ↦
    ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m) q ^ 2) / 4))
  set E : Fin (L + 1) → ENNReal := fun l ↦
    ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))
  have hA1 : ∀ m, A m ≤ 1 := fun m ↦ ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by norm_num)))
  have hAA : ∀ m, A m * A m = ENNReal.ofReal
      (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m) q ^ 2) / 2)) := fun m ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hstep : ∀ p (i j : Finset (SlabIndex s n Y ×ₗ Fin 2)),
      ‖chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu p) (fun _ ↦ Yl p)
        (slabStep D p.rev) i j‖ₑ ≤
        ENNReal.ofReal (K p) * (A p.rev.succ * A p.rev.castSucc * E p.rev) := fun p i j ↦
    enorm_chamberSymSlabIntegrand_const_le' τ e' γ w ρ M ev bgs (Yu p) (Yl p) (hK p) _ i j
  have hprod := enorm_list_prod_ofFn_apply_le _ hstep I I'
  have hre : ∏ p : Fin (L + 1), ENNReal.ofReal (K p) * (A p.rev.succ * A p.rev.castSucc *
      E p.rev) = (∏ p, ENNReal.ofReal (K p)) *
        ((∏ l : Fin (L + 1), A l.succ * A l.castSucc) * ∏ l, E l) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 2
    · exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
    · exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hre] at hprod
  have hG' : ‖G D‖ₑ ≤ ENNReal.ofReal CG := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hG D)
  rw [stepChamberIntegrand, Matrix.smul_apply, smul_eq_mul, enorm_mul]
  calc ‖G D‖ₑ * ‖(List.ofFn fun p ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs
        (fun _ ↦ Yu p) (fun _ ↦ Yl p) (slabStep D p.rev)).prod I I'‖ₑ
      ≤ ENNReal.ofReal CG * ((Fintype.card (Finset (SlabIndex s n Y ×ₗ Fin 2)) : ENNReal) ^
          (L + 1) * ((∏ p, ENNReal.ofReal (K p)) *
            ((A 0 * ∏ m : Fin L, (A m.succ.castSucc * A m.succ.castSucc)) * ∏ l, E l))) := by
        gcongr
        exact hprod.trans (by gcongr; exact prod_steps_gauss_le A hA1)
    _ = _ := by
        simp only [hAA, A, E]
        ring

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The step-product slab operator with fixed insertions and a bounded scalar is
Hilbert–Schmidt** ([LP] `eq:slab-kernel-bound` for slabs of several steps). -/
theorem lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) {G : SlabData e' r L → ℂ} {CG : ℝ}
    (hG : ∀ D, ‖G D‖ ≤ CG) (Yu Yl : Fin (L + 1) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ∫⁻ p, slabAbsKernel (stepChamberIntegrand τ e' s γ w ρ M ev bgs G (fun p _ ↦ Yu p)
        (fun p _ ↦ Yl p)) p ^ 2
      ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := by
  choose K hK using fun p ↦ exists_norm_chamberSymSlabMatrix_le τ e' (r := r) hr γ w ρ M ev
    (Yu p) (Yl p)
  have hmeas (c : ℝ) : Measurable fun x : Configuration e' r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / c)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun q _ ↦ ((measurable_pi_apply q).comp measurable_fieldStrength).pow_const 2).neg.div_const
        c))
  have hint : ∫⁻ x : Configuration e' r 1,
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) ≠ ⊤ := by
    have := lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this.ne
  have hsq (x : Configuration e' r 1) :
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)) ^ 2 =
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  refine lintegral_slabAbsKernel_sq_ne_top_of_le_steps_maxwell hr
    (C := ENNReal.ofReal CG * ((Fintype.card (Finset (SlabIndex s n Y ×ₗ Fin 2)) : ENNReal) ^
      (L + 1) * ∏ p, ENNReal.ofReal (K p)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top))) (hmeas 4)
    (by simp only [hsq]; exact hint) (hmeas 2) hint fun D I' I ↦ ?_
  exact enorm_stepChamberIntegrand_const_le τ e' γ w ρ M ev bgs hG Yu Yl hK D I' I

end Bound

end AbelianGauge
