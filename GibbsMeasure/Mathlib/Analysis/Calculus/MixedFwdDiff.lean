/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.MixedFwdDiff
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed differences are integrals of mixed derivatives

The fundamental theorem of calculus on the cube. Let `f : V → F` be `Cⁿ` on an open set containing
the parallelepiped `{y + ∑ᵢ tᵢ hᵢ | t ∈ [0, 1]^s}` spanned by steps `hᵢ`, `i ∈ s`. Then the mixed
forward difference (`mixedFwdDiff`) is the integral over the cube of the mixed derivative:

`Δ_s f (y) = ∫_{[0,1]^s} D^n f (y + ∑_{i ∈ s} tᵢ hᵢ) (h (e 0), …, h (e (n - 1))) dt`

for every enumeration `e : Fin n ≃ s` (so the integral does not depend on the order of the
derivatives, without any symmetry of `D^n f`):

* `mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv` (steps `Fin n → V`), by induction on `n`:
  the last step is a one-variable fundamental theorem of calculus (`fwdDiff_eq_setIntegral_fderiv`)
  at the vertices of the remaining cube, the mixed difference passes under the integral
  (`mixedFwdDiff_integral`), and Fubini splits off the last coordinate
  (`setIntegral_Icc_fin_succ`);
* `mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv_of_equiv` (steps indexed by a finite type) and
  `mixedFwdDiff_eq_setIntegral_iteratedFDeriv` (steps `h i`, `i ∈ s`, integral over `[0, 1]^s`).

With Newton's formula `sum_powerset_mixedFwdDiff` and the decoupling of the mixed differences
`mixedFwdDiff_eq_zero_of_not_subset`, this is Bałaban's decoupling expansion (CMP 116
(1.9)–(1.10)) in the integral form in which he writes it:

* `sum_powerset_setIntegral_iteratedFDeriv` (1.9):
  `f (y + ∑_{i ∈ s} hᵢ) = ∑_{t ⊆ s} ∫_{[0,1]^t} (∏_{i ∈ t} ∂_{hᵢ}) f (y + ∑_{i ∈ t} uᵢ hᵢ) du`;
  on the unit cube, `eq_sum_setIntegral_iteratedFDeriv_extend`:
  `E 1 = ∑_{σ ⊆ ι} ∫_{[0,1]^σ} (∏_{Δ ∈ σ} ∂_{s(Δ)}) E (s_σ, 0_{σᶜ}) ds`;
* `setIntegral_iteratedFDeriv_eq_zero_of_not_subset`,
  `sum_powerset_filter_setIntegral_iteratedFDeriv` (1.10): a term vanishes when a derivative
  falls on a coordinate that `f` does not see at the vertices of the face, such as one whose cube
  is not in the component of the root.

The hypotheses on the values of `f` in (1.10) are only at the vertices of the faces, as for the
mixed differences, which need no differentiability.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory fwdDiff

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **The fundamental theorem of calculus along a segment**: if `f` is `C¹` on an open set
containing `[x, x + v]`, then `f (x + v) - f x = ∫_{[0,1]} ∂_v f (x + τ v) dτ`. -/
theorem fwdDiff_eq_setIntegral_fderiv {f : V → F} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {x v : V} (hxv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • v ∈ U) :
    Δ_[v] f x = ∫ τ in Set.Icc (0 : ℝ) 1, fderiv ℝ f (x + τ • v) v := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    fwdDiff]
  have hmem : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, x + τ • v ∈ U := fun τ hτ =>
    hxv τ (by rwa [Set.uIcc_of_le zero_le_one] at hτ)
  have hcont : ContinuousOn (fun τ : ℝ => fderiv ℝ f (x + τ • v) v) (Set.uIcc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun τ hτ => hmem τ hτ).clm_apply continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => f (x + τ • v))
    (fun τ hτ => ?_) hcont.intervalIntegrable]
  · simp
  · have hd := ((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hmem τ hτ))).hasFDerivAt
    simpa [Function.comp_def] using hd.comp_hasDerivAt τ
      (HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id τ) v))

omit [CompleteSpace F] in
/-- A mixed difference of a parametric integral is the integral of the mixed differences, when the
integrand is integrable at every vertex. -/
theorem mixedFwdDiff_integral {ι α M : Type*} [DecidableEq ι] [AddCommMonoid M]
    [MeasurableSpace α] {μ : Measure α} (h : ι → M) (s : Finset ι) (G : α → M → F) (y : M)
    (hG : ∀ t ⊆ s, Integrable (fun a => G a (y + ∑ i ∈ t, h i)) μ) :
    mixedFwdDiff h s (fun x => ∫ a, G a x ∂μ) y = ∫ a, mixedFwdDiff h s (G a) y ∂μ := by
  simp only [mixedFwdDiff, ← Int.cast_smul_eq_zsmul ℝ]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun t ht => (hG t (mem_powerset.1 ht)).smul _

omit [CompleteSpace F] in
/-- The `n`-th derivative of `z ↦ ∂_v f (z + a)` in the directions `init m` is the `n + 1`-st
derivative of `f` at `z + a` in the directions `m`, `v = m (last n)`. -/
theorem iteratedFDeriv_fderiv_comp_add_apply {n : ℕ} {f : V → F} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) {x a : V} (hx : x + a ∈ U) (m : Fin (n + 1) → V) :
    iteratedFDeriv ℝ n (fun z => fderiv ℝ f (z + a) (m (Fin.last n))) x (Fin.init m) =
      iteratedFDeriv ℝ (n + 1) f (x + a) m := by
  have hf' : ContDiffOn ℝ n (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by push_cast; rfl)
  have ht : ContDiffAt ℝ n (fun z : V => z + a) x := ContDiffAt.add contDiffAt_id contDiffAt_const
  have hd : ContDiffAt ℝ n (fun z => fderiv ℝ f (z + a)) x :=
    ContDiffAt.comp x (hf'.contDiffAt (hU.mem_nhds hx)) ht
  have hc := (ContinuousLinearMap.apply ℝ F (m (Fin.last n))).iteratedFDeriv_comp_left hd le_rfl
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun y => fderiv ℝ f y) n a x
  rw [iteratedFDeriv_succ_apply_right, ← h2]
  exact congrArg (fun T => T (Fin.init m)) hc

omit [CompleteSpace F] in
/-- **Fubini on the unit cube**, splitting off the last coordinate. -/
theorem setIntegral_Icc_fin_succ {n : ℕ} (φ : (Fin (n + 1) → ℝ) → F)
    (hφ : IntegrableOn φ (Set.Icc 0 1)) :
    ∫ u in Set.Icc (0 : Fin (n + 1) → ℝ) 1, φ u =
      ∫ τ in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : Fin n → ℝ) 1, φ (Fin.snoc t τ) := by
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hpi : ∀ k : ℕ, (volume : Measure (Fin k → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ => ν := fun k => by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)).symm
  rw [IntegrableOn, hpi] at hφ
  have hint : Integrable (fun p => φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
      (Fin.last n)).symm p)) (ν.prod (Measure.pi fun _ => ν)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hφ
  rw [hpi, hpi, ← mp.integral_comp', integral_prod _ hint]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]

omit [CompleteSpace F] in
/-- The iterated derivatives of a function `Cⁿ` on an open set are continuous there. -/
theorem ContDiffOn.continuousOn_iteratedFDeriv_of_isOpen {n : ℕ} {f : V → F} {U : Set V}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) :
    ContinuousOn (iteratedFDeriv ℝ n f) U :=
  (hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
    (iteratedFDerivWithin_of_isOpen n hU).symm

/-- **Mixed differences as integrals of mixed derivatives** (the fundamental theorem of calculus
on the cube), steps indexed by `Fin n`: if `f` is `Cⁿ` on an open set containing the
parallelepiped `{y + ∑ᵢ tᵢ hᵢ | t ∈ [0, 1]ⁿ}`, then
`Δ_{h 0} ⋯ Δ_{h (n-1)} f (y) = ∫_{[0,1]ⁿ} D^n f (y + ∑ᵢ tᵢ hᵢ) (h 0, …, h (n-1)) dt`. -/
theorem mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv {n : ℕ} {f : V → F} {U : Set V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (h : Fin n → V) (y : V)
    (hyU : ∀ t ∈ Set.Icc (0 : Fin n → ℝ) 1, y + ∑ i, t i • h i ∈ U) :
    mixedFwdDiff h univ f y =
      ∫ t in Set.Icc (0 : Fin n → ℝ) 1, iteratedFDeriv ℝ n f (y + ∑ i, t i • h i) h := by
  induction n generalizing f U y with
  | zero =>
    have hv : volume.real (Set.Icc (0 : Fin 0 → ℝ) 1) = 1 := by
      simp [measureReal_def, Real.volume_Icc_pi]
    simp only [univ_eq_empty, mixedFwdDiff_empty, sum_empty, add_zero, iteratedFDeriv_zero_apply,
      setIntegral_const, hv, one_smul]
  | succ n ih =>
    set v := h (Fin.last n) with hv
    set h' : Fin n → V := Fin.init h with hh'
    have hsnoc : ∀ (t : Fin n → ℝ) (τ : ℝ),
        y + ∑ i, (Fin.snoc t τ : Fin (n + 1) → ℝ) i • h i = y + ∑ i, t i • h' i + τ • v := by
      intro t τ
      simp [Fin.sum_univ_castSucc, hh', hv, Fin.init, add_assoc]
    have hmem : ∀ t ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        y + ∑ i, t i • h' i + τ • v ∈ U := by
      intro t ht τ hτ
      rw [← hsnoc]
      refine hyU _ ⟨fun i => ?_, fun i => ?_⟩
      · cases i using Fin.lastCases with
        | last => simpa using hτ.1
        | cast i => simpa using ht.1 i
      · cases i using Fin.lastCases with
        | last => simpa using hτ.2
        | cast i => simpa using ht.2 i
    -- the vertices of the cube of `h'`
    have hvert : ∀ u ⊆ (univ : Finset (Fin n)), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        y + ∑ i ∈ u, h' i + τ • v ∈ U := by
      intro u _ τ hτ
      have := hmem (fun i => if i ∈ u then 1 else 0) ⟨fun i => by
        by_cases hi : i ∈ u <;> simp [hi], fun i => by by_cases hi : i ∈ u <;> simp [hi]⟩ τ hτ
      simpa [ite_smul, Finset.sum_ite_mem] using this
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hcont : ∀ x : V, (∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • v ∈ U) →
        ContinuousOn (fun τ : ℝ => fderiv ℝ f (x + τ • v) v) (Set.Icc 0 1) := fun x hx =>
      ((hf1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun τ hτ => hx τ hτ).clm_apply continuousOn_const
    have huniv : (univ : Finset (Fin (n + 1))) = insert (Fin.last n) (univ.map Fin.castSuccEmb) :=
      by rw [Fin.univ_castSuccEmb, cons_eq_insert]
    have hL : mixedFwdDiff h univ f y = mixedFwdDiff h' univ (Δ_[v] f) y := by
      rw [huniv, mixedFwdDiff_insert' h f (by simp), mixedFwdDiff_map]
      rfl
    rw [hL, mixedFwdDiff_congr h' (Δ_[v] f) (g := fun x => ∫ τ in Set.Icc (0 : ℝ) 1,
        fderiv ℝ f (x + τ • v) v) fun u hu => fwdDiff_eq_setIntegral_fderiv hU hf1 (hvert u hu),
      mixedFwdDiff_integral h' univ (fun τ x => fderiv ℝ f (x + τ • v) v) y fun u hu =>
        (hcont _ (hvert u hu)).integrableOn_compact isCompact_Icc]
    have hφ : IntegrableOn
        (fun u : Fin (n + 1) → ℝ => iteratedFDeriv ℝ (n + 1) f (y + ∑ i, u i • h i) h)
        (Set.Icc (0 : Fin (n + 1) → ℝ) 1) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine (ContinuousMultilinearMap.apply ℝ (fun _ => V) F h).continuous.comp_continuousOn
        ((hf.continuousOn_iteratedFDeriv_of_isOpen hU).comp
          (continuous_const.add (continuous_finsetSum _ fun i _ =>
            (continuous_apply i).smul continuous_const)).continuousOn hyU)
    rw [setIntegral_Icc_fin_succ _ hφ]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
    have hf' : ContDiffOn ℝ n (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by push_cast; rfl)
    have ht : ContDiffOn ℝ n (fun z : V => z + τ • v) ((· + τ • v) ⁻¹' U) :=
      ContDiffOn.add contDiffOn_id contDiffOn_const
    have hfτ : ContDiffOn ℝ n (fun x => fderiv ℝ f (x + τ • v) v) ((· + τ • v) ⁻¹' U) :=
      (hf'.comp ht fun _ hx => hx).clm_apply contDiffOn_const
    rw [ih (hU.preimage (continuous_id.add continuous_const)) hfτ h' y fun t ht => hmem t ht τ hτ]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [hsnoc]
    exact iteratedFDeriv_fderiv_comp_add_apply hU hf (hmem t ht τ hτ) h

/-- **Mixed differences as integrals of mixed derivatives**, steps indexed by a finite type `κ`:
if `f` is `Cⁿ` on an open set containing `{y + ∑ᵢ tᵢ hᵢ | t ∈ [0, 1]^κ}`, then for every
enumeration `e : Fin n ≃ κ`, `Δ_κ f (y) = ∫_{[0,1]^κ} D^n f (y + ∑ᵢ tᵢ hᵢ) (h ∘ e) dt`. In
particular the integral does not depend on the enumeration. -/
theorem mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv_of_equiv {κ : Type*} [Fintype κ]
    [DecidableEq κ] {n : ℕ} (e : Fin n ≃ κ) {f : V → F} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (h : κ → V) (y : V)
    (hyU : ∀ t ∈ Set.Icc (0 : κ → ℝ) 1, y + ∑ i, t i • h i ∈ U) :
    mixedFwdDiff h univ f y =
      ∫ t in Set.Icc (0 : κ → ℝ) 1, iteratedFDeriv ℝ n f (y + ∑ i, t i • h i) (h ∘ e) := by
  set Φ : (Fin n → ℝ) ≃ᵐ (κ → ℝ) := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
  have hΦ : ∀ t i, Φ t i = t (e.symm i) := fun _ _ => rfl
  have hsum : ∀ t : Fin n → ℝ, ∑ i, Φ t i • h i = ∑ l, t l • (h ∘ e) l := fun t => by
    simp only [hΦ, Function.comp_apply]
    exact (e.sum_comp fun i => t (e.symm i) • h i).symm.trans (by simp)
  have hpre : Φ ⁻¹' Set.Icc (0 : κ → ℝ) 1 = Set.Icc 0 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, hΦ, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h => ⟨fun l => by simpa using h.1 (e l), fun l => by simpa using h.2 (e l)⟩,
      fun h => ⟨fun i => h.1 _, fun i => h.2 _⟩⟩
  have hmp : MeasurePreserving Φ :=
    volume_preserving_arrowCongr' e _ (MeasurePreserving.id volume)
  have hL : mixedFwdDiff h univ f y = mixedFwdDiff (h ∘ e) univ f y := by
    conv_lhs => rw [← map_univ_equiv e]
    rw [mixedFwdDiff_map]
    rfl
  rw [hL, mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv hU hf
    (h ∘ e) y fun t ht => by rw [← hsum]; exact hyU _ (by rwa [← Set.mem_preimage, hpre]),
    ← hmp.setIntegral_preimage_emb Φ.measurableEmbedding, hpre]
  simp only [hsum]

/-- `∑_{i ∈ s'} t̃ᵢ hᵢ = ∑_{i : s} tᵢ hᵢ` for `t : s → ℝ` extended by `0` to `t̃`, `s ⊆ s'`. -/
theorem Finset.sum_extend_val_smul {ι : Type*} {s s' : Finset ι} (hs : s ⊆ s') (t : s → ℝ)
    (h : ι → V) :
    ∑ i ∈ s', Function.extend Subtype.val t 0 i • h i = ∑ i : s, t i • h i := by
  classical
  rw [← Finset.sum_subset hs fun i _ hi => by
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi (ha ▸ a.2), Pi.zero_apply, zero_smul],
    ← Finset.sum_coe_sort s]
  exact sum_congr rfl fun i _ => by rw [Subtype.val_injective.extend_apply]

variable {ι : Type*} [DecidableEq ι] {f : V → F} {U : Set V}

/-- **Mixed differences as integrals of mixed derivatives** (the fundamental theorem of calculus
on the cube `[0, 1]^s`): if `f` is `Cⁿ` on an open set containing `{y + ∑_{i ∈ s} tᵢ hᵢ | t ∈
[0, 1]^s}`, then for every enumeration `e : Fin n ≃ s`,
`Δ_s f (y) = ∫_{[0,1]^s} D^n f (y + ∑_{i ∈ s} tᵢ hᵢ) (h (e 0), …, h (e (n-1))) dt`. -/
theorem mixedFwdDiff_eq_setIntegral_iteratedFDeriv {s : Finset ι} {n : ℕ} (e : Fin n ≃ s)
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (h : ι → V) (y : V)
    (hyU : ∀ t : ι → ℝ, (∀ i ∈ s, t i ∈ Set.Icc 0 1) → y + ∑ i ∈ s, t i • h i ∈ U) :
    mixedFwdDiff h s f y = ∫ t in Set.Icc (0 : s → ℝ) 1,
      iteratedFDeriv ℝ n f (y + ∑ i : s, t i • h i) fun l => h (e l) := by
  have hs : (univ : Finset s).map (Function.Embedding.subtype (· ∈ s)) = s := by
    rw [univ_eq_attach, attach_map_val]
  have hL : mixedFwdDiff h s f y = mixedFwdDiff (h ∘ Subtype.val) (univ : Finset s) f y := by
    conv_lhs => rw [← hs]
    rw [mixedFwdDiff_map]
    rfl
  rw [hL]
  refine mixedFwdDiff_univ_eq_setIntegral_iteratedFDeriv_of_equiv e hU hf _ y fun t ht => ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_extend_val_smul subset_rfl]
  refine hyU _ fun i hi => ?_
  rw [show i = ((⟨i, hi⟩ : s) : ι) from rfl, Subtype.val_injective.extend_apply]
  exact ⟨ht.1 _, ht.2 _⟩

omit [DecidableEq ι] [CompleteSpace F] in
/-- The image of a face `[0, 1]^t` of the cube `[0, 1]^s`, `t ⊆ s`, lies in the image of the
cube. -/
theorem add_sum_smul_mem_of_subset {s t : Finset ι} (hts : t ⊆ s) (h : ι → V) (y : V)
    (hyU : ∀ u : ι → ℝ, (∀ i ∈ s, u i ∈ Set.Icc 0 1) → y + ∑ i ∈ s, u i • h i ∈ U) (u : ι → ℝ)
    (hu : ∀ i ∈ t, u i ∈ Set.Icc 0 1) : y + ∑ i ∈ t, u i • h i ∈ U := by
  classical
  have hsum : ∑ i ∈ s, (if i ∈ t then u i else 0) • h i = ∑ i ∈ t, u i • h i := by
    rw [← Finset.sum_subset hts fun i _ hi => by simp [hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [← hsum]
  refine hyU _ fun i _ => ?_
  split_ifs with hi
  · exact hu i hi
  · exact ⟨le_rfl, zero_le_one⟩

omit [DecidableEq ι] in
/-- **Bałaban's decoupling expansion in integral form** (CMP 116 (1.9)): if `f` is `C^{#s}` on an
open set containing `{y + ∑_{i ∈ s} tᵢ hᵢ | t ∈ [0, 1]^s}`, then
`f (y + ∑_{i ∈ s} hᵢ) = ∑_{t ⊆ s} ∫_{[0,1]^t} (∏_{i ∈ t} ∂_{hᵢ}) f (y + ∑_{i ∈ t} uᵢ hᵢ) du`,
the derivatives taken in the order of any enumerations `e t : Fin #t ≃ t`. -/
theorem sum_powerset_setIntegral_iteratedFDeriv {s : Finset ι}
    (e : ∀ t : Finset ι, Fin #t ≃ t) (hU : IsOpen U) (hf : ContDiffOn ℝ #s f U) (h : ι → V)
    (y : V) (hyU : ∀ u : ι → ℝ, (∀ i ∈ s, u i ∈ Set.Icc 0 1) → y + ∑ i ∈ s, u i • h i ∈ U) :
    ∑ t ∈ s.powerset, ∫ u in Set.Icc (0 : t → ℝ) 1,
        iteratedFDeriv ℝ #t f (y + ∑ i : t, u i • h i) (fun l => h (e t l)) =
      f (y + ∑ i ∈ s, h i) := by
  classical
  rw [← sum_powerset_mixedFwdDiff h f s y]
  refine sum_congr rfl fun t ht => (mixedFwdDiff_eq_setIntegral_iteratedFDeriv (e t) hU
    (hf.of_le (by exact_mod_cast card_le_card (mem_powerset.1 ht))) h y
    (add_sum_smul_mem_of_subset (mem_powerset.1 ht) h y hyU)).symm

/-- **Decoupling** (Bałaban, CMP 116 (1.10)): the integral over `[0, 1]^t` of the mixed derivative
over `t` vanishes when, at the vertices of the cube of `t`, `f` only sees the steps in a set
`Y ⊉ t`. -/
theorem setIntegral_iteratedFDeriv_eq_zero_of_not_subset {t Y : Finset ι} {n : ℕ}
    (e : Fin n ≃ t) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (h : ι → V) (y : V)
    (hyU : ∀ u : ι → ℝ, (∀ i ∈ t, u i ∈ Set.Icc 0 1) → y + ∑ i ∈ t, u i • h i ∈ U) (hY : ¬ t ⊆ Y)
    (hfY : ∀ u ⊆ t, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ u ∩ Y, h j)) :
    ∫ u in Set.Icc (0 : t → ℝ) 1, iteratedFDeriv ℝ n f (y + ∑ i : t, u i • h i)
      (fun l => h (e l)) = 0 := by
  rw [← mixedFwdDiff_eq_setIntegral_iteratedFDeriv e hU hf h y hyU,
    mixedFwdDiff_eq_zero_of_not_subset h f hY hfY]

/-- **Bałaban's decoupling expansion in integral form, with vanishing** (CMP 116 (1.9)–(1.10)):
under the hypotheses of `sum_powerset_setIntegral_iteratedFDeriv`, if at the vertices of the cube
of each `t ⊆ s` the function only sees the steps in `Y t`, only the `t ⊆ Y t` contribute. For
`Y t` the cubes of `t` in the component of the root, these are the `t` whose union with the root
is connected. -/
theorem sum_powerset_filter_setIntegral_iteratedFDeriv {s : Finset ι}
    (e : ∀ t : Finset ι, Fin #t ≃ t) (hU : IsOpen U) (hf : ContDiffOn ℝ #s f U) (h : ι → V)
    (y : V) (hyU : ∀ u : ι → ℝ, (∀ i ∈ s, u i ∈ Set.Icc 0 1) → y + ∑ i ∈ s, u i • h i ∈ U)
    (Y : Finset ι → Finset ι)
    (hfY : ∀ t ⊆ s, ∀ u ⊆ t, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ u ∩ Y t, h j)) :
    ∑ t ∈ s.powerset with t ⊆ Y t, ∫ u in Set.Icc (0 : t → ℝ) 1,
        iteratedFDeriv ℝ #t f (y + ∑ i : t, u i • h i) (fun l => h (e t l)) =
      f (y + ∑ i ∈ s, h i) := by
  rw [← sum_powerset_filter_mixedFwdDiff h f s Y y hfY]
  refine sum_congr rfl fun t ht => ?_
  have hts := mem_powerset.1 (mem_filter.1 ht).1
  exact (mixedFwdDiff_eq_setIntegral_iteratedFDeriv (e t) hU
    (hf.of_le (by exact_mod_cast card_le_card hts)) h y
    (add_sum_smul_mem_of_subset hts h y hyU)).symm

/-- The point `(t_σ, 0_{σᶜ})` of the face `[0, 1]^σ` of the cube `[0, 1]^ι`:
`∑_{i ∈ σ} tᵢ eᵢ` is `t` extended by `0`. -/
theorem sum_smul_single_eq_extend (σ : Finset ι) (t : σ → ℝ) :
    ∑ i : σ, t i • (Pi.single (i : ι) (1 : ℝ) : ι → ℝ) = Function.extend Subtype.val t 0 := by
  ext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ σ
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by
      simp [show j ≠ i from fun h => hi (Subtype.ext h.symm)]) (by simp)]
    have := Subtype.val_injective.extend_apply t (0 : ι → ℝ) ⟨j, hj⟩
    simp only at this
    rw [this, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj (ha ▸ a.2), Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      simp [show j ≠ i from fun h => hj (by rw [h]; exact i.2)]

/-- **Bałaban's decoupling expansion on the unit cube** (CMP 116 (1.9)): if `E : (ι → ℝ) → F`
is `C^{#ι}` on an open set containing `[0, 1]^ι`, then
`E 1 = ∑_{σ ⊆ ι} ∫_{[0,1]^σ} (∏_{Δ ∈ σ} ∂_{s(Δ)}) E (s_σ, 0_{σᶜ}) ds`, the point `(s_σ, 0_{σᶜ})`
being `s` extended by `0` and the derivatives taken in the order of any enumerations
`e σ : Fin #σ ≃ σ`. -/
theorem eq_sum_setIntegral_iteratedFDeriv_extend [Fintype ι] {E : (ι → ℝ) → F}
    {U : Set (ι → ℝ)} (e : ∀ σ : Finset ι, Fin #σ ≃ σ) (hU : IsOpen U)
    (hcube : Set.Icc 0 1 ⊆ U) (hE : ContDiffOn ℝ (Fintype.card ι) E U) :
    E 1 = ∑ σ : Finset ι, ∫ s in Set.Icc (0 : σ → ℝ) 1,
      iteratedFDeriv ℝ #σ E (Function.extend Subtype.val s 0)
        fun l => Pi.single (e σ l : ι) 1 := by
  have hsum : ∀ u : ι → ℝ, ∑ i ∈ univ, u i • (Pi.single i (1 : ℝ) : ι → ℝ) = u := fun u => by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := sum_powerset_setIntegral_iteratedFDeriv (s := univ) e hU (by rwa [card_univ])
    (fun i => Pi.single i (1 : ℝ)) 0 fun u hu => by
      rw [zero_add, hsum]
      exact hcube ⟨fun i => (hu i (mem_univ i)).1, fun i => (hu i (mem_univ i)).2⟩
  simp only [zero_add, powerset_univ, sum_smul_single_eq_extend] at h
  rw [h]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end
