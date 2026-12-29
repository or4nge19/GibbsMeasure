/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.Polar
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie

/-!
# Logarithmic derivatives in a closed ideal for the commutator

Let `N` be a closed complex subspace of a complex Banach algebra with `[a, n] ∈ N` for all `a` and
all `n ∈ N`. Then `N` is invariant under `Ad (e^a)`, and the map `Ψ_Z V = D exp(Z)[V] e^{-Z}`
preserves `N` for every `Z`; near `Z = 0` it also reflects `N`. So the property that the
right-logarithmic derivative `(D g(x) v) g(x)⁻¹` lies in `N` passes from `g` to `log g` and back.

* `NormedSpace.exp_mul_mul_exp_neg_mem_of_lie`, `NormedSpace.expDeriv_mul_exp_neg_mem_of_lie`;
* `NormedSpace.mem_of_expDeriv_mul_exp_neg_mem`: `Ψ_Z V ∈ N` implies `V ∈ N` for `‖Z‖ ≤ 1/12`;
* `NormedSpace.eventually_fderiv_localLog_mem`, `Submodule.fderiv_exp_mem`: the logarithm and the
  exponential; `Submodule.fderiv_units_mul_mem`, `Submodule.fderiv_units_inv_mem`: products and
  inverses;
* `Submodule.units_conj_mem_of_unitary`: a closed subspace of a C⋆-algebra which is invariant under
  the conjugations by the unitaries and is such an ideal is invariant under those by all units.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {N : Submodule ℂ A}

/-- **A closed ideal for the commutator is invariant under `Ad (e^a)`** for every `a`. -/
theorem exp_mul_mul_exp_neg_mem_of_lie (hN : IsClosed (N : Set A))
    (hl : ∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N) (a : A) {V : A} (hV : V ∈ N) :
    exp a * V * exp (-a) ∈ N := by
  set S : Submodule ℝ A := N.restrictScalars ℝ with hS_def
  have hS : IsClosed (S : Set A) := hN
  have hmem (z : A) : z ∈ S ↔ z ∈ N := Iff.rfl
  set f : ℝ → A := fun t ↦ exp (t • a) * V * exp (t • -a) with hf_def
  have hd (t : ℝ) : HasDerivAt f (a * f t - f t * a) t := by
    have h := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).mul_const V).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a) t)
    convert h using 1
    simp only [hf_def]
    noncomm_ring
  have h1 := Submodule.mem_of_hasDerivWithinAt_infDist_le S hS (K := 2 * ‖a‖) (by positivity)
    (f := f) (a := 0) (b := 1) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) ((hmem _).2 (by simpa [hf_def] using hV))
    (fun t _ g hg ↦ ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simpa [hf_def] using (hmem _).1 h1
  · have hg' : a * g - g * a ∈ S := hl a g hg
    calc infDist (a * f t - f t * a) S ≤ dist (a * f t - f t * a) (a * g - g * a) :=
          infDist_le_dist_of_mem hg'
      _ = ‖a * (f t - g) - (f t - g) * a‖ := by rw [dist_eq_norm]; congr 1; noncomm_ring
      _ ≤ ‖a‖ * ‖f t - g‖ + ‖f t - g‖ * ‖a‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖a‖ * dist (f t) g := by rw [dist_eq_norm]; ring

variable [NormOneClass A]

/-- **The left-normalised Dyson map preserves a closed ideal for the commutator**:
`D exp(Z)[V] e^{-Z} ∈ N` for `V ∈ N` and every `Z`. -/
theorem expDeriv_mul_exp_neg_mem_of_lie (hN : IsClosed (N : Set A))
    (hl : ∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N) (Z : A) {V : A} (hV : V ∈ N) :
    expDeriv Z V * exp (-Z) ∈ N := by
  set S : Submodule ℝ A := N.restrictScalars ℝ with hS_def
  have : IsClosed (S : Set A) := hN
  have hz (m : A) : S.mkQL m = 0 ↔ m ∈ S := by
    simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
  have hint := (continuous_exp_smul_mul_mul_exp_neg_smul Z V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [expDeriv_mul_exp_neg]
  refine (hz _).1 ?_
  rw [← S.mkQL.intervalIntegral_comp_comm hint]
  have h0 (s : ℝ) : S.mkQL (exp (s • Z) * V * exp (-(s • Z))) = 0 :=
    (hz _).2 (exp_mul_mul_exp_neg_mem_of_lie hN hl (s • Z) hV)
  simp [h0]

/-- **Near `0` the left-normalised Dyson map reflects a closed ideal for the commutator**: for
`‖Z‖ ≤ 1/12`, `D exp(Z)[V] e^{-Z} ∈ N` implies `V ∈ N`. The map is within `1/2` of the identity on
the quotient by `N`. -/
theorem mem_of_expDeriv_mul_exp_neg_mem (hN : IsClosed (N : Set A))
    (hl : ∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N) {Z V : A} (hZ : ‖Z‖ ≤ 1 / 12)
    (h : expDeriv Z V * exp (-Z) ∈ N) : V ∈ N := by
  have hne : (N : Set A).Nonempty := ⟨0, N.zero_mem⟩
  have key (w : A) (hw : w ∈ N) : infDist V N ≤ 1 / 2 * dist V w := by
    have hm : expDeriv Z V * exp (-Z) - (expDeriv Z w * exp (-Z) - w) ∈ N :=
      N.sub_mem h (N.sub_mem (expDeriv_mul_exp_neg_mem_of_lie hN hl Z hw) hw)
    refine (infDist_le_dist_of_mem hm).trans ?_
    have e : dist V (expDeriv Z V * exp (-Z) - (expDeriv Z w * exp (-Z) - w)) =
        ‖expDeriv Z (V - w) * exp (-Z) - (V - w)‖ := by
      rw [dist_eq_norm, ← norm_neg, map_sub, sub_mul]
      congr 1
      abel
    rw [e, dist_eq_norm]
    refine (norm_expDeriv_mul_exp_neg_sub_le (by linarith) (V - w)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h2 : 2 * infDist V N ≤ infDist V N :=
    (le_infDist hne).2 fun w hw ↦ by linarith [key w hw]
  have h3 : infDist V N = 0 := le_antisymm (by linarith) infDist_nonneg
  exact (hN.mem_iff_infDist_zero hne).2 h3

/-- **The logarithm of a map with logarithmic derivative in a closed ideal**: near `1` the local
logarithm is analytic and, for every closed ideal `N` for the commutator and every map `p`
differentiable at `x` with `p x` there, `log ∘ p` has a derivative in `N` in every direction `v`
with `(D p(x) v) p(x)⁻¹ ∈ N`. -/
theorem eventually_fderiv_localLog_mem :
    ∀ᶠ a in 𝓝 (1 : A), AnalyticAt ℂ (localLog ℂ A) a ∧
      ∀ N : Submodule ℂ A, IsClosed (N : Set A) → (∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N) →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E → A) (x : E),
        DifferentiableAt ℂ p x → p x = a →
      ∀ (v : E) (w : Aˣ), (w : A) = a → fderiv ℂ p x v * (w⁻¹ : Aˣ) ∈ N →
        fderiv ℂ (fun y ↦ localLog ℂ A (p y)) x v ∈ N := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨han, h0, -, -, hright⟩ := localLog_spec ℂ A
  have hc : ∀ᶠ a in 𝓝 (1 : A), ‖localLog ℂ A a‖ < 1 / 12 := by
    have h := han.continuousAt.norm.tendsto
    rw [h0, norm_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [han.eventually_analyticAt, hright.eventually_nhds, hc] with a ha hr hn
  refine ⟨ha, fun N hN hl E _ _ p x hp hpx v w hw hv ↦ ?_⟩
  subst hpx
  have hd : HasFDerivAt (fun y ↦ localLog ℂ A (p y))
      (fderiv ℂ (fun y ↦ localLog ℂ A (p y)) x) x :=
    (ha.differentiableAt.comp x hp).hasFDerivAt
  -- the derivative of `exp ∘ log ∘ p = p`
  have h1 : HasFDerivAt (fun y ↦ exp (localLog ℂ A (p y)))
      ((expDeriv (localLog ℂ A (p x))).comp
        ((fderiv ℂ (fun y ↦ localLog ℂ A (p y)) x).restrictScalars ℝ)) x :=
    (hasFDerivAt_exp_expDeriv (localLog ℂ A (p x))).comp x (hd.restrictScalars ℝ)
  have h2 : (fun y ↦ exp (localLog ℂ A (p y))) =ᶠ[𝓝 x] p := hp.continuousAt.eventually hr
  have h3 : expDeriv (localLog ℂ A (p x)) (fderiv ℂ (fun y ↦ localLog ℂ A (p y)) x v) =
      fderiv ℂ p x v :=
    DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).unique
      (hp.hasFDerivAt.restrictScalars ℝ)) v
  have h4 : ((w⁻¹ : Aˣ) : A) = exp (-localLog ℂ A (p x)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    calc (w : A) * exp (-localLog ℂ A (p x)) =
          exp (localLog ℂ A (p x)) * exp (-localLog ℂ A (p x)) := by rw [hw, hr.self_of_nhds]
      _ = 1 := by
          rw [← exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel, exp_zero]
  refine mem_of_expDeriv_mul_exp_neg_mem hN hl hn.le ?_
  rw [h3, ← h4]
  exact hv

end NormedSpace

namespace Submodule

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {N : Submodule ℂ A} (hN : ∀ g : Aˣ, ∀ n ∈ N, (g : A) * n * (g⁻¹ : Aˣ) ∈ N)
  {G H : E → Aˣ} {x v : E}

omit [CompleteSpace A] in
include hN in
/-- **The logarithmic derivative of a product** is in a subspace invariant under the conjugations
by units if those of the factors are. -/
theorem fderiv_units_mul_mem (hG : DifferentiableAt ℂ (fun y ↦ (G y : A)) x)
    (hH : DifferentiableAt ℂ (fun y ↦ (H y : A)) x)
    (h₁ : fderiv ℂ (fun y ↦ (G y : A)) x v * ((G x)⁻¹ : Aˣ) ∈ N)
    (h₂ : fderiv ℂ (fun y ↦ (H y : A)) x v * ((H x)⁻¹ : Aˣ) ∈ N) :
    DifferentiableAt ℂ (fun y ↦ ((G y * H y : Aˣ) : A)) x ∧
      fderiv ℂ (fun y ↦ ((G y * H y : Aˣ) : A)) x v * ((G x * H x)⁻¹ : Aˣ) ∈ N := by
  have hd : HasFDerivAt (𝕜 := ℂ) (fun y ↦ ((G y * H y : Aˣ) : A)) _ x :=
    hG.hasFDerivAt.mul' hH.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  have e : fderiv ℂ (fun y ↦ ((G y * H y : Aˣ) : A)) x v * ((G x * H x)⁻¹ : Aˣ) =
      fderiv ℂ (fun y ↦ (G y : A)) x v * ((G x)⁻¹ : Aˣ) +
        (G x : A) * (fderiv ℂ (fun y ↦ (H y : A)) x v * ((H x)⁻¹ : Aˣ)) * ((G x)⁻¹ : Aˣ) := by
    rw [hd.fderiv, mul_inv_rev, Units.val_mul]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, add_mul]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ (by simp only [mul_assoc])
    calc fderiv ℂ (fun y ↦ (G y : A)) x v * (H x : A) * (((H x)⁻¹ : Aˣ) * ((G x)⁻¹ : Aˣ)) =
          fderiv ℂ (fun y ↦ (G y : A)) x v * ((H x : A) * ((H x)⁻¹ : Aˣ)) * ((G x)⁻¹ : Aˣ) := by
          simp only [mul_assoc]
      _ = _ := by rw [Units.mul_inv, mul_one]
  rw [e]
  exact N.add_mem h₁ (hN _ _ h₂)

include hN in
/-- **The logarithmic derivative of an inverse** is in a subspace invariant under the conjugations
by units if that of the map is. -/
theorem fderiv_units_inv_mem (hG : DifferentiableAt ℂ (fun y ↦ (G y : A)) x)
    (h₁ : fderiv ℂ (fun y ↦ (G y : A)) x v * ((G x)⁻¹ : Aˣ) ∈ N) :
    DifferentiableAt ℂ (fun y ↦ (((G y)⁻¹ : Aˣ) : A)) x ∧
      fderiv ℂ (fun y ↦ (((G y)⁻¹ : Aˣ) : A)) x v * (((G x)⁻¹)⁻¹ : Aˣ) ∈ N := by
  have hd : HasFDerivAt (𝕜 := ℂ) (fun y ↦ (((G y)⁻¹ : Aˣ) : A)) _ x :=
    (HasFDerivAt.comp (g := Ring.inverse) x (hasFDerivAt_ringInverse (𝕜 := ℂ) (G x))
      hG.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Ring.inverse_unit (G y)).symm)
  refine ⟨hd.differentiableAt, ?_⟩
  have e : fderiv ℂ (fun y ↦ (((G y)⁻¹ : Aˣ) : A)) x v * (((G x)⁻¹)⁻¹ : Aˣ) =
      -((((G x)⁻¹ : Aˣ) : A) * (fderiv ℂ (fun y ↦ (G y : A)) x v * ((G x)⁻¹ : Aˣ)) *
        (((G x)⁻¹)⁻¹ : Aˣ)) := by
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, neg_mul, mul_assoc]
  rw [e]
  exact N.neg_mem (hN _ _ h₁)

/-- **The logarithmic derivative of an exponential** is in a closed ideal for the commutator if the
derivative of the exponent is. -/
theorem fderiv_exp_mem [NormOneClass A] (hc : IsClosed (N : Set A))
    (hl : ∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N) {Y : E → A} (hY : DifferentiableAt ℂ Y x)
    (h : fderiv ℂ Y x v ∈ N) :
    DifferentiableAt ℂ (fun y ↦ NormedSpace.exp (Y y)) x ∧
      fderiv ℂ (fun y ↦ NormedSpace.exp (Y y)) x v * NormedSpace.exp (-Y x) ∈ N := by
  have hd : DifferentiableAt ℂ (fun y ↦ NormedSpace.exp (Y y)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (Y x)).differentiableAt.comp x hY
  have h1 : HasFDerivAt (fun y ↦ NormedSpace.exp (Y y))
      ((NormedSpace.expDeriv (Y x)).comp ((fderiv ℂ Y x).restrictScalars ℝ)) x :=
    (NormedSpace.hasFDerivAt_exp_expDeriv (Y x)).comp x (hY.hasFDerivAt.restrictScalars ℝ)
  have h2 : fderiv ℂ (fun y ↦ NormedSpace.exp (Y y)) x v =
      NormedSpace.expDeriv (Y x) (fderiv ℂ Y x v) :=
    DFunLike.congr_fun ((hd.hasFDerivAt.restrictScalars ℝ).unique h1) v
  refine ⟨hd, ?_⟩
  rw [h2]
  exact NormedSpace.expDeriv_mul_exp_neg_mem_of_lie hc hl (Y x) h

end Submodule

/-- **Invariance under all units from invariance under the unitaries**: a closed subspace `N` of a
C⋆-algebra with `u n u⋆ ∈ N` for the unitaries `u`, and `[a, n] ∈ N` for all `a`, has
`g n g⁻¹ ∈ N` for every unit `g` (the polar decomposition `g = u e^h`). -/
theorem Submodule.units_conj_mem_of_unitary {A : Type*} [CStarAlgebra A] {N : Submodule ℂ A}
    (hN : IsClosed (N : Set A)) (hl : ∀ a : A, ∀ n ∈ N, ⁅a, n⁆ ∈ N)
    (hu : ∀ u : unitary A, ∀ n ∈ N, (u : A) * n * star (u : A) ∈ N) (g : Aˣ) {n : A}
    (hn : n ∈ N) : (g : A) * n * (g⁻¹ : Aˣ) ∈ N := by
  let := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨u, huu, h, -, hg⟩ := IsUnit.exists_mem_unitary_eq_mul_exp g.isUnit
  have hinv : ((g⁻¹ : Aˣ) : A) = NormedSpace.exp (-h) * star u := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    calc (g : A) * (NormedSpace.exp (-h) * star u) =
          u * (NormedSpace.exp h * NormedSpace.exp (-h)) * star u := by
          rw [hg]
          simp only [mul_assoc]
      _ = 1 := by
          rw [← NormedSpace.exp_add_of_commute ((Commute.refl h).neg_right), add_neg_cancel,
            NormedSpace.exp_zero, mul_one, (Unitary.mem_iff.1 huu).2]
  have e : (g : A) * n * (g⁻¹ : Aˣ) =
      u * (NormedSpace.exp h * n * NormedSpace.exp (-h)) * star u := by
    rw [hinv, hg]
    simp only [mul_assoc]
  rw [e]
  exact hu ⟨u, huu⟩ _ (NormedSpace.exp_mul_mul_exp_neg_mem_of_lie hN hl h hn)
