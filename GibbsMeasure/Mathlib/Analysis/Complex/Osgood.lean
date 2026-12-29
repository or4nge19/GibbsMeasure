/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import GibbsMeasure.Mathlib.Analysis.Complex.WeakHolomorphic

/-!
# Osgood's lemma: complex differentiable maps in several variables are analytic

A map `f : E → F` from a finite-dimensional complex normed space to a complex Banach space that is
complex (Fréchet) differentiable on an open set `U` is analytic on `U`
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`). This is the several-variable form of
Mathlib's `DifferentiableOn.analyticOnNhd` for `f : ℂ → F`, and it follows from **Osgood's lemma**:
a continuous map that is holomorphic in each coordinate separately is analytic
(`ContinuousOn.analyticOnNhd_of_differentiableAt_update`, on `ι → ℂ`), or more generally along the
complex lines of any basis (`ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul`).

The proof is an induction on the dimension through `ℂ × ℂⁿ ≃ ℂⁿ⁺¹` whose step needs the inductive
hypothesis with values in a Banach space of functions, not in `F`. For `f : ℂ × E → F`, the traces
`W x = (ζ ↦ f (ζ, x))` on a circle `sphere z₀ r` form a map `W : E → C(sphere z₀ r, F)`. It is
continuous because `f` is, and holomorphic along every coordinate line because each evaluation
`W x ζ` is: holomorphy into `C(X, F)` is pointwise
(`Complex.differentiableOn_of_continuousOn_of_differentiableOn_apply`, through the norming family
`ℓ ∘ eval ζ`, `‖ℓ‖ ≤ 1`, of `Complex.differentiableOn_of_norming_family`). So `W` is analytic, by
induction. Cauchy's formula `f (z, x) = (2πi)⁻¹ ∮ (ζ - z)⁻¹ f (ζ, x) dζ` writes `f` as a continuous
bilinear pairing of `W x` with the kernel `ζ ↦ (ζ - z)⁻¹`; the kernel is the inverse of `ζ ↦ ζ - z`
in the Banach algebra `C(sphere z₀ r, ℂ)`, hence analytic in `z`. So `f` is jointly analytic
(`analyticAt_prod_of_analyticAt_sphere`).

## Main statements

* `Complex.differentiableOn_of_continuousOn_of_differentiableOn_apply`: a continuous map
  `ℂ → C(X, F)`, `X` compact, all of whose evaluations are holomorphic is holomorphic.
* `analyticAt_prod_of_analyticAt_sphere`: `f : ℂ × E → F`, holomorphic in `z` up to a circle, is
  analytic at `(z₀, x₀)` when its traces on the circle depend analytically on `x`.
* `ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul`: **Osgood's lemma** along a basis.
* `ContinuousOn.analyticOnNhd_of_differentiableAt_update`: **Osgood's lemma** on `ι → ℂ`.
* `continuousOn_of_locallyBounded_of_differentiableAt_add_smul`,
  `analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`: a locally bounded map holomorphic
  on every complex line is continuous (any `E`, by the Schwarz lemma), hence analytic (`E` finite
  dimensional).
* `DifferentiableOn.analyticOnNhd_of_finiteDimensional`, `analyticAt`, `analyticOn`,
  `contDiffOn` versions, `Differentiable.analyticAt_of_finiteDimensional`,
  `Differentiable.contDiff_of_finiteDimensional`, and the equivalences
  `analyticOnNhd_iff_differentiableOn_of_finiteDimensional`,
  `analyticOn_iff_differentiableOn_of_finiteDimensional`,
  `analyticAt_iff_eventually_differentiableAt_of_finiteDimensional`.

## Implementation notes

Searched at the pin: Mathlib has the one-variable `analyticOnNhd_iff_differentiableOn` and no
several-variable analyticity, no Osgood and no Hartogs theorem. Geoffrey Irving's `ray` (commit
`0dc9e47`, same pin, Apache 2.0), `Ray/Hartogs/Osgood.lean`, proves Osgood's lemma on `ℂ × ℂ`
only, from the two-variable Cauchy series; its docstring leaves more variables to a generalized
Hartogs theorem. A statement on `ℂ × ℂ` does not induct to `ℂ × ℂⁿ`, so no code is taken from
`ray`. LeanPool's `SeveralComplexVariables` (B. J. Braams, Lean `v4.35.0-rc3`) proves the
`n`-variable theorem through a polydisc Cauchy series, with its own polydisc carriers. The proof
here has no new definitions and reuses the one-variable Cauchy theory.

The `_of_finiteDimensional` names keep Mathlib's one-variable names free; upstream, the
one-variable statements generalize to `[FiniteDimensional ℂ E]`.

## Provenance

Ported from or4nge19/DeSitterObservers `3e2b731`,
`DeSitterObservers/ToMathlib/Analysis/Complex/Osgood.lean`.
Restaged from lgt `pin-v4.34.1` `8fde35b`, `EuclideanQFT/ToMathlib/Analysis/Complex/Osgood.lean`,
at the same Mathlib path; `ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul` takes
`[Finite ι]` (the type does not use `Fintype`).

This is the one Osgood lemma and the one several-variable analyticity theorem of the library. It
replaces the port of `xiyin137/OSreconstruction` `32feb1f`
(`os-reconstruction/OSReconstruction/SCV/{Osgood,Analyticity,IteratedCauchyIntegral,Polydisc}`),
which proved joint differentiability (`SCV.osgood_lemma`, through the product form
`SCV.osgood_lemma_prod` and Cauchy–Taylor remainders) and analyticity separately
(`SCV.differentiableOn_analyticAt`, through the Cauchy series on polydiscs). Here one induction
gives analyticity directly, on any finite-dimensional space and along any basis. `SCV.osgood_lemma`
keeps xiyin's statement as the corollary below, for its consumers.
-/

public section

open Set Filter Metric Function Complex
open scoped Topology Real Interval

universe u

variable {E : Type*} {F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace Complex

/-- **Holomorphy into `C(X, F)` is pointwise.** For `X` compact, a continuous map
`Ψ : ℂ → C(X, F)` whose evaluations `z ↦ Ψ z x` are all holomorphic on an open set is holomorphic
there. The functionals `ℓ ∘ eval x`, `‖ℓ‖ ≤ 1`, form a norming family of `C(X, F)` (Hahn–Banach,
**exists_dual_vector''**), and continuity gives local boundedness, so
**differentiableOn_of_norming_family** applies. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_apply {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {Ψ : ℂ → C(X, F)} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn Ψ U) (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) :
    DifferentiableOn ℂ Ψ U := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h : Ψ = fun _ ↦ 0 := funext fun z ↦ ContinuousMap.ext fun x ↦ isEmptyElim x
    rw [h]
    exact differentiableOn_const _
  refine differentiableOn_of_norming_family
    (φ := fun i : X × {ℓ : StrongDual ℂ F // ‖ℓ‖ ≤ 1} ↦
      (i.2 : StrongDual ℂ F).comp (ContinuousMap.evalCLM ℂ i.1)) (C := 1)
    (fun i ↦ ?_) (fun g K hK ↦ ?_) hU (fun z hz ↦ ?_) (fun i ↦ ?_)
  · refine ((i.2 : StrongDual ℂ F).opNorm_comp_le _).trans ?_
    calc ‖(i.2 : StrongDual ℂ F)‖ * ‖ContinuousMap.evalCLM ℂ i.1‖ ≤ 1 * 1 := by
          refine mul_le_mul i.2.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun g ↦ ?_) (norm_nonneg _) zero_le_one
          simpa using g.norm_coe_le_norm i.1
      _ = 1 := one_mul 1
  · have hK0 : 0 ≤ K := by simpa using hK (x₀, ⟨0, by simp⟩)
    rw [one_mul, ContinuousMap.norm_le g hK0]
    intro x
    obtain ⟨ℓ, hℓ, hℓx⟩ := exists_dual_vector'' ℂ (g x)
    simpa [hℓx] using hK (x, ⟨ℓ, hℓ⟩)
  · exact (hc.continuousAt (hU.mem_nhds hz)).norm.tendsto.isBoundedUnder_le
  · exact (i.2 : StrongDual ℂ F).differentiable.comp_differentiableOn (hd i.1)

end Complex

/-- **Cauchy's formula in the first variable.** Let `f : ℂ × E → F` be holomorphic in `z` on the
disc `ball z₀ r` and continuous on its closure, for every `x` near `x₀`, and let `W x` be the trace
`ζ ↦ f (ζ, x)` on the circle, an element of the Banach space `C(sphere z₀ r, F)`. If `W` is
analytic at `x₀`, then `f` is analytic at `(z₀, x₀)`. By Cauchy's formula `f (z, x)` is the
pairing of `W x` with the kernel `ζ ↦ (ζ - z)⁻¹` under a continuous bilinear form on
`C(sphere z₀ r, ℂ) × C(sphere z₀ r, F)`, and the kernel is the inverse of `ζ ↦ ζ - z` in the
Banach algebra `C(sphere z₀ r, ℂ)`, analytic in `z` (**analyticAt_inverse**). -/
theorem analyticAt_prod_of_analyticAt_sphere {f : ℂ × E → F} {z₀ : ℂ} {x₀ : E} {r : ℝ}
    (hr : 0 < r) {W : E → C(sphere z₀ r, F)} (hW : AnalyticAt ℂ W x₀)
    (hWf : ∀ᶠ x in 𝓝 x₀, ∀ ζ : sphere z₀ r, W x ζ = f (ζ, x))
    (hf : ∀ᶠ x in 𝓝 x₀, DiffContOnCl ℂ (fun z ↦ f (z, x)) (ball z₀ r)) :
    AnalyticAt ℂ f (z₀, x₀) := by
  let p : ℝ → sphere z₀ r := fun θ ↦ ⟨circleMap z₀ r θ, circleMap_mem_sphere z₀ hr.le θ⟩
  have hp : Continuous p := (continuous_circleMap z₀ r).subtype_mk _
  let J : C(sphere z₀ r, ℂ) → C(sphere z₀ r, F) → ℝ → F := fun a g θ ↦
    deriv (circleMap z₀ r) θ • a (p θ) • g (p θ)
  have hJ : ∀ a g, IntervalIntegrable (J a g) MeasureTheory.volume 0 (2 * π) := fun a g ↦ by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [J, deriv_circleMap]
    exact ((continuous_circleMap 0 r).mul continuous_const).smul
      ((a.continuous.comp hp).smul (g.continuous.comp hp))
  -- the Cauchy pairing `(a, g) ↦ ∮ a • g` on the circle
  let Φ : C(sphere z₀ r, ℂ) →L[ℂ] C(sphere z₀ r, F) →L[ℂ] F :=
    LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (fun a g ↦ ∫ θ in 0..2 * π, J a g θ)
      (fun a₁ a₂ g ↦ by
        have h : J (a₁ + a₂) g = fun θ ↦ J a₁ g θ + J a₂ g θ := funext fun θ ↦ by
          simp only [J, ContinuousMap.add_apply, add_smul, smul_add]
        rw [h, intervalIntegral.integral_add (hJ a₁ g) (hJ a₂ g)])
      (fun c a g ↦ by
        have h : J (c • a) g = fun θ ↦ c • J a g θ := funext fun θ ↦ by
          simp only [J, ContinuousMap.smul_apply, smul_eq_mul, mul_smul]
          exact smul_comm _ _ _
        rw [h, intervalIntegral.integral_smul])
      (fun a g₁ g₂ ↦ by
        have h : J a (g₁ + g₂) = fun θ ↦ J a g₁ θ + J a g₂ θ := funext fun θ ↦ by
          simp only [J, ContinuousMap.add_apply, smul_add]
        rw [h, intervalIntegral.integral_add (hJ a g₁) (hJ a g₂)])
      (fun c a g ↦ by
        have h : J a (c • g) = fun θ ↦ c • J a g θ := funext fun θ ↦ by
          simp only [J, ContinuousMap.smul_apply]
          rw [smul_comm (a (p θ)) c, smul_comm _ c]
        rw [h, intervalIntegral.integral_smul]))
      (2 * π * r) fun a g ↦ by
        rw [LinearMap.mk₂_apply]
        have h : ∀ θ ∈ Ι (0 : ℝ) (2 * π), ‖J a g θ‖ ≤ r * (‖a‖ * ‖g‖) := fun θ _ ↦ by
          simp only [J, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I,
            mul_one, abs_of_pos hr]
          gcongr
          exacts [a.norm_coe_le_norm _, g.norm_coe_le_norm _]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
        rw [sub_zero, abs_of_pos Real.two_pi_pos]
        ring
  -- the Cauchy kernel `ζ ↦ (ζ - z)⁻¹` as an element of `C(sphere z₀ r, ℂ)`
  let ι₀ : C(sphere z₀ r, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let κ : ℂ → C(sphere z₀ r, ℂ) := fun z ↦ Ring.inverse (ι₀ - z • 1)
  have hunit : ∀ z ∈ ball z₀ r, IsUnit (ι₀ - z • 1) := fun z hz ↦ by
    refine (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun ζ h ↦ ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, ι₀, ContinuousMap.coe_mk, sub_eq_zero] at h
    have hζ : dist (ζ : ℂ) z₀ = r := ζ.2
    rw [h] at hζ
    exact (mem_ball.1 hz).ne hζ
  have hκ : ∀ z ∈ ball z₀ r, ∀ ζ : sphere z₀ r, κ z ζ = ((ζ : ℂ) - z)⁻¹ := fun z hz ζ ↦ by
    have h := congrArg (fun φ : C(sphere z₀ r, ℂ) ↦ φ ζ)
      (Ring.mul_inverse_cancel _ (hunit z hz))
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, ι₀, ContinuousMap.coe_mk] at h
    exact eq_inv_of_mul_eq_one_right h
  have hκa : AnalyticAt ℂ κ z₀ := by
    have hu := hunit z₀ (mem_ball_self hr)
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ ι₀ - z • (1 : C(sphere z₀ r, ℂ))) z₀ :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq h1 hu.unit_spec.symm
  -- Cauchy's formula: `f = (2πi)⁻¹ • Φ (κ z) (W x)` near `(z₀, x₀)`
  have hrep : (fun q : ℂ × E ↦ (2 * π * I : ℂ)⁻¹ • Φ (κ q.1) (W q.2)) =ᶠ[𝓝 (z₀, x₀)] f := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hr) (hWf.and hf)] with q hq
    obtain ⟨hz, hWx, hfx⟩ := hq
    rw [← hfx.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hκ q.1 hz, hWx]
    rfl
  have hκ1 : AnalyticAt ℂ (fun q : ℂ × E ↦ κ q.1) (z₀, x₀) :=
    hκa.comp (analyticAt_fst (p := (z₀, x₀)))
  have hW1 : AnalyticAt ℂ (fun q : ℂ × E ↦ W q.2) (z₀, x₀) :=
    hW.comp (analyticAt_snd (p := (z₀, x₀)))
  have h1 : AnalyticAt ℂ (fun q : ℂ × E ↦ (κ q.1, W q.2)) (z₀, x₀) := hκ1.prod hW1
  exact (((Φ.analyticAt_bilinear (κ z₀, W x₀)).comp_of_eq h1 rfl).const_smul
    (c := (2 * π * I : ℂ)⁻¹)).congr hrep

/-- **Osgood's lemma along a basis.** Let `b` be a finite basis of `E`. A map `f : E → F` that is
continuous on an open set `U` and holomorphic on each complex line `t ↦ x + t • b i` through each
point of `U` is analytic on `U`. In coordinates this is an induction on the dimension: on
`ℂ × ℂⁿ`, the traces of `f` on a circle in the first variable form a map into
`C(sphere z₀ r, F)` that is continuous and coordinatewise holomorphic
(**Complex.differentiableOn_of_continuousOn_of_differentiableOn_apply**), hence analytic by
induction, and **analyticAt_prod_of_analyticAt_sphere** concludes. -/
theorem ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℂ E) {f : E → F} {U : Set E} (hc : ContinuousOn f U) (hU : IsOpen U)
    (hd : ∀ x ∈ U, ∀ i, DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • b i)) 0) :
    AnalyticOnNhd ℂ f U := by
  classical
  cases nonempty_fintype ι
  have key : ∀ (n : ℕ) (G : Type u) [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
      (g : (Fin n → ℂ) → G) (V : Set (Fin n → ℂ)), IsOpen V → ContinuousOn g V →
      (∀ y ∈ V, ∀ j, DifferentiableAt ℂ (fun t ↦ g (update y j t)) (y j)) →
      AnalyticOnNhd ℂ g V := by
    intro n
    induction n with
    | zero =>
      intro G _ _ _ g V _ _ _ y _
      have h : g = fun _ ↦ g y := funext fun y' ↦ congrArg g (Subsingleton.elim y' y)
      rw [h]
      exact analyticAt_const
    | succ n ih =>
      intro G _ _ _ g V hV hgc hgd
      let e := Fin.consEquivL ℂ (fun _ : Fin (n + 1) ↦ ℂ)
      have he : ∀ q : ℂ × (Fin n → ℂ), e q = Fin.cons q.1 q.2 := fun q ↦
        funext fun i ↦ Fin.consEquivL_apply ℂ (fun _ : Fin (n + 1) ↦ ℂ) q i
      let h : ℂ × (Fin n → ℂ) → G := fun q ↦ g (e q)
      have hO : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
      have hhc : ContinuousOn h (e ⁻¹' V) :=
        hgc.comp e.continuous.continuousOn (mapsTo_preimage _ _)
      have hzd : ∀ q ∈ e ⁻¹' V, DifferentiableAt ℂ (fun t ↦ h (t, q.2)) q.1 := fun q hq ↦ by
        simpa [h, he] using hgd _ hq 0
      have hxd : ∀ q ∈ e ⁻¹' V, ∀ j,
          DifferentiableAt ℂ (fun t ↦ h (q.1, update q.2 j t)) (q.2 j) := fun q hq j ↦ by
        simpa [h, he] using hgd _ hq j.succ
      have hh : AnalyticOnNhd ℂ h (e ⁻¹' V) := by
        rintro ⟨z₀, x₀⟩ hq
        obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hq)
        have hmem : ∀ z x, z ∈ closedBall z₀ r → x ∈ closedBall x₀ r → (z, x) ∈ e ⁻¹' V :=
          fun z x hz hx ↦ hrV (by rw [← closedBall_prod_same]; exact mk_mem_prod hz hx)
        let W : (Fin n → ℂ) → C(sphere z₀ r, G) := fun x ↦
          if hx : x ∈ closedBall x₀ r then
            ⟨fun ζ ↦ h (ζ, x), hhc.comp_continuous
              (continuous_subtype_val.prodMk continuous_const)
              fun ζ ↦ hmem _ _ (sphere_subset_closedBall ζ.2) hx⟩
          else 0
        have hW : ∀ x ∈ closedBall x₀ r, ∀ ζ : sphere z₀ r, W x ζ = h (ζ, x) :=
          fun x hx ζ ↦ by simp only [W, hx, ↓reduceDIte, ContinuousMap.coe_mk]
        have hWc : ContinuousOn W (closedBall x₀ r) := by
          refine ContinuousMap.continuousOn_of_continuousOn_uncurry W ?_
          refine (hhc.comp ((continuous_subtype_val.comp continuous_snd).prodMk
            continuous_fst).continuousOn ?_).congr ?_
          · rintro ⟨x, ζ⟩ ⟨hx, -⟩
            exact hmem _ _ (sphere_subset_closedBall ζ.2) hx
          · rintro ⟨x, ζ⟩ ⟨hx, -⟩
            exact hW x hx ζ
        have hWd : ∀ x ∈ ball x₀ r, ∀ j,
            DifferentiableAt ℂ (fun t ↦ W (update x j t)) (x j) := by
          intro x hx j
          have hu : Continuous fun t : ℂ ↦ update x j t := continuous_const.update j continuous_id
          have hOo : IsOpen ((fun t : ℂ ↦ update x j t) ⁻¹' ball x₀ r) := isOpen_ball.preimage hu
          have hxO : x j ∈ (fun t : ℂ ↦ update x j t) ⁻¹' ball x₀ r := by simpa using hx
          refine (Complex.differentiableOn_of_continuousOn_of_differentiableOn_apply hOo
            (hWc.comp hu.continuousOn fun t ht ↦ ball_subset_closedBall ht)
            fun ζ t ht ↦ ?_).differentiableAt (hOo.mem_nhds hxO)
          have hdx := hxd _ (hmem _ _ (sphere_subset_closedBall ζ.2) (ball_subset_closedBall ht)) j
          simp only [update_idem, update_self] at hdx
          exact (hdx.congr_of_eventuallyEq (eventually_of_mem (hOo.mem_nhds ht) fun s hs ↦
            hW _ (ball_subset_closedBall hs) ζ)).differentiableWithinAt
        have hWa : AnalyticAt ℂ W x₀ := ih (C(sphere z₀ r, G)) W (ball x₀ r) isOpen_ball
          (hWc.mono ball_subset_closedBall) hWd x₀ (mem_ball_self hr)
        refine analyticAt_prod_of_analyticAt_sphere hr hWa ?_ ?_
        · filter_upwards [closedBall_mem_nhds x₀ hr] with x hx using hW x hx
        · filter_upwards [ball_mem_nhds x₀ hr] with x hx
          refine ⟨fun z hz1 ↦ (hzd (z, x) (hmem _ _ (ball_subset_closedBall hz1)
            (ball_subset_closedBall hx))).differentiableWithinAt, ?_⟩
          rw [closure_ball z₀ hr.ne']
          exact hhc.comp (continuous_id.prodMk continuous_const).continuousOn
            fun z hz ↦ hmem _ _ hz (ball_subset_closedBall hx)
      intro y hy
      have hy' : e.symm y ∈ e ⁻¹' V := by simpa using hy
      have := (hh _ hy').comp_of_eq (e.symm.analyticAt y) rfl
      simpa [h, Function.comp_def] using this
  let b' := b.reindex (Fintype.equivFin ι)
  let e : E ≃L[ℂ] (Fin (Fintype.card ι) → ℂ) := b'.equivFunL
  have he : ∀ j, e.symm (Pi.single j 1) = b ((Fintype.equivFin ι).symm j) := fun j ↦ by
    rw [← b.reindex_apply, ContinuousLinearEquiv.symm_apply_eq]
    ext k
    change (Pi.single j (1 : ℂ) : Fin (Fintype.card ι) → ℂ) k = b'.equivFun (b' j) k
    rw [b'.equivFun_self j k]
    rcases eq_or_ne j k with rfl | h
    · simp
    · simp [h]
  have hsymm : ∀ (y : Fin (Fintype.card ι) → ℂ) j t, e.symm (update y j t) =
      e.symm y + (t - y j) • b ((Fintype.equivFin ι).symm j) := fun y j t ↦ by
    have h : update y j t = y + (t - y j) • Pi.single j 1 := by
      ext k
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [hk]
    rw [h, map_add, map_smul, he]
  have hga := key _ F (f ∘ e.symm) (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
    (hc.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)) fun y hy j ↦ by
      have h0' : DifferentiableAt ℂ
          (fun s : ℂ ↦ f (e.symm y + s • b ((Fintype.equivFin ι).symm j)))
          ((fun t : ℂ ↦ t - y j) (y j)) := by
        simpa using hd (e.symm y) hy ((Fintype.equivFin ι).symm j)
      have := h0'.comp (f := fun t : ℂ ↦ t - y j) (y j) (differentiableAt_id.sub_const (y j))
      simpa [Function.comp_def, hsymm] using this
  intro x hx
  have := (hga (e x) (by simpa using hx)).comp_of_eq (e.analyticAt x) rfl
  simpa [Function.comp_def] using this

/-- **Osgood's lemma.** A map on an open subset of `ι → ℂ`, `ι` finite, that is continuous and
holomorphic in each coordinate separately is analytic: the coordinate lines are the lines of the
standard basis (**ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul**). -/
theorem ContinuousOn.analyticOnNhd_of_differentiableAt_update {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℂ) → F} {U : Set (ι → ℂ)} (hc : ContinuousOn f U) (hU : IsOpen U)
    (hd : ∀ x ∈ U, ∀ i, DifferentiableAt ℂ (fun t ↦ f (update x i t)) (x i)) :
    AnalyticOnNhd ℂ f U :=
  hc.analyticOnNhd_of_differentiableAt_add_smul (Pi.basisFun ℂ ι) hU fun x hx i ↦ by
    have h0 : DifferentiableAt ℂ (fun t ↦ f (update x i t)) ((fun t : ℂ ↦ x i + t) 0) := by
      simpa using hd x hx i
    have heq : (fun t : ℂ ↦ f (x + t • Pi.basisFun ℂ ι i)) =
        (fun t ↦ f (update x i t)) ∘ fun t ↦ x i + t := by
      funext t
      congr 1
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp [add_comm]
      · simp [hk]
    rw [heq]
    exact h0.comp (f := fun t : ℂ ↦ x i + t) 0
      ((differentiableAt_const _).add differentiableAt_id)

omit [CompleteSpace F] in
/-- **Locally bounded maps holomorphic on every complex line are continuous.** If `f : E → F` is
bounded near every point of an open set `s` and holomorphic on every complex line
`t ↦ x + t • v` through every point `x ∈ s`, then `f` is continuous on `s`: if `‖f‖ ≤ M` on
`ball x r ⊆ s`, the Schwarz lemma on the line through `x` and `y ∈ ball x r`
(**Complex.dist_le_div_mul_dist_of_mapsTo_ball**, on the disc of radius `r / ‖y - x‖ > 1`)
gives `‖f y - f x‖ ≤ 2 M / r · ‖y - x‖`. -/
theorem continuousOn_of_locallyBounded_of_differentiableAt_add_smul {f : E → F} {s : Set E}
    (hs : IsOpen s) (hb : ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (hd : ∀ x ∈ s, ∀ v, DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) 0) :
    ContinuousOn f s := by
  intro x hx
  obtain ⟨M, hM⟩ := hb x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (hs.mem_nhds hx) hM)
  refine (continuousAt_of_locally_lipschitz hr (2 * M / r) fun y hy ↦ ?_).continuousWithinAt
  rcases eq_or_ne y x with rfl | hyx
  · simp
  set v := y - x with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hmem : ∀ t ∈ ball (0 : ℂ) (r / ‖v‖), x + t • v ∈ ball x r := fun t ht ↦ by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hv0] at ht
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hg : DifferentiableOn ℂ (fun t : ℂ ↦ f (x + t • v)) (ball 0 (r / ‖v‖)) := fun t ht ↦ by
    have h := hd _ (hrs (hmem t ht)).1 v
    have heq : (fun u : ℂ ↦ f (x + u • v)) =
        (fun u ↦ f ((x + t • v) + u • v)) ∘ fun u ↦ u - t := by
      funext u
      simp only [comp_apply, sub_smul]
      congr 1
      abel
    rw [heq]
    rw [← sub_self t] at h
    exact (h.comp (f := fun u : ℂ ↦ u - t) t
      (differentiableAt_id.sub_const t)).differentiableWithinAt
  have hmaps : MapsTo (fun t : ℂ ↦ f (x + t • v)) (ball 0 (r / ‖v‖))
      (closedBall (f (x + (0 : ℂ) • v)) (2 * M)) := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have h₁ := (hrs (hmem t ht)).2
    have h₂ := (hrs (mem_ball_self hr)).2
    simp only [zero_smul, add_zero, mem_ofPred_eq] at h₁ h₂ ⊢
    linarith [norm_sub_le (f (x + t • v)) (f x)]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (r / ‖v‖) := by
    rw [mem_ball, dist_zero_right, norm_one, one_lt_div hv0]
    rwa [dist_eq_norm] at hy
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmaps h1
  simp only [one_smul, zero_smul, add_zero, dist_zero_right, norm_one, mul_one] at key
  rw [dist_eq_norm y x, ← hv]
  calc dist (f y) (f x) ≤ 2 * M / (r / ‖v‖) := by simpa [hv] using key
    _ = 2 * M / r * ‖v‖ := by field_simp

section FiniteDimensional

variable [FiniteDimensional ℂ E] {f : E → F} {s : Set E} {z : E}

/-- **Complex differentiable maps on finite-dimensional spaces are analytic.** If `f : E → F` is
complex differentiable on an open set `s`, then it is analytic on `s`: it is continuous and
holomorphic on every complex line, so **Osgood's lemma**
(**ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul**) applies. -/
theorem DifferentiableOn.analyticOnNhd_of_finiteDimensional (hd : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : AnalyticOnNhd ℂ f s :=
  hd.continuousOn.analyticOnNhd_of_differentiableAt_add_smul (Module.finBasis ℂ E) hs
    fun x hx i ↦ by
      have h0 : DifferentiableAt ℂ f ((fun t : ℂ ↦ x + t • Module.finBasis ℂ E i) 0) := by
        simpa using hd.differentiableAt (hs.mem_nhds hx)
      exact h0.comp (f := fun t : ℂ ↦ x + t • Module.finBasis ℂ E i) (0 : ℂ)
        ((differentiableAt_const x).add (differentiableAt_id.smul_const _))

/-- **Osgood's lemma for locally bounded maps.** A map on an open subset `s` of a
finite-dimensional space that is bounded near every point of `s` and holomorphic on every complex
line through every point of `s` is analytic on `s`: it is continuous
(**continuousOn_of_locallyBounded_of_differentiableAt_add_smul**), and
**ContinuousOn.analyticOnNhd_of_differentiableAt_add_smul** applies. -/
theorem analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul (hs : IsOpen s)
    (hb : ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (hd : ∀ x ∈ s, ∀ v, DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) 0) :
    AnalyticOnNhd ℂ f s :=
  (continuousOn_of_locallyBounded_of_differentiableAt_add_smul hs hb
    hd).analyticOnNhd_of_differentiableAt_add_smul (Module.finBasis ℂ E) hs fun x hx _ ↦ hd x hx _

/-- **A map bounded on a set and holomorphic along the complex lines inside it is analytic on
its interior** (finite-dimensional source): if `‖f‖ ≤ C` on `D` and `t ↦ f (x + t • v)` is
holomorphic on every open `U ⊆ ℂ` whose line points lie in `D`, then `f` is analytic on
`interior D` (Osgood's lemma for locally bounded maps,
`analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`, on the open interior). -/
theorem analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul {D : Set E} {C : ℝ}
    (hb : ∀ x ∈ D, ‖f x‖ ≤ C)
    (hd : ∀ x v (U : Set ℂ), IsOpen U → (∀ t ∈ U, x + t • v ∈ D) →
      DifferentiableOn ℂ (fun t : ℂ ↦ f (x + t • v)) U) :
    AnalyticOnNhd ℂ f (interior D) := by
  refine analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul isOpen_interior
    (fun x hx ↦ ⟨C, Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ hb y (interior_subset hy)⟩) fun x hx v ↦ ?_
  have hU : IsOpen {t : ℂ | x + t • v ∈ interior D} :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℂ) ∈ {t : ℂ | x + t • v ∈ interior D} := by simpa using hx
  exact (hd x v _ hU (fun t ht ↦ interior_subset ht) 0 h0).differentiableAt (hU.mem_nhds h0)

/-- A map complex differentiable on a neighbourhood of `z` in a finite-dimensional space is
analytic at `z` (**DifferentiableOn.analyticOnNhd_of_finiteDimensional**). -/
theorem DifferentiableOn.analyticAt_of_finiteDimensional (hd : DifferentiableOn ℂ f s)
    (hz : s ∈ 𝓝 z) : AnalyticAt ℂ f z := by
  obtain ⟨t, hts, ht, hzt⟩ := _root_.mem_nhds_iff.1 hz
  exact (hd.mono hts).analyticOnNhd_of_finiteDimensional ht z hzt

theorem DifferentiableOn.analyticOn_of_finiteDimensional (hd : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : AnalyticOn ℂ f s :=
  (hd.analyticOnNhd_of_finiteDimensional hs).analyticOn

/-- A map complex differentiable on an open subset of a finite-dimensional space is `C^∞` there,
since it is analytic (**DifferentiableOn.analyticOnNhd_of_finiteDimensional**). -/
theorem DifferentiableOn.contDiffOn_of_finiteDimensional {n : WithTop ℕ∞}
    (hd : DifferentiableOn ℂ f s) (hs : IsOpen s) : ContDiffOn ℂ n f s :=
  (hd.analyticOnNhd_of_finiteDimensional hs).contDiffOn_of_completeSpace

/-- A complex differentiable map on a finite-dimensional space is analytic at every point. -/
theorem Differentiable.analyticAt_of_finiteDimensional (hf : Differentiable ℂ f) (z : E) :
    AnalyticAt ℂ f z :=
  hf.differentiableOn.analyticAt_of_finiteDimensional univ_mem

/-- A complex differentiable map on a finite-dimensional space is `C^∞`. -/
theorem Differentiable.contDiff_of_finiteDimensional {n : WithTop ℕ∞}
    (hf : Differentiable ℂ f) : ContDiff ℂ n f :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (hf.analyticAt_of_finiteDimensional z).contDiffAt

/-- On an open subset of a finite-dimensional space, `f` is analytic iff it is complex
differentiable. -/
theorem analyticOnNhd_iff_differentiableOn_of_finiteDimensional (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, fun hd ↦ hd.analyticOnNhd_of_finiteDimensional hs⟩

theorem analyticOn_iff_differentiableOn_of_finiteDimensional (hs : IsOpen s) :
    AnalyticOn ℂ f s ↔ DifferentiableOn ℂ f s := by
  rw [hs.analyticOn_iff_analyticOnNhd]
  exact analyticOnNhd_iff_differentiableOn_of_finiteDimensional hs

/-- On a finite-dimensional space, `f` is analytic at `z` iff it is complex differentiable near
`z`. -/
theorem analyticAt_iff_eventually_differentiableAt_of_finiteDimensional :
    AnalyticAt ℂ f z ↔ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := by
  refine ⟨fun h ↦ h.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt, fun h ↦ ?_⟩
  obtain ⟨t, ht, hto, hzt⟩ := _root_.eventually_nhds_iff.1 h
  exact DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (fun w hw ↦ (ht w hw).differentiableWithinAt) hto z hzt

end FiniteDimensional

/-- **Osgood's lemma** in the coordinates `Fin m → ℂ`, with joint differentiability as conclusion
(the statement of `xiyin137/OSreconstruction` `32feb1f`, `SCV/Osgood.lean`): the analytic form
**`ContinuousOn.analyticOnNhd_of_differentiableAt_update`**. -/
theorem SCV.osgood_lemma {m : ℕ} {U' : Set (Fin m → ℂ)} (hU' : IsOpen U')
    (f' : (Fin m → ℂ) → F) (hf'_cont : ContinuousOn f' U')
    (hf'_sep : ∀ z ∈ U', ∀ i : Fin m,
      DifferentiableAt ℂ (fun w => f' (Function.update z i w)) (z i)) :
    DifferentiableOn ℂ f' U' :=
  (hf'_cont.analyticOnNhd_of_differentiableAt_update hU' hf'_sep).differentiableOn
