/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.MixedUpdate
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic

/-!
# The mixed derivative of the scalar part of the interaction

QED3.tex 31a47c5, eq:interacting-tree-interaction (l.18499–18506): the scalar part of the
interaction is `V_0(t) = ∑_X E^a_{00}(X; t)` (l.18505), the sum of the constant coefficients
(`ExteriorAlgebra.algebraMapInv`) of the activities, and it is analytic (l.18508). The proof of
prop:interacting-differentiated-norms controls `∂_c ∂_{c'} V_0` by the term with no legs of the
differentiated activities (l.18750–18752). Here the mixed derivative of `V_0`, read as the Fréchet
derivative `D²V_0(t)(e_c, e_{c'})` that eq:interacting-differentiated-norms (l.18541) bounds, is
the sum of the constant coefficients of the coefficientwise derivatives `∂_{c'} ∂_c E^a(X; t)`.

* `AbelianGauge.iteratedFDeriv_two_eq_sum_algebraMapInv_of_hasDerivAt_repr`: at one mark.
* `AbelianGauge.forall_mem_norm_iteratedFDeriv_two_le_of_eq_sum_algebraMapInv`: at every field of
  a set, every pair `c ≠ c'` and every mark `|t|_∞ ≤ t_x/2`, the bound
  `|∂_c ∂_{c'} V_0(t)| ≤ |∑_X (∂_{c'} ∂_c E^a(X; t))_{00}|`.
-/

@[expose] public section

open Filter Function Topology

namespace AbelianGauge

/-- **The mixed derivative of the scalar part at one mark** (QED3.tex 31a47c5, `V_0` at l.18505;
l.18750–18752), a REDUCTION. WEAKER THAN THE PRINT, said first: the identity
`V_0 = ∑_X E^a_{00}(X; ·)` on the open polydisc `𝔻(t_x)` is a PREMISE (the print's definition,
l.18505), and so is the analyticity of `V_0` there (l.18508). PREMISES, named first: that
identity; `V_0` analytic on `𝔻(t_x)`; at the mark `t` with `|t|_∞ ≤ t_x/2`, for `z` within
`t_x/2` of `t_{c'}`, the constant coefficient of `E^a(X; t[c' ↦ z][c ↦ w])` has the
`w`-derivative the constant coefficient of `DE X (t[c' ↦ z])` at `w = t_c`; the constant
coefficient of `DE X (t[c' ↦ w])` has the `w`-derivative the constant coefficient of `DDE X` at
`w = t_{c'}`. CONCLUSION: `D²V_0(t)(e_c, e_{c'}) = ∑_X (DDE X)_{00}`. -/
theorem iteratedFDeriv_two_eq_sum_algebraMapInv_of_hasDerivAt_repr {σ M I P : Type*}
    [Fintype σ] [DecidableEq σ] [AddCommGroup M] [Module ℂ M] [LinearOrder I]
    (bM : Module.Basis I ℂ M) (𝒳 : Finset P) {V₀ : (σ → ℂ) → ℂ}
    {E DE : P → (σ → ℂ) → ExteriorAlgebra ℂ M} {DDE : P → ExteriorAlgebra ℂ M} {tx : ℝ}
    {t : σ → ℂ} {c c' : σ} (hcc : c ≠ c') (htx : 0 < tx) (ht : ∀ b, ‖t b‖ ≤ tx / 2)
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV₀E : ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.ball (0 : ℂ) tx),
      V₀ u = ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X u))
    (hDE : ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳,
      HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E X (update (update t c' z) c w)) ∅)
        (bM.ExteriorAlgebra.repr (DE X (update t c' z)) ∅) (t c))
    (hDDE : ∀ X ∈ 𝒳, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DE X (update t c' w)) ∅)
      (bM.ExteriorAlgebra.repr (DDE X) ∅) (t c')) :
    iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1] =
      ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (DDE X) := by
  have hUo : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have htU : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx :=
    Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((ht b).trans_lt (by linarith))
  have hcont : ContinuousAt (update t c') (t c') := (hasDerivAt_update t c' (t c')).continuousAt
  have hnear : ∀ᶠ z in 𝓝 (t c'), update t c' z ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx :=
    hcont.eventually_mem (by simpa only [update_eq_self] using hUo.mem_nhds htU)
  refine iteratedFDeriv_two_single_eq_of_hasDerivAt_update hcc (hV₀ t htU)
    (g := fun z ↦ ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (DE X (update t c' z))) ?_ ?_
  · filter_upwards [hnear, Metric.closedBall_mem_nhds (t c') (half_pos htx)] with z hzU hz
    have hsum := HasDerivAt.fun_sum fun X hX ↦ hDE z hz X hX
    simp only [ExteriorAlgebra.repr_empty_eq_algebraMapInv] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (update (update t c' z) c) (t c) :=
      (hasDerivAt_update (update t c' z) c (t c)).continuousAt
    have hy : update (update t c' z) c (t c) = update t c' z :=
      update_eq_self_iff.2 (update_of_ne hcc z t).symm
    have hw : ∀ᶠ w in 𝓝 (t c),
        update (update t c' z) c w ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx :=
      hc.eventually_mem (by rw [hy]; exact hUo.mem_nhds hzU)
    filter_upwards [hw] with w hw
    exact hV₀E _ hw
  · have hsum := HasDerivAt.fun_sum fun X hX ↦ hDDE X hX
    simpa only [ExteriorAlgebra.repr_empty_eq_algebraMapInv] using hsum

/-- **The mixed derivative of the scalar part at every field** (QED3.tex 31a47c5, `V_0` at
l.18505; the term `|∂_c ∂_{c'} V_0(t)|` of eq:interacting-differentiated-norms, l.18541, by the
term with no legs, l.18750–18752), a REDUCTION. WEAKER THAN THE PRINT, said first: the identity
`V_0 = ∑_X E^a_{00}(X; ·)` on the open polydisc `𝔻(t_x)` is a PREMISE at every field (the print's
definition, l.18505), and so is the analyticity of `V_0` (l.18508). PREMISES, named first: those
of `iteratedFDeriv_two_eq_sum_algebraMapInv_of_hasDerivAt_repr` at every field `x ∈ Ω_sf`, every
pair `c ≠ c'` and every mark `|t|_∞ ≤ t_x/2`, with `DE x c` the coefficientwise `∂_c E^a` and
`DDE x c c'` the coefficientwise `∂_{c'} ∂_c E^a`. CONCLUSION: at every such field, pair and mark,
`|∂_c ∂_{c'} V_0(t)| ≤ |∑_X (∂_{c'} ∂_c E^a(X; t))_{00}|`, with equality inside the norms. -/
theorem forall_mem_norm_iteratedFDeriv_two_le_of_eq_sum_algebraMapInv {Ω σ M I P : Type*}
    [Fintype σ] [DecidableEq σ] [AddCommGroup M] [Module ℂ M] [LinearOrder I]
    (bM : Module.Basis I ℂ M) (Ωsf : Set Ω) (𝒳 : Ω → Finset P) (V₀ : Ω → (σ → ℂ) → ℂ)
    (E : Ω → P → (σ → ℂ) → ExteriorAlgebra ℂ M)
    (DE : Ω → σ → P → (σ → ℂ) → ExteriorAlgebra ℂ M)
    (DDE : Ω → σ → σ → P → (σ → ℂ) → ExteriorAlgebra ℂ M) {tx : ℝ} (htx : 0 < tx)
    (hV₀ : ∀ x ∈ Ωsf, AnalyticOnNhd ℂ (V₀ x) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV₀E : ∀ x ∈ Ωsf, ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.ball (0 : ℂ) tx),
      V₀ x u = ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))
    (hDE : ∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x,
      HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (update (update t c' z) c w)) ∅)
        (bM.ExteriorAlgebra.repr (DE x c X (update t c' z)) ∅) (t c))
    (hDDE : ∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x,
      HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DE x c X (update t c' w)) ∅)
        (bM.ExteriorAlgebra.repr (DDE x c c' X t) ∅) (t c')) :
    ∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDE x c c' X t)‖ := by
  intro x hx c c' hcc t ht
  exact le_of_eq (congrArg norm (iteratedFDeriv_two_eq_sum_algebraMapInv_of_hasDerivAt_repr bM
    (𝒳 x) hcc htx ht (hV₀ x hx) (hV₀E x hx) (hDE x hx c c' hcc t ht)
    (hDDE x hx c c' hcc t ht)))

end AbelianGauge
