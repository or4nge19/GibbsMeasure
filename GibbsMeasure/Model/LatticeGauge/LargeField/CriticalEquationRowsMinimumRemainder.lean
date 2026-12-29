/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.ThirdOrderIsBigO
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The remainder `V` of the action in the chart is holomorphic and cubic

T. Bałaban, CMP 102 (1985), 277, (80), (99), (141)–(142): in the chart `χ(B) = B - H D(B)` the
action splits as `𝒜(0) + 𝒜′(0) T B + ½ ⟨B, Δ₁ B⟩ + V(B)` with `Δ₁ = P - 𝒜′(0) T H Φ″(0)`.
If `𝒜` is analytic at `0`, `D = O(‖B‖²)` and `D - ½ Φ″(0) = O(‖B‖³)`, then `V = O(‖B‖³)`, and
`V` is holomorphic where `D` is.

* `LatticeGauge.differentiableOn_chartRemainder`: `V` is complex-differentiable where `D` is;
* `LatticeGauge.isBigO_chartRemainder_cube`, `LatticeGauge.isLittleO_chartRemainder_sq`:
  `V = O(‖B‖³)`, hence `V = o(‖B‖²)`, at `0`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace LatticeGauge

variable {E Fd Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Fd]
  [NormedSpace ℂ Fd] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **The remainder `V` of (80) is holomorphic where the linearising map is**: for an action `𝒜`
holomorphic everywhere and `D` holomorphic on `s`, the functional `V` of (80) at
`χ(B) = B - H D(B)` and `K(B) = H (Q B B)` is complex-differentiable on `s`. -/
theorem differentiableOn_chartRemainder {T : E →L[ℂ] Fd} {Act : Fd → ℂ}
    {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {H : Y →L[ℂ] E} {Q : E →L[ℂ] E →L[ℂ] Y} {Dl : E → Y}
    {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (Q B B)))))
    (hAct : Differentiable ℂ Act) {s : Set E} (hDl : DifferentiableOn ℂ Dl s) :
    DifferentiableOn ℂ V s := by
  have hu : DifferentiableOn ℂ (fun B ↦ T (B - H (Dl B))) s :=
    T.differentiable.comp_differentiableOn
      (differentiableOn_id.sub (H.differentiable.comp_differentiableOn hDl))
  have hT : DifferentiableOn ℂ (fun B ↦ T B) s := T.differentiable.differentiableOn
  have hbil : ∀ (M : Fd →L[ℂ] Fd →L[ℂ] ℂ) {g h : E → Fd}, DifferentiableOn ℂ g s →
      DifferentiableOn ℂ h s → DifferentiableOn ℂ (fun B ↦ M (g B) (h B)) s :=
    fun M _ _ hg hh ↦ (M.differentiable.comp_differentiableOn hg).clm_apply hh
  have hK : DifferentiableOn ℂ (fun B ↦ fderiv ℂ Act 0 (T (H (Q B B)))) s :=
    (fderiv ℂ Act 0).differentiable.comp_differentiableOn
      (T.differentiable.comp_differentiableOn (H.differentiable.comp_differentiableOn
        ((Q.differentiable.comp_differentiableOn differentiableOn_id).clm_apply
          differentiableOn_id)))
  have hA1 : DifferentiableOn ℂ (fun B ↦ fderiv ℂ Act 0 (T (B - H (Dl B)))) s :=
    (fderiv ℂ Act 0).differentiable.comp_differentiableOn hu
  have hAu : DifferentiableOn ℂ (fun B ↦ Act (T (B - H (Dl B)))) s :=
    hAct.comp_differentiableOn hu
  rw [show V = fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (Q B B))))
    from funext hV]
  fun_prop

/-- **The remainder `V` of (80) is cubic at `0`**: for an action `𝒜` analytic at `0` and a map
`D` with `D(B) = O(‖B‖²)` and `D(B) - ½ Q B B = O(‖B‖³)`, the functional `V` of (80) at
`χ(B) = B - H D(B)` and `K(B) = H (Q B B)` is `O(‖B‖³)`. -/
theorem isBigO_chartRemainder_cube {T : E →L[ℂ] Fd} {Act : Fd → ℂ}
    {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {H : Y →L[ℂ] E} {Q : E →L[ℂ] E →L[ℂ] Y} {Dl : E → Y}
    {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (Q B B)))))
    (hAct : AnalyticAt ℂ Act 0) (hD1 : Dl =O[𝓝 0] fun B ↦ ‖B‖ ^ 2)
    (hD2 : (fun B ↦ Dl B - (2 : ℂ)⁻¹ • Q B B) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3) :
    V =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 := by
  have h21' : (fun B : E ↦ ‖B‖ ^ 2) =o[𝓝 0] fun B ↦ ‖B‖ ^ 1 :=
    isLittleO_norm_pow_norm_pow (by norm_num)
  have h21 : (fun B : E ↦ ‖B‖ ^ 2) =O[𝓝 0] fun B ↦ ‖B‖ :=
    h21'.isBigO.congr_right fun B ↦ pow_one _
  have h43' : (fun B : E ↦ ‖B‖ ^ 4) =o[𝓝 0] fun B ↦ ‖B‖ ^ 3 :=
    isLittleO_norm_pow_norm_pow (by norm_num)
  have h43 := h43'.isBigO
  have hTB : (fun B ↦ T B) =O[𝓝 0] fun B ↦ ‖B‖ :=
    IsBigO.of_bound ‖T‖ (Eventually.of_forall fun B ↦ by rw [norm_norm]; exact T.le_opNorm B)
  have he : (fun B ↦ T (H (Dl B))) =O[𝓝 0] fun B ↦ ‖B‖ ^ 2 :=
    ((T.comp H).isBigO_comp Dl (𝓝 0)).trans hD1
  have hu : (fun B ↦ T (B - H (Dl B))) =O[𝓝 0] fun B ↦ ‖B‖ :=
    (hTB.sub (he.trans h21)).congr_left fun B ↦ (map_sub T B (H (Dl B))).symm
  have hu0 : Tendsto (fun B ↦ T (B - H (Dl B))) (𝓝 0) (𝓝 0) := hu.trans_tendsto tendsto_norm_zero
  -- the Taylor remainder of the action at `χ(B)`
  have hR : (fun z ↦ Act z - Act 0 - fderiv ℂ Act 0 z -
      (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 z z) =O[𝓝 0] fun z ↦ ‖z‖ ^ 3 :=
    hAct.isBigO_sub_taylor_two.congr_left fun z ↦ by rw [zero_add, smul_eq_mul, one_div]
  have hRu : (fun B ↦ Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
      (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B))))
        =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 :=
    (hR.comp_tendsto hu0).trans (hu.norm_left.pow 3)
  -- the linear part: `-𝒜′(0) T H (D(B) - ½ Q B B)`
  have hlin : (fun B ↦ fderiv ℂ Act 0 (T (B - H (Dl B))) - fderiv ℂ Act 0 (T B) +
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (Q B B)))) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 := by
    refine ((((fderiv ℂ Act 0).comp (T.comp H)).isBigO_comp _ (𝓝 0)).trans hD2).neg_left.congr_left
      fun B ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
    ring
  -- the quadratic part: `P(χ, χ) - P(B, B)`
  have hb := P.isBoundedBilinearMap
  have hq1 : (fun B ↦ P (T B) (T (H (Dl B)))) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 :=
    (hb.isBigO_comp (g := fun B ↦ T B) (h := fun B ↦ T (H (Dl B)))).trans
      ((hTB.norm_left.mul he.norm_left).congr_right fun B ↦ by ring)
  have hq2 : (fun B ↦ P (T (H (Dl B))) (T B)) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 :=
    (hb.isBigO_comp (g := fun B ↦ T (H (Dl B))) (h := fun B ↦ T B)).trans
      ((he.norm_left.mul hTB.norm_left).congr_right fun B ↦ by ring)
  have hq3 : (fun B ↦ P (T (H (Dl B))) (T (H (Dl B)))) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 :=
    (hb.isBigO_comp (g := fun B ↦ T (H (Dl B))) (h := fun B ↦ T (H (Dl B)))).trans
      (((he.norm_left.mul he.norm_left).congr_right fun B ↦ by ring).trans h43)
  have hquad : (fun B ↦ P (T (B - H (Dl B))) (T (B - H (Dl B))) - P (T B) (T B))
      =O[𝓝 0] fun B ↦ ‖B‖ ^ 3 := by
    refine ((hq3.sub hq1).sub hq2).congr_left fun B ↦ ?_
    simp only [map_sub, _root_.sub_apply]
    ring
  refine ((hRu.add hlin).add (hquad.const_mul_left (1 / 2 : ℂ))).congr_left fun B ↦ ?_
  rw [hV B]
  ring

/-- **The remainder `V` of (80) vanishes to third order**: under the hypotheses of
`isBigO_chartRemainder_cube`, `V = o(‖B‖²)` at `0`. -/
theorem isLittleO_chartRemainder_sq {T : E →L[ℂ] Fd} {Act : Fd → ℂ}
    {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {H : Y →L[ℂ] E} {Q : E →L[ℂ] E →L[ℂ] Y} {Dl : E → Y}
    {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (Q B B)))))
    (hAct : AnalyticAt ℂ Act 0) (hD1 : Dl =O[𝓝 0] fun B ↦ ‖B‖ ^ 2)
    (hD2 : (fun B ↦ Dl B - (2 : ℂ)⁻¹ • Q B B) =O[𝓝 0] fun B ↦ ‖B‖ ^ 3) :
    V =o[𝓝 0] fun B ↦ ‖B‖ ^ 2 :=
  (isBigO_chartRemainder_cube hV hAct hD1 hD2).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (by norm_num))

end LatticeGauge

/-- info:
'LatticeGauge.differentiableOn_chartRemainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.differentiableOn_chartRemainder

/-- info:
'LatticeGauge.isBigO_chartRemainder_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isBigO_chartRemainder_cube

/-- info:
'LatticeGauge.isLittleO_chartRemainder_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isLittleO_chartRemainder_sq
