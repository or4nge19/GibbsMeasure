/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The gradient of the nonlinear part of the action after a linearising change

On fine fields `I → 𝕜` (measure `μ`) and coarse fields `C → 𝕜` (measure `μ_C`), let `H` be the
minimiser of the constraint (kernel `C → X`), `E = Δ H` (kernel `C → Y`), `F = Hᵀ E`
(kernel `C → C⋆`), and at a configuration `A` let `D′`, `D_r′` be the kernels of the derivatives
of the linearising map `D` and of its remainder `D_r`, `J` the background current, `D(A)` the
value of `D`, and `g₀` the gradient of the plaquette remainder `V₀` at `P(A) = A - H D(A)`. For
the nonlinear part

  `V(A) = -⟨H D_r(A), J⟩ - ⟨A, E D(A)⟩ + ½ ⟨D(A), F D(A)⟩ + V₀(A - H D(A))`

of the action, T. Bałaban's expression of its functional derivative (CMP 102 (1985), 277,
(85)–(90)) is

  `G = -D_r′ᵀ Hᵀ J - E D(A) - D′ᵀ Eᵀ A + ½ D′ᵀ (F + Fᵀ) D(A) + g₀ - D′ᵀ Hᵀ g₀`

(`Matrix.remainderGradient`); the transposes are for the measured pairings
(`Matrix.measuredApplyT`, `Matrix.sum_mul_measuredApply_eq`). It is the gradient of `V` for the
measured pairing (`Matrix.hasFDerivAt_remainderAction`: the chain rule with the measured kernels
of the derivatives of `D`, `D_r` and the gradient `g₀` of `V₀`).

**Theorem** (`Matrix.mul_norm_remainderGradient_le`, the estimate (97) of Proposition 4
assembled from its pieces, in the two-sided norms of the research note RS6 §3): with
normalizers `W_X`, `W_Y` (values and forces, `s` and `s³`) on the fine fields and `W_C`,
`W_C⋆` on the coarse fields, if `H`, `E`, `F`, `D′`, `D_r′` are two-sided bounded by `b_H`, `b_E`,
`b_F`, `d₁`, `d_r`, then

  `W_Y ‖G‖ ≤ d_r b_H J_* + b_E d₀ + d₁ b_E a + d₁ b_F d₀ + (1 + d₁ b_H) v₀`

for `W_X ‖A‖ ≤ a`, `W_Y ‖J‖ ≤ J_*`, `W_C ‖D(A)‖ ≤ d₀`, `W_Y ‖g₀‖ ≤ v₀`. With
`d₀, d_r, v₀ = O(a²)` (Proposition 3, the remainder `D_r` of third order, and the plaquette bound
of `V₀`) this is `|δV/δA′|_{(-3)} ≤ C₄ a²`.
-/

@[expose] public section

open Finset Real
open scoped NNReal

namespace Matrix

variable {𝕜 I C P : Type*} [RCLike 𝕜] [Fintype I] [Fintype C] [PseudoMetricSpace P]

/-- **The functional derivative of the nonlinear part of the action** after the linearising
change (CMP 102 (85)–(90)): see the module documentation. -/
noncomputable def remainderGradient (μ : I → ℝ) (μC : C → ℝ) (Hk Ek : Matrix I C 𝕜)
    (Fk : Matrix C C 𝕜) (Dk Drk : Matrix C I 𝕜) (J A g₀ : I → 𝕜) (Dv : C → 𝕜) : I → 𝕜 :=
  -measuredApplyT μC Drk (measuredApplyT μ Hk J) - measuredApply μC Ek Dv -
    measuredApplyT μC Dk (measuredApplyT μ Ek A) +
    (1 / 2 : 𝕜) • (measuredApplyT μC Dk (measuredApply μC Fk Dv) +
      measuredApplyT μC Dk (measuredApplyT μC Fk Dv)) +
    g₀ - measuredApplyT μC Dk (measuredApplyT μ Hk g₀)

/-- **The scaled bound of the functional derivative** (CMP 102 (97), assembled): see the module
documentation. -/
theorem mul_norm_remainderGradient_le {pI : I → P} {pC : C → P} {μ : I → ℝ} {μC : C → ℝ}
    {WX WY : I → ℝ} {WC WCs : C → ℝ} (hWX : ∀ x, 0 < WX x) (hWY : ∀ x, 0 < WY x)
    (hWC : ∀ c, 0 < WC c) (hWCs : ∀ c, 0 < WCs c) {Hk Ek : Matrix I C 𝕜} {Fk : Matrix C C 𝕜}
    {Dk Drk : Matrix C I 𝕜} {bH bE bF d₁ dr : ℝ≥0}
    (hH : IsKernelBounded 0 pI pC μ μC WX WY WC WCs Hk bH)
    (hE : IsKernelBounded 0 pI pC μ μC WY WX WC WCs Ek bE)
    (hF : IsKernelBounded 0 pC pC μC μC WCs WC WC WCs Fk bF)
    (hD : IsKernelBounded 0 pC pI μC μ WC WCs WX WY Dk d₁)
    (hDr : IsKernelBounded 0 pC pI μC μ WC WCs WX WY Drk dr) {J A g₀ : I → 𝕜} {Dv : C → 𝕜}
    {Jb a d₀ v₀ : ℝ} (hJb : 0 ≤ Jb) (ha : 0 ≤ a) (hd₀ : 0 ≤ d₀) (hv₀ : 0 ≤ v₀)
    (hJ : ∀ x, WY x * ‖J x‖ ≤ Jb) (hA : ∀ x, WX x * ‖A x‖ ≤ a)
    (hDv : ∀ c, WC c * ‖Dv c‖ ≤ d₀) (hg₀ : ∀ x, WY x * ‖g₀ x‖ ≤ v₀) (x : I) :
    WY x * ‖remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ Dv x‖ ≤
      dr * (bH * Jb) + bE * d₀ + d₁ * (bE * a) + d₁ * (bF * d₀) + v₀ + d₁ * (bH * v₀) := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have hY := (hWY x).le
  -- the six terms
  have hHJ : ∀ c, WCs c * ‖measuredApplyT μ Hk J c‖ ≤ bH * Jb := fun c ↦ by
    have := hH.mul_norm_measuredApplyT_le h0 hWY hJb hJ c
    rwa [abs_of_pos (hWCs c)] at this
  have hHg : ∀ c, WCs c * ‖measuredApplyT μ Hk g₀ c‖ ≤ bH * v₀ := fun c ↦ by
    have := hH.mul_norm_measuredApplyT_le h0 hWY hv₀ hg₀ c
    rwa [abs_of_pos (hWCs c)] at this
  have hEA : ∀ c, WCs c * ‖measuredApplyT μ Ek A c‖ ≤ bE * a := fun c ↦ by
    have := hE.mul_norm_measuredApplyT_le h0 hWX ha hA c
    rwa [abs_of_pos (hWCs c)] at this
  have hFD : ∀ c, WCs c * ‖measuredApply μC Fk Dv c‖ ≤ bF * d₀ := fun c ↦ by
    have := hF.mul_norm_measuredApply_le h0 hWC hd₀ hDv c
    rwa [abs_of_pos (hWCs c)] at this
  have hFTD : ∀ c, WCs c * ‖measuredApplyT μC Fk Dv c‖ ≤ bF * d₀ := fun c ↦ by
    have := hF.mul_norm_measuredApplyT_le h0 hWC hd₀ hDv c
    rwa [abs_of_pos (hWCs c)] at this
  have hDT : ∀ {g : C → 𝕜} {G : ℝ}, 0 ≤ G → (∀ c, WCs c * ‖g c‖ ≤ G) →
      WY x * ‖measuredApplyT μC Dk g x‖ ≤ d₁ * G := fun hG hg ↦ by
    have := hD.mul_norm_measuredApplyT_le h0 hWCs hG hg x
    rwa [abs_of_pos (hWY x)] at this
  have t1 : WY x * ‖measuredApplyT μC Drk (measuredApplyT μ Hk J) x‖ ≤ dr * (bH * Jb) := by
    have := hDr.mul_norm_measuredApplyT_le h0 hWCs (by positivity) hHJ x
    rwa [abs_of_pos (hWY x)] at this
  have t2 : WY x * ‖measuredApply μC Ek Dv x‖ ≤ bE * d₀ := by
    have := hE.mul_norm_measuredApply_le h0 hWC hd₀ hDv x
    rwa [abs_of_pos (hWY x)] at this
  have t3 := hDT (by positivity) hEA
  have t4 := hDT (by positivity) hFD
  have t5 := hDT (by positivity) hFTD
  have t6 := hDT (by positivity) hHg
  -- the triangle inequality
  set a₁ := measuredApplyT μC Drk (measuredApplyT μ Hk J) x
  set a₂ := measuredApply μC Ek Dv x
  set a₃ := measuredApplyT μC Dk (measuredApplyT μ Ek A) x
  set a₄ := measuredApplyT μC Dk (measuredApply μC Fk Dv) x
  set a₅ := measuredApplyT μC Dk (measuredApplyT μC Fk Dv) x
  set a₆ := measuredApplyT μC Dk (measuredApplyT μ Hk g₀) x
  have e : remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ Dv x =
      -a₁ - a₂ - a₃ + (1 / 2 : 𝕜) * (a₄ + a₅) + g₀ x - a₆ := by
    simp only [remainderGradient, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, a₁, a₂, a₃, a₄, a₅, a₆]
  have hn : ‖remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ Dv x‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + (1 / 2) * (‖a₄‖ + ‖a₅‖) + ‖g₀ x‖ + ‖a₆‖ := by
    rw [e]
    have h12 : ‖(1 / 2 : 𝕜) * (a₄ + a₅)‖ ≤ 1 / 2 * (‖a₄‖ + ‖a₅‖) := by
      rw [norm_mul]
      have : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    have := norm_sub_le (-a₁ - a₂ - a₃ + (1 / 2 : 𝕜) * (a₄ + a₅) + g₀ x) a₆
    have := norm_add_le (-a₁ - a₂ - a₃ + (1 / 2 : 𝕜) * (a₄ + a₅)) (g₀ x)
    have := norm_add_le (-a₁ - a₂ - a₃) ((1 / 2 : 𝕜) * (a₄ + a₅))
    have := norm_sub_le (-a₁ - a₂) a₃
    have := norm_sub_le (-a₁) a₂
    have := norm_neg a₁
    linarith
  have hg0 := hg₀ x
  calc WY x * ‖remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ Dv x‖
      ≤ WY x * (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + (1 / 2) * (‖a₄‖ + ‖a₅‖) + ‖g₀ x‖ + ‖a₆‖) :=
        mul_le_mul_of_nonneg_left hn hY
    _ = WY x * ‖a₁‖ + WY x * ‖a₂‖ + WY x * ‖a₃‖ + 1 / 2 * (WY x * ‖a₄‖ + WY x * ‖a₅‖) +
        WY x * ‖g₀ x‖ + WY x * ‖a₆‖ := by ring
    _ ≤ dr * (bH * Jb) + bE * d₀ + d₁ * (bE * a) + 1 / 2 * (d₁ * (bF * d₀) + d₁ * (bF * d₀)) +
        v₀ + d₁ * (bH * v₀) := by gcongr
    _ = dr * (bH * Jb) + bE * d₀ + d₁ * (bE * a) + d₁ * (bF * d₀) + v₀ + d₁ * (bH * v₀) := by
        ring

/-! ### The gradient identity -/

/-- The measured action as a continuous linear map. -/
noncomputable def measuredApplyCLM (μ : C → ℝ) (K : Matrix I C 𝕜) : (C → 𝕜) →L[𝕜] (I → 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := measuredApply μ K
      map_add' := measuredApply_add μ K
      map_smul' := fun c q ↦ measuredApply_smul μ K c q }

omit [Fintype I] in
@[simp] theorem measuredApplyCLM_apply (μ : C → ℝ) (K : Matrix I C 𝕜) (q : C → 𝕜) :
    measuredApplyCLM μ K q = measuredApply μ K q :=
  rfl

/-- **The nonlinear part of the action** after the linearising change, in the measured pairings
(CMP 102 (80)): `V(A) = -⟨H D_r(A), J⟩ - ⟨A, E D(A)⟩ + ½ ⟨D(A), F D(A)⟩ + V₀(A - H D(A))`. -/
noncomputable def remainderAction (μ : I → ℝ) (μC : C → ℝ) (Hk Ek : Matrix I C 𝕜)
    (Fk : Matrix C C 𝕜) (J : I → 𝕜) (D Dr : (I → 𝕜) → (C → 𝕜)) (V₀ : (I → 𝕜) → 𝕜)
    (A : I → 𝕜) : 𝕜 :=
  -∑ x, (μ x : 𝕜) * (measuredApply μC Hk (Dr A) x * J x) -
    ∑ x, (μ x : 𝕜) * (A x * measuredApply μC Ek (D A) x) +
    (1 / 2 : 𝕜) * ∑ c, (μC c : 𝕜) * (D A c * measuredApply μC Fk (D A) c) +
    V₀ (A - measuredApply μC Hk (D A))

/-- **The gradient of the nonlinear part** (CMP 102 (84)–(90)): if `D`, `D_r` have derivatives
with measured kernels `D′`, `D_r′` at `A` and `V₀` has gradient `g₀` at `A - H D(A)` for the
measured pairing, then `V` is differentiable at `A` with gradient `remainderGradient`. -/
theorem hasFDerivAt_remainderAction (μ : I → ℝ) (μC : C → ℝ)
    (Hk Ek : Matrix I C 𝕜) (Fk : Matrix C C 𝕜) (Dk Drk : Matrix C I 𝕜) (J g₀ : I → 𝕜)
    {D Dr : (I → 𝕜) → (C → 𝕜)} {V₀ : (I → 𝕜) → 𝕜} {A : I → 𝕜}
    {D' Dr' : (I → 𝕜) →L[𝕜] (C → 𝕜)} {V₀' : (I → 𝕜) →L[𝕜] 𝕜} (hD : HasFDerivAt D D' A)
    (hDk : ∀ h, D' h = measuredApply μ Dk h) (hDr : HasFDerivAt Dr Dr' A)
    (hDrk : ∀ h, Dr' h = measuredApply μ Drk h)
    (hV₀ : HasFDerivAt V₀ V₀' (A - measuredApply μC Hk (D A)))
    (hg₀ : ∀ h, V₀' h = ∑ x, (μ x : 𝕜) * (g₀ x * h x)) :
    ∃ L : (I → 𝕜) →L[𝕜] 𝕜,
      HasFDerivAt (remainderAction μ μC Hk Ek Fk J D Dr V₀) L A ∧
      ∀ h, L h = ∑ x, (μ x : 𝕜) *
        (remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ (D A) x * h x) := by
  set Hc := measuredApplyCLM μC Hk
  set Ec := measuredApplyCLM μC Ek
  set Fc := measuredApplyCLM μC Fk
  -- the four terms
  have h1 : HasFDerivAt (fun B ↦ ∑ x, (μ x : 𝕜) * (measuredApply μC Hk (Dr B) x * J x))
      (∑ x, (μ x : 𝕜) • (J x • (ContinuousLinearMap.proj x).comp (Hc.comp Dr'))) A := by
    refine HasFDerivAt.fun_sum fun x _ ↦ ?_
    have hx : HasFDerivAt (fun B ↦ measuredApply μC Hk (Dr B) x)
        ((ContinuousLinearMap.proj x).comp (Hc.comp Dr')) A :=
      hasFDerivAt_pi'.1 (Hc.hasFDerivAt.comp A hDr) x
    exact (hx.mul_const (J x)).const_mul (μ x : 𝕜)
  have h2 : HasFDerivAt (fun B ↦ ∑ x, (μ x : 𝕜) * (B x * measuredApply μC Ek (D B) x))
      (∑ x, (μ x : 𝕜) • (A x • (ContinuousLinearMap.proj x).comp (Ec.comp D') +
        measuredApply μC Ek (D A) x • ContinuousLinearMap.proj x)) A := by
    refine HasFDerivAt.fun_sum fun x _ ↦ ?_
    have hA : HasFDerivAt (fun B : I → 𝕜 ↦ B x) (ContinuousLinearMap.proj x) A :=
      hasFDerivAt_apply (𝕜 := 𝕜) x _
    have hE : HasFDerivAt (fun B ↦ measuredApply μC Ek (D B) x)
        ((ContinuousLinearMap.proj x).comp (Ec.comp D')) A :=
      hasFDerivAt_pi'.1 (Ec.hasFDerivAt.comp A hD) x
    exact (hA.mul hE).const_mul (μ x : 𝕜)
  have h3 : HasFDerivAt (fun B ↦ ∑ c, (μC c : 𝕜) * (D B c * measuredApply μC Fk (D B) c))
      (∑ c, (μC c : 𝕜) • (D A c • (ContinuousLinearMap.proj c).comp (Fc.comp D') +
        measuredApply μC Fk (D A) c • (ContinuousLinearMap.proj c).comp D')) A := by
    refine HasFDerivAt.fun_sum fun c _ ↦ ?_
    have hDc : HasFDerivAt (fun B ↦ D B c) ((ContinuousLinearMap.proj c).comp D') A :=
      hasFDerivAt_pi'.1 hD c
    have hF : HasFDerivAt (fun B ↦ measuredApply μC Fk (D B) c)
        ((ContinuousLinearMap.proj c).comp (Fc.comp D')) A :=
      hasFDerivAt_pi'.1 (Fc.hasFDerivAt.comp A hD) c
    exact (hDc.mul hF).const_mul (μC c : 𝕜)
  have hP : HasFDerivAt (fun B ↦ B - measuredApply μC Hk (D B))
      (ContinuousLinearMap.id 𝕜 (I → 𝕜) - Hc.comp D') A :=
    (hasFDerivAt_id A).sub (Hc.hasFDerivAt.comp A hD)
  have h4 : HasFDerivAt (fun B ↦ V₀ (B - measuredApply μC Hk (D B)))
      (V₀'.comp (ContinuousLinearMap.id 𝕜 (I → 𝕜) - Hc.comp D')) A :=
    hV₀.comp A hP
  refine ⟨_, ((h1.neg.sub h2).add (h3.const_mul (1 / 2 : 𝕜))).add h4, fun h ↦ ?_⟩
  -- the gradient
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    measuredApplyCLM_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hDk, hDrk, hg₀, Hc, Ec, Fc]
  have t1 := (sum_mul_measuredApply_eq μC μ Drk (measuredApplyT μ Hk J) h).symm.trans
    (sum_mul_measuredApply_eq μ μC Hk J (measuredApply μ Drk h)).symm
  have t3 := (sum_mul_measuredApply_eq μC μ Dk (measuredApplyT μ Ek A) h).symm.trans
    (sum_mul_measuredApply_eq μ μC Ek A (measuredApply μ Dk h)).symm
  have t4 := (sum_mul_measuredApply_eq μC μ Dk (measuredApply μC Fk (D A)) h).symm
  have t5 := (sum_mul_measuredApply_eq μC μ Dk (measuredApplyT μC Fk (D A)) h).symm.trans
    (sum_mul_measuredApply_eq μC μC Fk (D A) (measuredApply μ Dk h)).symm
  have t6 := (sum_mul_measuredApply_eq μC μ Dk (measuredApplyT μ Hk g₀) h).symm.trans
    (sum_mul_measuredApply_eq μ μC Hk g₀ (measuredApply μ Dk h)).symm
  have hpt : ∀ x, (μ x : 𝕜) * (remainderGradient μ μC Hk Ek Fk Dk Drk J A g₀ (D A) x * h x) =
      -((μ x : 𝕜) * (measuredApplyT μC Drk (measuredApplyT μ Hk J) x * h x)) -
        (μ x : 𝕜) * (measuredApply μC Ek (D A) x * h x) -
        (μ x : 𝕜) * (measuredApplyT μC Dk (measuredApplyT μ Ek A) x * h x) +
        1 / 2 * ((μ x : 𝕜) * (measuredApplyT μC Dk (measuredApply μC Fk (D A)) x * h x)) +
        1 / 2 * ((μ x : 𝕜) * (measuredApplyT μC Dk (measuredApplyT μC Fk (D A)) x * h x)) +
        (μ x : 𝕜) * (g₀ x * h x) -
        (μ x : 𝕜) * (measuredApplyT μC Dk (measuredApplyT μ Hk g₀) x * h x) := fun x ↦ by
    simp only [remainderGradient, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hpt x]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [t1, t3, t4, t5, t6]
  simp only [Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end Matrix
