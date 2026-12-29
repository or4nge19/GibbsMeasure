/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ShortestChainImage
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# The transport of a short pair

[RN1, §2.1]: for a short ordered pair `x = (c, g)`, `x' = (c', g')`, `τ B(c, c')` is the mean of
the sums of `B` along the six coordinate-order paths from `c` to `c'`, and
`U_B(x, x') = exp{i e_k η_k τ B(c, c')}`. On the torus `(ℤ/m)^ι` the paths have the offset
`torusOffset c c'` (the shortest lift), `τ` is the complex-linear extension of the contour average
`contourSumₗ`, and `pairTransport q B c c'` is `U_B` with `q = e_k η_k`.

* `pairTransport_zero`, `pairTransport_ne_zero`: `U_0 = 1`, `U_B ≠ 0`.
* `differentiable_pairTransport`: `B ↦ U_B` is entire.
* `norm_pairTransport_le`, `norm_inv_pairTransport_le`: `|U_B^{±1}| ≤ e^{|q| ℓ ε}` when
  `|Im B| ≤ ε` and the offset has `ℓ¹` length `ℓ` ([RN1, §3.2], the transport bound).
* `contourSumₗ_congr`, `pairTransport_of_eq_sub_gradient`: if `B₁ = B - ∇Λ` on the links of the six
  paths, `U_{B₁}(c, c') = e^{i q (Λ(c) - Λ(c'))} U_B(c, c')` (the sums of a gradient telescope).
* The premises of the shortest face chain images (`ShortestChainImage`) for the transport
  `u ζ a b = U_{𝒜 + 𝒞}(pos a, pos b)` of the total connection: `pairTransport_total_zero`,
  `differentiable_pairTransport_total`, `norm_pairTransport_total_le`,
  `pairTransport_total_gauge`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`U_B`, `τ B`), §3.2 (the transport bound and the gauge telescoping).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The contour average reads the field only on the links of its paths.** -/
theorem contourSumₗ_congr (e : ι → X) (x : X) (m : ι → ℤ) {A A' : LatticeLink X ι → ℝ}
    (h : ∀ w ∈ contourFamily m, ∀ l ∈ pathLinks e x w, A l = A' l) :
    contourSumₗ e x m A = contourSumₗ e x m A' := by
  rw [contourSumₗ_apply, contourSumₗ_apply]
  congr 1
  exact sum_congr rfl fun w hw ↦ pathSum_congr (h w hw)

end LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The transport of a short pair** `U_B(c, c') = exp{i q τ B(c, c')}` ([RN1, §2.1]): `τ B` the
mean of the sums of the complex link field `B` along the six coordinate-order paths from `c` with
the offset `torusOffset c c'`. -/
def pairTransport (q : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) : ℂ :=
  Complex.exp (Complex.I * q *
    (contourSumₗ (Pi.single · (1 : ZMod m)) c (torusOffset c c')).complexExtend B)

theorem pairTransport_zero (q : ℝ) (c c' : ι → ZMod m) : pairTransport q 0 c c' = 1 := by
  simp [pairTransport]

theorem pairTransport_ne_zero (q : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) :
    pairTransport q B c c' ≠ 0 :=
  Complex.exp_ne_zero _

/-- **The transport is entire in the field.** -/
theorem differentiable_pairTransport [NeZero m] (q : ℝ) (c c' : ι → ZMod m) :
    Differentiable ℂ fun B : LatticeLink (ι → ZMod m) ι → ℂ ↦ pairTransport q B c c' := by
  set T := (contourSumₗ (Pi.single · (1 : ZMod m)) c (torusOffset c c')).complexExtend
  have hT : Differentiable ℂ T := (LinearMap.toContinuousLinearMap T).differentiable
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul hT)

/-- **The transport bound** ([RN1, §3.2]): `|U_B| ≤ e^{|q| ℓ ε}` if `|Im B| ≤ ε` on every link and
the offset has `ℓ¹` length at most `ℓ`. -/
theorem norm_pairTransport_le {q : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ} {ε ℓ : ℝ}
    (hε : 0 ≤ ε) (hB : ∀ l, |(B l).im| ≤ ε) {c c' : ι → ZMod m}
    (hℓ : (∑ ν, (torusOffset c c' ν).natAbs : ℕ) ≤ ℓ) :
    ‖pairTransport q B c c'‖ ≤ Real.exp (|q| * ℓ * ε) := by
  refine (norm_exp_contourSum_le _ c _ q B hB).trans (Real.exp_le_exp.2 ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ hε) (abs_nonneg q)

/-- **The inverse transport bound**: `|U_B⁻¹| ≤ e^{|q| ℓ ε}` under the same conditions. -/
theorem norm_inv_pairTransport_le {q : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ} {ε ℓ : ℝ}
    (hε : 0 ≤ ε) (hB : ∀ l, |(B l).im| ≤ ε) {c c' : ι → ZMod m}
    (hℓ : (∑ ν, (torusOffset c c' ν).natAbs : ℕ) ≤ ℓ) :
    ‖(pairTransport q B c c')⁻¹‖ ≤ Real.exp (|q| * ℓ * ε) := by
  have h : (pairTransport q B c c')⁻¹ = pairTransport q (-B) c c' := by
    rw [pairTransport, pairTransport, ← Complex.exp_neg, map_neg]
    ring_nf
  rw [h]
  exact norm_pairTransport_le hε (fun l ↦ by simpa using hB l) hℓ

/-- **The transport of a gauge transform** ([RN1, §3.2]: the sums of a gradient telescope): if
`B₁ = B - ∇Λ` on the links of the six paths from `c` to `c'`, then
`U_{B₁}(c, c') = e^{i q (Λ(c) - Λ(c'))} U_B(c, c')`. -/
theorem pairTransport_of_eq_sub_gradient (q : ℝ) {B B₁ : LatticeLink (ι → ZMod m) ι → ℂ}
    (Λ : (ι → ZMod m) → ℝ) {c c' : ι → ZMod m}
    (h : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      B₁ l = B l - (gradient (Pi.single · 1) Λ l : ℂ)) :
    pairTransport q B₁ c c' =
      Complex.exp (Complex.I * q * ((Λ c : ℂ) - Λ c')) * pairTransport q B c c' := by
  set T := contourSumₗ (Pi.single · (1 : ZMod m)) c (torusOffset c c')
  have hre : T (fun l ↦ (B₁ l).re) =
      T (fun l ↦ (B l).re) - T (gradient (Pi.single · 1) Λ) := by
    rw [← map_sub]
    exact contourSumₗ_congr _ c _ fun w hw l hl ↦ by simp [h w hw l hl]
  have him : T (fun l ↦ (B₁ l).im) = T (fun l ↦ (B l).im) :=
    contourSumₗ_congr _ c _ fun w hw l hl ↦ by simp [h w hw l hl]
  have hend : c + ∑ ν, torusOffset c c' ν • (Pi.single ν (1 : ZMod m) : ι → ZMod m) = c' := by
    have h1 := pathEnd_axialWord_torusOffset (N := m) c c'
    rwa [pathEnd_axialWord_toList] at h1
  have hg : T (gradient (Pi.single · 1) Λ) = Λ c' - Λ c := by
    rw [contourSumₗ_gradient, hend]
  rw [pairTransport, pairTransport, ← Complex.exp_add, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply, hre, him, hg]
  congr 1
  push_cast
  ring

/-! ### The transport of the total connection -/

variable {V : Type*}

/-- At the zero connection the transport of the total connection is one. -/
theorem pairTransport_total_zero (q : ℝ) (pos : V → ι → ZMod m) (a b : V) :
    pairTransport q ((0 : (LatticeLink (ι → ZMod m) ι → ℂ) ×
      (LatticeLink (ι → ZMod m) ι → ℂ)).1 + (0 : (LatticeLink (ι → ZMod m) ι → ℂ) ×
      (LatticeLink (ι → ZMod m) ι → ℂ)).2) (pos a) (pos b) = 1 := by
  simp [pairTransport_zero]

/-- The transport of the total connection is entire in the connection pair. -/
theorem differentiable_pairTransport_total [NeZero m] (q : ℝ) (pos : V → ι → ZMod m) (a b : V) :
    Differentiable ℂ fun ζ : (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ) ↦
      pairTransport q (ζ.1 + ζ.2) (pos a) (pos b) :=
  (differentiable_pairTransport q (pos a) (pos b)).comp (differentiable_fst.add differentiable_snd)

/-- **The bounds of the transport of the total connection** (`hu` of
`weightedCoeffNorm_ι_chainImg_le`): `|U^{±1}| ≤ e^{|q| ℓ ε}` when `|Im (𝒜 + 𝒞)| ≤ ε` and the
offset of the pair has `ℓ¹` length at most `ℓ`. -/
theorem norm_pairTransport_total_le {q : ℝ}
    {ζ : (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ)} {ε ℓ : ℝ}
    (hε : 0 ≤ ε) (hB : ∀ l, |(ζ.1 l + ζ.2 l).im| ≤ ε) {c c' : ι → ZMod m}
    (hℓ : (∑ ν, (torusOffset c c' ν).natAbs : ℕ) ≤ ℓ) :
    ‖pairTransport q (ζ.1 + ζ.2) c c'‖ ≤ Real.exp (|q| * ℓ * ε) ∧
      ‖(pairTransport q (ζ.1 + ζ.2) c c')⁻¹‖ ≤ Real.exp (|q| * ℓ * ε) :=
  ⟨norm_pairTransport_le hε hB hℓ, norm_inv_pairTransport_le hε hB hℓ⟩

/-- **The gauge law of the transport of the total connection** (`hu` of `gaugeSubst_chainImg`): if
`ζ₁ = (𝒜 - ∇λ, 𝒞 - ∇λ')` on the links of the six paths from `c` to `c'`, then
`U_{ζ₁}(c, c') = e^{i q (Λ(c) - Λ(c'))} U_ζ(c, c')` with `Λ = λ + λ'`. -/
theorem pairTransport_total_gauge (q : ℝ)
    {ζ ζ₁ : (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ)}
    (lam lam' : (ι → ZMod m) → ℝ) {c c' : ι → ZMod m}
    (h₁ : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      ζ₁.1 l = ζ.1 l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      ζ₁.2 l = ζ.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) :
    pairTransport q (ζ₁.1 + ζ₁.2) c c' =
      Complex.exp (Complex.I * q * (((lam + lam') c : ℝ) - ((lam + lam') c' : ℝ) : ℂ)) *
        pairTransport q (ζ.1 + ζ.2) c c' := by
  refine pairTransport_of_eq_sub_gradient q (lam + lam') fun w hw l hl ↦ ?_
  simp only [Pi.add_apply, h₁ w hw l hl, h₂ w hw l hl, map_add]
  push_cast
  ring

end AbelianGauge.Extraction
