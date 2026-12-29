/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeKernel

/-!
# The kernel of the derivative of the linearising change in coordinates

`norm_fderiv_linearizingChange_single_apply_le` (`LinearizingChangeKernel`) bounds the kernel of
the derivative of the linearising change `D = C(B − h D)` on fields `F → V`, `B → V` with the
supremum norms. A linearising change on other normed spaces `E`, `Y` (in the application the
layered space of a multiscale geometry, whose norm is not the supremum of the field values) is
read in COORDINATES: continuous linear equivalences `e₁ : (F → V) ≃L E`, `e₂ : (B → V) ≃L Y`. The
hypotheses and the conclusion are those of `norm_fderiv_linearizingChange_single_apply_le` for
the conjugated maps `e₂⁻¹ ∘ D ∘ e₁`, `e₂⁻¹ ∘ C ∘ e₁`, `e₁⁻¹ ∘ h ∘ e₂`: the choice of coordinates
is the choice of units in which the averaging and the decaying kernel are both uniformly bounded
(for CMP 102b (73): the layered units, `e₁ v = ℓ⁻¹ v`).

## Main statements

* `norm_fderiv_linearizingChange_single_apply_le_of_equiv`
-/

@[expose] public section

open Finset Real

variable {𝕜 F B P V E Y : Type*} [NontriviallyNormedField 𝕜] [Fintype F] [Fintype B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {dP : P → P → ℝ} {posF : F → P}
  {posB : B → P}

/-- **The kernel of the derivative of the linearising change, in coordinates** (CMP 102b (73)):
for continuous linear equivalences `e₁ : (F → V) ≃L E` and `e₂ : (B → V) ≃L Y` and a linearising
change `D = C(A − h D)` on an open set of `E`, if in these coordinates `C′(A − h D(A))` is a local
averaging (`γ`, `q`) and `h` a decaying kernel (`B₀`, `δ₀`, `S`) with `γ e^{ρ r} B₀ S ≤ 1/2`, then
for one marked fine input `δ_b u`,
`‖(e₂⁻¹ D′(A) e₁ (δ_b u)) (c)‖ ≤ 2 γ e^{ρ r} q₀ e^{-ρ dP(c, b)} ‖u‖`. -/
theorem norm_fderiv_linearizingChange_single_apply_le_of_equiv [DecidableEq F]
    (e₁ : (F → V) ≃L[𝕜] E) (e₂ : (B → V) ≃L[𝕜] Y) (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E}
    (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ A ∈ s, D A = C (A - h (D A)))
    {A : E} (hA : A ∈ s) (hC : DifferentiableAt 𝕜 C (A - h (D A)))
    (htri : ∀ x y z, dP x z ≤ dP x y + dP y z) {ρ γ r δ₀ B₀ S q₀ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B₀) (hS0 : 0 ≤ S)
    {q : B → F → ℝ} (hq0 : ∀ c b, 0 ≤ q c b) (hq1 : ∀ c, ∑ b, q c b ≤ 1)
    (hqr : ∀ c b, q c b ≠ 0 → dP (posB c) (posF b) ≤ r)
    (hC' : ∀ v c, ‖e₂.symm (fderiv 𝕜 C (A - h (D A)) (e₁ v)) c‖ ≤ γ * ∑ b, q c b * ‖v b‖)
    (hh : ∀ X b, ‖e₁.symm (h (e₂ X)) b‖ ≤
      B₀ * ∑ c, exp (-(δ₀ * dP (posF b) (posB c))) * ‖X c‖)
    (hS : ∀ b, ∑ c, exp (-((δ₀ - ρ) * dP (posF b) (posB c))) ≤ S)
    (hsmall : γ * exp (ρ * r) * (B₀ * S) ≤ 1 / 2) (b : F) (hq₀ : ∀ c, q c b ≤ q₀) (u : V)
    (c : B) :
    ‖e₂.symm (fderiv 𝕜 D A (e₁ (Pi.single b u))) c‖ ≤
      2 * (γ * exp (ρ * r) * q₀ * ‖u‖) * exp (-(ρ * dP (posB c) (posF b))) := by
  set h' : (B → V) →L[𝕜] (F → V) :=
    (e₁.symm : E →L[𝕜] (F → V)).comp (h.comp (e₂ : (B → V) →L[𝕜] Y)) with hh'
  have hD' : ∀ x ∈ e₁ ⁻¹' s, DifferentiableAt 𝕜 D (e₁ x) := fun x hx ↦
    (hD _ hx).differentiableAt (hs.mem_nhds hx)
  have hpt : e₁.symm A - h' (e₂.symm (D (e₁ (e₁.symm A)))) = e₁.symm (A - h (D A)) := by
    simp [hh', map_sub]
  have hfD : ∀ x ∈ e₁ ⁻¹' s, HasFDerivAt (fun x ↦ e₂.symm (D (e₁ x)))
      ((e₂.symm : Y →L[𝕜] (B → V)).comp ((fderiv 𝕜 D (e₁ x)).comp (e₁ : (F → V) →L[𝕜] E))) x :=
    fun x hx ↦ (e₂.symm : Y →L[𝕜] (B → V)).hasFDerivAt.comp x
      ((hD' x hx).hasFDerivAt.comp x (e₁ : (F → V) →L[𝕜] E).hasFDerivAt)
  have hA' : e₁.symm A ∈ e₁ ⁻¹' s := by simpa using hA
  have hC1 : HasFDerivAt C (fderiv 𝕜 C (A - h (D A))) (e₁ (e₁.symm (A - h (D A)))) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hC.hasFDerivAt
  have hfC : HasFDerivAt (fun x ↦ e₂.symm (C (e₁ x)))
      ((e₂.symm : Y →L[𝕜] (B → V)).comp ((fderiv 𝕜 C (A - h (D A))).comp
        (e₁ : (F → V) →L[𝕜] E))) (e₁.symm (A - h (D A))) :=
    (e₂.symm : Y →L[𝕜] (B → V)).hasFDerivAt.comp (e₁.symm (A - h (D A)))
      (hC1.comp (e₁.symm (A - h (D A))) (e₁ : (F → V) →L[𝕜] E).hasFDerivAt)
  have key := norm_fderiv_linearizingChange_single_apply_le (𝕜 := 𝕜) (dP := dP) (posF := posF)
    (posB := posB) h' (C := fun x ↦ e₂.symm (C (e₁ x))) (D := fun x ↦ e₂.symm (D (e₁ x)))
    (s := e₁ ⁻¹' s) (hs.preimage e₁.continuous)
    (fun x hx ↦ (hfD x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have e : e₁ (x - h' (e₂.symm (D (e₁ x)))) = e₁ x - h (D (e₁ x)) := by
        simp [hh', map_sub]
      rw [e, ← hfix (e₁ x) hx])
    hA' (by rw [hpt]; exact hfC.differentiableAt) htri hρ hγ hB₀ hS0 hq0 hq1 hqr
    (fun v c ↦ by
      rw [hpt, hfC.fderiv]
      exact hC' v c)
    (fun X b ↦ hh X b) hS hsmall b hq₀ u c
  rw [(hfD _ hA').fderiv] at key
  simpa using key
