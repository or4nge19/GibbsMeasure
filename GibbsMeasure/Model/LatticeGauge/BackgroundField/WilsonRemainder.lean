/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform

/-!
# The cubic remainder of the holomorphic Wilson action, uniformly in the volume

At the flat field the holomorphic Wilson action `f = wilsonActionC` on the torus `(ℤ/M)^ι`
vanishes with its derivative (`fderiv_wilsonActionC_zero`), so
`V₀(Z) = f(Z) - ½ f″(0)(Z, Z)` is its remainder of degree three: the plaquette functional `V₀` of
T. Bałaban, CMP 102 (1985), 277, Section B, at the flat background. This file bounds its gradient
and its Hessian link by link, with constants depending on `d = #ι` and `‖τ‖` only.

**Local bound** (`norm_localWilson_le_localWilsonBound`). On the unit ball of the supremum norm
the local Wilson action `f_l` of a link (the plaquettes through `l`) is bounded by
`localWilsonBound ι τ = d² (d + 1) ‖τ‖ (1 + e⁴)` (`card_plaquettesAt_le`,
`norm_plaquetteTerm_le`).

**Theorems.** For `‖Z‖ ≤ 1 / 8` and every link `l`, with `δ_l` the insertion at `l`:

* `norm_fderiv_wilsonActionC_sub_comp_single_le`: the gradient of `V₀` along `l` is quadratic,
  `‖(f′(Z) - f″(0) Z) ∘ δ_l‖ ≤ 64 C_W ‖Z‖²`;
* `norm_fderiv_fderiv_wilsonActionC_sub_apply_comp_single_le`: the Hessian of `V₀` along `l` is
  linear, `‖(f″(Z) - f″(0)) h ∘ δ_l‖ ≤ 64 C_W ‖Z‖ ‖h‖`;

`C_W = localWilsonBound ι τ`. Along `l` the action is `f_l`
(`fderiv_wilsonActionC_comp_single`, `fderiv_fderiv_wilsonActionC_apply_comp_single`), and the
dimension-free Cauchy estimates for the cubic remainder of `f_l`
(`norm_fderiv_localWilson_remainder_le` of the volume-uniform background field, and
`norm_fderiv_fderiv_sub_fderiv_fderiv_zero_le`) give the bounds. These are the inputs
`v₀ = O(a²)` and `V₀″ = O(a)` of the gradient and Hessian kernels of `δV/δA′`
(`Matrix.mul_norm_remainderGradient_le`, `Matrix.isKernelBounded_remainderHessian`) at the flat
background and at one scale.

**Not in this file.** The scaled bound on nested domains, CMP 102 (37)–(40):
`|V₀(A, ∂p)| ≤ C ε₂³ (L^j η)^{-4}` on `Ω_j` for `|A| < ε₂ (L^j η)^{-1}`,
`|∇A| < ε₂ (L^j η)^{-2}`. It needs the commutator form (34), (36) of the cubic term (one factor
`DA`, two factors `A`) and the curvature of the background; the bounds here, in the supremum norm
of `A` alone, lose one factor `L^j η`.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]
  (τ : A →L[ℂ] ℂ)

variable (ι) in
/-- The bound `d² (d + 1) ‖τ‖ (1 + e⁴)` of the local Wilson action on the unit ball. -/
noncomputable def localWilsonBound : ℝ :=
  Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1) * (‖τ‖ * (1 + Real.exp 4))

omit [LinearOrder ι] in
theorem localWilsonBound_nonneg : 0 ≤ localWilsonBound ι τ := by
  unfold localWilsonBound
  positivity

/-- **The local Wilson action on the unit ball** is bounded by `d² (d + 1) ‖τ‖ (1 + e⁴)`. -/
theorem norm_localWilson_le_localWilsonBound (l : LatticeLink (ι → ZMod M) ι)
    (Z : LatticeLink (ι → ZMod M) ι → A) (hZ : ‖Z‖ ≤ 1) :
    ‖localWilson (Pi.single · 1) τ l Z‖ ≤ localWilsonBound ι τ := by
  refine (norm_localWilson_le _ τ l Z (r := 1) fun l' ↦ (norm_le_pi_norm Z l').trans hZ).trans ?_
  rw [mul_one]
  unfold localWilsonBound
  gcongr
  exact_mod_cast card_plaquettesAt_le l

theorem analyticOnNhd_localWilson (l : LatticeLink (ι → ZMod M) ι) (s : Set _) :
    AnalyticOnNhd ℂ (localWilson (Pi.single · (1 : ZMod M)) τ l) s := fun Z₀ _ ↦
  analyticAt_localWilson _ τ l Z₀

/-- **The gradient of the cubic remainder of the Wilson action is quadratic**, along every link
and uniformly in the volume: `‖(f′(Z) - f″(0) Z) ∘ δ_l‖ ≤ 64 C_W ‖Z‖²` for `‖Z‖ ≤ 1 / 8`. -/
theorem norm_fderiv_wilsonActionC_sub_comp_single_le (Z : LatticeLink (ι → ZMod M) ι → A)
    (hZ : ‖Z‖ ≤ 1 / 8) (l : LatticeLink (ι → ZMod M) ι) :
    ‖(fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) Z -
        fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 Z) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l‖ ≤ 64 * localWilsonBound ι τ * ‖Z‖ ^ 2 := by
  set S := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod M) ι ↦ A) l
  have h0 : fderiv ℂ (localWilson (Pi.single · 1) τ l) 0 ∘L S = 0 := by
    rw [← fderiv_wilsonActionC_comp_single, fderiv_wilsonActionC_zero,
      ContinuousLinearMap.zero_comp]
  have heq : (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) Z -
        fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 Z) ∘L S =
      (fderiv ℂ (localWilson (Pi.single · 1) τ l) Z -
        fderiv ℂ (localWilson (Pi.single · 1) τ l) 0 -
        fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) 0 Z) ∘L S := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
      fderiv_wilsonActionC_comp_single, fderiv_fderiv_wilsonActionC_apply_comp_single, h0,
      sub_zero]
  rw [heq]
  have h := norm_fderiv_localWilson_remainder_le (Pi.single · 1) τ l one_pos
    (fun z hz ↦ norm_localWilson_le_localWilsonBound τ l z (mem_ball_zero_iff.1 hz).le)
    (ρ := ‖Z‖) (by linarith) le_rfl (by rw [norm_zero]; exact norm_nonneg Z) (Z' := 0)
  simp only [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **The Hessian of the cubic remainder of the Wilson action is linear**, along every link and
uniformly in the volume: `‖(f″(Z) - f″(0)) h ∘ δ_l‖ ≤ 64 C_W ‖Z‖ ‖h‖` for `‖Z‖ ≤ 1 / 8`. -/
theorem norm_fderiv_fderiv_wilsonActionC_sub_apply_comp_single_le
    (Z h : LatticeLink (ι → ZMod M) ι → A) (hZ : ‖Z‖ ≤ 1 / 8) (l : LatticeLink (ι → ZMod M) ι) :
    ‖(fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) Z h -
        fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 h) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l‖ ≤
      64 * localWilsonBound ι τ * ‖Z‖ * ‖h‖ := by
  set S := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod M) ι ↦ A) l
  have heq : (fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) Z h -
        fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 h) ∘L S =
      ((fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) Z -
        fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) 0) h) ∘L S := by
    rw [_root_.sub_apply, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.sub_comp, fderiv_fderiv_wilsonActionC_apply_comp_single,
      fderiv_fderiv_wilsonActionC_apply_comp_single]
  rw [heq]
  have hH := norm_fderiv_fderiv_sub_fderiv_fderiv_zero_le one_pos
    (analyticOnNhd_localWilson τ l _)
    (fun z hz ↦ norm_localWilson_le_localWilsonBound τ l z (mem_ball_zero_iff.1 hz).le) (x := Z)
    (by linarith)
  have hC := localWilsonBound_nonneg (ι := ι) τ
  calc ‖((fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) Z -
        fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) 0) h) ∘L S‖
      ≤ ‖(fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) Z -
          fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) 0) h‖ * ‖S‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) Z -
          fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) 0‖ * ‖h‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.norm_single_le_one ℂ _ l) (norm_nonneg _) (by positivity)
    _ ≤ (64 * localWilsonBound ι τ / 1 ^ 3 * ‖Z‖ * ‖h‖) * 1 := by gcongr
    _ = 64 * localWilsonBound ι τ * ‖Z‖ * ‖h‖ := by ring

end LatticeGauge
