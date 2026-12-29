/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAxisThreeFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWidthCell
public import GibbsMeasure.Model.AbelianGauge.CubicPartitionTranslation

/-!
# Translation invariance of the photon–fermion integrals of `D(a, b, c)`

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4556–4564): "Translation by `v(j)` permutes the cell walls, conjugates their reflected maps,
and preserves `D_m`. Thus it translates the full array of `e^{tO}` into that of `G_j`, and
translation invariance of the finite functional gives `Z_{D_m}[Fold G_j] = Z_{D_m}[e^{tO^fold}]`".
This file proves the invariance of the finite functional for every lattice translation, at the
level of the unnormalized integrals (no positivity of the partition function is used), and the
translation that starts the assembly on `C(n)`:

* `AbelianGauge.integral_photonFermionWeight_diagTorus_mul_comp_translate`: for every `u ∈ ℤ³` and
  every measurable observable `G` of the torus field strength,
  `∫ w_{D(a,b,c)} G(τ_u^* F) = ∫ w_{D(a,b,c)} G(F)` in the seam background (the translate of the
  background is the background times a gauge, `pullbackLinkField_translate_diagTorusBackground_eq`);
* `AbelianGauge.integral_photonFermionWeight_diagTorus_mul_translateField`: the same for observables
  of the periodically extended field strength, `∫ w_{D(a,b,c)} Φ(τ_u F̃) = ∫ w_{D(a,b,c)} Φ(F̃)`;
* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add`: on `C(n)`,
  the array of translates `∑_κ O(τ_{v κ} F̃)` may be moved by any `u` inside the exponential
  (`w i ≠ 0`, `ρ² ≠ 1`). At `u = e₀ + e₂` (heights `(1, 1, 1)` in the diagonal frame) the open
  cells of eq:sides-partition-comparison (offsets `(0, 0, -½)`) become the open cells of the
  offsets `(1, 1, ½)`, whose walls are the mirrors of the carrier's three one-step folds (the
  levels `x₀ - x₁ ∈ 1 + hℤ`, `x₀ + x₁ ∈ 1 + hℤ`, `x₂ ∈ ½ + hℤ`);
* witnesses: `D(36, 72, 72) = D_m` at the printed scale `m = 72` with `u = e₀ + e₂` and the
  evaluation at any plaquette; `C(73)` with `u = e₀ + e₂`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

section Translate

variable {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] {r : ℝ}

/-- **The photon–fermion integrals of `D(a, b, c)` are translation invariant** ([LP1]
`prop:fold-any-side`, L4556–4564, "translation invariance of the finite functional"): for every
lattice translation `u` and every measurable observable `G` of the torus field strength,
`∫ w_{D(a,b,c)} G(τ_u^* F) = ∫ w_{D(a,b,c)} G(F)` in the seam background
`diagTorusBackground a b c 1 1 1`, for all `w`, `ρ`, `M` (the transport
`integral_photonFermionWeight_mul_comp_pullback` along the translation; the translated background
is the background times the gauge `diagTorusShiftGauge`,
`pullbackLinkField_translate_diagTorusBackground_eq`, which the weight does not see,
`photonFermionWeight_mul_gaugeLinkField`). -/
theorem integral_photonFermionWeight_diagTorus_mul_comp_translate (hr : 0 < r) (w : Fin 4 → ℝ)
    (ρ M : ℝ) (u : Fin 3 → ℤ)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hG : Measurable G) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        G (pullback (fun x ↦ x + QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) u)
          (Equiv.refl (Fin 3)) (fun _ ↦ 1) (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b : ℤ) (c : ℤ)) (Pi.single μ 1)) (1 + 1) (fieldStrength _ r 1 ω)) =
      ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        G (fieldStrength _ r 1 ω) := by
  have h := integral_photonFermionWeight_mul_comp_pullback (LatticeIsometry.translate
    (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Pi.single μ 1))
    (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) u)) hr w ρ M
    (diagTorusBackground a b c 1 1 1) hG
  rw [pullbackLinkField_translate_diagTorusBackground_eq a b c u] at h
  simp only [photonFermionWeight_mul_gaugeLinkField] at h
  exact h

omit [NeZero a] [NeZero b] [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] in
/-- **The translate of the periodic extension is the periodic extension of the torus
translate**: `τ_u F̃ = (τ_u^* F)~` on `D(a, b, c)` (`periodicExtension_apply`,
`pullback_refl_one_apply`). -/
theorem translateField_periodicExtension_diagTorus (u : Fin 3 → ℤ)
    (F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) :
    translateField u 2 (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) 2 F) =
      periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) 2
        (pullback (fun x ↦ x + QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) u)
          (Equiv.refl (Fin 3)) (fun _ ↦ 1) (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b : ℤ) (c : ℤ)) (Pi.single μ 1)) (1 + 1) F) := by
  funext σ
  rw [periodicExtension_apply, pullback_refl_one_apply]
  exact congrArg (fun x ↦ F ⟨x, σ.dirs⟩)
    (map_add (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) σ.site u)

/-- **The photon–fermion integrals of `D(a, b, c)` are translation invariant, for observables of
the periodically extended field strength** ([LP1] `prop:fold-any-side`, L4556–4564): for every
`u ∈ ℤ³` and every measurable `Φ`, `∫ w_{D(a,b,c)} Φ(τ_u F̃) = ∫ w_{D(a,b,c)} Φ(F̃)`
(`translateField_periodicExtension_diagTorus`,
`integral_photonFermionWeight_diagTorus_mul_comp_translate`). -/
theorem integral_photonFermionWeight_diagTorus_mul_translateField (hr : 0 < r) (w : Fin 4 → ℝ)
    (ρ M : ℝ) (u : Fin 3 → ℤ) {Φ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hΦ : Measurable Φ) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        Φ (translateField u 2 (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) 2 (fieldStrength _ r 1 ω))) =
      ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c 1 1 1) ω *
        Φ (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) 2
          (fieldStrength _ r 1 ω)) := by
  simp only [translateField_periodicExtension_diagTorus u]
  exact integral_photonFermionWeight_diagTorus_mul_comp_translate hr w ρ M u
    (G := Φ ∘ periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) 2)
    (hΦ.comp (measurable_periodicExtension _ 2))

end Translate

/-- **The array of translates may be moved by any lattice vector on `C(n)`** ([LP1]
`prop:fold-any-side`, eq:sides-jensen L4471–4480 and the free offsets L4421–4424): for every side
`n`, `w i ≠ 0`, `ρ² ≠ 1`, every family of translations `v κ`, every `u ∈ ℤ³`, every measurable
`O` and `t`, `Z_{C(n)}[e^{t ∑_κ O(τ_{v κ} F̃)}] = Z_{C(n)}[e^{t ∑_κ O(τ_{v κ + u} F̃)}]`
(`integral_photonFermionWeight_cubicProjHom_translateField` at `-u`, `translateField_mul`). -/
theorem integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add {r : ℝ}
    (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (n : ℕ)
    [NeZero n] (u : Fin 3 → ℤ) {K : Type*} [Fintype K] (v : K → Fin 3 → ℤ)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : Measurable O) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2 (fieldStrength _ r 1 c)))) =
      ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ + u) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2 (fieldStrength _ r 1 c)))) := by
  have hΦ : Measurable fun F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      Real.exp (t * ∑ κ, O (translateField (v κ + u) 2 F)) :=
    Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun κ _ ↦
      hO.comp (continuous_translateField (v κ + u) 2).measurable))
  have hτ : ∀ κ (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      translateField (v κ + u) 2 (translateField (-u) 2 F) = translateField (v κ) 2 F :=
    fun κ F ↦ (congrFun (translateField_mul (v κ + u) (-u) 2) F).trans (by
      rw [add_neg_cancel_right])
  refine (integral_congr_ae (ae_of_all _ fun c ↦ ?_)).trans
    (integral_photonFermionWeight_cubicProjHom_translateField hr hw hρ M n (-u) hΦ)
  simp only [hτ]

/-! ### Witnesses -/

section Witness

/-- **Translation invariance at the printed scale**: on `D_m = D(36, 72, 72)` (`m = 72`), for the
translation `u = e₀ + e₂` and the evaluation at any plaquette `σ₀`,
`∫ w F(σ₀ + u) = ∫ w F(σ₀)`. -/
theorem integral_photonFermionWeight_diagTorus_seventyTwo_translate_apply
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (σ₀ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))
      (Fin 3) (1 + 1)) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
        ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground 36 72 72 1 1 1) ω *
        fieldStrength _ r 1 ω ⟨σ₀.site + QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ)) (Pi.single 0 1 + Pi.single 2 1), σ₀.dirs⟩ =
      ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
        ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
          (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) pauli
          w ρ M (diagTorusBackground 36 72 72 1 1 1) ω * fieldStrength _ r 1 ω σ₀ := by
  have h := integral_photonFermionWeight_diagTorus_mul_comp_translate (a := 36) (b := 72)
    (c := 72) hr w ρ M (Pi.single 0 1 + Pi.single 2 1) (measurable_pi_apply σ₀)
  simp only [pullback_refl_one_apply] at h
  exact h

/-- **The translation that starts the assembly, at the odd side `n = 73`** (`u = e₀ + e₂`,
`w = 1`, `ρ = 0`): the instance of
`integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add` for every family of
translations and every measurable `O`. -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_exp_sum_translateField_add
    {r : ℝ} (hr : 0 < r) (M : ℝ) {K : Type*} [Fintype K] (v : K → Fin 3 → ℤ)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : Measurable O) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli (fun _ ↦ 1) 0 M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2 (fieldStrength _ r 1 c)))) =
      ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli (fun _ ↦ 1) 0 M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ + (Pi.single 0 1 + Pi.single 2 1)) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2 (fieldStrength _ r 1 c)))) :=
  integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add hr
    (fun _ ↦ one_ne_zero) (by norm_num) M 73 _ v hO t

end Witness

end AbelianGauge
