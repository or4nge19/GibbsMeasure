/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistChart
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistReal
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerMap
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationSubgroup
public import Mathlib.Analysis.Complex.Schwarz

/-!
# One-step tower coordinates on a volume independent neighbourhood

A special-unitary step map agreeing with the complex barycentric average on a curvature
window has analytic real tower coordinates on a twist ball uniform in the volume.
-/

@[expose] public section

open Complex Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

section Chart

variable {X ι G E A : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A group twist in an exponential chart is the existing complex twist of its unitary
image, on the real slice. -/
theorem toUnits_comp_expChart_mul (e : OpenPartialHomeomorph G E) (φ : G →* unitary A)
    (j : E →ₗᵢ[ℝ] selfAdjoint A)
    (he : ∀ Y, φ (e.symm Y) = selfAdjoint.expUnitary (j Y))
    (U : LatticeLink X ι → G) (Y : LatticeLink X ι → E) :
    Unitary.toUnits ∘ (fun l ↦ φ (e.symm (Y l) * U l)) =
      twistedField 1 (fun l ↦ (j (Y l) : A)) (φ ∘ U) := by
  funext l
  apply Units.ext
  simp only [Function.comp_apply, map_mul, he, Unitary.val_toUnits_apply,
    selfAdjoint.expUnitary_coe, twistedField, Units.val_mul, coe_expUnit,
    Complex.ofReal_one, one_smul]

omit [TopologicalSpace G] in
/-- Equality of two group values with units transports their relative product as well. -/
theorem coe_mul_inv_eq_units (φ : G →* unitary A) (a b : G) (u v : Aˣ)
    (ha : (φ a : A) = (u : A)) (hb : (φ b : A) = (v : A)) :
    ((φ (a * b⁻¹) : unitary A) : A) = ((u * v⁻¹ : Aˣ) : A) := by
  have hau : Unitary.toUnits (φ a) = u := Units.ext ha
  have hbu : Unitary.toUnits (φ b) = v := Units.ext hb
  rw [map_mul, map_inv, Submonoid.coe_mul, Units.val_mul,
    ← Unitary.val_toUnits_apply (φ a), ← Unitary.val_inv_toUnits_apply (φ b), hau, hbu]

omit [TopologicalSpace G] in
/-- The principal argument of a group value agrees with the complex relative logarithm
whenever their ambient values agree in the small logarithmic ball. -/
theorem coe_arg_eq_neg_I_smul_seriesLog_of_coe_eq (φ : G →* unitary A) (g : G) (u : Aˣ)
    (hu : (φ g : A) = (u : A)) (hn : ‖(u : A) - 1‖ < 1 / 4) :
    (Unitary.argSelfAdjoint (φ g) : A) = (-Complex.I) • seriesLog ℂ (u : A) ∧
      ‖(φ g : A) - 1‖ < 1 / 4 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    have h₀ : (φ g : A) = 1 := Subsingleton.elim _ _
    rw [h₀, sub_self, norm_zero]
    norm_num
  have hg : ‖(φ g : A) - 1‖ < 1 / 4 := by rw [hu]; exact hn
  have hlog := Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint (hg.le.trans (by norm_num))
  refine ⟨?_, hg⟩
  calc (Unitary.argSelfAdjoint (φ g) : A)
      = (-Complex.I) • seriesLog ℂ (φ g : A) := by
        rw [hlog, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    _ = (-Complex.I) • seriesLog ℂ (u : A) :=
      congrArg (fun x : A ↦ (-Complex.I) • seriesLog ℂ x) hu

end Chart

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- At depth one the tower coordinates are exactly those of its one-step map. -/
theorem levelCoordOfTower_finestAverageTower_one {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) E)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → E) :
    levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y =
      fun c ↦ e (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹) := by
  rfl

omit [NeZero L] in
/-- The real one-step tower chart is obtained by projecting the ambient arguments of the
relative coarse field. This statement also applies to an identified analytic extension. -/
theorem levelCoordOfTower_one_eq_of_arg_eq {N : ℕ} [NeZero N]
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) (Matrix.tracelessSelfAdjoint n))
    (he : ∀ g, e g = Matrix.tracelessPart n
      (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)))
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
    (harg : ∀ c, ((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
      (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹)) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = b c) :
    levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y =
      fun c ↦ Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) (b c)) := by
  rw [levelCoordOfTower_finestAverageTower_one]
  funext c
  rw [he]
  have h := congrArg (fun x : Matrix n n ℂ ↦
    Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) x)) (harg c)
  simpa only [selfAdjointPartL_coe] using h

/-- A real twist in an exponential chart changes the plaquette bound by at most
`exp (4 ρ) - 1`. The estimate is independent of the number of links. -/
theorem norm_plaquetteHolonomy_expChart_mul_sub_one_le [Nonempty n] {N : ℕ} [NeZero N]
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) (Matrix.tracelessSelfAdjoint n))
    (hesymm : ∀ Y, Matrix.specialUnitaryGroup.toUnitary (e.symm Y) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n Y))
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {κ ρ : ℝ}
    (hU : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ κ)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    (hY : Y ∈ Metric.ball 0 ρ) (q : LatticePlaquette (ι → ZMod (L * N)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ e.symm (Y l) * U l) q :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ Real.exp (4 * ρ) - 1 + κ := by
  let Z := fun l ↦ ((Y l : Matrix.tracelessSelfAdjoint n) : Matrix n n ℂ)
  let W : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ) := toUnitaryField U
  let V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
    fun l ↦ e.symm (Y l) * U l
  have hZ (l : LatticeLink (ι → ZMod (L * N)) ι) : ‖Z l‖ ≤ ρ :=
    (norm_le_pi_norm Y l).trans (mem_ball_zero_iff.1 hY).le
  have hVU : Unitary.toUnits ∘ toUnitaryField V = twistedField 1 Z W :=
    toUnits_comp_expChart_mul e Matrix.specialUnitaryGroup.toUnitary
      (Matrix.tracelessToSelfAdjoint n) hesymm U Y
  have h := norm_plaquetteHolonomy_sub_one_le_of_twistedField (Pi.single · 1) W
    (toUnitaryField V) Z hVU hZ q (δ := κ) (by
      rw [coe_plaquetteHolonomy_toUnitaryField]; exact hU q)
  rw [coe_plaquetteHolonomy_toUnitaryField] at h
  exact h

omit [NeZero L] in
/-- Identification of a step map with the native complex branch transports relative
coarse values whenever the two input fields lie in the same curvature window. -/
theorem coe_relative_step_eq_complexBlockAverage {N : ℕ} [NeZero N]
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    {σ : ℝ}
    (h𝓐 : ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ σ) → ∀ c,
          (𝓐 N U c : Matrix n n ℂ) =
            (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c : Matrix n n ℂ))
    (U V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
    (hVU : Unitary.toUnits ∘ toUnitaryField V = twistedField 1 Z (toUnitaryField U))
    (hU : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ σ)
    (hV : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ σ) (c : LatticeLink (ι → ZMod N) ι) :
    ((Matrix.specialUnitaryGroup.toUnitary (𝓐 N V c * (𝓐 N U c)⁻¹) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
        ((complexBlockAverage L N (twistedField 1 Z (toUnitaryField U)) c *
          (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  have hAV := h𝓐 N V hV c
  have hAW := congrArg (fun T ↦ (complexBlockAverage L N T c : Matrix n n ℂ)) hVU
  exact coe_mul_inv_eq_units (A := Matrix n n ℂ)
    (G := Matrix.specialUnitaryGroup n ℂ) Matrix.specialUnitaryGroup.toUnitary
    (𝓐 N V c) (𝓐 N U c)
    (complexBlockAverage L N (twistedField 1 Z (toUnitaryField U)) c)
    (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c)
    (hAV.trans hAW) (h𝓐 N U hU c)

/-- A real exponential twist stays in the curvature window, and the argument of its
relative coarse value agrees with the native complex relative logarithm. -/
theorem coe_arg_one_step_eq_complexBlockAverage [Nonempty n] {N : ℕ} [NeZero N]
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    {σ : ℝ} (hσ : 0 < σ)
    (h𝓐 : ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ σ) → ∀ c,
          (𝓐 N U c : Matrix n n ℂ) =
            (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c : Matrix n n ℂ))
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) (Matrix.tracelessSelfAdjoint n))
    (hesymm : ∀ Y, Matrix.specialUnitaryGroup.toUnitary (e.symm Y) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n Y))
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {κ ρ : ℝ} (hκσ : κ ≤ σ / 4) (hρσ : Real.exp (4 * ρ) - 1 < σ / 2)
    (hU : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ κ)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    (hY : Y ∈ Metric.ball 0 ρ) :
    let Z := fun l ↦ ((Y l : Matrix.tracelessSelfAdjoint n) : Matrix n n ℂ)
    let W := toUnitaryField U
    let V := fun l ↦ e.symm (Y l) * U l
    let u := fun c ↦ complexBlockAverage L N (twistedField 1 Z W) c *
      (complexBlockAverage L N (Unitary.toUnits ∘ W) c)⁻¹
    (∀ c, ‖(u c : Matrix n n ℂ) - 1‖ < 1 / 4) → ∀ c,
      ((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
        (𝓐 N V c * (𝓐 N U c)⁻¹)) : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
          (-I) • seriesLog ℂ (u c : Matrix n n ℂ) ∧
      ‖((𝓐 N V c * (𝓐 N U c)⁻¹ : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ < 1 / 4 := by
  intro Z W V u hu
  have hVU : Unitary.toUnits ∘ toUnitaryField V = twistedField 1 Z W :=
    toUnits_comp_expChart_mul e Matrix.specialUnitaryGroup.toUnitary
      (Matrix.tracelessToSelfAdjoint n) hesymm U Y
  have hV : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ σ := by
    intro q
    have h := norm_plaquetteHolonomy_expChart_mul_sub_one_le e hesymm U hU Y hY q
    exact h.trans (by linarith)
  have hUσ : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ σ := fun q ↦
    (hU q).trans (hκσ.trans (by linarith))
  intro c
  have hM := coe_relative_step_eq_complexBlockAverage 𝓐 h𝓐 U V Z hVU hUσ hV c
  exact coe_arg_eq_neg_I_smul_seriesLog_of_coe_eq (A := Matrix n n ℂ)
    (G := Matrix.specialUnitaryGroup n ℂ) Matrix.specialUnitaryGroup.toUnitary
    (𝓐 N V c * (𝓐 N U c)⁻¹) (u c) hM (hu c)

/-- A fixed curvature window and a bounded holomorphic relative logarithm give analytic
real one-step coordinates and a Schwarz bound on the same specified twist ball. -/
theorem analyticOnNhd_levelCoordOfTower_one_of_complexBlockAverage [Nonempty n]
    {N : ℕ} [NeZero N]
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    {σ : ℝ} (hσ : 0 < σ)
    (h𝓐 : ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ σ) → ∀ c,
          (𝓐 N U c : Matrix n n ℂ) =
            (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c : Matrix n n ℂ))
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) (Matrix.tracelessSelfAdjoint n))
    (he : ∀ g, e g = Matrix.tracelessPart n
      (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)))
    (hesymm : ∀ Y, Matrix.specialUnitaryGroup.toUnitary (e.symm Y) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n Y))
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {κ ρ R : ℝ} (hκσ : κ ≤ σ / 4) (hρ : 0 < ρ) (hρR : ρ < R)
    (hρσ : Real.exp (4 * ρ) - 1 < σ / 2)
    (hU : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ κ) :
    let W := toUnitaryField U
    let f := fun (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
      (c : LatticeLink (ι → ZMod N) ι) ↦ (-I) • seriesLog ℂ
        ((complexBlockAverage L N (twistedField 1 Z W) c *
          (complexBlockAverage L N (Unitary.toUnits ∘ W) c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
    AnalyticOnNhd ℂ f (Metric.ball 0 R) →
    (∀ Z ∈ Metric.ball 0 R, ‖f Z‖ ≤ 1 ∧ ∀ c,
      ‖((complexBlockAverage L N (twistedField 1 Z W) c *
        (complexBlockAverage L N (Unitary.toUnits ∘ W) c)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ < 1 / 4) →
    AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
      (Metric.ball 0 ρ) ∧
      ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
        Y ∈ Metric.ball 0 ρ → ∀ c,
          ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
            (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹))‖ ≤ R⁻¹ * ‖Y‖ ∧
            ‖((𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 1 / 4 := by
  intro W f hf hfb
  have hR : 0 < R := hρ.trans hρR
  let j := (Matrix.tracelessSelfAdjoint n).subtypeₗᵢ
  let p : Matrix n n ℂ →L[ℝ] Matrix.tracelessSelfAdjoint n :=
    (Matrix.tracelessPart n).comp (selfAdjointPartL ℝ (Matrix n n ℂ))
  have hf0 : f 0 = 0 := by
    funext c
    simp only [f, twistedField_zero, mul_inv_cancel, Units.val_one, seriesLog_one, smul_zero,
      Pi.zero_apply]
  have hfs (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
      (hZ : Z ∈ Metric.ball 0 R) : ‖f Z‖ ≤ R⁻¹ * ‖Z‖ := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := f) hf.differentiableOn
      (fun Z hZ ↦ by
        rw [Metric.mem_closedBall, hf0, dist_zero_right]
        exact (hfb Z hZ).1) hZ
    simpa only [hf0, dist_zero_right, one_div] using h
  have hfρ : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) :=
    hf.mono (Metric.ball_subset_ball hρR.le)
  have hid : ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
      Y ∈ Metric.ball 0 ρ →
      levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y =
        (fun c ↦ p (f (fun l ↦ j (Y l)) c)) ∧
      ∀ c, ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
        (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹))‖ ≤ R⁻¹ * ‖Y‖ ∧
        ‖((𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 1 / 4 := by
    intro Y hY
    let Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ := fun l ↦ j (Y l)
    let V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
      fun l ↦ e.symm (Y l) * U l
    have hZn : ‖Z‖ ≤ ‖Y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 fun l ↦ by
      change ‖j (Y l)‖ ≤ ‖Y‖
      rw [j.norm_map]
      exact norm_le_pi_norm Y l
    have hZR : Z ∈ Metric.ball 0 R := by
      rw [mem_ball_zero_iff]
      exact hZn.trans_lt ((mem_ball_zero_iff.1 hY).trans hρR)
    have hrow := coe_arg_one_step_eq_complexBlockAverage 𝓐 hσ h𝓐 e hesymm U
      hκσ hρσ hU Y hY ((hfb Z hZR).2)
    refine ⟨levelCoordOfTower_one_eq_of_arg_eq 𝓐 e he U Y (f Z)
      (fun c ↦ (hrow c).1), fun c ↦ ⟨?_, (hrow c).2⟩⟩
    change ‖((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
      (𝓐 N V c * (𝓐 N U c)⁻¹)) : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ R⁻¹ * ‖Y‖
    exact (congrArg (fun x : Matrix n n ℂ ↦ ‖x‖) (hrow c).1).le.trans
      ((norm_le_pi_norm (f Z) c).trans ((hfs Z hZR).trans
        (mul_le_mul_of_nonneg_left hZn (inv_pos.2 hR).le)))
  exact ⟨analyticOnNhd_levelCoordOfTower_of_complexExtension e (finestAverageTower L 𝓐)
    (K := 1) U 0 j p f hfρ (fun Y hY ↦ (hid Y hY).1), fun Y hY ↦ (hid Y hY).2⟩

/-- A step rule with the stated complex continuation has analytic one-step tower
coordinates on one twist ball at all sufficiently small curvature backgrounds and all volumes. -/
theorem exists_analyticOnNhd_levelCoordOfTower_one_of_complexBlockAverage
    (𝓐 : (N : ℕ) → (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ)
    {σ : ℝ} (hσ : 0 < σ)
    (h𝓐 : ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ σ) → ∀ c,
          (𝓐 N U c : Matrix n n ℂ) =
            (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c : Matrix n n ℂ))
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) (Matrix.tracelessSelfAdjoint n))
    (he : ∀ g, e g = Matrix.tracelessPart n
      (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)))
    (hesymm : ∀ Y, Matrix.specialUnitaryGroup.toUnitary (e.symm Y) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n Y)) :
    ∃ κ > 0, ∃ ρ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ κ) →
        AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
          (Metric.ball 0 ρ) ∧
          ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
            Y ∈ Metric.ball 0 ρ → ∀ c,
            ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
              (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹))‖ ≤ C * ‖Y‖ ∧
              ‖((𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 1 / 4 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨σ / 4, by positivity, 1, zero_lt_one, 1, zero_lt_one, fun N _ U _ ↦ ?_⟩
    have h : levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    refine ⟨?_, ?_⟩
    · rw [h]
      exact fun _ _ ↦ analyticAt_const
    · intro Y _ c
      refine ⟨?_, ?_⟩
      · simp only [Subsingleton.elim (Unitary.argSelfAdjoint _) 0, norm_zero, one_mul]
        exact norm_nonneg Y
      · have h₀ : ((𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = 1 := Subsingleton.elim _ _
        rw [h₀, sub_self, norm_zero]
        norm_num
  obtain ⟨δ, hδ, R, hR, hF⟩ :=
    exists_analyticOnNhd_seriesLog_complexBlockAverage_twistedField
      (A := Matrix n n ℂ) (ι := ι) L
  have hc : Continuous (fun t : ℝ ↦ Real.exp (4 * t) - 1) := by fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (4 * t) - 1 < σ / 2 :=
    ((hc.tendsto 0).eventually
      (gt_mem_nhds (a := σ / 2) (by simpa using half_pos hσ))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨hρσ, hρR⟩, hρ⟩ := ((ht.and (Ioo_mem_nhdsGT hR)).and self_mem_nhdsWithin).exists
  refine ⟨min δ (σ / 4), lt_min hδ (by positivity), ρ, hρ, R⁻¹, inv_pos.2 hR,
    fun N _ U hU ↦ ?_⟩
  let W : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ) := toUnitaryField U
  have hW : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W q : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        δ := fun q ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact (hU q).trans (min_le_left _ _)
  obtain ⟨hf, hfb⟩ := hF N W hW
  exact analyticOnNhd_levelCoordOfTower_one_of_complexBlockAverage 𝓐 hσ h𝓐 e he hesymm U
    (min_le_right _ _) hρ hρR.2 hρσ hU hf hfb

end LatticeGauge
