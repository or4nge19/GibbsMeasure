/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog

/-!
# The H-map of an analytic family of backgrounds

T. Bałaban, CMP 122 (1989) 175, (1.85)–(1.87): inside `Λ` the background is
`U₀ = U(𝐁_k(Λ), M•(U₀))`; for small data it is `(exp iη 𝐇_{k,Λ}((1/i) log M•(U₀)))^{u₀⁻¹}`, and
`𝐀₀ = 𝐇_{k,Λ}(·)` is analytic on a large domain. CMP 122 (1989) 355, (1.61)–(1.64), localizes the
three such maps `𝐇″_k`, `𝐇_{𝐁₁}`, `𝐇_k`.

On the carrier the background of a determining set is read through W94's axial continuations
(`LargeField.IsAxialContinuation`, CMP 109 (iv), CMP 102b Theorem 1): a family `F B` of fields,
analytic in the twist `B`, agreeing at the real points with an axial minimiser for the data of
`exp (i ξ B) U`. Its **H-map** is the generator of `F B` relative to the base `F 0`:

  `hMap ξ F B l = (i ξ)⁻¹ log ((F B l) (F 0 l)⁻¹)`,

with the carrier's local logarithm `NormedSpace.localLog` (the analytic local inverse of `exp` at
`1`).

* `hMap_zero`: `𝐇(0) = 0`;
* `analyticOnNhd_hMap`: `𝐇` is analytic on the tube where `F` is analytic and
  `(F B l) (F 0 l)⁻¹` stays in a ball about `1` on which `localLog` is analytic (the ball of
  `NormedSpace.exists_ball_localLog`); for an axial continuation,
  `LargeField.IsAxialContinuation.analyticOnNhd_hMap`;
* `coe_apply_eq_exp_hMap_mul`, `twistedField_hMap`: on such a ball
  `F B l = exp (i ξ 𝐇(B)(l)) F 0 l`, so a family with unitary base `F 0 = U` is the twisted field
  `exp (i ξ 𝐇(B)) U` of CMP 109 (1.10)–(1.13).

The bounds (1.87) on `𝐇` and its lattice derivatives are W94's (CMP 102b Proposition 9 on the
domain). Bałaban's `𝐇` is a function of the coarse data `(1/i) log M•(U₀)`; W94's continuations
are parametrized by fine twists, whose averages are not the twisted averages (the group is not
abelian), so the coarse-data presentations (1.61)–(1.64) need the continuation in the data
(signatures in `lanes/w118/R-expansion-signatures.md`).
-/

@[expose] public section

noncomputable section

open NormedSpace Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι A P : Type*} [CStarAlgebra A]

/-- **The H-map of a family of fields** (CMP 122 (1989) 175, (1.86)): the generator of `F B`
relative to the base `F 0`, `(i ξ)⁻¹ log ((F B l) (F 0 l)⁻¹)` on every link, with the local
logarithm `localLog`. -/
noncomputable def hMap [Zero P] (ξ : ℝ) (F : P → LatticeLink X ι → Aˣ) (B : P) :
    LatticeLink X ι → A :=
  fun l ↦ (-(I / ξ)) • localLog ℂ A ((F B l : A) * ((F 0 l)⁻¹ : Aˣ))

/-- **The H-map vanishes at the base**: `𝐇(0) = 0`. -/
theorem hMap_zero [Zero P] (ξ : ℝ) (F : P → LatticeLink X ι → Aˣ) : hMap ξ F 0 = 0 := by
  funext l
  simp [hMap, (localLog_spec ℂ A).2.1]

/-- **The H-map is analytic** (CMP 122 (1989) 175, (1.87), the analyticity): if `F` is analytic on
`T` and `(F B l) (F 0 l)⁻¹` stays in a ball about `1` on which `localLog` is analytic, then
`𝐇` is analytic on `T`. -/
theorem analyticOnNhd_hMap [NormedAddCommGroup P] [NormedSpace ℂ P] [Fintype (LatticeLink X ι)]
    {ξ : ℝ} {F : P → LatticeLink X ι → Aˣ} {T : Set P} {ρ : ℝ}
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    (hF : AnalyticOnNhd ℂ (fun B l ↦ (F B l : A)) T)
    (hsmall : ∀ B ∈ T, ∀ l, ‖(F B l : A) * ((F 0 l)⁻¹ : Aˣ) - 1‖ < ρ) :
    AnalyticOnNhd ℂ (hMap ξ F) T := fun B hB ↦ by
  refine analyticAt_pi_iff.2 fun l ↦ ?_
  have hc : AnalyticAt ℂ (fun B ↦ (F B l : A)) B := analyticAt_pi_iff.1 (hF B hB) l
  have hm : AnalyticAt ℂ (fun B ↦ (F B l : A) * ((F 0 l)⁻¹ : Aˣ)) B := hc.mul analyticAt_const
  have hl := (hlog _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hsmall B hB l)).comp hm
  exact hl.const_smul (c := -(I / ξ))

/-- **The field is the exponential of its H-map times the base** (CMP 122 (1989) 175, (1.86)):
where `(F B l) (F 0 l)⁻¹` lies in a ball about `1` on which `exp ∘ localLog = id`,
`F B l = exp (i ξ 𝐇(B)(l)) F 0 l`. -/
theorem coe_apply_eq_exp_hMap_mul [Zero P] {ξ : ℝ} (hξ : ξ ≠ 0) {F : P → LatticeLink X ι → Aˣ}
    {ρ : ℝ} (hexp : ∀ a : A, ‖a - 1‖ < ρ → exp (localLog ℂ A a) = a) {B : P}
    {l : LatticeLink X ι} (hsmall : ‖(F B l : A) * ((F 0 l)⁻¹ : Aˣ) - 1‖ < ρ) :
    (F B l : A) = exp ((ξ : ℂ) • I • hMap ξ F B l) * F 0 l := by
  have hξ' : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ
  have hsc : (ξ : ℂ) • I • hMap ξ F B l = localLog ℂ A ((F B l : A) * ((F 0 l)⁻¹ : Aˣ)) := by
    simp only [hMap, smul_smul]
    rw [show (ξ : ℂ) * (I * -(I / ξ)) = 1 by field_simp; rw [I_sq]; ring, one_smul]
  rw [hsc, hexp _ hsmall, mul_assoc, Units.inv_mul, mul_one]

/-- **A family with unitary base is the twisted field of its H-map** (CMP 109 (1.10)–(1.13),
CMP 122 (1989) 175, (1.86)): if `F 0 = U` and `(F B l) U(l)⁻¹` lies in a ball about `1` on which
`exp ∘ localLog = id` for every link, then `F B = exp (i ξ 𝐇(B)) U`. -/
theorem twistedField_hMap [AddCommGroup X] [Zero P] {ξ : ℝ} (hξ : ξ ≠ 0)
    {F : P → LatticeLink X ι → Aˣ} {U : LatticeLink X ι → unitary A}
    (hU : ∀ l, F 0 l = Unitary.toUnits (U l)) {ρ : ℝ}
    (hexp : ∀ a : A, ‖a - 1‖ < ρ → exp (localLog ℂ A a) = a) {B : P}
    (hsmall : ∀ l, ‖(F B l : A) * ((F 0 l)⁻¹ : Aˣ) - 1‖ < ρ) :
    F B = twistedField ξ (hMap ξ F B) U := by
  funext l
  refine Units.ext ?_
  rw [coe_apply_eq_exp_hMap_mul hξ hexp (hsmall l), twistedField, Units.val_mul, coe_expUnit,
    hU l]

/-- **The H-map of an axial continuation is analytic** (CMP 122 (1989) 175, (1.86)–(1.87), the
analyticity of `𝐀₀ = 𝐇_{k,Λ}(·)`): W94's continuation `F` is analytic on its tube `T`, so its
H-map is analytic where `(F B l) (F 0 l)⁻¹` stays in a ball on which `localLog` is analytic. -/
theorem LargeField.IsAxialContinuation.analyticOnNhd_hMap {ι' n : Type*} [Fintype ι']
    [LinearOrder ι'] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N] {ε₀ ξ : ℝ}
    {Ω : ℕ → Finset (ι' → ZMod (towerSize L N K))}
    {U : LatticeLink (ι' → ZMod (towerSize L N K)) ι' → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι' → ZMod (towerSize L N K)) ι' → tracelessSubmodule n)}
    {F : (LatticeLink (ι' → ZMod (towerSize L N K)) ι' → tracelessSubmodule n) →
      LatticeLink (ι' → ZMod (towerSize L N K)) ι' → (Matrix n n ℂ)ˣ}
    (hF : LargeField.IsAxialContinuation ε₀ ξ Ω U T F) {ρ : ℝ}
    (hlog : AnalyticOnNhd ℂ (localLog ℂ (Matrix n n ℂ)) (Metric.ball 1 ρ))
    (hsmall : ∀ B ∈ T, ∀ l, ‖(F B l : Matrix n n ℂ) * ((F 0 l)⁻¹ : (Matrix n n ℂ)ˣ) - 1‖ < ρ) :
    AnalyticOnNhd ℂ (hMap ξ F) T :=
  LatticeGauge.analyticOnNhd_hMap hlog hF.1 hsmall

end LatticeGauge
