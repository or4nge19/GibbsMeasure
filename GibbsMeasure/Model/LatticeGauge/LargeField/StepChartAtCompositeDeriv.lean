/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtComposite

/-!
# The bridge (150) on a neighbourhood of the field, and the derivative of the composite

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127), (130), (150)–(153) (extract D l.147, l.191, l.337–355):
the bridge `Q_{j+1}(U₀, ηA) = Q(Ū₀^j, Q_j(U₀, ηA))` holds at every field of the open ball of the
composite T2-1′ (`IsStepChartAt.norm_towerNewCoordC_le`), hence on a neighbourhood of every field
of that ball: the form that is differentiated in (153) (extract D l.355).

* `towerNewCoordC_eventuallyEq_self`, `fderiv_towerNewCoordC_self` — near a field of the ball of
  `log ∘ exp = id`, the chart of the finest level is the identity.
* `IsStepChartAt.towerNewCoordC_eventuallyEq_stepChartAt` — **the bridge (150) on a
  neighbourhood of the field**.
* `IsStepChartAt.differentiableAt_towerNewCoordC` — every level is differentiable at the field,
  and its derivative is the derivative of the step at the level background composed with the
  derivative of the next level (the chain rule along (150), differentiated; (153) is the same
  identity for the remainders, not stated).
* `IsStepChartAt.norm_towerNewCoordC_sub_fderiv_le` — **(130) with the print's `Q_j(U₀) A`**: the
  linear part of the composite is its derivative at `0`.
* `exists_norm_towerNewCoordC_sub_fderiv_le` — the instance at the step of (0.4), constants
  before the threshold and the torus.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **Near a field of the ball of `log ∘ exp = id`, the finest level of the continued chart is the
identity** (CMP 98 (127), the composition of no step): if `log (exp x) = x` for `‖x‖ < ρ₁` and
`‖Z‖ < ρ₁`, then `towerNewCoordC F U K =ᶠ[𝓝 Z] id`. -/
theorem towerNewCoordC_eventuallyEq_self {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ₁ : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < ρ₁) :
    towerNewCoordC F U K =ᶠ[𝓝 Z] id :=
  eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hZ)) fun Z' hZ' ↦
    (towerNewCoordC_self_of_localLog F U fun l ↦ hρ₁ _ (by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_le_pi_norm Z' l).trans_lt (mem_ball_zero_iff.1 hZ'))).1

/-- **The derivative of the finest level is the identity** (under the hypotheses of
`towerNewCoordC_eventuallyEq_self`). -/
theorem fderiv_towerNewCoordC_self {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ₁ : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < ρ₁) :
    fderiv ℂ (towerNewCoordC F U K) Z = ContinuousLinearMap.id ℂ _ :=
  (towerNewCoordC_eventuallyEq_self F U hρ₁ hZ).fderiv_eq.trans fderiv_id

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The bridge (150) on a neighbourhood of the field** (CMP 98 (150), the form differentiated in
(153); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed).
WEAKER THAN THE PRINT: as `norm_towerNewCoordC_le`. Under the premises of
`norm_towerNewCoordC_le` with `e ≤ ρ₁` and a field in the OPEN ball, `‖Z‖ < e`, at every level
`j ≤ m < K` the continued chart of level `m` agrees NEAR `Z` with one step at the level background
`exp (i Y_{m+1})` read at the continued chart of level `m + 1` (`norm_towerNewCoordC_le` at every
field of the open ball `e`). -/
theorem towerNewCoordC_eventuallyEq_stepChartAt
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m < K) :
    towerNewCoordC F U m =ᶠ[𝓝 Z] fun Z' ↦
      stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
        (towerNewCoordC F U (m + 1) Z') :=
  eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hZ)) fun _ hZ' ↦
    (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ (mem_ball_zero_iff.1 hZ').le
      ((mem_ball_zero_iff.1 hZ').trans_le he) h1 h2 hjm hmK.le).1 hmK

/-- **Every level of the continued chart is differentiable at the field, by the chain rule along
the bridge** (CMP 98 (150) differentiated, extract D l.337; (153) is the same identity for the
remainders `C_j`, not stated here; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: as `norm_towerNewCoordC_le`. Under the
premises of `towerNewCoordC_eventuallyEq_stepChartAt`, at every level `m ∈ [j, K]` the continued
chart is differentiable at `Z`, and for `m < K` its derivative is
`T_m′(z_{m+1}(Z)) ∘ z_{m+1}′(Z)`, `T_m` the step at the background of level `m + 1`. -/
theorem differentiableAt_towerNewCoordC
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ < e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) :
    DifferentiableAt ℂ (towerNewCoordC F U m) Z ∧
      (m < K → fderiv ℂ (towerNewCoordC F U m) Z =
        (fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
          (towerNewCoordC F U (m + 1) Z)).comp (fderiv ℂ (towerNewCoordC F U (m + 1)) Z)) := by
  have hr := hS.flat.pos
  have hZρ : ‖Z‖ < ρ₁ := hZ.trans_le he
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlam1 : ∀ l, j ≤ l → l < K →
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l hjl hlK ↦
    le_add_of_le_of_nonneg hL1 (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2.1))
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ.le
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _
    exact ⟨differentiableAt_id.congr_of_eventuallyEq
      (towerNewCoordC_eventuallyEq_self F U hρ₁ hZρ), fun h ↦ absurd h (lt_irrefl K)⟩
  | of_succ m hmK ih =>
    intro hjm
    have hd := (ih (by omega)).1
    obtain ⟨-, hYh, hYr, -, -⟩ := hY (m + 1) (by omega) hmK
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hgr := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ hZ.le hZρ h1 h2
      (m := m + 1) (by omega) hmK).2.2.2
    have h5 : ∏ l ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        ∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
      prod_Ico_le_prod_Ico_of_one_le hlam1 (by omega) (by omega)
    have h6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
    have hz : towerNewCoordC F U (m + 1) Z ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
    have hT : DifferentiableAt ℂ
        (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
        (towerNewCoordC F U (m + 1) Z) :=
      (hS.analyticOnNhd (towerSize L N m) hM (Y (m + 1)) hYh hYr _ hz).differentiableAt
    have hev := hS.towerNewCoordC_eventuallyEq_stepChartAt hC hL hN U h0 Y α hY hρ₁ he h1 h2 hZ
      hjm hmK
    exact ⟨(hT.comp Z hd).congr_of_eventuallyEq hev,
      fun _ ↦ hev.fderiv_eq.trans (fderiv_fun_comp Z hT hd)⟩

/-- **The composite T2-1′, the closeness (130) to the print's `Q_j(U₀) A`** (CMP 98 (130),
(133), (150); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the
print's backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is
owed). WEAKER THAN THE PRINT: as `norm_towerNewCoordC_sub_le`. Under the premises of
`norm_towerNewCoordC_le` with `0 < e < ρ₁`, the linear part of the composite is its derivative
at `0`, and every level `m ∈ [j, K]` has
`‖z_m(Z) − z_m′(0) Z‖ ≤ 2 (8 B / r²) Λ_m² e²`: the chain `b_m = z_m′(0) Z` of the level linear
parts (from the chain rule at `0` along the bridge, `z_{m+1}(0) = 0`) witnesses the chain premise
of `norm_towerNewCoordC_sub_le`. -/
theorem norm_towerNewCoordC_sub_fderiv_le
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ ≤ e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) :
    ‖towerNewCoordC F U m Z - fderiv ℂ (towerNewCoordC F U m) 0 Z‖ ≤ 2 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  have hr := hS.flat.pos
  have hρ₁0 : 0 < ρ₁ := he0.trans he
  have h00 : ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)‖ < e := by
    rw [norm_zero]
    exact he0
  have h00' : ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)‖ < ρ₁ := h00.trans he
  have hz0 : ∀ i, j ≤ i → i ≤ K → towerNewCoordC F U i 0 = 0 := fun i hji hiK ↦ by
    have h := (hS.norm_towerNewCoordC_le hC hL hN U h0 Y α hY hρ₁ (e := 0) norm_zero.le
      h00' (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith) hji hiK).2.2.2
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  refine hS.norm_towerNewCoordC_sub_le hC hL hN U h0 Y α hY hρ₁ hZ (hZ.trans_lt he) h1 h2
    (fun i ↦ fderiv ℂ (towerNewCoordC F U i) 0 Z) ?_ ?_ hjm hmK
  · exact congrArg (fun f ↦ f Z) (fderiv_towerNewCoordC_self F U hρ₁ h00')
  · intro i hji hiK
    have hch := (hS.differentiableAt_towerNewCoordC hC hL hN U h0 Y α hY hρ₁ he.le h1 h2 h00 hji
      hiK.le).2 hiK
    exact (congrArg (fun f ↦ f Z) hch).trans (congrArg (fun z ↦
      fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N i) (Y (i + 1))) z
        (fderiv ℂ (towerNewCoordC F U (i + 1)) 0 Z)) (hz0 (i + 1) (by omega) hiK))

end IsStepChartAt

variable (A) in
/-- **The bridge on a neighbourhood, the chain rule and the closeness (130) to the derivative at
`0`, for the step of (0.4), constants before the threshold and the torus** (CMP 98 (130),
(150), (153), on the print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS
ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT: as
`exists_norm_towerNewCoordC_le`. BINDERS: `r, B, r₀, C₁′, ρ₁` are chosen first, then the threshold
`M₀`, the torus `N` and the depth `K`, the background `U`, the loop ball `ρ`, the level `j`, the
level backgrounds `Y`, `α`, the radius `e` and the field `Z`: the constants do not depend on `M₀`,
`N`, `K`, `U` or `Z`. Under the premises of `exists_norm_towerNewCoordC_le` with `0 < e < ρ₁` and
`‖Z‖ < e`, at every level `m ∈ [j, K]`: for `m < K` the chart of level `m` agrees near `Z` with
the step at the level background read at the chart of level `m + 1`; it is differentiable at
`Z` with derivative `T_m′(z_{m+1}(Z)) ∘ z_{m+1}′(Z)` for `m < K`; and
`‖z_m(Z) − z_m′(0) Z‖ ≤ 2 (8 B / r²) Λ_m² e²`. -/
theorem exists_norm_towerNewCoordC_sub_fderiv_le [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ j : ℕ, (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∀ e : ℝ, 0 < e → e < ρ₁ →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < e → ∀ m, j ≤ m → m ≤ K →
        (m < K → towerNewCoordC contourFamily U m =ᶠ[𝓝 Z] fun Z' ↦
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) (Y (m + 1))
            (towerNewCoordC contourFamily U (m + 1) Z')) ∧
        DifferentiableAt ℂ (towerNewCoordC contourFamily U m) Z ∧
        (m < K → fderiv ℂ (towerNewCoordC contourFamily U m) Z =
          (fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m)
            (Y (m + 1))) (towerNewCoordC contourFamily U (m + 1) Z)).comp
            (fderiv ℂ (towerNewCoordC contourFamily U (m + 1)) Z)) ∧
        ‖towerNewCoordC contourFamily U m Z - fderiv ℂ (towerNewCoordC contourFamily U m) 0 Z‖ ≤
          2 * (8 * B / r ^ 2) *
            (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 *
              e ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY e he0 he h1 h2 Z hZ m hjm hmK ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hS := H M₀ hM₀ hM₀4
  have g := hS.differentiableAt_towerNewCoordC hC₁' hL hN U h0 Y α hY hlog' he.le h1 h2 hZ hjm
    hmK
  exact ⟨fun h ↦ hS.towerNewCoordC_eventuallyEq_stepChartAt hC₁' hL hN U h0 Y α hY hlog' he.le
    h1 h2 hZ hjm h, g.1, g.2,
    hS.norm_towerNewCoordC_sub_fderiv_le hC₁' hL hN U h0 Y α hY hlog' he0 he h1 h2 hZ.le hjm hmK⟩

end LatticeGauge
