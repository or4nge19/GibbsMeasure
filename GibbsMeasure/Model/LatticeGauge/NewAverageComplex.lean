/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# The holomorphic continuation of Bałaban's new averages

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), (105); CMP 99 (1985), 389, (3.13): the source
chart `Q_j(U, A) = i⁻¹ log (Ū^j(e^{iA} U) Ū^j(U)⁻¹)` of the new averages, with BOTH endpoint
normalisers (`towerNewCoord`), continued holomorphically to complex fields `A`.

* **Fields in the units.** For a field `W` with values in `Aˣ`: the block average
  `exp (∑ₜ wₜ log W(loopₜ)) W(straight)` (`unitBlockAverage`; the double-contour average
  `blockAverageC` is its value at `exp (i Z)`, `coe_unitBlockAverage_expField`), the logarithmic
  average of the relative contour variables (`relativeLogAverageUnits`, CMP 98 (105)), the new
  average of one step `n(c₋)⁻¹ M(W)_c n(c₊)`, `n = exp (relative log average)`
  (`stepNewAverageUnits`, CMP 98 (63), (89)), and along the tower (`towerNewAverageUnits`, CMP 98
  (90)–(91)). All use the analytic local logarithm `localLog`.
* **The continuation of the source chart** (`towerNewCoordC`): on a complex field `Z` of the
  finest torus, `-i log (Ū^j_{new}(exp (i Z) U) Ū^j(U)⁻¹)` on every link of level `i`, `j = K - i`.
* **Identification** (`exists_towerNewCoordC`): there is `r > 0`, depending on `A` only, such that
  on every tower, at every background `U` whose loops of every level are within `r` of `1`, for
  every choice of contours and every level `i ≤ K`: `towerNewCoordC` vanishes at `0`, is
  holomorphic at `0`, and on Hermitian fields near `0` it is the source chart `towerNewCoord`.
  The one-step comparison is `coe_stepNewAverageUnits_toUnits` (the self-adjoint part in
  `stepNewGauge` is the identity on unitary data near the background).
* **The linear part** (`exists_fderiv_towerNewCoordC`): the `ℂ`-derivative at `0` restricted to
  Hermitian directions is Bałaban's block-sum average `Q^B_i(U)` (`towerBlockSumAverage`).
* **The `C` of the linearising change** (`exists_linearizingChange_towerNewCoordC`, rs103 (2.3),
  (2.5)): `C = towerNewCoordC - Q`, `Q` its derivative at `0`, satisfies the hypotheses of
  `exists_linearizingChange`; for every right inverse `h` of `Q` the solution `D = C(B - h D)`
  straightens the chart, `Q_{K-i}(U, B - h D(B)) = Q B`.

The radius of holomorphy produced here depends on the volume, the depth and the background (it is
the radius of `AnalyticAt`); a radius uniform in these is the source chart estimate owed in rs103
§9 (1).
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The local logarithm on unitaries -/

variable (A) in
/-- **One ball for the local logarithm**: a ball about `1` on which `log` is holomorphic and, on
unitaries, `i` times the argument (home: `ExpBarycenter/LocalLog`). -/
theorem exists_ball_localLog_unitary : ∃ ρ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ) ∧
    ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A) := by
  obtain ⟨ρ₁, hρ₁, han, -⟩ := exists_ball_localLog A
  obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.eventually_nhds_iff.1 (eventually_localLog_coe_unitary A)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, han.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun u hu ↦ h₂ ?_ u rfl⟩
  rw [dist_eq_norm]
  exact hu.trans_le (min_le_right _ _)

/-! ### Fields in the units -/

section Units

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- The transports of a unitary field, read in the units. -/
theorem coe_pathHolonomy_toUnits (U : LatticeLink X ι → unitary A) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (Unitary.toUnits ∘ U) x w : Aˣ) : A) =
      ((pathHolonomy e U x w : unitary A) : A) := by
  rw [← map_pathHolonomy, Unitary.val_toUnits_apply]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The transports of a holomorphic family of fields in the units are holomorphic.** -/
theorem analyticAt_coe_pathHolonomy_units {G : P → LatticeLink X ι → Aˣ} {p₀ : P}
    (hG : ∀ l, AnalyticAt ℂ (fun p ↦ (G p l : A)) p₀) (x : X) (w : List (ι × Bool)) :
    AnalyticAt ℂ (fun p ↦ ((pathHolonomy e (G p) x w : Aˣ) : A)) p₀ := by
  induction w generalizing x with
  | nil => simpa using analyticAt_const
  | cons s w ih =>
    simp only [pathHolonomy_cons, Units.val_mul]
    refine AnalyticAt.mul ?_ (ih _)
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, ← Ring.inverse_unit]
      exact (analyticAt_inverse (𝕜 := ℂ) (G p₀ ⟨x - e μ, μ⟩)).comp_of_eq (hG _) rfl
    · simpa only [stepTransport, ↓reduceIte] using hG _

variable [Fintype ι] [LinearOrder ι]

/-- **The block average of a field in the units** (CMP 109 (0.4) on a complexified configuration):
`exp (∑ₜ wₜ log W(loopₜ)) W(straight)` with the analytic local logarithm. -/
noncomputable def unitBlockAverage (L : ℕ) (W : LatticeLink X ι → Aˣ) (y : X) (μ : ι) : Aˣ :=
  expUnit (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
    localLog ℂ A ((pathHolonomy e W y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)) *
  pathHolonomy e W y (List.replicate L (μ, true))

/-- **Witness**: at `exp (i Z)` it is the double-contour average `blockAverageC`. -/
theorem coe_unitBlockAverage_expField (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (μ : ι) :
    (unitBlockAverage e L (expField Z) y μ : A) = blockAverageC e L Z y μ := by
  simp only [unitBlockAverage, blockAverageC, averageLogC, Units.val_mul, coe_expUnit]

/-- **On a unitary field it is the carrier's block average** where the loops are within the ball
on which `log` is `i` times the argument. -/
theorem coe_unitBlockAverage_toUnits {r : ℝ}
    (hr : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (L : ℕ) (U : LatticeLink X ι → unitary A) (y : X) (μ : ι)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    (unitBlockAverage e L (Unitary.toUnits ∘ U) y μ : A) = (blockAverage e L U y μ : A) := by
  rw [blockAverage_eq_expUnitary_sum, Submonoid.coe_mul, selfAdjoint.expUnitary_coe,
    unitBlockAverage, Units.val_mul, coe_expUnit, coe_pathHolonomy_toUnits]
  congr 2
  rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [coe_pathHolonomy_toUnits, hr _ (hloops t ht), selfAdjoint.val_smul, smul_comm,
    Complex.coe_smul]

/-- **The logarithmic average of the relative contour variables of fields in the units** (CMP 98
(105), CMP 99a (1.31), on complexified configurations): at `y`, the contour average of
`log (W(Γ) W₀(Γ)⁻¹)`. -/
noncomputable def relativeLogAverageUnits (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (W₀ W : LatticeLink X ι → Aˣ) (y : X) : A :=
  contourAverage F L fun _ Γ ↦
    localLog ℂ A ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : Aˣ) : A)

/-- **Witness**: on unitary fields it is the carrier's `relativeLogAverage`. -/
theorem relativeLogAverageUnits_toUnits (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (W₀ W : LatticeLink X ι → unitary A) (y : X) :
    relativeLogAverageUnits e F L (Unitary.toUnits ∘ W₀) (Unitary.toUnits ∘ W) y =
      relativeLogAverage F L e W₀ W y := by
  refine congrArg (contourAverage F L) (funext fun n ↦ funext fun Γ ↦ ?_)
  rw [← map_pathHolonomy, ← map_pathHolonomy, ← map_inv, ← map_mul, Unitary.val_toUnits_apply]

/-- **Witness**: the average vanishes when the field is the background. -/
@[simp]
theorem relativeLogAverageUnits_self (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (W : LatticeLink X ι → Aˣ) (y : X) : relativeLogAverageUnits e F L W W y = 0 := by
  simp [relativeLogAverageUnits, (localLog_spec ℂ A).2.1, contourAverage]

end Units

/-! ### One step -/

section Step

variable [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)

/-- **The new average of one step of fields in the units** (CMP 98 (63), (89)): at the background
`V₀`, `n(c₋)⁻¹ M(V)_c n(c₊)` with `n(z) = exp (relativeLogAverageUnits V₀ V (centre z))`.

READING (by hand, not compiled): with `V = V₁ V₀` this is the print's (89) (CMP 98 PDF p. 31)
multiplied on the right by the root average `(V̄₀)_c` (by hand: `R̃_{0,c}` is the conjugation by
`M(V₀)_c`); along the tower it is the new average of the relative field times the root average of
the background. The chart `towerNewCoordC` divides by that root average and is `(1/i) log` of the
print's new average. -/
noncomputable def stepNewAverageUnits (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) :
    LatticeLink (ι → ZMod M) ι → Aˣ := fun c ↦
  expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M c.site)) *
    unitBlockAverage (Pi.single · 1) L V (torusBlockCenter L M c.site) c.dir *
    expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V
      (torusBlockCenter L M (c.target (Pi.single · 1))))

/-- **On unitary fields it is the carrier's new average** (`stepNewAverage`), where the loops of
`V` and the relative contour variables are within the ball on which `log` is `i` times the
argument: there the correction `θ = ℜ(-i log …)` of `stepNewGauge` is `-i` times the relative
logarithmic average itself. -/
theorem coe_stepNewAverageUnits_toUnits {r : ℝ}
    (hr : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r)
    (hrel : ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
          1‖ < r) :
    (stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) c : A) =
      (stepNewAverage F L M V₀ V c : A) := by
  have hθ (z : ι → ZMod M) : I • (stepNewGauge F L M V₀ V z : A) =
      relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) := by
    set S : A := contourAverage F L fun _ Γ ↦ (Unitary.argSelfAdjoint
      (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹) : A) with hS
    have hR : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) = I • S := by
      rw [hS, ← contourAverage_smul_complex]
      unfold relativeLogAverage contourAverage
      refine Finset.sum_congr rfl fun n hn ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
      exact congrArg _ (hr _ (hrel z n hn Γ hΓ))
    have hs : S ∈ selfAdjoint A :=
      contourAverage_mem_selfAdjoint fun _ _ ↦ (Unitary.argSelfAdjoint _).2
    have e₁ : -(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)) = S := by
      rw [hR, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rw [hR, stepNewGauge, e₁]
    exact congrArg (I • ·) (congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨S, hs⟩))
  rw [coe_stepNewAverage_apply]
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit, relativeLogAverageUnits_toUnits]
  rw [coe_unitBlockAverage_toUnits _ hr L V _ _ hloops, smul_neg, hθ, hθ]
  rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The new average of a holomorphic family through the background is holomorphic** where the
loops of the background are within a ball of holomorphy of `log`. -/
theorem analyticAt_coe_stepNewAverageUnits {ρ : ℝ}
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    {V₀ : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {G : P → LatticeLink (ι → ZMod (L * M)) ι → Aˣ}
    {p₀ : P} (hG : ∀ l, AnalyticAt ℂ (fun p ↦ (G p l : A)) p₀) (h₀ : G p₀ = V₀)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) :
    AnalyticAt ℂ (fun p ↦ (stepNewAverageUnits F L M V₀ (G p) c : A)) p₀ := by
  have hrel (z : ι → ZMod M) : AnalyticAt ℂ (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L
      V₀ (G p) (torusBlockCenter L M z)) p₀ := by
    simp only [relativeLogAverageUnits, contourAverage]
    refine Finset.analyticAt_fun_sum _ fun n _ ↦ AnalyticAt.fun_const_smul
      (Finset.analyticAt_fun_sum _ fun Γ _ ↦ AnalyticAt.fun_const_smul ?_)
    refine (localLog_spec ℂ A).1.comp_of_eq ?_ (by simp [h₀])
    simp only [Units.val_mul]
    exact (analyticAt_coe_pathHolonomy_units _ hG _ _).mul analyticAt_const
  have hM : AnalyticAt ℂ (fun p ↦ (unitBlockAverage (Pi.single · 1) L (G p)
      (torusBlockCenter L M c.site) c.dir : A)) p₀ := by
    simp only [unitBlockAverage, Units.val_mul, coe_expUnit]
    refine AnalyticAt.mul ?_ (analyticAt_coe_pathHolonomy_units _ hG _ _)
    refine AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) ?_
    refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
    refine (hlog _ ?_).comp_of_eq (analyticAt_coe_pathHolonomy_units _ hG _ _) (by rw [h₀])
    rw [Metric.mem_ball, dist_eq_norm]
    exact hloops t ht
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit]
  exact ((AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel _).neg).mul hM).mul
    (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel _))

end Step

/-! ### Along the tower -/

section Tower

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The new average of level `i` of a field in the units** at the unitary background `U`
(CMP 98 (90)–(91)): on a level `i < K`, the new average of one step at the root average
`Ū^{i+1}(U)` of the background (`levelFieldN`) of the new average of level `i + 1`; the field
itself on the finest level `K`, and `1` above it.

READING (by hand, not compiled): with `V = V₁ V₀` this is the print's (89) (CMP 98 PDF p. 31)
multiplied on the right by the root average `(V̄₀)_c` (by hand: `R̃_{0,c}` is the conjugation by
`M(V₀)_c`); along the tower it is the new average of the relative field times the root average of
the background. The chart `towerNewCoordC` divides by that root average and is `(1/i) log` of the
print's new average. -/
noncomputable def towerNewAverageUnits (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
    (i : ℕ) : LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ :=
  if i < K then
    stepNewAverageUnits F L (towerSize L N i) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
      (towerNewAverageUnits W (i + 1))
  else if h : i = K then cast (by rw [h]) W else 1
termination_by K - i

theorem towerNewAverageUnits_of_lt (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
    {i : ℕ} (hi : i < K) :
    towerNewAverageUnits F U W i = stepNewAverageUnits F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) (towerNewAverageUnits F U W (i + 1)) := by
  rw [towerNewAverageUnits, ite_eq_left hi]

/-- **Witness**: on the finest level it is the field. -/
@[simp]
theorem towerNewAverageUnits_self (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) :
    towerNewAverageUnits F U W K = W := by
  rw [towerNewAverageUnits, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

/-- **The holomorphic continuation of Bałaban's `Q_j(U, ·)`** (CMP 99 (1985), 389, (3.13); CMP 98
(89)–(91)): on a complex field `Z` of the finest torus, `-i log (Ū^j_{new}(exp (i Z) U) Ū^j(U)⁻¹)`
on every link of level `i`, `j = K - i`, the new averages taken in the units
(`towerNewAverageUnits`). On Hermitian fields near `0` it is `towerNewCoord`
(`exists_towerNewCoordC`). -/
noncomputable def towerNewCoordC (i : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → A := fun c ↦
  -(I • localLog ℂ A ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
    (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A)))

variable [NeZero L] [NeZero N]

/-- **The new averages of the twisted field in the units, along the tower**: at a background whose
loops of every level are within `min ρ r₁` of `1` (`ρ` a ball of holomorphy of `log` on which it is
`i` times the argument of unitaries, `r₁` a radius of analyticity of the argument), the new
average of level `i ≤ K` of `exp (i Z) U` is holomorphic in `Z` at `0`, is `Ū^{K-i}(U)` at `0`,
and is the carrier's new average of `exp (i Y) U` (`towerNewAverage`) on Hermitian `Y` near `0`. -/
theorem towerNewAverageUnits_expField {ρ r₁ : ℝ} (hρ : 0 < ρ)
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (H : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r₁ →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K (min ρ r₁) U) {i : ℕ} (hi : i ≤ K) :
    (∀ l, AnalyticAt ℂ (fun Z ↦
      (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i l : A)) 0) ∧
    towerNewAverageUnits F U (expField 0 * (Unitary.toUnits ∘ U)) i =
      Unitary.toUnits ∘ levelFieldN A L N K U i ∧
    ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
      towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) i =
        Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) i := by
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_right _ _)
  have hUρ : TowerLoopsNear A L N K ρ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [towerNewAverageUnits_self]
    refine ⟨fun l ↦ ?_, ?_, Eventually.of_forall fun Y ↦ ?_⟩
    · simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
        Unitary.val_toUnits_apply]
      exact (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
          (ι → ZMod (towerSize L N K)) ι ↦ A) l).analyticAt 0).fun_const_smul).mul analyticAt_const
    · rw [expField_zero, one_mul, levelFieldN_self]
    · rw [towerNewAverage_of_le F U _ le_rfl, levelFieldN_self]
      funext l
      refine Units.ext ?_
      simp [twistField, selfAdjoint.expUnitary_coe]
  | of_succ i hiK ih =>
    obtain ⟨ha, h0, hev⟩ := ih
    refine ⟨fun c ↦ ?_, ?_, ?_⟩
    · simp only [towerNewAverageUnits_of_lt F U _ hiK]
      refine analyticAt_coe_stepNewAverageUnits F L (towerSize L N i) hlog
        (G := fun Z ↦ towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
        ha h0 c fun t ht ↦ ?_
      have e := coe_pathHolonomy_toUnits (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
      exact (congrArg (fun a : A ↦ ‖a - 1‖) e).trans_lt (hUρ i hiK c t ht)
    · rw [towerNewAverageUnits_of_lt F U _ hiK, h0]
      funext c
      refine Units.ext ((coe_stepNewAverageUnits_toUnits F L (towerSize L N i) harg
        (levelFieldN A L N K U (i + 1)) (levelFieldN A L N K U (i + 1)) c
        (fun t ht ↦ hUρ i hiK c t ht) (fun z n _ Γ _ ↦ by simp [hρ])).trans ?_)
      rw [Function.comp_apply, Unitary.val_toUnits_apply, levelFieldN_succ U hiK]
      exact congrArg (fun f ↦ ((f c : unitary A) : A))
        (stepNewAverage_self F L (towerSize L N i) (levelFieldN A L N K U (i + 1)))
    · have hW (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) : AnalyticAt ℝ
          (fun Y : FineField ι A L N K ↦ (towerNewAverage F U (twistField U Y) (i + 1) l : A)) 0 :=
        analyticAt_coe_towerNewAverage_of_arg F U (fun hf h₀ ↦ H hf h₀) hU₁ hiK l
      have hl : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
          ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, ∀ t ∈ loopIndex L,
            ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (i + 1))
              (torusBlockCenter L (towerSize L N i) c.site)
                (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
        refine eventually_all.2 fun c ↦ (eventually_all_finset _).2 fun t ht ↦ ?_
        have hc := ((analyticAt_coe_pathHolonomy (Pi.single · 1) hW
          (torusBlockCenter L (towerSize L N i) c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2)).continuousAt.sub
              (continuousAt_const (y := (1 : A)))).norm
        refine hc.eventually (gt_mem_nhds ?_)
        simp only [Pi.sub_apply, twistField_zero, towerNewAverage_self]
        exact hUρ i hiK c t ht
      have hr : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ * (pathHolonomy (Pi.single · 1)
              (levelFieldN A L N K U (i + 1)) (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ :
                unitary A) : A) - 1‖ < ρ := by
        refine eventually_all.2 fun z ↦ (eventually_all_finset _).2 fun n _ ↦
          (eventually_all_finset _).2 fun Γ _ ↦ ?_
        have hc := (((analyticAt_coe_pathHolonomy (Pi.single · 1) hW
          (torusBlockCenter L (towerSize L N i) z) Γ).continuousAt.mul
            (continuousAt_const (y := (((pathHolonomy (Pi.single · 1)
              (levelFieldN A L N K U (i + 1)) (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ :
                unitary A) : A)))).sub (continuousAt_const (y := (1 : A)))).norm
        refine (hc.eventually (gt_mem_nhds (show _ < ρ by
          simp only [Pi.sub_apply, Pi.mul_apply, twistField_zero, towerNewAverage_self]
          rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
          exact hρ))).mono fun Y hY ↦ ?_
        simpa only [Pi.sub_apply, Pi.mul_apply, Submonoid.coe_mul] using hY
      filter_upwards [hev, hl, hr] with Y hY hl hr
      rw [towerNewAverageUnits_of_lt F U _ hiK, hY, towerNewAverage_of_lt F U _ hiK]
      funext c
      exact Units.ext (coe_stepNewAverageUnits_toUnits F L (towerSize L N i) harg _ _ c (hl c) hr)


/-- **The holomorphic continuation of the source chart** (CMP 99 (1985), 389, (3.13); CMP 98 (89)
–(91)): there is `r > 0`, depending on `A` only, such that on every tower, at every background `U`
whose loops of every level are within `r` of `1`, for every choice of contours and every level
`i ≤ K`, the continuation `towerNewCoordC` of `Q_{K-i}(U, ·)` vanishes at `0`, is holomorphic at
`0`, and on Hermitian fields near `0` it is the carrier's `towerNewCoord`. -/
theorem exists_towerNewCoordC : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K →
        towerNewCoordC F U i 0 = 0 ∧ AnalyticAt ℂ (towerNewCoordC F U i) 0 ∧
          ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
            towerNewCoordC F U i (fun l ↦ (Y l : A)) = fun c ↦ (towerNewCoord F U i Y c : A) := by
  obtain ⟨ρ, hρ, hlog, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨r₁, hr₁, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨min ρ r₁, lt_min hρ hr₁, fun N K _ U hU F i hi ↦ ?_⟩
  obtain ⟨ha, h0, hev⟩ :=
    towerNewAverageUnits_expField F U hρ hlog harg (fun hf h₀ ↦ H hf h₀) hU hi
  have hone (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      (towerNewAverageUnits F U (expField 0 * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) = 1 := by
    rw [h0, Function.comp_apply, Unitary.val_toUnits_apply, ← Submonoid.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one]
  refine ⟨funext fun c ↦ ?_, analyticAt_pi_iff.2 fun c ↦ ?_, ?_⟩
  · simp only [towerNewCoordC, hone, (localLog_spec ℂ A).2.1, smul_zero, neg_zero, Pi.zero_apply]
  · simp only [towerNewCoordC]
    exact ((localLog_spec ℂ A).1.comp_of_eq ((ha c).mul analyticAt_const)
      (hone c)).fun_const_smul.fun_neg
  · have hU₁ : TowerLoopsNear A L N K r₁ U := fun j hj c t ht ↦
      (hU j hj c t ht).trans_le (min_le_right _ _)
    have hW (l : LatticeLink (ι → ZMod (towerSize L N i)) ι) : AnalyticAt ℝ
        (fun Y : FineField ι A L N K ↦ (towerNewAverage F U (twistField U Y) i l : A)) 0 :=
      analyticAt_coe_towerNewAverage_of_arg F U (fun hf h₀ ↦ H hf h₀) hU₁ hi l
    have hn : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖((towerNewAverage F U (twistField U Y) i c * (levelFieldN A L N K U i c)⁻¹ :
          unitary A) : A) - 1‖ < ρ := by
      refine eventually_all.2 fun c ↦ ?_
      have hc := (((hW c).continuousAt.mul (continuousAt_const (y :=
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A)))).sub
          (continuousAt_const (y := (1 : A)))).norm
      refine (hc.eventually (gt_mem_nhds (show _ < ρ by
        simp only [Pi.sub_apply, Pi.mul_apply, twistField_zero, towerNewAverage_self]
        rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
        exact hρ))).mono fun Y hY ↦ ?_
      simpa only [Pi.sub_apply, Pi.mul_apply, Submonoid.coe_mul] using hY
    filter_upwards [hev, hn] with Y hY hn
    funext c
    simp only [towerNewCoordC, hY, Function.comp_apply, Unitary.val_toUnits_apply]
    rw [← Submonoid.coe_mul, harg _ (hn c), smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rfl

/-- **The linear part of the continuation is Bałaban's `Q^B_i(U)`** (CMP 98 (124), CMP 99 (1985),
389, (3.15)): with the radius of `exists_towerNewCoordC` and of `exists_hasFDerivAt_towerNewCoord`,
the `ℂ`-derivative at `0` of `towerNewCoordC` maps a Hermitian field `Y` to the block-sum average
`Q^B_i(U) Y` (`towerBlockSumAverage`). -/
theorem exists_fderiv_towerNewCoordC : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K → ∀ Y : FineField ι A L N K,
        fderiv ℂ (towerNewCoordC F U i) 0 (fun l ↦ (Y l : A)) =
          fun c ↦ (towerBlockSumAverage F U i Y c : A) := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_hasFDerivAt_towerNewCoord (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU F i hi Y ↦ ?_⟩
  obtain ⟨-, han, hev⟩ := H₁ N K U (fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)) F hi
  obtain ⟨f, hf, hfQ⟩ := H₂ N K U (fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_right _ _)) F hi
  obtain ⟨ιF, hιF⟩ : ∃ ιF : FineField ι A L N K →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ Y' l, ιF Y' l = (Y' l : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
  obtain ⟨ιC, hιC⟩ : ∃ ιC : (LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → A, ∀ Y' c, ιC Y' c = (Y' c : A) :=
    ⟨ContinuousLinearMap.pi fun c ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj c), fun _ _ ↦ rfl⟩
  have hg : HasFDerivAt (towerNewCoordC F U i)
      ((fderiv ℂ (towerNewCoordC F U i) 0).restrictScalars ℝ) (ιF 0) := by
    rw [map_zero]
    exact han.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h₁ := hg.comp (0 : FineField ι A L N K) ιF.hasFDerivAt
  have hev' : towerNewCoordC F U i ∘ ιF =ᶠ[𝓝 0] ιC ∘ towerNewCoord F U i := by
    filter_upwards [hev] with Y' hY'
    have e : ιF Y' = fun l ↦ (Y' l : A) := funext (hιF Y')
    simp only [Function.comp_apply, e, hY']
    exact funext fun c ↦ (hιC _ c).symm
  have h₃ : HasFDerivAt (ιC ∘ towerNewCoord F U i) (ιC.comp f) 0 :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := FineField ι A L N K)
      (F := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
      (G := LatticeLink (ι → ZMod (towerSize L N i)) ι → A) 0 ιC.hasFDerivAt hf
  have key := congrArg (fun T : FineField ι A L N K →L[ℝ] _ ↦ T Y)
    (h₁.unique (h₃.congr_of_eventuallyEq hev'))
  have e : ιF Y = fun l ↦ (Y l : A) := funext (hιF Y)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', e] at key
  rw [key, ← LinearMap.congr_fun hfQ Y]
  exact funext (hιC _)

/-- **The source chart as the `C` of the linearising change** (rs103 (2.3), (2.5); CMP 109 §2 after
(2.10); CMP 99 (1985), 75, (1.113)–(1.117)): with `Q = Q_{K-i}(U, ·)′(0)` the `ℂ`-derivative at `0`
of the continuation (`Q^B_i(U)` on Hermitian fields, `exists_fderiv_towerNewCoordC`) and
`C = towerNewCoordC - Q` (so `C 0 = 0`, `C′(0) = 0`), there are `ρ > 0` and `M` with `C`
holomorphic and bounded by `M` on the ball of radius `ρ`, and for every right inverse `h` of `Q`
with `‖h‖ ≤ η` the solution `D = C(B - h D)` of `exists_linearizingChange` straightens the chart:
`Q_{K-i}(U, B - h D(B)) = Q B` on the ball of radius `min (ρ / 8) (1 / (4 K η + 1))`,
`K = 8 M / ρ²`, with `‖D(B)‖ ≤ 2 K ‖B‖²` and `‖D(B) - C(B)‖ ≤ 4 K² η ‖B‖³`.

NOT the source statement: `ρ` and `M` here depend on the volume, the depth and the background (the
radius of `AnalyticAt`); the uniform source radius and bound are rs103 §9 (1), owed (Divergences
CMP102b-P4-C4 (vi)). The constants `8`, `2`, `4` are those of `exists_linearizingChange` (ours). -/
theorem exists_linearizingChange_towerNewCoordC : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K → ∃ ρ > 0, ∃ M : ℝ,
        AnalyticOnNhd ℂ (fun Z ↦ towerNewCoordC F U i Z - fderiv ℂ (towerNewCoordC F U i) 0 Z)
          (Metric.ball 0 ρ) ∧
        (∀ Z ∈ Metric.ball (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ρ,
          ‖towerNewCoordC F U i Z - fderiv ℂ (towerNewCoordC F U i) 0 Z‖ ≤ M) ∧
        ∀ (h : (LatticeLink (ι → ZMod (towerSize L N i)) ι → A) →L[ℂ]
            LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
          (∀ w, fderiv ℂ (towerNewCoordC F U i) 0 (h w) = w) → ∀ {η : ℝ}, ‖h‖ ≤ η →
          ∃ D : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
              LatticeLink (ι → ZMod (towerSize L N i)) ι → A,
            AnalyticOnNhd ℂ D (Metric.ball 0 (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)))) ∧
            ∀ B ∈ Metric.ball (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
                (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
              D B = towerNewCoordC F U i (B - h (D B)) -
                fderiv ℂ (towerNewCoordC F U i) 0 (B - h (D B)) ∧
              towerNewCoordC F U i (B - h (D B)) = fderiv ℂ (towerNewCoordC F U i) 0 B ∧
              ‖D B‖ ≤ 2 * (8 * M / ρ ^ 2) * ‖B‖ ^ 2 ∧
              ‖D B - (towerNewCoordC F U i B - fderiv ℂ (towerNewCoordC F U i) 0 B)‖ ≤
                4 * (8 * M / ρ ^ 2) ^ 2 * η * ‖B‖ ^ 3 := by
  obtain ⟨r, hr, H⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U hU F i hi ↦ ?_⟩
  obtain ⟨h0, han, -⟩ := H N K U hU F hi
  have hCan : AnalyticAt ℂ
      (fun Z ↦ towerNewCoordC F U i Z - fderiv ℂ (towerNewCoordC F U i) 0 Z) 0 :=
    han.fun_sub ((fderiv ℂ (towerNewCoordC F U i) 0).analyticAt 0)
  have hC0 : towerNewCoordC F U i 0 - fderiv ℂ (towerNewCoordC F U i) 0 0 = 0 := by
    rw [h0, map_zero, sub_zero]
  have hC1 : fderiv ℂ
      (fun Z ↦ towerNewCoordC F U i Z - fderiv ℂ (towerNewCoordC F U i) 0 Z) 0 = 0 := by
    rw [(han.differentiableAt.hasFDerivAt.fun_sub
      (fderiv ℂ (towerNewCoordC F U i) 0).hasFDerivAt).fderiv, sub_self]
  obtain ⟨ρ₁, hρ₁, hball⟩ := hCan.exists_ball_analyticOnNhd
  obtain ⟨δ, hδ, hδC⟩ := Metric.continuousAt_iff.1 hCan.continuousAt 1 one_pos
  have hM : ∀ Z ∈ Metric.ball (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (min ρ₁ δ), ‖towerNewCoordC F U i Z - fderiv ℂ (towerNewCoordC F U i) 0 Z‖ ≤ 1 := by
    intro Z hZ
    have hZδ : dist Z 0 < δ := (Metric.mem_ball.1 hZ).trans_le (min_le_right _ _)
    have h1 := hδC hZδ
    rw [hC0, dist_zero_right] at h1
    exact h1.le
  have hball' := hball.mono (Metric.ball_subset_ball (min_le_left ρ₁ δ))
  refine ⟨min ρ₁ δ, lt_min hρ₁ hδ, 1, hball', hM, fun h hQh η hη ↦ ?_⟩
  obtain ⟨D, hD, hDB⟩ := exists_linearizingChange (fderiv ℂ (towerNewCoordC F U i) 0) h hQh
    (lt_min hρ₁ hδ) hball' hM hC0 hC1 hη
  refine ⟨D, hD, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hDB B hB
  refine ⟨h₁, ?_, h₃, h₄⟩
  rw [← h₂, add_sub_cancel]

end Tower

end LatticeGauge
