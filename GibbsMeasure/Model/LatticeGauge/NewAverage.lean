/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartCoarseData

/-!
# Bałaban's new average and its linear part

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), and CMP 99 (1985), 389, (3.13)–(3.15): the new
average of a configuration `U′U₀` at a background `U₀`, and its linear part, which is the
block-sum average `Q^B` of `BlockSumAverage`.

* **One step** (CMP 98 (63), (89)). At a background `V₀` of the torus `(ℤ/LM)^ι`, the new average
  of a field `V` is the root average `M(V)` (`torusBlockAverageMap`) transformed by the inverse of
  the correction `g(z) = exp (i θ(z))`: `V̄_c = g(c₋)⁻¹ M(V)_c g(c₊)` (`stepNewAverage`). The
  exponent `θ(z)` is the (105) average of the logarithms of the relative contour variables
  `V(Γ) V₀(Γ)⁻¹` from the centre of the block of `z` (`relativeLogAverage`), times `-i`, in the
  self-adjoint part (`stepNewGauge`), so that `V̄` is a unitary field for all `V₀`, `V`. At
  `V = V₀` the correction is `1` and `V̄ = M(V₀)` (`stepNewAverage_self`).
* **Along the tower** (CMP 98 (90)–(91)): on level `i < K` the new average of one step at the
  root average `Ū^{i+1}(U)` of the background (`levelFieldN`) of the new average of level
  `i + 1`; the field itself on the finest level (`towerNewAverage`). Bałaban's
  `Q_j(U, A) = (1/i) log Ū^j(e^{iA}U)` of CMP 99 (3.13), relative to `Ū^j(U)`, `j = K - i`, is
  `towerNewCoord`.
* **The linear part.** The one-step coordinate has derivative `Q^B(V₀) = q(V₀) - D(M(V₀)) Λ(V₀)`
  at `0` when the loops of `V₀` are within a fixed `r` of `1` (`exists_hasFDerivAt_stepNewCoord`;
  the derivative of the correction is the contour potential,
  `hasDerivAt_coe_stepNewGauge_twistField`). Along the tower, uniformly in the volume and the
  depth, at every background whose loops of every level are within a fixed `r` of `1`:
  `Q_j(U, ·)` has derivative `Q^B_i(U)` at `0` (`exists_hasFDerivAt_towerNewCoord`), and
  `A ↦ (L^j η)⁻¹ Q_j(U, η A)` has derivative Bałaban's normalised `Q_j(U)`
  (`towerBlockSumAverageNormalized`, CMP 99 (3.14); `exists_hasFDerivAt_towerNewCoord_smul`).
* **The normaliser** (CMP 98 (89)–(91)). The new average of level `i` is the root average
  transformed by the inverse of a gauge transformation `a_i` (`towerNewNormalizer`,
  `towerNewAverage_eq_gaugeTransform`), `a_i(z) = a_{i+1}(c(z)) exp (i θ(z))`.
* **The averages of a gauge transform** (CMP 99a (1.30); the corrected (1.145) of Codex rs34
  (B.9)–(B.12)). On every link `b` of every level `i ≤ K`, with `B = Ū^{K-i}(U)` and
  `g_i = u_i a_i`: `Ū^{K-i}(W^u)(b) B(b)⁻¹ = g_i(b₋) (Ū^{K-i}_{new}(W)(b) B(b)⁻¹) R(B(b))
  g_i(b₊)⁻¹` (`levelFieldN_gaugeTransform_mul_inv`), in the coordinate `Q_{K-i}` on the branch of
  the argument (`levelFieldN_gaugeTransform_twistField_mul_inv`), and
  `‖Ū^{K-i}(W^u)(b) - B(b)‖ ≤ ‖g_i(b₋) - 1‖ + ‖Ū^{K-i}_{new}(W)(b) - B(b)‖ + ‖g_i(b₊) - 1‖`
  (`norm_levelFieldN_gaugeTransform_sub_le`). Both endpoint gauges stay: the equality of norms
  printed in CMP 99a (1.145) on all of `Ω_j^{(j)}` is false (Divergences CMP99a-1.145; the
  negated sentence is owed there).
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The derivative of `exp (i x(t))` at a zero of `x`.** -/
theorem hasDerivAt_exp_I_smul_of_eq_zero {x : ℝ → A} {v : A} (hx : HasDerivAt x v 0)
    (h0 : x 0 = 0) : HasDerivAt (fun t ↦ exp (I • x t)) (I • v) 0 := by
  have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp_hasDerivAt_of_eq (0 : ℝ)
    (hx.const_smul I) (by simp [h0])
  simp only [one_apply_eq_self] at h
  exact h

/-- **The derivative of an average over the contours** is the average of the derivatives. -/
theorem hasDerivAt_contourAverage {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ}
    {f : ℝ → (ι → ℤ) → List (ι × Bool) → A} {f' : (ι → ℤ) → List (ι × Bool) → A} {t₀ : ℝ}
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, HasDerivAt (fun t ↦ f t n Γ) (f' n Γ) t₀) :
    HasDerivAt (fun t ↦ contourAverage F L (f t)) (contourAverage F L f') t₀ := by
  simp only [contourAverage]
  refine HasDerivAt.fun_sum fun n hn ↦ ?_
  exact (HasDerivAt.fun_sum fun Γ hΓ ↦ (h n hn Γ hΓ).const_smul _).const_smul _

/-- An average over the contours is `ℂ`-homogeneous. -/
theorem contourAverage_smul_complex {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ} (z : ℂ)
    (f : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L (fun n Γ ↦ z • f n Γ) = z • contourAverage F L f := by
  simp only [contourAverage, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [smul_comm z, smul_comm z]

/-! ### One step -/

section Step

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)

/-- **The exponent of the correction of the new average** (T. Bałaban, CMP 98 (1985), (63),
(105)): at a coarse site `z`, the self-adjoint part of `-i` times the average over the offsets of
the block of `z` and the contours `F` from its centre of the logarithms of the relative contour
variables `V(Γ) V₀(Γ)⁻¹` (`relativeLogAverage`). -/
noncomputable def stepNewGauge (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (z : ι → ZMod M) : selfAdjoint A :=
  selfAdjointPartL ℝ A
    (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)))

/-- **The new average of one step** at the background `V₀` (T. Bałaban, CMP 98 (1985), (63),
(89)): the root average `M(V)` transformed by the inverse of the correction
`g = exp (i θ)`, `θ = stepNewGauge`: `V̄_c = g(c₋)⁻¹ M(V)_c g(c₊)`. -/
noncomputable def stepNewAverage (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) :
    LatticeLink (ι → ZMod M) ι → unitary A :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (fun z ↦ (selfAdjoint.expUnitary (stepNewGauge F L M V₀ V z))⁻¹) (torusBlockAverageMap L M V)

/-- **The coordinate of the new average of one step** at the background `V₀`:
`arg (V̄(exp (i Y) V₀) M(V₀)⁻¹)` on every coarse link. -/
noncomputable def stepNewCoord (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    LatticeLink (ι → ZMod M) ι → selfAdjoint A :=
  fun c ↦ Unitary.argSelfAdjoint
    (stepNewAverage F L M V₀ (twistField V₀ Y) c * (torusBlockAverageMap L M V₀ c)⁻¹)

/-- **Witness**: the correction vanishes at the background. -/
@[simp]
theorem stepNewGauge_self (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (z : ι → ZMod M) :
    stepNewGauge F L M V V z = 0 := by
  simp [stepNewGauge, relativeLogAverage_self]

/-- **At the background the new average is the root average.** -/
@[simp]
theorem stepNewAverage_self (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) :
    stepNewAverage F L M V V = torusBlockAverageMap L M V := by
  funext c
  simp [stepNewAverage, selfAdjoint.expUnitary_zero]

@[simp]
theorem stepNewCoord_zero (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) :
    stepNewCoord F L M V₀ 0 = 0 := by
  funext c
  simp [stepNewCoord, twistField_zero, Unitary.argSelfAdjoint_one]

/-- The values of the new average: `exp (-i θ(c₋)) M(V)_c exp (i θ(c₊))`. -/
theorem coe_stepNewAverage_apply (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) :
    (stepNewAverage F L M V₀ V c : A) =
      exp (I • -(stepNewGauge F L M V₀ V c.site : A)) * (torusBlockAverageMap L M V c : A) *
        exp (I • (stepNewGauge F L M V₀ V (c.target (Pi.single · 1)) : A)) := by
  rw [stepNewAverage, gaugeTransform_apply, inv_inv, expUnitary_inv, Submonoid.coe_mul,
    Submonoid.coe_mul, selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe]
  rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The correction of an analytic family through the background is analytic.** -/
theorem analyticAt_coe_stepNewGauge {V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {G : P → LatticeLink (ι → ZMod (L * M)) ι → unitary A} {p₀ : P}
    (hG : ∀ l, AnalyticAt ℝ (fun p ↦ (G p l : A)) p₀) (h₀ : G p₀ = V₀) (z : ι → ZMod M) :
    AnalyticAt ℝ (fun p ↦ (stepNewGauge F L M V₀ (G p) z : A)) p₀ := by
  have hlog : AnalyticAt ℝ (localLog ℂ A) 1 := (localLog_spec ℂ A).1.restrictScalars
  have hterm (n : ι → ℤ) (Γ : List (ι × Bool)) : AnalyticAt ℝ (fun p ↦ localLog ℂ A
      ((pathHolonomy (Pi.single · 1) (G p) (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A)) p₀ := by
    refine hlog.comp_of_eq ?_ (by simp [h₀])
    simp only [Submonoid.coe_mul]
    exact (analyticAt_coe_pathHolonomy _ hG _ _).mul analyticAt_const
  have havg : AnalyticAt ℝ (fun p ↦ relativeLogAverage F L (Pi.single · 1) V₀ (G p)
      (torusBlockCenter L M z)) p₀ := by
    simp only [relativeLogAverage, contourAverage]
    exact Finset.analyticAt_fun_sum _ fun n _ ↦ AnalyticAt.fun_const_smul
      (Finset.analyticAt_fun_sum _ fun Γ _ ↦ (hterm n Γ).fun_const_smul)
  have h := ((selfAdjoint.submodule ℝ A).subtypeL.comp (selfAdjointPartL ℝ A)).analyticAt _ |>.comp
    (havg.const_smul (c := I)).neg
  exact h

/-- **The new average of an analytic family through the background is analytic** where the loops
of the background are within the radius `r` of analyticity of the argument. -/
theorem analyticAt_coe_stepNewAverage_of_arg {r : ℝ}
    (harg : ∀ {f : P → unitary A} {p₀ : P}, AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ →
      ‖(f p₀ : A) - 1‖ < r → AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {G : P → LatticeLink (ι → ZMod (L * M)) ι → unitary A} {p₀ : P}
    (hG : ∀ l, AnalyticAt ℝ (fun p ↦ (G p l : A)) p₀) (h₀ : G p₀ = V₀)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun p ↦ (stepNewAverage F L M V₀ (G p) c : A)) p₀ := by
  simp only [coe_stepNewAverage_apply]
  have hexp {g : P → A} (hg : AnalyticAt ℝ g p₀) :
      AnalyticAt ℝ (fun p ↦ NormedSpace.exp (I • g p)) p₀ :=
    AnalyticAt.comp (g := NormedSpace.exp) (f := fun p ↦ I • g p)
      (NormedSpace.exp_analytic (𝕂 := ℝ) _)
      (hg.const_smul (c := I))
  refine (AnalyticAt.mul (AnalyticAt.mul ?_ ?_) ?_)
  · exact hexp (analyticAt_coe_stepNewGauge F L M hG h₀ _).neg
  · exact analyticAt_coe_blockAverage_of_arg _ harg L hG _ _ fun t ht ↦ by
      rw [h₀]
      exact hloops t ht
  · exact hexp (analyticAt_coe_stepNewGauge F L M hG h₀ _)

/-- **The derivative of the correction is the contour potential**: along `t ↦ exp (i t Y) V₀`,
the exponent `θ` of the correction has derivative `Λ(V₀) Y` at `0` (CMP 98 (111)–(112)). -/
theorem hasDerivAt_coe_stepNewGauge_twistField (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (z : ι → ZMod M) :
    HasDerivAt (fun t : ℝ ↦ (stepNewGauge F L M V₀ (twistField V₀ (t • Y)) z : A))
      (stepContourPotential F L M V₀ Y z : A) 0 := by
  set y := torusBlockCenter L M z with hy
  have hlog : HasFDerivAt (localLog ℂ A)
      ((ContinuousLinearMap.id ℂ A).restrictScalars ℝ) 1 :=
    (localLog_spec ℂ A).2.2.1.restrictScalars ℝ
  have hterm (n : ι → ℤ) (Γ : List (ι × Bool)) : HasDerivAt (fun t : ℝ ↦ localLog ℂ A
      ((pathHolonomy (Pi.single · 1) (twistField V₀ (t • Y)) y Γ *
        (pathHolonomy (Pi.single · 1) V₀ y Γ)⁻¹ : unitary A) : A))
      (I • pathHolonomyDeriv V₀ (Pi.single · 1) Y y Γ) 0 := by
    have hP := (hasDerivAt_pathHolonomy_twistField V₀ (Pi.single · 1) Y y Γ).mul_const
      (((pathHolonomy (Pi.single · 1) V₀ y Γ)⁻¹ : unitary A) : A)
    have hu : ((pathHolonomy (Pi.single · 1) V₀ y Γ : unitary A) : A) *
        (((pathHolonomy (Pi.single · 1) V₀ y Γ)⁻¹ : unitary A) : A) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    rw [mul_assoc, hu, mul_one] at hP
    have h := hlog.comp_hasDerivAt_of_eq (0 : ℝ) hP (by simp [hu])
    simpa only [Function.comp_def, Submonoid.coe_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.coe_id', id_eq] using h
  have havg := hasDerivAt_contourAverage (F := F) (L := L) fun n _ Γ _ ↦ hterm n Γ
  rw [contourAverage_smul_complex] at havg
  have h := ((selfAdjoint.submodule ℝ A).subtypeL.comp (selfAdjointPartL ℝ A)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (havg.const_smul I).neg
  refine h.congr_deriv ?_
  have hs : IsSelfAdjoint
      (contourAverage F L fun _ Γ ↦ pathHolonomyDeriv V₀ (Pi.single · 1) Y y Γ) :=
    contourAverage_mem_selfAdjoint fun _ _ ↦ isSelfAdjoint_pathHolonomyDeriv _ _ _ _ _
  rw [smul_smul, I_mul_I, neg_one_smul, neg_neg]
  exact congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨_, hs⟩)

end Step

/-! ### The linear part of one step -/

section StepDeriv

/-- **The linear part of the new average of one step is the block-sum average** (T. Bałaban,
CMP 98 (1985), (124); CMP 99 (1985), 389, (3.15)): there is `r > 0`, depending on `A` only, such
that for every choice of contours and every background `V₀` whose loops of the double-contour
average are within `r` of `1`, the coordinate of the new average has derivative
`Q^B(V₀) = q(V₀) - D(M(V₀)) Λ(V₀)` at `0` (`stepBlockSumAverage`). -/
theorem exists_hasFDerivAt_stepNewCoord : ∃ r > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L M : ℕ} [NeZero L] [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A),
    (∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    ∃ f : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →L[ℝ]
        LatticeLink (ι → ZMod M) ι → selfAdjoint A,
      HasFDerivAt (stepNewCoord F L M V₀) f 0 ∧ f.toLinearMap = stepBlockSumAverage F V₀ := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨ℓ, r₂, C, hr₂, hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  refine ⟨r, hr, fun F L M _ _ V₀ hloops ↦ ?_⟩
  have hF : ∀ l, AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦
      (twistField V₀ Y l : A)) 0 := fun l ↦ analyticAt_coe_twistField V₀ l 0
  have hM (c : LatticeLink (ι → ZMod M) ι) : AnalyticAt ℝ
      (fun Y ↦ (torusBlockAverageMap L M (twistField V₀ Y) c : A)) 0 :=
    analyticAt_coe_blockAverage_of_arg _ (fun hf h₀ ↦ H hf h₀) L hF _ _ fun t ht ↦ by
      rw [twistField_zero]
      exact hloops c t ht
  have hΦ : AnalyticAt ℝ (stepNewCoord F L M V₀) 0 := by
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ stepNewAverage F L M V₀ (twistField V₀ Y) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      exact (analyticAt_coe_stepNewAverage_of_arg F L M (fun hf h₀ ↦ H hf h₀) hF
        (twistField_zero V₀) c (hloops c)).mul analyticAt_const
    · simp [twistField_zero, hr]
  have hq : DifferentiableAt ℝ (stepCoord L M V₀) 0 := by
    suffices hA : AnalyticAt ℝ (stepCoord L M V₀) 0 from hA.differentiableAt
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ torusBlockAverageMap L M (twistField V₀ Y) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      exact (hM c).mul analyticAt_const
    · simp [twistField_zero, hr]
  refine ⟨fderiv ℝ (stepNewCoord F L M V₀) 0, hΦ.differentiableAt.hasFDerivAt, ?_⟩
  refine LinearMap.ext fun Y ↦ funext fun c ↦ Subtype.ext ?_
  -- derivatives along `t ↦ t • Y`, in the coordinate of `c`
  have hline (g : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →
      LatticeLink (ι → ZMod M) ι → selfAdjoint A) (hg : DifferentiableAt ℝ g 0) :
      HasDerivAt (fun t : ℝ ↦ (g (t • Y) c : A)) (fderiv ℝ g 0 Y c : A) 0 := by
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ)
      (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      (E := LatticeLink (ι → ZMod M) ι → selfAdjoint A) (0 : ℝ) hg.hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)
    have h₂ := hasDerivAt_pi.1 h₁ c
    have h₃ := (selfAdjoint.submodule ℝ A).subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₂
    simp only [one_smul] at h₃
    exact h₃
  set m : A := (torusBlockAverageMap L M V₀ c : A) with hm_def
  have hm : m * star m = 1 := Unitary.mul_star_self_of_mem (torusBlockAverageMap L M V₀ c).2
  have hθ0 (z : ι → ZMod M) :
      (stepNewGauge F L M V₀ (twistField V₀ ((0 : ℝ) • Y)) z : A) = 0 := by
    simp [twistField_zero]
  -- the root average along the line
  have hs0 : (stepCoord L M V₀ ((0 : ℝ) • Y) c : A) = 0 := by
    simp [stepCoord, twistField_zero, Unitary.argSelfAdjoint_one]
  have hMt : ContinuousAt (fun t : ℝ ↦
      ((torusBlockAverageMap L M (twistField V₀ (t • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A)) 0 := by
    simp only [Submonoid.coe_mul]
    refine ContinuousAt.mul ?_ continuousAt_const
    exact (hM c).continuousAt.comp_of_eq (continuous_id.smul continuous_const).continuousAt
      (by simp)
  have hev : (fun t : ℝ ↦ (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A)) =ᶠ[𝓝 0]
      fun t ↦ NormedSpace.exp (I • (stepCoord L M V₀ (t • Y) c : A)) * m := by
    have h2 : ‖((torusBlockAverageMap L M (twistField V₀ ((0 : ℝ) • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A) - 1‖ < 2 := by
      simp [twistField_zero]
    filter_upwards [(hMt.sub continuousAt_const).norm.eventually (gt_mem_nhds h2)] with t ht
    have he := expUnitary_argSelfAdjoint ht
    calc (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A)
        = ((torusBlockAverageMap L M (twistField V₀ (t • Y)) c *
            (torusBlockAverageMap L M V₀ c)⁻¹ * torusBlockAverageMap L M V₀ c :
              unitary A) : A) := by
          rw [inv_mul_cancel_right]
      _ = NormedSpace.exp (I • (stepCoord L M V₀ (t • Y) c : A)) * m := by
          rw [← he, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
          rfl
  have hMc : HasDerivAt (fun t : ℝ ↦ (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A))
      ((I • (stepAverageDeriv L M V₀ Y c : A)) * m) 0 := by
    have h := ((hasDerivAt_exp_I_smul_of_eq_zero (hline _ hq) hs0).mul_const
      m).congr_of_eventuallyEq hev
    rwa [(hasFDerivAt_stepCoord hq).fderiv] at h
  -- the corrections along the line
  have hE₁ := hasDerivAt_exp_I_smul_of_eq_zero
    (hasDerivAt_coe_stepNewGauge_twistField F L M V₀ Y c.site).neg (by simp)
  have hE₂ := hasDerivAt_exp_I_smul_of_eq_zero
    (hasDerivAt_coe_stepNewGauge_twistField F L M V₀ Y (c.target (Pi.single · 1)))
    (hθ0 _)
  -- the relative new average along the line
  have hG : HasDerivAt (fun t : ℝ ↦ ((stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A))
      (I • (stepBlockSumAverage F V₀ Y c : A)) 0 := by
    have h := ((hE₁.mul hMc).mul hE₂).mul_const (star m)
    have hfun : (fun t : ℝ ↦ ((stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A)) = fun t ↦
          NormedSpace.exp (I • -(stepNewGauge F L M V₀ (twistField V₀ (t • Y)) c.site : A)) *
            (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A) *
            NormedSpace.exp (I • (stepNewGauge F L M V₀ (twistField V₀ (t • Y))
              (c.target (Pi.single · 1)) : A)) * star m := by
      funext t
      rw [Submonoid.coe_mul, coe_stepNewAverage_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
    rw [hfun]
    refine h.congr_deriv ?_
    rw [stepBlockSumAverage_apply, Pi.sub_apply, AddSubgroupClass.coe_sub,
      coe_gaugeDirection_apply]
    simp only [Pi.neg_apply, Pi.mul_apply, zero_smul, twistField_zero, stepNewGauge_self,
      ZeroMemClass.coe_zero, neg_zero, smul_zero, NormedSpace.exp_zero, one_mul, mul_one]
    rw [← hm_def]
    simp only [add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, hm, mul_one, smul_sub,
      smul_neg, neg_mul]
    abel
  have hG0 : ((stepNewAverage F L M V₀ (twistField V₀ ((0 : ℝ) • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A) = 1 := by
    simp [twistField_zero]
  have h₂ := hasDerivAt_argSelfAdjoint_comp hℓ harg
    (G := fun t : ℝ ↦ stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) hG (by rw [hG0, sub_self, norm_zero]; exact hr₂)
  rw [hG0, hℓ1, ContinuousLinearMap.id_apply, smul_smul, I_mul_I, neg_one_smul, neg_neg] at h₂
  exact (hline _ hΦ.differentiableAt).unique h₂

end StepDeriv

/-! ### Along the tower -/

section Tower

variable {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The new average of level `i`** of a field `W` of the finest torus at the background `U`
(T. Bałaban, CMP 98 (1985), (90)–(91)): on a level `i < K`, the new average of one step at the
root average `Ū^{i+1}(U)` of the background (`levelFieldN`) of the new average of level `i + 1`;
the root averages of `W` on the levels `i ≥ K` (`W` itself on the finest level). -/
noncomputable def towerNewAverage (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (i : ℕ) : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A :=
  if i < K then
    stepNewAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
      (towerNewAverage W (i + 1))
  else levelFieldN A L N K W i
termination_by K - i

/-- **Bałaban's `Q_j(U, A)`** (T. Bałaban, CMP 99 (1985), 389, (3.13)), `j = K - i`: the
right-trivialised new average of level `i` of the twisted field `exp (i Y) U`,
`arg (Ū^j(exp (i Y) U) Ū^j(U)⁻¹)` on every link of level `i`. -/
noncomputable def towerNewCoord (i : ℕ) (Y : FineField ι A L N K) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  fun c ↦ Unitary.argSelfAdjoint
    (towerNewAverage F U (twistField U Y) i c * (levelFieldN A L N K U i c)⁻¹)

theorem towerNewAverage_of_lt (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i < K) :
    towerNewAverage F U W i = stepNewAverage F L (towerSize L N i)
      (levelFieldN A L N K U (i + 1)) (towerNewAverage F U W (i + 1)) := by
  rw [towerNewAverage, ite_eq_left hi]

theorem towerNewAverage_of_le (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : K ≤ i) : towerNewAverage F U W i = levelFieldN A L N K W i := by
  rw [towerNewAverage, ite_eq_right (not_lt.2 hi)]

/-- **Witness: at the background the new averages are the root averages.** -/
theorem towerNewAverage_self (i : ℕ) : towerNewAverage F U U i = levelFieldN A L N K U i := by
  induction h : K - i generalizing i with
  | zero => exact towerNewAverage_of_le F U U (by omega)
  | succ m ih =>
    have hi : i < K := by omega
    rw [towerNewAverage_of_lt F U U hi, ih (i + 1) (by omega)]
    exact (stepNewAverage_self F L (towerSize L N i) (levelFieldN A L N K U (i + 1))).trans
      (levelFieldN_succ U hi).symm

@[simp]
theorem towerNewCoord_zero (i : ℕ) : towerNewCoord F U i 0 = 0 := by
  funext c
  simp [towerNewCoord, twistField_zero, towerNewAverage_self, Unitary.argSelfAdjoint_one]

/-- **The normaliser of the new averages** (T. Bałaban, CMP 98 (1985), (89)–(91)): the gauge
transformation `a_i` of level `i` whose inverse carries the root average of `W` to its new
average, `Ū^{K-i}_{new}(W) = a_i⁻¹ · Ū^{K-i}(W)` (`towerNewAverage_eq_gaugeTransform`). It is `1`
on the levels `i ≥ K`; on a level `i < K` it is the normaliser of level `i + 1` at the centre of
the block of `z` times the correction `exp (i θ(z))` of the step (`stepNewGauge`). -/
noncomputable def towerNewNormalizer
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    (ι → ZMod (towerSize L N i)) → unitary A :=
  if i < K then fun z ↦
    towerNewNormalizer W (i + 1) (torusBlockCenter L (towerSize L N i) z) *
      selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerNewAverage F U W (i + 1)) z)
  else 1
termination_by K - i

theorem towerNewNormalizer_of_lt (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i < K) (z : ι → ZMod (towerSize L N i)) :
    towerNewNormalizer F U W i z =
      towerNewNormalizer F U W (i + 1) (torusBlockCenter L (towerSize L N i) z) *
        selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i)
          (levelFieldN A L N K U (i + 1)) (towerNewAverage F U W (i + 1)) z) := by
  rw [towerNewNormalizer, ite_eq_left hi]

theorem towerNewNormalizer_of_le (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : K ≤ i) : towerNewNormalizer F U W i = 1 := by
  rw [towerNewNormalizer, ite_eq_right (not_lt.2 hi)]

/-- **Witness: at the background the normaliser is `1`.** -/
@[simp]
theorem towerNewNormalizer_self (i : ℕ) : towerNewNormalizer F U U i = 1 := by
  induction h : K - i generalizing i with
  | zero => exact towerNewNormalizer_of_le F U U (by omega)
  | succ m ih =>
    funext z
    rw [towerNewNormalizer_of_lt F U U (by omega), ih (i + 1) (by omega), towerNewAverage_self,
      stepNewGauge_self F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) z,
      selfAdjoint.expUnitary_zero, mul_one]
    rfl

variable [NeZero L] [NeZero N]

/-- **The new averages of the twisted field are analytic** at a background whose loops of every
level are within the radius `r` of analyticity of the argument. -/
theorem analyticAt_coe_towerNewAverage_of_arg {r : ℝ}
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (towerNewAverage F U (twistField U Y) i c : A))
      0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [towerNewAverage_of_le F U _ le_rfl, levelFieldN_self]
    exact analyticAt_coe_twistField U c 0
  | of_succ i hiK ih =>
    simp only [towerNewAverage_of_lt F U _ hiK]
    exact analyticAt_coe_stepNewAverage_of_arg F L (towerSize L N i) harg
      (G := fun Y ↦ towerNewAverage F U (twistField U Y) (i + 1)) ih
      (by rw [twistField_zero, towerNewAverage_self]) c (hU i hiK c)

/-- **The coordinates factor through one step** near `0`: where the new averages of level `i + 1`
are continuous, `Q_{j+1}(U, ·) = Q(Ū^{i+1}(U), ·) ∘ Q_j(U, ·)` near `0`, `j = K - i - 1`. -/
theorem towerNewCoord_eventuallyEq_comp {i : ℕ} (hi : i < K)
    (hcont : ∀ l, ContinuousAt
      (fun Y : FineField ι A L N K ↦ (towerNewAverage F U (twistField U Y) (i + 1) l : A)) 0) :
    towerNewCoord F U i =ᶠ[𝓝 0] stepNewCoord F L (towerSize L N i)
      (levelFieldN A L N K U (i + 1)) ∘ towerNewCoord F U (i + 1) := by
  set W : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A :=
    levelFieldN A L N K U (i + 1) with hW
  have hev : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ l,
      ‖((towerNewAverage F U (twistField U Y) (i + 1) l *
        (W l)⁻¹ : unitary A) : A) - 1‖ < 2 := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    have hc : ContinuousAt (fun Y : FineField ι A L N K ↦
        ‖((towerNewAverage F U (twistField U Y) (i + 1) l *
          (W l)⁻¹ : unitary A) : A) - 1‖) 0 := by
      simp only [Submonoid.coe_mul]
      exact (((hcont l).mul continuousAt_const).sub continuousAt_const).norm
    have h₀ : ‖((towerNewAverage F U (twistField U 0) (i + 1) l * (W l)⁻¹ : unitary A) : A) -
        1‖ = 0 := by
      rw [twistField_zero, towerNewAverage_self, hW, mul_inv_cancel]
      simp
    exact hc.eventually (gt_mem_nhds (lt_of_eq_of_lt h₀ two_pos))
  filter_upwards [hev] with Y hY
  have htw : twistField W (towerNewCoord F U (i + 1) Y) =
      towerNewAverage F U (twistField U Y) (i + 1) := by
    funext l
    simp only [twistField, towerNewCoord]
    rw [expUnitary_argSelfAdjoint (hY l), inv_mul_cancel_right]
  funext c
  change Unitary.argSelfAdjoint (towerNewAverage F U (twistField U Y) i c *
      (levelFieldN A L N K U i c)⁻¹) = Unitary.argSelfAdjoint
    (stepNewAverage F L (towerSize L N i) W (twistField W (towerNewCoord F U (i + 1) Y)) c *
      (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)
  rw [htw, towerNewAverage_of_lt F U _ hi, levelFieldN_succ U hi]

/-- **Bałaban's `Q_j(U)` is the linear part of `Q_j(U, ·)`, uniformly in the volume and the
depth** (T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.15); CMP 98 (1985), (88)–(92), (124)): there is
`r > 0` such that on every tower, at every background `U` whose loops of every level are within
`r` of `1`, for every choice of contours and every level `i ≤ K`, the coordinate
`Q_j(U, Y) = arg (Ū^j(exp (i Y) U) Ū^j(U)⁻¹)` of the new average (`towerNewCoord`) has derivative
the block-sum average `Q^B_i(U)` (`towerBlockSumAverage`) at `Y = 0`. -/
theorem exists_hasFDerivAt_towerNewCoord : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K →
        ∃ f : FineField ι A L N K →L[ℝ] LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
          HasFDerivAt (towerNewCoord F U i) f 0 ∧ f.toLinearMap = towerBlockSumAverage F U i := by
  obtain ⟨r₁, hr₁, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨r₂, hr₂, S⟩ := exists_hasFDerivAt_stepNewCoord (ι := ι) (A := A)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU F i hi ↦ ?_⟩
  have h₁ : TowerLoopsNear A L N K r₁ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)
  have h₂ : TowerLoopsNear A L N K r₂ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_right _ _)
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨ContinuousLinearMap.id ℝ _, ?_, by rw [towerBlockSumAverage_self]; rfl⟩
    refine (hasFDerivAt_id (0 : FineField ι A L N K)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K) Real.pi_pos] with Y hY
    funext l
    have hl : ‖Y l‖ < Real.pi :=
      (norm_le_pi_norm Y l).trans_lt (by simpa [dist_zero_right] using hY)
    simp only [towerNewCoord, towerNewAverage_of_le F U _ le_rfl, levelFieldN_self, twistField,
      mul_inv_cancel_right, id]
    exact argSelfAdjoint_expUnitary hl
  | of_succ i hiK ih =>
    obtain ⟨f, hf, hfQ⟩ := ih
    obtain ⟨g, hg, hgQ⟩ := S F (levelFieldN A L N K U (i + 1)) fun c t ht ↦ h₂ i hiK c t ht
    have hg' : HasFDerivAt (stepNewCoord F L (towerSize L N i) (levelFieldN A L N K U (i + 1)))
        g (towerNewCoord F U (i + 1) 0) := by
      rw [towerNewCoord_zero]
      exact hg
    have hcomp := HasFDerivAt.comp (𝕜 := ℝ) (E := FineField ι A L N K)
      (F := LatticeLink (ι → ZMod (L * towerSize L N i)) ι → selfAdjoint A)
      (G := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) 0 hg' hf
    refine ⟨_, hcomp.congr_of_eventuallyEq
      (towerNewCoord_eventuallyEq_comp F U hiK fun l ↦
        (analyticAt_coe_towerNewAverage_of_arg F U (fun hf h₀ ↦ H hf h₀) h₁ hiK l).continuousAt),
      ?_⟩
    rw [towerBlockSumAverage_of_lt F U hiK]
    exact congrArg₂ (fun a b ↦ LinearMap.comp a b) hgQ hfQ

/-- **Bałaban's normalisation** (T. Bałaban, CMP 99 (1985), 389, (3.14)): with the spacing `η` of
the finest lattice, `A ↦ (L^j η)⁻¹ Q_j(U, η A)` has derivative Bałaban's `Q_j(U)`
(`towerBlockSumAverageNormalized`, `L^{-j} Q^B_i(U)`, `j = K - i`) at `A = 0`, uniformly in the
volume and the depth. -/
theorem exists_hasFDerivAt_towerNewCoord_smul : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K → ∀ {η : ℝ}, η ≠ 0 →
        ∃ f : FineField ι A L N K →L[ℝ] LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
          HasFDerivAt (fun Y ↦ (((L : ℝ) ^ (K - i) * η)⁻¹ • towerNewCoord F U i (η • Y))) f 0 ∧
            f.toLinearMap = towerBlockSumAverageNormalized F U i := by
  obtain ⟨r, hr, H⟩ := exists_hasFDerivAt_towerNewCoord (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U hU F i hi η hη ↦ ?_⟩
  obtain ⟨f, hf, hfQ⟩ := H N K U hU F hi
  have hs := HasFDerivAt.const_smul (𝕜 := ℝ) (E := FineField ι A L N K)
    (F := FineField ι A L N K) (hasFDerivAt_id (𝕜 := ℝ) (0 : FineField ι A L N K)) η
  have hf' : HasFDerivAt (towerNewCoord F U i) f ((η • id : FineField ι A L N K →
      FineField ι A L N K) 0) := by
    simpa using hf
  have h := HasFDerivAt.const_smul (𝕜 := ℝ) (E := FineField ι A L N K)
    (F := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (HasFDerivAt.comp (𝕜 := ℝ) (E := FineField ι A L N K) (F := FineField ι A L N K)
      (G := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) 0 hf' hs)
    ((L : ℝ) ^ (K - i) * η)⁻¹
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_), ?_⟩
  · simp
  refine LinearMap.ext fun Y ↦ ?_
  have hL : ((L : ℝ) ^ (K - i)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [towerBlockSumAverageNormalized_eq_smul, ← hfQ]
  change ((L : ℝ) ^ (K - i) * η)⁻¹ • f (η • Y) = ((L : ℝ) ^ (K - i))⁻¹ • f Y
  rw [map_smul, smul_smul]
  congr 1
  field_simp


/-! ### The averages of a gauge transform, with both endpoint gauges -/

/-- **The new averages are gauge transforms of the root averages** (CMP 98 (89)–(91)):
`Ū^{K-i}_{new}(W) = a_i⁻¹ · Ū^{K-i}(W)` on every level, `a_i = towerNewNormalizer`; the order
`a_i(z) = a_{i+1}(c(z)) exp (i θ(z))` of the noncommuting factors is the recursion. -/
theorem towerNewAverage_eq_gaugeTransform
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    towerNewAverage F U W i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (towerNewNormalizer F U W i)⁻¹ (levelFieldN A L N K W i) := by
  induction h : K - i generalizing i with
  | zero =>
    rw [towerNewAverage_of_le F U W (by omega), towerNewNormalizer_of_le F U W (by omega),
      inv_one, gaugeTransform_one]
  | succ m ih =>
    have hi : i < K := by omega
    have hn := funext (towerNewNormalizer_of_lt F U W hi)
    rw [towerNewAverage_of_lt F U W hi, hn]
    unfold stepNewAverage
    generalize stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
      (towerNewAverage F U W (i + 1)) = θ
    rw [ih (i + 1) (by omega), levelFieldN_succ W hi]
    refine (congrArg (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      fun z ↦ (selfAdjoint.expUnitary (θ z))⁻¹) (torusBlockAverageMap_gaugeTransform
        (L := L) (N := towerSize L N i) (towerNewNormalizer F U W (i + 1))⁻¹
        (levelFieldN A L N K W (i + 1)))).trans ?_
    rw [← gaugeTransform_mul]
    congr 1
    funext z
    simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, mul_inv_rev]
    rfl

/-- **Corrected CMP 99a (1.145): the averages of a gauge transform keep both endpoint gauges**
(T. Bałaban, CMP 99 (1985), 75, (1.30); Codex rs34 (B.9)–(B.11)). For every gauge
transformation `u` of the finest level, every field `W` and every link `b` of a level `i ≤ K`,
with `B = Ū^{K-i}(U)` the averaged background and `g_i = u_i a_i` (`levelGaugeN`,
`towerNewNormalizer`):
`Ū^{K-i}(W^u)(b) B(b)⁻¹ = g_i(b₋) (Ū^{K-i}_{new}(W)(b) B(b)⁻¹) R(B(b)) g_i(b₊)⁻¹`, where
`R(B) g = B g B⁻¹`. No domain restriction: every link of the level. -/
theorem levelFieldN_gaugeTransform_mul_inv (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    levelFieldN A L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
        i b * (levelFieldN A L N K U i b)⁻¹ =
      (levelGaugeN A L N K u i * towerNewNormalizer F U W i) b.site *
        (towerNewAverage F U W i b * (levelFieldN A L N K U i b)⁻¹) *
        (levelFieldN A L N K U i b * ((levelGaugeN A L N K u i * towerNewNormalizer F U W i)
          (b.target (Pi.single · 1)))⁻¹ * (levelFieldN A L N K U i b)⁻¹) := by
  rw [levelFieldN_gaugeTransform u W hi, towerNewAverage_eq_gaugeTransform F U W i]
  simp only [gaugeTransform_apply, Pi.mul_apply, Pi.inv_apply]
  group

/-- **Corrected CMP 99a (1.145) in the coordinate `Q_j`** (Codex rs34 (B.11)): for the twisted
field `W = exp (i Y) U` and a link `b` of a level `i ≤ K` on which `Ū^{K-i}_{new}(W) B⁻¹` is on
the branch of the argument (`‖· - 1‖ < 2`), `Q_{K-i}(U, Y) = towerNewCoord`:
`Ū^{K-i}(W^u)(b) B(b)⁻¹ = g_i(b₋) exp (i Q_{K-i}(U, Y)(b)) R(B(b)) g_i(b₊)⁻¹`. -/
theorem levelFieldN_gaugeTransform_twistField_mul_inv
    (u : (ι → ZMod (towerSize L N K)) → unitary A) (Y : FineField ι A L N K) {i : ℕ}
    (hi : i ≤ K) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hb : ‖((towerNewAverage F U (twistField U Y) i b * (levelFieldN A L N K U i b)⁻¹ :
      unitary A) : A) - 1‖ < 2) :
    levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (twistField U Y))
        i b * (levelFieldN A L N K U i b)⁻¹ =
      (levelGaugeN A L N K u i * towerNewNormalizer F U (twistField U Y) i) b.site *
        selfAdjoint.expUnitary (towerNewCoord F U i Y b) *
        (levelFieldN A L N K U i b *
          ((levelGaugeN A L N K u i * towerNewNormalizer F U (twistField U Y) i)
            (b.target (Pi.single · 1)))⁻¹ * (levelFieldN A L N K U i b)⁻¹) := by
  rw [levelFieldN_gaugeTransform_mul_inv F U u _ hi b, towerNewCoord,
    expUnitary_argSelfAdjoint hb]

/-- **The all-domain estimate** (Codex rs34 (B.12)): on every link `b` of a level `i ≤ K`,
`‖Ū^{K-i}(W^u)(b) - B(b)‖ ≤ ‖g_i(b₋) - 1‖ + ‖Ū^{K-i}_{new}(W)(b) - B(b)‖ + ‖g_i(b₊) - 1‖`. -/
theorem norm_levelFieldN_gaugeTransform_sub_le (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(levelFieldN A L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        u W) i b : A) - levelFieldN A L N K U i b‖ ≤
      ‖((levelGaugeN A L N K u i * towerNewNormalizer F U W i) b.site : A) - 1‖ +
        ‖(towerNewAverage F U W i b : A) - levelFieldN A L N K U i b‖ +
        ‖((levelGaugeN A L N K u i * towerNewNormalizer F U W i)
          (b.target (Pi.single · 1)) : A) - 1‖ := by
  rw [CStarRing.norm_coe_unitary_sub, levelFieldN_gaugeTransform_mul_inv F U u W hi b,
    CStarRing.norm_coe_unitary_sub (towerNewAverage F U W i b)]
  refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans (le_of_eq ?_)
  congr 1
  have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (levelFieldN A L N K U i b)⁻¹
    ((levelGaugeN A L N K u i * towerNewNormalizer F U W i) (b.target (Pi.single · 1)))⁻¹
  rw [inv_inv, CStarRing.norm_coe_unitary_inv_sub_one] at h
  exact h
end Tower

end LatticeGauge
