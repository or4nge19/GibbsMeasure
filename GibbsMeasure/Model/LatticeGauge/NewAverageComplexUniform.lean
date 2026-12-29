/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionRelative
public import GibbsMeasure.Model.LatticeGauge.ComplexPlaquetteStep
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogGauge
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The continued source chart on a ball uniform in the volume, the depth and the background

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), (105), (120)–(122); CMP 99 (1985), 389, (3.13):
the continuation `towerNewCoordC` of the source chart `Q_j(U, ·)` (`NewAverageComplex`) on a
ball whose radius does not depend on the volume, the depth or the background (rs103 §9 (1)).

**Why not the gauge-slice identity.** `towerNewCoordC` (new averages, both endpoint normalisers)
and W118's `relativeIterCoarseLogC` (root averages in Bałaban's chart) agree on the averaged
relative axial gauge, where every normaliser is `1`; off that slice the normalisers do not
vanish, so the identity holds on no ball and cannot carry a radius. The new averages are instead
gauge transforms of the root averages (CMP 98 (89)–(91); the unitary form is
`towerNewAverage_eq_gaugeTransform`), and the gauge is bounded level by level.

* `unitBlockAverage_gaugeTransform`: the block average of fields in the units is covariant under
  complex gauge transformations (loops in the conjugation ball of `log`).
* `exists_unitBlockAverage_expField_eq`: on small fields the block average of `exp (i W)` is
  `exp (i coarseLogC W)`; `exists_toUnits_levelFieldN_eq`: the background tower of a small
  Hermitian field is `exp (i W₀ j)` at every level.
* `coe_pathHolonomy_gaugeTransform_mul_inv`: the relative contour variable of a gauge transform is
  `e^{-α(y)} e^{p} e^{β}`, `e^{p}` the relative contour variable of the root field and
  `β = V₀(Γ) α(end) V₀(Γ)⁻¹`.
* `exists_norm_localLog_exp_mul_exp_contourAverage_le`: the composed normaliser
  `log (e^{α₀} e^{⟨log (e^{-α₀} e^{p} e^{β})⟩})` is at most `π + s + C (π + s)²`: the finer gauge
  enters with coefficient one (second-order cancellation, `LocalLogGauge`).
* `exists_stepNewAverageUnits_gaugeTransform`: one step of the new averages of the gauge transform
  by `exp (-α)` of `exp (i W)` is the gauge transform by `exp (-α′)` of `exp (i coarseLogC W)`,
  `‖α′‖ ≤ k δ + s + C (k δ + s)²`, and `log` is analytic at everything the step reads.
* `exists_towerNewAverageUnits_gaugeTransform_level`: along the tower from a level `i` on (with
  `L^{K-i} η ≤ 1`), `‖α_j‖ ≤ C L^{K-j} η t` for every `L ≥ 2` (the factor `1 / L` of the spacing
  closes the recursion), and the new averages are holomorphic at every point of the small-field
  ball; `exists_towerNewAverageUnits_gaugeTransform` is the case `i = 0`.
* `levelLogCN`, `exists_norm_levelLogCN_le_level`: the averages of a level `j` with
  `L^{K-j} η ≤ 1` on the curl-aware ball, uniformly in the depth (W118's region Proposition 4 on
  all sites); `exists_norm_levelLogCN_le` under `L^K η ≤ 1`.
* `towerNewAverageUnits_toUnits_of_loops`, `towerNewCoordC_zero_of_loops`: the new averages of the
  background are its averages and the chart vanishes at `0`, from a level `i` on.
* `exists_towerNewCoordC_curlBall_level` (**the uniform radius, at a level**): there are `r`, `M`,
  depending on `d`, `L ≥ 2`, `A` only, with `towerNewCoordC` of level `i` vanishing at `0`,
  holomorphic at every complex field of the curl-aware ball of radius `r` and bounded there by
  `L^{K-i} η M`, at every Hermitian background of that ball, for every volume, depth, contours,
  level `i` and spacing with `L^{K-i} η ≤ 1` (only the levels `j ≥ i` are read);
  `exists_towerNewCoordC_curlBall` is the case `L^K η ≤ 1`, every level.
* `exists_linearizingChange_towerNewCoordC_curlBall`: the linearising change of the normalised chart
  on a ball whose radius and bound do not depend on the volume, the depth, the background or the
  contours (the uniform form of `exists_linearizingChange_towerNewCoordC`).

The background class is the curl-aware ball of AVG-X (`exp (i Z₀)`), not every background with
small plaquettes: Divergences CMP102b-P4-C4 (vi).
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Covariance of the block average of fields in the units -/

section Covariance

variable [Fintype ι] [LinearOrder ι] {X : Type*} [AddCommGroup X] {e : ι → X}

/-- **The block average of a field in the units is covariant under complex gauge
transformations**: if the loops of `V` read by the average from `y` along `μ` are within `ρ` of
`1` also after conjugation by `u(y)` (`ρ` of `exists_localLog_conj`), the average of the gauge
transform of `V` by `u` is `u(y)` times the average of `V` times `u(y + L e_μ)⁻¹`. -/
theorem unitBlockAverage_gaugeTransform {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (L : ℕ) (V : LatticeLink X ι → Aˣ) (u : X → Aˣ) (y : X) (μ : ι)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ ∧
      ‖((u y : Aˣ) : A)‖ * ‖(((u y)⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) :
    unitBlockAverage e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) y μ =
      u y * unitBlockAverage e L V y μ * (u (y + L • e μ))⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine Units.ext ?_
  have hS : pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) y
      (List.replicate L (μ, true)) =
        u y * pathHolonomy e V y (List.replicate L (μ, true)) * (u (y + L • e μ))⁻¹ := by
    rw [pathHolonomy_gaugeTransform, pathEnd_replicate]
  have hY : (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) • localLog ℂ A
      ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) y
        (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)) =
      (u y : A) * (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) • localLog ℂ A
        ((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)) *
        (((u y)⁻¹ : Aˣ) : A) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ', Units.val_mul, Units.val_mul,
      hρ _ (hloop t ht).1 (u y) (hloop t ht).2, mul_smul_comm, smul_mul_assoc]
  simp only [unitBlockAverage, Units.val_mul, coe_expUnit, hY, exp_units_conj, hS]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Covariance

/-! ### The block average of a small exponential field -/

section Small

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- A positive radius below which a continuous function vanishing at `0` stays below `ρ`. -/
theorem exists_pos_lt_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ τ > 0, f τ < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf.continuousAt ρ hρ
  refine ⟨δ / 2, by positivity, ?_⟩
  have h₁ := h (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [Real.dist_eq, h0, sub_zero] at h₁
  exact (le_abs_self _).trans_lt h₁

variable (A L) in
/-- **The block average of a small exponential field is the exponential of the constraint**:
there is `τ > 0`, depending on `d`, `L` and `A` only, such that on every torus, for `‖W‖ ≤ τ`,
the block average of the field in the units `exp (i W)` on the coarse link `c` (read from the
centre of its block) is `exp (i coarseLogC W c)`. -/
theorem exists_unitBlockAverage_expField_eq : ∃ τ > 0, ∀ (M : ℕ) [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → A), (∀ l, ‖W l‖ ≤ τ) →
    ∀ c : LatticeLink (ι → ZMod M) ι,
      unitBlockAverage (Pi.single · 1) L (expField W) (torusBlockCenter L M c.site) c.dir =
        expField (coarseLogC L M W) c := by
  obtain ⟨ρ, hρ, Cl, hCl, hlog⟩ := exists_localLog_conj (A := A)
  set K : ℝ := 2 * Fintype.card ι * L + 2 * L with hK
  obtain ⟨τ, hτ, hτρ⟩ := exists_pos_lt_of_continuous
    (f := fun τ ↦ Real.exp (Cl * (Real.exp (K * τ) - 1) + K * τ) - 1) (by fun_prop)
    (by simp) hρ
  have hK0 : 0 ≤ K := by positivity
  have hr : Real.exp (K * τ) - 1 < ρ := by
    refine lt_of_le_of_lt ?_ hτρ
    have h₁ : 0 ≤ Real.exp (K * τ) - 1 := by
      have := Real.one_le_exp (mul_nonneg hK0 hτ.le)
      linarith
    have h₂ : K * τ ≤ Cl * (Real.exp (K * τ) - 1) + K * τ := by nlinarith
    linarith [Real.exp_le_exp.2 h₂]
  refine ⟨τ, hτ, fun M _ W hW c ↦ Units.ext ?_⟩
  obtain ⟨-, hB⟩ := norm_loops_blockAverageC_le (Pi.single · 1) (fun a ha ↦ (hlog a ha).2.1)
    hCl L W (torusBlockCenter L M c.site) c.dir hτ.le hW hr
  rw [coe_unitBlockAverage_expField, coe_expField, coarseLogC, smul_neg, smul_smul, I_mul_I,
    neg_one_smul, neg_neg, (hlog _ (hB.trans_lt hτρ)).1]

variable (A L) in
/-- **The background tower of a small Hermitian field, from a level `i` on**: there is `τ > 0`,
depending on `d`, `L` and `A` only, such that if a unitary field `U` of the finest torus is
`exp (i W₀ K)` and the fields `W₀ j` of the levels `i ≤ j ≤ K` are the constraints of the next
level (`coarseLogC`), all with links at most `τ`, then the averaged field of every level
`i ≤ j ≤ K` is `exp (i W₀ j)`. The levels below `i` are not read. -/
theorem exists_toUnits_levelFieldN_eq : ∃ τ > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (W₀ : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A),
    Unitary.toUnits ∘ U = expField (W₀ K) → ∀ i : ℕ,
    (∀ j, i ≤ j → j < K → W₀ j = coarseLogC L (towerSize L N j) (W₀ (j + 1))) →
    (∀ j, i ≤ j → j ≤ K → ∀ l, ‖W₀ j l‖ ≤ τ) →
    ∀ j, i ≤ j → j ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U j = expField (W₀ j) := by
  obtain ⟨τ₁, hτ₁, H₁⟩ := exists_unitBlockAverage_expField_eq (ι := ι) A L
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  set R : ℝ := 2 * Fintype.card ι * L + 2 * L with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨τ₂, hτ₂, hτ₂ρ⟩ := exists_pos_lt_of_continuous
    (f := fun τ ↦ Real.exp (R * τ) - 1) (by fun_prop) (by simp) hρ
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun N K _ U W₀ hU i hW₀ hb j hij hj ↦ ?_⟩
  revert hij
  induction hj using Nat.decreasingInduction with
  | self => intro _; rw [levelFieldN_self]; exact hU
  | of_succ j hjK ih =>
    intro hij
    have ih := ih (by omega)
    have hb (j' : ℕ) (hj' : j' = j + 1) (l : LatticeLink (ι → ZMod (towerSize L N j')) ι) :
        ‖W₀ j' l‖ ≤ min τ₁ τ₂ := hb j' (by omega) (by omega) l
    have hW₀ := hW₀ j hij hjK
    have hW (l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι) : ‖W₀ (j + 1) l‖ ≤ τ₁ :=
      (hb (j + 1) rfl l).trans (min_le_left _ _)
    have hloops (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) : ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ := by
      intro t ht
      obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      have e₀ : pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
          pathHolonomy (Pi.single · 1) (expField (W₀ (j + 1)))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :=
        pathHolonomy_congr fun l _ ↦ congrFun ih l
      have e := (coe_pathHolonomy_toUnits (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2)).symm.trans (congrArg Units.val e₀)
      refine (congrArg (fun a : A ↦ ‖a - 1‖) e).trans_lt ?_
      refine (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) _ _ _
        fun l ↦ hb (j + 1) rfl l).trans_lt (lt_of_le_of_lt ?_ hτ₂ρ)
      have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ R := by
        rw [hR]
        exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
      have := mul_le_mul hlen (min_le_right τ₁ τ₂) (le_min hτ₁.le hτ₂.le) hR0
      linarith [Real.exp_le_exp.2 this]
    funext c
    refine Units.ext ?_
    have e₁ := coe_unitBlockAverage_toUnits (Pi.single · 1) harg L (levelFieldN A L N K U (j + 1))
      (torusBlockCenter L (towerSize L N j) c.site) c.dir (hloops c)
    have e₂ := H₁ (towerSize L N j) (W₀ (j + 1)) hW c
    rw [Function.comp_apply, Unitary.val_toUnits_apply, levelFieldN_succ U hjK]
    refine e₁.symm.trans (congrArg Units.val ?_)
    exact (congrArg (fun V ↦ unitBlockAverage (Pi.single · 1) L V
      (torusBlockCenter L (towerSize L N j) c.site) c.dir) ih).trans
        (e₂.trans (congrArg (fun W ↦ expField W c) hW₀).symm)

end Small

/-! ### The relative contour variables of a gauge transform -/

section Factor

variable {X : Type*} [AddCommGroup X] {e : ι → X}

/-- **The relative contour variable of a gauge transform**: for the gauge transform of `V` by
`exp (-α)` at the unitary background `V₀`, along a word `w` from `y`,
`W(w) V₀(w)⁻¹ = e^{-α(y)} e^{p} e^{β}` with `e^{p} = V(w) V₀(w)⁻¹` (given) and
`β = V₀(w) α(end) V₀(w)⁻¹`. -/
theorem coe_pathHolonomy_gaugeTransform_mul_inv (V₀ : LatticeLink X ι → unitary A)
    (V : LatticeLink X ι → Aˣ) (α : X → A) (y : X) (w : List (ι × Bool))
    (hP : exp (localLog ℂ A (((pathHolonomy e V y w : Aˣ) : A) *
      (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A))) =
      ((pathHolonomy e V y w : Aˣ) : A) * (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A)) :
    ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ (expUnit (α x))⁻¹) V) y w *
      (pathHolonomy e (Unitary.toUnits ∘ V₀) y w)⁻¹ : Aˣ) : A) =
      exp (-α y) * exp (localLog ℂ A (((pathHolonomy e V y w : Aˣ) : A) *
        (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A))) *
      exp (((pathHolonomy e V₀ y w : unitary A) : A) * α (pathEnd e y w) *
        (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hc := exp_units_conj (Unitary.toUnits (pathHolonomy e V₀ y w)) (α (pathEnd e y w))
  rw [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply] at hc
  have hu : (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A) *
      ((pathHolonomy e V₀ y w : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  rw [hP, hc, pathHolonomy_gaugeTransform, ← map_pathHolonomy]
  simp only [Units.val_mul, inv_inv, Unitary.val_inv_toUnits_apply, coe_expUnit_inv, coe_expUnit]
  calc _ = exp (-α y) * ((pathHolonomy e V y w : Aˣ) : A) *
        ((((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A) *
          ((pathHolonomy e V₀ y w : unitary A) : A)) * exp (α (pathEnd e y w)) *
          (((pathHolonomy e V₀ y w)⁻¹ : unitary A) : A) := by rw [hu, mul_one]
    _ = _ := by simp only [mul_assoc]

end Factor

/-! ### The normaliser of one step, to second order -/

section Normaliser

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The composed normaliser of one step cancels the finer gauge to second order** (CMP 98 (63),
(89), (105)): there are `τ > 0`, `C` and a ball of analyticity of `log` about `1`, depending on
`A` only, such that for every choice of contours, if `‖α₀‖ ≤ s` and on the offsets and the
contours `‖p‖ ≤ π`, `‖β‖ ≤ s` (`π, s ≤ τ`), then every `e^{-α₀} e^{p} e^{β}` lies in that ball,
and with `ρ` the contour average of `log (e^{-α₀} e^{p} e^{β})`, `e^{α₀} e^{ρ}` is the
exponential of its logarithm and `‖log (e^{α₀} e^{ρ})‖ ≤ π + s + C (π + s)²`. -/
theorem exists_norm_localLog_exp_mul_exp_contourAverage_le :
    ∃ τ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ₁) ∧
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (α₀ : A) (p β : (ι → ℤ) → List (ι × Bool) → A) (π s : ℝ), 0 ≤ π → π ≤ τ → 0 ≤ s →
      s ≤ τ → ‖α₀‖ ≤ s → (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, ‖p n Γ‖ ≤ π ∧ ‖β n Γ‖ ≤ s) →
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, ‖exp (-α₀) * exp (p n Γ) * exp (β n Γ) - 1‖ < ρ₁) ∧
      exp (localLog ℂ A (exp α₀ * exp (contourAverage F L fun n Γ ↦
          localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ))))) =
        exp α₀ * exp (contourAverage F L fun n Γ ↦
          localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ))) ∧
      ‖localLog ℂ A (exp α₀ * exp (contourAverage F L fun n Γ ↦
          localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ))))‖ ≤
        π + s + C * (π + s) ^ 2 := by
  obtain ⟨ρg, hρg, Cg, hCg, ρ₁, hρ₁, han, hG⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le A
  obtain ⟨ρm, hρm, Cm, hCm, ρm₁, -, -, hM⟩ := NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le A
  set τ : ℝ := min (ρg / 2) (min (1 / 2) (ρm / (4 + 6 * Cg))) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hτg : τ ≤ ρg / 2 := min_le_left _ _
  have hτ1 : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτm : τ ≤ ρm / (4 + 6 * Cg) := (min_le_right _ _).trans (min_le_right _ _)
  have hτm' : (4 + 6 * Cg) * τ ≤ ρm := by
    rw [le_div_iff₀ (by positivity)] at hτm
    linarith
  refine ⟨τ, hτ0, 3 * Cg + Cm * (2 + 3 * Cg), by positivity, ρ₁, hρ₁, han,
    fun F hF α₀ p β π s hπ0 hπτ hs0 hsτ hα₀ hpβ ↦ ?_⟩
  set E : ℝ := Cg * ((π + 2 * s) * s + π * (2 * s)) with hE
  have hone (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :
      ‖exp (-α₀) * exp (p n Γ) * exp (β n Γ) - 1‖ < ρ₁ ∧
      ‖localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) + α₀ - (p n Γ + β n Γ)‖ ≤ E := by
    obtain ⟨hp, hβ⟩ := hpβ n hn Γ hΓ
    have hv : ‖α₀ - β n Γ‖ ≤ 2 * s := (norm_sub_le _ _).trans (by linarith)
    have h := hG (p n Γ) (-α₀) (α₀ - β n Γ) (by linarith) (by rw [norm_neg]; linarith)
      (by linarith)
    have e : -(-α₀ + (α₀ - β n Γ)) = β n Γ := by abel
    rw [e] at h
    refine ⟨h.1, ?_⟩
    have e₂ : localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) + α₀ - (p n Γ + β n Γ) =
        localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) - p n Γ + (α₀ - β n Γ) := by abel
    rw [e₂]
    refine h.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hCg)
    rw [norm_neg]
    exact add_le_add (mul_le_mul (add_le_add hp hv) hα₀ (norm_nonneg _) (by positivity))
      (mul_le_mul hp hv (norm_nonneg _) hπ0)
  set ρz : A := contourAverage F L fun n Γ ↦
    localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) with hρz
  have hsum : ‖ρz + α₀‖ ≤ π + s + E := by
    have e : (contourAverage F L fun n Γ ↦
        localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) + α₀) = ρz + α₀ := by
      rw [contourAverage_add, contourAverage_const hF]
    rw [← e]
    refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
    have e₃ : localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) + α₀ =
        (localLog ℂ A (exp (-α₀) * exp (p n Γ) * exp (β n Γ)) + α₀ - (p n Γ + β n Γ)) +
          (p n Γ + β n Γ) := by abel
    rw [e₃]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hone n hn Γ hΓ).2
    have h₂ := norm_add_le (p n Γ) (β n Γ)
    have h₃ := hpβ n hn Γ hΓ
    linarith [h₃.1, h₃.2]
  -- arithmetic of the constants
  set q : ℝ := π + s with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hEq : E ≤ 3 * Cg * q ^ 2 := by
    have : (π + 2 * s) * s + π * (2 * s) ≤ 3 * q ^ 2 := by
      rw [hq]; nlinarith [sq_nonneg π, mul_nonneg hπ0 hs0, sq_nonneg s]
    have h := mul_le_mul_of_nonneg_left this hCg
    linarith
  have hq2 : q ^ 2 ≤ q := by nlinarith
  have hρzq : ‖ρz‖ ≤ (2 + 3 * Cg) * q := by
    have e : ρz = (ρz + α₀) - α₀ := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hq2 (show (0 : ℝ) ≤ 3 * Cg by positivity)
    nlinarith
  have hρzm : ‖ρz‖ ≤ ρm := by
    refine hρzq.trans ?_
    have : q ≤ 2 * τ := by linarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 + 3 * Cg by positivity)
    linarith
  have hαm : ‖α₀‖ ≤ ρm := by
    have : τ ≤ ρm := by nlinarith
    linarith
  obtain ⟨-, hexp, hlog⟩ := hM α₀ ρz hαm hρzm
  refine ⟨fun n hn Γ hΓ ↦ (hone n hn Γ hΓ).1, hexp, ?_⟩
  have e : localLog ℂ A (exp α₀ * exp ρz) =
      (localLog ℂ A (exp α₀ * exp ρz) - α₀ - ρz) + (ρz + α₀) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h₁ : Cm * ‖α₀‖ * ‖ρz‖ ≤ Cm * (2 + 3 * Cg) * q ^ 2 := by
    have hαq : ‖α₀‖ ≤ q := by linarith
    have := mul_le_mul hαq hρzq (norm_nonneg _) hq0
    have := mul_le_mul_of_nonneg_left this hCm
    nlinarith
  nlinarith

end Normaliser

/-! ### One step of the new averages of a gauge transform -/

section Step

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Contour averages agree when their terms agree on the offsets and the chosen contours. -/
theorem contourAverage_congr {F : (ι → ℤ) → Finset (List (ι × Bool))}
    {f g : (ι → ℤ) → List (ι × Bool) → A}
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, f n Γ = g n Γ) :
    contourAverage F L f = contourAverage F L g := by
  unfold contourAverage
  exact Finset.sum_congr rfl fun n hn ↦ congrArg _
    (Finset.sum_congr rfl fun Γ hΓ ↦ by rw [h n hn Γ hΓ])

theorem expUnit_neg (a : A) : expUnit (-a) = (expUnit a)⁻¹ :=
  Units.ext (by rw [coe_expUnit, coe_expUnit_inv])

variable (A L) in
/-- **One step of the new averages of a gauge transform of a small field** (CMP 98 (63), (89),
(105)): there are `τ > 0`, `k`, `C`, depending on `d`, `L`, `A` only, such that for every choice
of contours and every torus: if the fine background is `exp (i W₀)`, the fine field is the gauge
transform by `exp (-α)` of `exp (i W)`, `‖W₀‖, ‖W‖ ≤ δ ≤ τ` and `‖α‖ ≤ s ≤ τ`, then the new
average of one step is the gauge transform by `exp (-α′)` of `exp (i coarseLogC W)`, with
`‖α′‖ ≤ k δ + s + C (k δ + s)²` (the finer gauge `α` enters with coefficient one: the composed
normaliser cancels it to second order); and `log` is analytic at every loop and every relative
contour variable read by the step. -/
theorem exists_stepNewAverageUnits_gaugeTransform :
    ∃ τ > 0, ∃ k ≥ 0, ∃ C ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (W₀ W : LatticeLink (ι → ZMod (L * M)) ι → A) (α : (ι → ZMod (L * M)) → A) (δ s : ℝ),
      0 ≤ δ → δ ≤ τ → 0 ≤ s → s ≤ τ → Unitary.toUnits ∘ V₀ = expField W₀ →
      (∀ l, ‖W₀ l‖ ≤ δ) → (∀ l, ‖W l‖ ≤ δ) → (∀ x, ‖α x‖ ≤ s) →
      (∃ α' : (ι → ZMod M) → A, (∀ z, ‖α' z‖ ≤ k * δ + s + C * (k * δ + s) ^ 2) ∧
        stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (fun x ↦ (expUnit (α x))⁻¹) (expField W)) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun z ↦ (expUnit (α' z))⁻¹) (expField (coarseLogC L M W))) ∧
      (∀ (c : LatticeLink (ι → ZMod M) ι), ∀ t ∈ loopIndex L, AnalyticAt ℂ (localLog ℂ A)
        ((pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (fun x ↦ (expUnit (α x))⁻¹) (expField W))
            (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A)) ∧
      ∀ (z : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (localLog ℂ A)
        ((pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (fun x ↦ (expUnit (α x))⁻¹) (expField W))
            (torusBlockCenter L M z) Γ * (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ V₀)
              (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) := by
  obtain ⟨τ₁, hτ₁, H₁⟩ := exists_unitBlockAverage_expField_eq (ι := ι) A L
  obtain ⟨ρc, hρc, Cc, hCc, hlog⟩ := exists_localLog_conj (A := A)
  obtain ⟨ρa, hρa, hana, -⟩ := exists_ball_localLog A
  obtain ⟨τN, hτN, CN, hCN, ρ₁, hρ₁, han₁, HN⟩ :=
    exists_norm_localLog_exp_mul_exp_contourAverage_le (ι := ι) A L
  set R : ℝ := 2 * Fintype.card ι * L + 2 * L with hR
  set D : ℝ := Fintype.card ι * L with hD
  have hR0 : 0 ≤ R := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hDR : D ≤ R := by rw [hR, hD]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  set m : ℝ := min ρc ρa with hm
  have hm0 : 0 < m := lt_min hρc hρa
  set k : ℝ := 4 * Cc * D with hk
  have hk0 : 0 ≤ k := by positivity
  set τ : ℝ := min (min τ₁ (1 / (2 * R + 2))) (min (m / (16 * R + 16)) (τN / (k + 1)))
    with hτ
  have hτ0 : 0 < τ := lt_min (lt_min hτ₁ (by positivity)) (lt_min (by positivity) (by positivity))
  have hτ₁' : τ ≤ τ₁ := by rw [hτ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hτR : (2 * R + 2) * τ ≤ 1 := by
    have h : τ ≤ 1 / (2 * R + 2) := by rw [hτ]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτm : (16 * R + 16) * τ ≤ m := by
    have h : τ ≤ m / (16 * R + 16) := by
      rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτN : (k + 1) * τ ≤ τN := by
    have h : τ ≤ τN / (k + 1) := by rw [hτ]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨τ, hτ0, k, hk0, CN, hCN,
    fun F hF M _ V₀ W₀ W α δ s hδ0 hδτ hs0 hsτ hV₀ hW₀ hW hα ↦ ?_⟩
  have hτ12 : τ ≤ 1 / 2 := by nlinarith
  have hsh : s ≤ 1 / 2 := hsτ.trans hτ12
  have hRδ : R * δ ≤ 1 := by nlinarith
  have hDδ : D * δ ≤ 1 := (mul_le_mul_of_nonneg_right hDR hδ0).trans hRδ
  have h8 : 8 * R * δ < m := by nlinarith
  have hmc : m ≤ ρc := min_le_left _ _
  have hma : m ≤ ρa := min_le_right _ _
  have hexp (x : ι → ZMod (L * M)) : ‖exp (α x)‖ ≤ 2 ∧ ‖exp (-α x)‖ ≤ 2 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (exp (α x)) 0, Subsingleton.elim (exp (-α x)) 0, norm_zero]
      norm_num
    · exact ⟨norm_exp_le_two ((hα x).trans hsh),
        norm_exp_le_two (by rw [norm_neg]; exact (hα x).trans hsh)⟩
  set V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ := gaugeTransform LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) (fun x ↦ (expUnit (α x))⁻¹) (expField W) with hVdef
  -- paths of the root field and of the background
  have hpath (Z : LatticeLink (ι → ZMod (L * M)) ι → A) (hZ : ∀ l, ‖Z l‖ ≤ δ)
      (y : ι → ZMod (L * M)) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ R) :
      ‖((pathHolonomy (Pi.single · 1) (expField Z) y w : Aˣ) : A) - 1‖ ≤ 2 * (w.length * δ) := by
    have h1 : (w.length : ℝ) * δ ≤ 1 := (mul_le_mul_of_nonneg_right hw hδ0).trans hRδ
    exact (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) Z y w hZ).trans
      (Real.exp_sub_one_le_two_mul (by positivity) h1)
  have hloopW (y : ι → ZMod (L * M)) (μ : ι) (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool))
      (ht : t ∈ loopIndex (ι := ι) L) :
      ‖((pathHolonomy (Pi.single · 1) (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
        A) - 1‖ ≤ 2 * R * δ := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have hlen : ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤ R := by
      rw [hR]; exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' μ
    refine (hpath W hW y _ hlen).trans ?_
    have := mul_le_mul_of_nonneg_right hlen hδ0
    linarith
  -- covariance of the block average
  have hcov (c : LatticeLink (ι → ZMod M) ι) :=
    unitBlockAverage_gaugeTransform (fun a ha u hu ↦ (hlog a ha).2.2 u hu) L (expField W)
      (fun x ↦ (expUnit (α x))⁻¹) (torusBlockCenter L M c.site) c.dir fun t ht ↦ by
        have hl := hloopW (torusBlockCenter L M c.site) c.dir t ht
        have h₂ : ‖(((expUnit (α (torusBlockCenter L M c.site)))⁻¹ : Aˣ) : A)‖ *
            ‖((((expUnit (α (torusBlockCenter L M c.site)))⁻¹)⁻¹ : Aˣ) : A)‖ ≤ 2 * 2 := by
          rw [inv_inv, coe_expUnit_inv, coe_expUnit]
          exact mul_le_mul (hexp _).2 (hexp _).1 (norm_nonneg _) (by norm_num)
        refine ⟨by linarith, ?_⟩
        have := mul_le_mul h₂ hl (norm_nonneg _) (by norm_num)
        linarith
  -- the normaliser at a coarse site
  have key (z : ι → ZMod M) :
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (localLog ℂ A)
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ * (pathHolonomy
          (Pi.single · 1) (Unitary.toUnits ∘ V₀) (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A)) ∧
      exp (localLog ℂ A (exp (α (torusBlockCenter L M z)) * exp (relativeLogAverageUnits
        (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V (torusBlockCenter L M z)))) =
        exp (α (torusBlockCenter L M z)) * exp (relativeLogAverageUnits
          (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V (torusBlockCenter L M z)) ∧
      ‖localLog ℂ A (exp (α (torusBlockCenter L M z)) * exp (relativeLogAverageUnits
        (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V (torusBlockCenter L M z)))‖ ≤
        k * δ + s + CN * (k * δ + s) ^ 2 := by
    set y := torusBlockCenter L M z with hy
    set u : List (ι × Bool) → unitary A := fun Γ ↦ pathHolonomy (Pi.single · 1) V₀ y Γ with hu
    set P : List (ι × Bool) → A := fun Γ ↦
      ((pathHolonomy (Pi.single · 1) (expField W) y Γ : Aˣ) : A) * ((u Γ)⁻¹ : unitary A) with hP
    have hPb (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :
        ‖P Γ - 1‖ ≤ 4 * D * δ := by
      have hlen : (Γ.length : ℝ) ≤ D := by
        rw [hD]; exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
      have hu1 : ((u Γ : unitary A) : A) * ((u Γ)⁻¹ : unitary A) = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
      have e₁ : P Γ - 1 = (((pathHolonomy (Pi.single · 1) (expField W) y Γ : Aˣ) : A) - 1 -
          (((u Γ : unitary A) : A) - 1)) * ((u Γ)⁻¹ : unitary A) := by
        rw [hP, sub_sub_sub_cancel_right, sub_mul, hu1]
      have e₂ : ((u Γ : unitary A) : A) =
          ((pathHolonomy (Pi.single · 1) (expField W₀) y Γ : Aˣ) : A) := by
        rw [hu, ← coe_pathHolonomy_toUnits, hV₀]
      rw [e₁, CStarRing.norm_mul_coe_unitary]
      refine (norm_sub_le _ _).trans ?_
      rw [e₂]
      have h₁ := hpath W hW y Γ (hlen.trans hDR)
      have h₂ := hpath W₀ hW₀ y Γ (hlen.trans hDR)
      have h₃ := mul_le_mul_of_nonneg_right hlen hδ0
      linarith
    have hPρ (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :
        ‖P Γ - 1‖ < ρc := by
      refine (hPb n hn Γ hΓ).trans_lt ?_
      have := mul_le_mul_of_nonneg_right hDR hδ0
      linarith
    have hfac (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :=
      coe_pathHolonomy_gaugeTransform_mul_inv (e := (Pi.single · 1)) V₀ (expField W) α y Γ
        (hlog _ (hPρ n hn Γ hΓ)).1
    have hρ : relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V y =
        contourAverage F L fun _ Γ ↦ localLog ℂ A (exp (-α y) * exp (localLog ℂ A (P Γ)) *
          exp ((u Γ : A) * α (pathEnd (Pi.single · 1) y Γ) * ((u Γ)⁻¹ : unitary A))) :=
      contourAverage_congr fun n hn Γ hΓ ↦ congrArg (localLog ℂ A) (hfac n hn Γ hΓ)
    obtain ⟨hball, hexp', hbound⟩ := HN F hF (α y) (fun _ Γ ↦ localLog ℂ A (P Γ))
      (fun _ Γ ↦ (u Γ : A) * α (pathEnd (Pi.single · 1) y Γ) * ((u Γ)⁻¹ : unitary A))
      (k * δ) s (by positivity) (by nlinarith) hs0 (by nlinarith) (hα y) fun n hn Γ hΓ ↦ by
        refine ⟨((hlog _ (hPρ n hn Γ hΓ)).2.1).trans ?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left (hPb n hn Γ hΓ) hCc
          rw [hk]; linarith
        · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
          exact hα _
    rw [hρ]
    refine ⟨fun n hn Γ hΓ ↦ ?_, hexp', hbound⟩
    rw [hfac n hn Γ hΓ]
    exact han₁ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hball n hn Γ hΓ)
  -- the new gauge
  have hE (z : ι → ZMod M) : expUnit (localLog ℂ A (exp (α (torusBlockCenter L M z)) *
      exp (relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V
        (torusBlockCenter L M z)))) = expUnit (α (torusBlockCenter L M z)) *
      expUnit (relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V
        (torusBlockCenter L M z)) :=
    Units.ext (by rw [Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit, (key z).2.1])
  have hWτ (l : LatticeLink (ι → ZMod (L * M)) ι) : ‖W l‖ ≤ τ₁ := (hW l).trans (hδτ.trans hτ₁')
  refine ⟨⟨fun z ↦ localLog ℂ A (exp (α (torusBlockCenter L M z)) *
    exp (relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V
      (torusBlockCenter L M z))), fun z ↦ (key z).2.2, ?_⟩, fun c t ht ↦ ?_,
    fun z n hn Γ hΓ ↦ (key z).1 n hn Γ hΓ⟩
  · funext c
    have hy : torusBlockCenter L M c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
        torusBlockCenter L M (c.target (Pi.single · 1)) :=
      (torusBlockCenter_add_single c.site c.dir).symm
    have hc := hcov c
    simp only [inv_inv] at hc
    rw [H₁ M W hWτ c, hy] at hc
    have hst : stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) V c =
        expUnit (-relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V
          (torusBlockCenter L M c.site)) *
        unitBlockAverage (Pi.single · 1) L V (torusBlockCenter L M c.site) c.dir *
        expUnit (relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀) V
          (torusBlockCenter L M (c.target (Pi.single · 1)))) := rfl
    rw [hst, hc, gaugeTransform_apply, inv_inv, hE, hE, expUnit_neg, mul_inv_rev]
    simp only [mul_assoc]
  · obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have hl := hloopW (torusBlockCenter L M c.site) c.dir t ht
    have e : ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1 =
        exp (-α (torusBlockCenter L M c.site)) * (((pathHolonomy (Pi.single · 1) (expField W)
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1) *
          exp (α (torusBlockCenter L M c.site)) := by
      have h1 : exp (-α (torusBlockCenter L M c.site)) * exp (α (torusBlockCenter L M c.site)) =
          1 := by
        simpa using NormedSpace.exp_mul_exp_neg (-α (torusBlockCenter L M c.site))
      rw [hVdef, pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ']
      simp only [Units.val_mul, inv_inv, coe_expUnit_inv, coe_expUnit]
      rw [mul_sub, sub_mul, mul_one, h1]
    refine hana _ ?_
    rw [Metric.mem_ball, dist_eq_norm, e]
    refine (norm_mul_le _ _).trans_lt ?_
    have h₁ := norm_mul_le (exp (-α (torusBlockCenter L M c.site)))
      (((pathHolonomy (Pi.single · 1) (expField W) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1)
    have h₂ := (hexp (torusBlockCenter L M c.site)).1
    have h₃ := (hexp (torusBlockCenter L M c.site)).2
    have h₄ := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (norm_nonneg
      (((pathHolonomy (Pi.single · 1) (expField W) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1))) (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [norm_nonneg (((pathHolonomy (Pi.single · 1) (expField W)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1)]

end Step

/-! ### Holomorphy of one step at a point of the ball -/

section StepAnalytic

variable [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The new average of a holomorphic family is holomorphic at a point** where `log` is analytic
at every loop of the block average and every relative contour variable read by the step (the
background need not be the field at the point; `analyticAt_coe_stepNewAverageUnits` is the case
of the background). -/
theorem analyticAt_coe_stepNewAverageUnits_of_analyticAt_localLog
    {V₀ : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {G : P → LatticeLink (ι → ZMod (L * M)) ι → Aˣ}
    {p₀ : P} (hG : ∀ l, AnalyticAt ℂ (fun p ↦ (G p l : A)) p₀) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, AnalyticAt ℂ (localLog ℂ A)
      ((pathHolonomy (Pi.single · 1) (G p₀) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A))
    (hrel : ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (localLog ℂ A)
      ((pathHolonomy (Pi.single · 1) (G p₀) (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A)) :
    AnalyticAt ℂ (fun p ↦ (stepNewAverageUnits F L M V₀ (G p) c : A)) p₀ := by
  have hrel' (z : ι → ZMod M) : AnalyticAt ℂ (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L
      V₀ (G p) (torusBlockCenter L M z)) p₀ := by
    simp only [relativeLogAverageUnits, contourAverage]
    refine Finset.analyticAt_fun_sum _ fun n hn ↦ AnalyticAt.fun_const_smul
      (Finset.analyticAt_fun_sum _ fun Γ hΓ ↦ AnalyticAt.fun_const_smul ?_)
    refine (hrel z n hn Γ hΓ).comp_of_eq ?_ rfl
    simp only [Units.val_mul]
    exact (analyticAt_coe_pathHolonomy_units _ hG _ _).mul analyticAt_const
  have hM : AnalyticAt ℂ (fun p ↦ (unitBlockAverage (Pi.single · 1) L (G p)
      (torusBlockCenter L M c.site) c.dir : A)) p₀ := by
    simp only [unitBlockAverage, Units.val_mul, coe_expUnit]
    refine AnalyticAt.mul ?_ (analyticAt_coe_pathHolonomy_units _ hG _ _)
    refine AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) ?_
    refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
    exact (hloops t ht).comp_of_eq (analyticAt_coe_pathHolonomy_units _ hG _ _) rfl
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit]
  exact ((AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel' _).neg).mul hM).mul
    (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel' _))

end StepAnalytic

/-! ### Along the tower -/

section Tower

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The new averages of a small field along the tower are gauge transforms of its root averages,
uniformly in the volume and the depth, from a level `i` on** (CMP 98 (89)–(91), (120)–(122)):
there are `τ > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only, such that for every choice of
contours, every tower, every level `i ≤ K` and every fine spacing `η` with `L^{K-i} η ≤ 1`: if the
background is `exp (i W₀ K)`, the fields `W₀ j`, `W_j` of the levels `i ≤ j ≤ K` are the
constraints of the next level (`coarseLogC`) with links at most `L^{K-j} η t`, `t ≤ τ`, then at
every level `i ≤ j ≤ K` the background tower is `exp (i W₀ j)`, the new average of `exp (i W_K)`
is the gauge transform by `exp (-α_j)` of `exp (i W_j)` with `‖α_j‖ ≤ C L^{K-j} η t`, and for
every holomorphic family `G` of fields in the units with `G(Z₁) = exp (i W_K)` the new averages
of `G` are holomorphic at `Z₁`. The levels below `i` are not read (the new averages of level `j`
are computed from the levels `j' ≥ j`). -/
theorem exists_towerNewAverageUnits_gaugeTransform_level (hL : 2 ≤ L) :
    ∃ τ > 0, ∃ C ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (i : ℕ) (η t : ℝ), 0 ≤ η → (L : ℝ) ^ (K - i) * η ≤ 1 → 0 ≤ t →
    t ≤ τ → ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (W₀ W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A),
      Unitary.toUnits ∘ U = expField (W₀ K) →
      (∀ j, i ≤ j → j < K → W₀ j = coarseLogC L (towerSize L N j) (W₀ (j + 1))) →
      (∀ j, i ≤ j → j < K → W j = coarseLogC L (towerSize L N j) (W (j + 1))) →
      (∀ j, i ≤ j → j ≤ K → ∀ l, ‖W₀ j l‖ ≤ (L : ℝ) ^ (K - j) * η * t) →
      (∀ j, i ≤ j → j ≤ K → ∀ l, ‖W j l‖ ≤ (L : ℝ) ^ (K - j) * η * t) →
      ∀ (G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
        (Z₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ l, AnalyticAt ℂ (fun Z ↦ (G Z l : A)) Z₁) → G Z₁ = expField (W K) →
      ∀ j, i ≤ j → j ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U j = expField (W₀ j) ∧
        (∃ α : (ι → ZMod (towerSize L N j)) → A,
          (∀ z, ‖α z‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * t) ∧
          towerNewAverageUnits F U (expField (W K)) j =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (fun z ↦ (expUnit (α z))⁻¹) (expField (W j))) ∧
        ∀ l, AnalyticAt ℂ (fun Z ↦ (towerNewAverageUnits F U (G Z) j l : A)) Z₁ := by
  obtain ⟨τB, hτB, HB⟩ := exists_toUnits_levelFieldN_eq (ι := ι) A L
  obtain ⟨τS, hτS, k, hk, CS, hCS, HS⟩ := exists_stepNewAverageUnits_gaugeTransform (ι := ι) A L
  set τ : ℝ := min τB (min (τS / (k + 1)) (1 / (CS * (2 * k + 1) ^ 2 + 1))) with hτ
  have hτ0 : 0 < τ := lt_min hτB (lt_min (by positivity) (by positivity))
  have hτB' : τ ≤ τB := by rw [hτ]; exact min_le_left _ _
  have hτS' : (k + 1) * τ ≤ τS := by
    have h : τ ≤ τS / (k + 1) := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hτC : CS * (2 * k + 1) ^ 2 * τ ≤ 1 := by
    have h : τ ≤ 1 / (CS * (2 * k + 1) ^ 2 + 1) := by
      rw [hτ]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨τ, hτ0, k + 1, by positivity, fun F hF N K _ i η t hη hσ ht0 htτ U W₀ W hU hW₀ hW
    hb₀ hb G Z₁ hG hGZ j hij hj ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσj (j : ℕ) (hij : i ≤ j) : (L : ℝ) ^ (K - j) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - j ≤ K - i)) hη).trans hσ
  have hBG := HB N K U W₀ hU i hW₀ fun j hij hj l ↦ (hb₀ j hij hj l).trans (by
    have := mul_le_mul (hσj j hij) htτ ht0 zero_le_one
    linarith)
  refine ⟨hBG j hij hj, ?_⟩
  revert hij
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    have h1 : (fun z : ι → ZMod (towerSize L N K) ↦
        (expUnit ((0 : (ι → ZMod (towerSize L N K)) → A) z))⁻¹) = 1 :=
      funext fun z ↦ by
        rw [Pi.zero_apply, Pi.one_apply, inv_eq_one]
        exact Units.ext (by rw [coe_expUnit, NormedSpace.exp_zero, Units.val_one])
    refine ⟨⟨0, fun z ↦ by rw [Pi.zero_apply, norm_zero]; positivity, ?_⟩, fun l ↦ ?_⟩
    · rw [towerNewAverageUnits_self, h1, gaugeTransform_one]
    · simp only [towerNewAverageUnits_self]
      exact hG l
  | of_succ j hjK ih =>
    intro hij
    obtain ⟨⟨α, hα, hdec⟩, han⟩ := ih (by omega)
    set σ' : ℝ := (L : ℝ) ^ (K - (j + 1)) * η with hσ'
    have hσ'0 : 0 ≤ σ' := by positivity
    have hσ'1 : σ' ≤ 1 := hσj (j + 1) (by omega)
    have hσL : (L : ℝ) ^ (K - j) * η = L * σ' := by
      rw [hσ', show K - j = (K - (j + 1)) + 1 by omega, pow_succ]
      ring
    have hδ : σ' * t ≤ t := mul_le_of_le_one_left ht0 hσ'1
    obtain ⟨⟨α', hα', hdec'⟩, hloops, hrel⟩ := HS F hF (towerSize L N j)
      (levelFieldN A L N K U (j + 1)) (W₀ (j + 1)) (W (j + 1)) α (σ' * t) ((k + 1) * (σ' * t))
      (by positivity) (by nlinarith) (by positivity) (by nlinarith) (hBG (j + 1) (by omega) hjK)
      (fun l ↦ (hb₀ (j + 1) (by omega) hjK l).trans (le_of_eq (by rw [hσ'])))
      (fun l ↦ (hb (j + 1) (by omega) hjK l).trans (le_of_eq (by rw [hσ'])))
      (fun z ↦ (hα z).trans (le_of_eq (by rw [mul_assoc])))
    have hV : towerNewAverageUnits F U (G Z₁) (j + 1) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun z ↦ (expUnit (α z))⁻¹) (expField (W (j + 1))) := by
      rw [hGZ]; exact hdec
    refine ⟨⟨α', fun z ↦ (hα' z).trans ?_, ?_⟩, fun l ↦ ?_⟩
    · rw [hσL]
      set x : ℝ := σ' * t with hx
      have hx0 : 0 ≤ x := by positivity
      have hxt : x ≤ t := hδ
      have e : k * x + (k + 1) * x + CS * (k * x + (k + 1) * x) ^ 2 =
          (2 * k + 1) * x + CS * (2 * k + 1) ^ 2 * x * x := by ring
      rw [e]
      have h1 : CS * (2 * k + 1) ^ 2 * x * x ≤ x := by
        have h₁ := mul_le_mul_of_nonneg_left hxt
          (show (0 : ℝ) ≤ CS * (2 * k + 1) ^ 2 by positivity)
        have h₂ : CS * (2 * k + 1) ^ 2 * t ≤ 1 :=
          (mul_le_mul_of_nonneg_left htτ (by positivity)).trans hτC
        have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hx0
        linarith
      have h2 : (k + 1) * (L * σ') * t = L * ((k + 1) * x) := by rw [hx]; ring
      rw [h2]
      have h3 : 2 * ((k + 1) * x) ≤ L * ((k + 1) * x) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
      linarith
    · exact (towerNewAverageUnits_of_lt F U _ hjK).trans
        ((congrArg (stepNewAverageUnits F L (towerSize L N j)
          (Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))) hdec).trans
          (hdec'.trans (congrArg (fun W' ↦ gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (fun z ↦ (expUnit (α' z))⁻¹) (expField W'))
              (hW j hij hjK).symm)))
    · simp only [towerNewAverageUnits_of_lt F U _ hjK]
      refine analyticAt_coe_stepNewAverageUnits_of_analyticAt_localLog F L (towerSize L N j)
        (G := fun Z ↦ towerNewAverageUnits F U (G Z) (j + 1)) han l (fun t ht ↦ ?_)
        fun z n hn Γ hΓ ↦ ?_
      · rw [hV]; exact hloops l t ht
      · rw [hV]; exact hrel z n hn Γ hΓ

variable (A L) in
/-- **The new averages of a small field along the tower are gauge transforms of its root averages,
uniformly in the volume and the depth** (CMP 98 (89)–(91), (120)–(122)): the case `i = 0` of
`exists_towerNewAverageUnits_gaugeTransform_level`, every level `j ≤ K` under `L^K η ≤ 1`. -/
theorem exists_towerNewAverageUnits_gaugeTransform (hL : 2 ≤ L) :
    ∃ τ > 0, ∃ C ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η t : ℝ), 0 ≤ η → (L : ℝ) ^ K * η ≤ 1 → 0 ≤ t → t ≤ τ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (W₀ W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A),
      Unitary.toUnits ∘ U = expField (W₀ K) →
      (∀ j < K, W₀ j = coarseLogC L (towerSize L N j) (W₀ (j + 1))) →
      (∀ j < K, W j = coarseLogC L (towerSize L N j) (W (j + 1))) →
      (∀ j ≤ K, ∀ l, ‖W₀ j l‖ ≤ (L : ℝ) ^ (K - j) * η * t) →
      (∀ j ≤ K, ∀ l, ‖W j l‖ ≤ (L : ℝ) ^ (K - j) * η * t) →
      ∀ (G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
        (Z₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ l, AnalyticAt ℂ (fun Z ↦ (G Z l : A)) Z₁) → G Z₁ = expField (W K) →
      ∀ j ≤ K, Unitary.toUnits ∘ levelFieldN A L N K U j = expField (W₀ j) ∧
        (∃ α : (ι → ZMod (towerSize L N j)) → A,
          (∀ z, ‖α z‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * t) ∧
          towerNewAverageUnits F U (expField (W K)) j =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (fun z ↦ (expUnit (α z))⁻¹) (expField (W j))) ∧
        ∀ l, AnalyticAt ℂ (fun Z ↦ (towerNewAverageUnits F U (G Z) j l : A)) Z₁ := by
  obtain ⟨τ, hτ, C, hC, H⟩ := exists_towerNewAverageUnits_gaugeTransform_level (ι := ι) A L hL
  refine ⟨τ, hτ, C, hC, fun F hF N K _ η t hη hσ ht0 htτ U W₀ W hU hW₀ hW hb₀ hb G Z₁ hG hGZ j
    hj ↦ H F hF N K 0 η t hη (by rwa [Nat.sub_zero]) ht0 htτ U W₀ W hU (fun j _ ↦ hW₀ j)
      (fun j _ ↦ hW j) (fun j _ ↦ hb₀ j) (fun j _ ↦ hb j) G Z₁ hG hGZ j (Nat.zero_le j) hj⟩

end Tower

/-! ### The continued chart on the curl-aware ball -/

section LevelsN

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ}

variable (A L N K) in
/-- **The averages of a field at the levels of the tower, indexed by natural numbers**: `levelLogC`
at the level `j ≤ K`, `0` above `K` (as `levelFieldN` for `levelField`). -/
noncomputable def levelLogCN (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N j)) ι → A :=
  if h : j < K + 1 then levelLogC A L N K Z ⟨j, h⟩ else 0

@[simp]
theorem levelLogCN_self (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    levelLogCN A L N K Z K = Z := by
  rw [levelLogCN, dite_eq_left (Nat.lt_succ_self K)]
  exact levelLogC_last K Z

/-- Each level is the constraint (`coarseLogC`) of the next. -/
theorem levelLogCN_of_lt (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {j : ℕ}
    (hj : j < K) :
    levelLogCN A L N K Z j = coarseLogC L (towerSize L N j) (levelLogCN A L N K Z (j + 1)) := by
  rw [levelLogCN, levelLogCN, dite_eq_left (by omega), dite_eq_left (by omega)]
  exact levelLogC_castSucc K Z ⟨j, hj⟩

end LevelsN

section Uniform

/-- `‖e^{a} e^{b} e^{c} e^{d} - 1‖ ≤ e^{‖a‖ + ‖b‖ + ‖c‖ + ‖d‖} - 1`. -/
theorem norm_exp_mul_exp_mul_exp_mul_exp_sub_one_le (a b c d : A) :
    ‖exp a * exp b * exp c * exp d - 1‖ ≤ Real.exp (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) - 1 := by
  refine (norm_mul_sub_one_le _ _).trans ?_
  have h₁ := norm_exp_mul_exp_mul_exp_sub_one_le a b c
  have h₂ := norm_exp_sub_one_le d
  have := mul_le_mul (show 1 + ‖exp a * exp b * exp c - 1‖ ≤ Real.exp (‖a‖ + ‖b‖ + ‖c‖) by
    linarith) (show 1 + ‖exp d - 1‖ ≤ Real.exp ‖d‖ by linarith) (by positivity) (by positivity)
  rw [Real.exp_add (‖a‖ + ‖b‖ + ‖c‖)]
  linarith

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The averages of a level on the curl-aware ball, uniformly in the depth** (CMP 98
Proposition 4 at every level of the whole torus; W118's `exists_norm_regionLevelLogC_apply_le` on
the region of all sites): there are `r > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only, such
that for a field with links at most `η s` and curls at most `η² s`, `s ≤ r`, the links of every
level `j ≤ K` with `L^{K-j} η ≤ 1` are at most `L^{K-j} η C s`. -/
theorem exists_norm_levelLogCN_le_level (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (K : ℕ) (η : ℝ), 0 < η →
    ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖X l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) X p‖ ≤ η ^ 2 * s) →
      ∀ j ≤ K, (L : ℝ) ^ (K - j) * η ≤ 1 → ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ‖levelLogCN A L N K X j l‖ ≤ (L : ℝ) ^ (K - j) * η * (C * s) := by
  obtain ⟨rS, hrS, CS, hCS, hS⟩ := exists_norm_regionLevelLogC_apply_le (ι := ι) A L hL
  refine ⟨rS, hrS, CS, hCS, fun N _ hN K η hη X s hs hsr hXl hXc j hj hσj l ↦ ?_⟩
  have hR : ∀ j', ((⟨j, Nat.lt_succ_of_le hj⟩ : Fin (K + 1)) : ℕ) ≤ j' → j' < K →
      ∀ x ∈ (Set.univ : Set (ι → ZMod (towerSize L N j'))),
      ∀ y : ι → ZMod (towerSize L N (j' + 1)),
      torusDist y (torusBlockCenter L (towerSize L N j') x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ (Set.univ : Set (ι → ZMod (towerSize L N (j' + 1)))) :=
    fun _ _ _ _ _ _ _ ↦ Set.mem_univ _
  have h := (hS N (fun j' ↦ (Set.univ : Set (ι → ZMod (towerSize L N j')))) hN K
    ⟨j, Nat.lt_succ_of_le hj⟩ Set.univ_nonempty hR η hη hσj X s hs hsr (fun l _ ↦ hXl l)
    (fun p _ ↦ hXc p)).2 l (Set.mem_univ _)
  rw [regionLevelLogC_apply_of_mem (fun j' ↦ (Set.univ : Set (ι → ZMod (towerSize L N j')))) K
    ⟨j, Nat.lt_succ_of_le hj⟩ hR X l (Set.mem_univ _)] at h
  rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
  refine h.trans (le_of_eq ?_)
  ring

variable (A L) in
/-- **The averages of every level on the curl-aware ball, uniformly in the depth**: the case
`L^K η ≤ 1` of `exists_norm_levelLogCN_le_level`, every level `j ≤ K`. -/
theorem exists_norm_levelLogCN_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖X l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) X p‖ ≤ η ^ 2 * s) →
      ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ‖levelLogCN A L N K X j l‖ ≤ (L : ℝ) ^ (K - j) * η * (C * s) := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_norm_levelLogCN_le_level (ι := ι) A L hL
  refine ⟨r, hr, C, hC, fun N _ hN K η hη hσ X s hs hsr hXl hXc j hj ↦
    H N hN K η hη X s hs hsr hXl hXc j hj ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ

omit [NeZero L] in
/-- **The loops of a small background tower, from a level `i` on**: if the averaged field of every
level `i ≤ j ≤ K` of `U` is `exp (i W₀ j)` with links at most `δ`, the loops read by the levels
`i ≤ j < K` (those of the level `j + 1`) are within `e^{R δ} - 1` of `1`, `R = 2 d L + 2 L`. At
`i = 0` this is `TowerLoopsNear A L N K ρ U`. -/
theorem norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq {N K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (W₀ : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A) {δ ρ : ℝ} (hδ : 0 ≤ δ)
    {i : ℕ} (hU : ∀ j, i ≤ j → j ≤ K →
      Unitary.toUnits ∘ levelFieldN A L N K U j = expField (W₀ j))
    (hb : ∀ j, i ≤ j → j ≤ K → ∀ l, ‖W₀ j l‖ ≤ δ)
    (hρ : Real.exp ((2 * Fintype.card ι * L + 2 * L) * δ) - 1 < ρ) :
    ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
  intro j hij hj c t ht
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have e₀ : pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))
      (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
      pathHolonomy (Pi.single · 1) (expField (W₀ (j + 1)))
        (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :=
    pathHolonomy_congr fun l _ ↦ congrFun (hU (j + 1) (by omega) hj) l
  have e := (coe_pathHolonomy_toUnits (Pi.single · 1) (levelFieldN A L N K U (j + 1))
    (torusBlockCenter L (towerSize L N j) c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2)).symm.trans (congrArg Units.val e₀)
  refine (congrArg (fun a : A ↦ ‖a - 1‖) e).trans_lt ?_
  refine (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) _ _ _
    fun l ↦ hb (j + 1) (by omega) hj l).trans_lt (lt_of_le_of_lt ?_ hρ)
  have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
      2 * Fintype.card ι * L + 2 * L := by
    exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
  have := mul_le_mul_of_nonneg_right hlen hδ
  linarith [Real.exp_le_exp.2 this]

omit [NeZero L] in
/-- **The new averages of the background are its averages, from a level `i` on**: if the loops
read by the levels `i ≤ j < K` are within a ball `ρ` on which `log` is `i` times the argument,
the new average of level `j ≥ i` of `U` itself is `Ū^{K-j}(U)` (the relative contour variables
are `1`, so every normaliser is `1`). The levels below `i` are not read. -/
theorem towerNewAverageUnits_toUnits_of_loops (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {N K : ℕ} [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (hρ : 0 < ρ) (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {i : ℕ}
    (hloops : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    ∀ j, i ≤ j → j ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) j =
      Unitary.toUnits ∘ levelFieldN A L N K U j := by
  intro j hij hj
  revert hij
  induction hj using Nat.decreasingInduction with
  | self => intro _; rw [towerNewAverageUnits_self, levelFieldN_self]
  | of_succ j hjK ih =>
    intro hij
    rw [towerNewAverageUnits_of_lt F U _ hjK, ih (by omega)]
    funext c
    refine Units.ext ((coe_stepNewAverageUnits_toUnits F L (towerSize L N j) harg
      (levelFieldN A L N K U (j + 1)) (levelFieldN A L N K U (j + 1)) c
      (fun t ht ↦ hloops j hij hjK c t ht) (fun z n _ Γ _ ↦ by simp [hρ])).trans ?_)
    rw [Function.comp_apply, Unitary.val_toUnits_apply, levelFieldN_succ U hjK]
    exact congrArg (fun f ↦ ((f c : unitary A) : A))
      (stepNewAverage_self F L (towerSize L N j) (levelFieldN A L N K U (j + 1)))

omit [NeZero L] in
/-- **The continued chart vanishes at `0`, from a level `i` on**: under the loop hypothesis of
`towerNewAverageUnits_toUnits_of_loops` for the levels `i ≤ j < K`, `towerNewCoordC F U i 0 = 0`
(level-local form of the first clause of `exists_towerNewCoordC`). -/
theorem towerNewCoordC_zero_of_loops (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {N K : ℕ} [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (hρ : 0 < ρ) (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {i : ℕ} (hi : i ≤ K)
    (hloops : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    towerNewCoordC F U i 0 = 0 := by
  have h0 : towerNewAverageUnits F U (expField 0 * (Unitary.toUnits ∘ U)) i =
      Unitary.toUnits ∘ levelFieldN A L N K U i := by
    rw [expField_zero, one_mul]
    exact towerNewAverageUnits_toUnits_of_loops F U hρ harg hloops i le_rfl hi
  funext c
  have hone : (towerNewAverageUnits F U (expField 0 * (Unitary.toUnits ∘ U)) i c : A) *
      (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) = 1 := by
    rw [h0, Function.comp_apply, Unitary.val_toUnits_apply, ← Submonoid.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one]
  simp only [towerNewCoordC, hone, (localLog_spec ℂ A).2.1, smul_zero, neg_zero, Pi.zero_apply]

variable (A L) in
/-- **The continued source chart on a ball uniform in the volume, the depth and the background,
at a level** (rs103 §9 (1); CMP 98 (89)–(91), (120)–(122), Propositions 4 and 7; CMP 99 (1985),
389, (3.13)): there are `r > 0` and `M`, depending on `d`, `L ≥ 2` and `A` only, such that for
every choice of contours, every volume with `2 (R + 1) ≤ L N` (`R = coarsePlaquetteRadius`),
every depth `K`, every level `i ≤ K` and every fine spacing `η` with `L^{K-i} η ≤ 1`, at every
Hermitian background `Z₀` of the curl-aware ball of radius `r` (`U = exp (i Z₀)`) and every
complex field `Z` of that ball, the continuation `towerNewCoordC` of `Q_{K-i}(U, ·)` vanishes at
`0`, is holomorphic at `Z` and its links are at most `L^{K-i} η M`. Only the levels `j ≥ i` are
read, so only `L^{K-i} η ≤ 1` is needed (the coarser levels may be large): this is the form to
which the chart of a retained row on the layered (multiscale) ball of a domain sequence reduces,
after a cut-off to the cone of the row (the layers there are at most one apart).

NOT the source statement: the backgrounds are the curl-aware ball `exp (i Z₀)` of AVG-X (W118's
`exists_relativeIterCoarseLogC_curlBall`), not every background with small plaquettes; the
volume bound `2 (R + 1) ≤ L N` is that of the carrier's Proposition 1 along the tower. -/
theorem exists_towerNewCoordC_curlBall_level [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ i ≤ K, (L : ℝ) ^ (K - i) * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη), ‖Z‖ ≤ r →
        towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i 0 = 0 ∧
        AnalyticAt ℂ (towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i)
          (ScaledSup.toFun Z) ∧
        ∀ c, ‖towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (ScaledSup.toFun Z) c‖ ≤
          (L : ℝ) ^ (K - i) * η * M := by
  obtain ⟨ρC, hρC, CC, hCC, hcb⟩ := exists_curlBall_mulChart (ι := ι) A
  obtain ⟨ρB, hρB, CB, hCB, ρB₁, hρB₁, hanB, hmc⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨rS, hrS, CS, hCS, hS⟩ := exists_norm_levelLogCN_le_level (ι := ι) A L hL
  obtain ⟨τT, hτT, CT, hCT, hT⟩ :=
    exists_towerNewAverageUnits_gaugeTransform_level (ι := ι) A L hL
  obtain ⟨ρa, hρa, hana, hlog⟩ := exists_ball_localLog A
  obtain ⟨r', hr', -, harg⟩ := exists_ball_localLog_unitary A
  set Rl : ℝ := 2 * Fintype.card ι * L + 2 * L with hRl
  obtain ⟨x₀, hx₀, hx₀r⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp (Rl * ((3 * CS + 1) * x)) - 1) (by fun_prop) (by simp) hr'
  set B : ℝ := (CT + 1) * (3 * CS + 1) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  set r₀ : ℝ := min (min (min ρC ρB) (min (1 / (4 * CC + 1)) (rS / 3)))
    (min (τT / (3 * CS + 1)) (min (ρa / (8 * B)) (1 / (4 * B)))) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min (lt_min hρC hρB) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set r : ℝ := min x₀ r₀ with hr
  have hr0 : 0 < r := lt_min hx₀ hr₀0
  have hrx : r ≤ x₀ := min_le_left _ _
  have hrr₀ : r ≤ r₀ := min_le_right _ _
  have hrC : r ≤ ρC := hrr₀.trans (by
    rw [hr₀]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrB : r ≤ ρB := hrr₀.trans (by
    rw [hr₀]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrCC : (4 * CC + 1) * r ≤ 1 := by
    have h : r ≤ 1 / (4 * CC + 1) := hrr₀.trans (by
      rw [hr₀]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrS' : 3 * r ≤ rS := by
    have h : r ≤ rS / 3 := hrr₀.trans (by
      rw [hr₀]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hrT : (3 * CS + 1) * r ≤ τT := by
    have h : r ≤ τT / (3 * CS + 1) := hrr₀.trans (by
      rw [hr₀]; exact (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hra : 8 * B * r ≤ ρa := by
    have h : r ≤ ρa / (8 * B) := hrr₀.trans (by
      rw [hr₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hr2 : 4 * B * r ≤ 1 := by
    have h : r ≤ 1 / (4 * B) := hrr₀.trans (by
      rw [hr₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set t : ℝ := CS * (3 * r) with ht
  have ht0 : 0 ≤ t := by positivity
  have htr : t ≤ (3 * CS + 1) * r := by rw [ht]; linarith
  have htT : t ≤ τT := htr.trans hrT
  set M : ℝ := 2 / ρa * (2 * (2 * (CT + 1) * t)) with hM
  refine ⟨r, hr0, M, by positivity, fun F hF N K _ η hη hN i hi hσ Z₀ hZ₀ hZ₀r Z hZr ↦ ?_⟩
  obtain ⟨-, hY⟩ := hcb (towerSize L N K) η hη
    ((le_mul_of_one_le_left hη.le (one_le_pow₀ (by exact_mod_cast NeZero.one_le))).trans hσ)
    Z₀ Z r r hZ₀r hZr hrC hrC
  obtain ⟨hZ₀l, hZ₀c⟩ := (CurlNorm.norm_le_iff hr0.le).1 hZ₀r
  obtain ⟨hZl, -⟩ := (CurlNorm.norm_le_iff hr0.le).1 hZr
  have hY3 : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)
      (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Z))‖ ≤ 3 * r := by
    refine hY.trans ?_
    have := mul_le_mul_of_nonneg_right (show 4 * CC * r ≤ 1 by linarith) hr0.le
    linarith
  obtain ⟨hYl, hYc⟩ := (CurlNorm.norm_le_iff (show (0 : ℝ) ≤ 3 * r by positivity)).1 hY3
  set Z₀f := ScaledSup.toFun Z₀ with hZ₀f
  set Zf := ScaledSup.toFun Z with hZf
  set Y := mulChart Z₀f Zf with hYdef
  set U := unitaryField Z₀f hZ₀ with hUdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)).trans hσ
  have hσj (j : ℕ) (hij : i ≤ j) : (L : ℝ) ^ (K - j) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - j ≤ K - i))
      hη.le).trans hσ
  have hYl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Y l‖ ≤ η * (3 * r) := by
    have h := hYl l
    rw [mul_comm]; exact h
  have hYc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * (3 * r) := by
    have h := hYc p
    rw [mul_comm]; exact h
  have hZ₀l' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Z₀f l‖ ≤ η * (3 * r) := by
    have h : ‖Z₀f l‖ ≤ r * η := hZ₀l l
    exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (show r ≤ 3 * r by linarith)
      hη.le) (mul_comm _ _))
  have hZ₀c' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) Z₀f p‖ ≤ η ^ 2 * (3 * r) := by
    have h : ‖curlC (Pi.single · 1) Z₀f p‖ ≤ r * η ^ 2 := hZ₀c p
    exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (show r ≤ 3 * r by linarith)
      (sq_nonneg η)) (mul_comm _ _))
  -- the levels, uniformly in the depth
  have hlev (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hXl : ∀ l, ‖X l‖ ≤ η * (3 * r)) (hXc : ∀ p, ‖curlC (Pi.single · 1) X p‖ ≤ η ^ 2 * (3 * r))
      (j : ℕ) (hij : i ≤ j) (hj : j ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖levelLogCN A L N K X j l‖ ≤ (L : ℝ) ^ (K - j) * η * t :=
    hS N hN K η hη X (3 * r) (by positivity) hrS' hXl hXc j hj (hσj j hij) l
  have hU' : Unitary.toUnits ∘ U = expField (levelLogCN A L N K Z₀f K) := by
    rw [levelLogCN_self]; exact toUnits_comp_unitaryField Z₀f hZ₀
  have hGan (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : AnalyticAt ℂ
      (fun Z' ↦ ((expField Z' * (Unitary.toUnits ∘ U)) l : A)) Zf := by
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply]
    exact (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N K)) ι ↦ A) l).analyticAt Zf).fun_const_smul).mul
          analyticAt_const
  have hGZ : expField Zf * (Unitary.toUnits ∘ U) = expField (levelLogCN A L N K Y K) := by
    rw [levelLogCN_self]
    funext l
    refine Units.ext ?_
    have hZ₀B : ‖Z₀f l‖ ≤ ρB := (hZ₀l l).trans ((mul_le_of_le_one_right hr0.le hη1).trans hrB)
    have hZB : ‖Zf l‖ ≤ ρB := (hZl l).trans ((mul_le_of_le_one_right hr0.le hη1).trans hrB)
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply, hUdef, coe_unitaryField]
    exact ((hmc Z₀f Zf l hZ₀B hZB).2.1).symm
  have hTall := hT F hF N K i η t hη.le hσ ht0 htT U
    (levelLogCN A L N K Z₀f) (levelLogCN A L N K Y) hU' (fun j _ hj ↦ levelLogCN_of_lt Z₀f hj)
    (fun j _ hj ↦ levelLogCN_of_lt Y hj) (hlev Z₀f hZ₀l' hZ₀c') (hlev Y hYl' hYc')
    (fun Z' ↦ expField Z' * (Unitary.toUnits ∘ U)) Zf hGan hGZ
  obtain ⟨hbg, ⟨α, hα, hdec⟩, han⟩ := hTall i le_rfl hi
  have hzero : towerNewCoordC F U i 0 = 0 := by
    refine towerNewCoordC_zero_of_loops F U hr' harg hi
      (norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq U (levelLogCN A L N K Z₀f) ht0
        (fun j hij hj ↦ (hTall j hij hj).1)
        (fun j hij hj l ↦ (hlev Z₀f hZ₀l' hZ₀c' j hij hj l).trans
          (mul_le_of_le_one_left ht0 (hσj j hij))) ?_)
    refine lt_of_le_of_lt ?_ hx₀r
    have h₁ : t ≤ (3 * CS + 1) * x₀ := htr.trans (mul_le_mul_of_nonneg_left hrx (by positivity))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ Rl by positivity)
    rw [← hRl]
    linarith [Real.exp_le_exp.2 h₂]
  -- the value of the chart
  have hval (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      (towerNewAverageUnits F U (expField Zf * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      exp (-α c.site) * exp (I • levelLogCN A L N K Y i c) *
        exp (α (c.target (Pi.single · 1))) * exp (-(I • levelLogCN A L N K Z₀f i c)) := by
    have e : (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
        (((expField (levelLogCN A L N K Z₀f i) c)⁻¹ : Aˣ) : A) :=
      (Unitary.val_inv_toUnits_apply _).symm.trans
        (congrArg (fun u : Aˣ ↦ ((u⁻¹ : Aˣ) : A)) (congrFun hbg c))
    rw [e, hGZ, hdec, gaugeTransform_apply, inv_inv]
    simp only [Units.val_mul, coe_expUnit_inv, coe_expUnit, coe_expField, coe_expField_inv]
  have hσi0 : 0 ≤ (L : ℝ) ^ (K - i) * η := by positivity
  have hI (a : A) : ‖I • a‖ = ‖a‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hSb (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ‖-α c.site‖ + ‖I • levelLogCN A L N K Y i c‖ + ‖α (c.target (Pi.single · 1))‖ +
        ‖-(I • levelLogCN A L N K Z₀f i c)‖ ≤ 2 * (CT + 1) * ((L : ℝ) ^ (K - i) * η) * t := by
    rw [norm_neg, norm_neg, hI, hI]
    have h₁ := hα c.site
    have h₂ := hα (c.target (Pi.single · 1))
    have h₃ := hlev Y hYl' hYc' i le_rfl hi c
    have h₄ := hlev Z₀f hZ₀l' hZ₀c' i le_rfl hi c
    linarith
  have hS1 (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      2 * (CT + 1) * ((L : ℝ) ^ (K - i) * η) * t ≤ 1 / 2 := by
    have h₁ : 2 * (CT + 1) * ((L : ℝ) ^ (K - i) * η) * t ≤ 2 * (CT + 1) * t := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσj i le_rfl)
        (show (0 : ℝ) ≤ 2 * (CT + 1) by positivity)) ht0
      linarith
    have h₂ : 2 * (CT + 1) * t ≤ 2 * B * r := by
      have := mul_le_mul_of_nonneg_left htr (show (0 : ℝ) ≤ 2 * (CT + 1) by positivity)
      rw [hB]; linarith
    linarith
  have hvb (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ‖(towerNewAverageUnits F U (expField Zf * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ ≤
          2 * (2 * (CT + 1) * ((L : ℝ) ^ (K - i) * η) * t) := by
    rw [hval]
    refine (norm_exp_mul_exp_mul_exp_mul_exp_sub_one_le _ _ _ _).trans ?_
    have h₁ := hSb c
    have h₂ := hS1 c
    refine (sub_le_sub_right (Real.exp_le_exp.2 h₁) 1).trans
      (Real.exp_sub_one_le_two_mul (by positivity) (by linarith))
  have hvρ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ‖(towerNewAverageUnits F U (expField Zf * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < ρa := by
    refine (hvb c).trans_lt ?_
    have h₁ : 2 * (CT + 1) * ((L : ℝ) ^ (K - i) * η) * t ≤ 2 * (CT + 1) * t := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσj i le_rfl)
        (show (0 : ℝ) ≤ 2 * (CT + 1) by positivity)) ht0
      linarith
    have h₂ : 2 * (CT + 1) * t ≤ 2 * B * r := by
      have := mul_le_mul_of_nonneg_left htr (show (0 : ℝ) ≤ 2 * (CT + 1) by positivity)
      rw [hB]; linarith
    have h₃ : 0 < B * r := by positivity
    linarith
  refine ⟨hzero, analyticAt_pi_iff.2 fun c ↦ ?_, fun c ↦ ?_⟩
  · simp only [towerNewCoordC]
    have hm : (towerNewAverageUnits F U (expField Zf * (Unitary.toUnits ∘ U)) i c : A) *
        (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) ∈ Metric.ball 1 ρa := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hvρ c
    exact ((hana _ hm).comp_of_eq ((han c).mul analyticAt_const) rfl).fun_const_smul.fun_neg
  · simp only [towerNewCoordC, norm_neg, hI]
    refine ((hlog _ (hvρ c)).2).trans ?_
    have h := mul_le_mul_of_nonneg_left (hvb c) (show (0 : ℝ) ≤ 2 / ρa by positivity)
    refine h.trans (le_of_eq ?_)
    rw [hM]
    ring

variable (A L) in
/-- **The continued source chart on a ball uniform in the volume, the depth and the background**
(rs103 §9 (1); CMP 98 (89)–(91), (120)–(122), Propositions 4 and 7; CMP 99 (1985), 389,
(3.13)): the case `L^K η ≤ 1` of `exists_towerNewCoordC_curlBall_level`, on every level `i ≤ K`.

NOT the source statement: the backgrounds are the curl-aware ball `exp (i Z₀)` of AVG-X (W118's
`exists_relativeIterCoarseLogC_curlBall`), not every background with small plaquettes; the
volume bound `2 (R + 1) ≤ L N` is that of the carrier's Proposition 1 along the tower. -/
theorem exists_towerNewCoordC_curlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ i ≤ K, ∀ Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη), ‖Z‖ ≤ r →
        towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i 0 = 0 ∧
        AnalyticAt ℂ (towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i)
          (ScaledSup.toFun Z) ∧
        ∀ c, ‖towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (ScaledSup.toFun Z) c‖ ≤
          (L : ℝ) ^ (K - i) * η * M := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_towerNewCoordC_curlBall_level (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r i hi Z hZr ↦
    H F hF N K η hη hN i hi ?_ Z₀ hZ₀ hZ₀r Z hZr⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le).trans hσ

variable (A L) in
/-- **The source chart as the `C` of the linearising change, with uniform radius and bound**
(rs103 (2.3), (2.5), §9 (1); CMP 109 §2 after (2.10); CMP 99 (1985), 75, (1.113)–(1.117)): with
`r`, `M` of `exists_towerNewCoordC_curlBall` (depending on `d`, `L ≥ 2`, `A` only), for every
choice of contours, volume, depth, fine spacing `η` with `L^K η ≤ 1`, Hermitian background `Z₀`
of the curl-aware ball of radius `r` and level `i ≤ K`, the normalised chart
`Φ(Z) = (L^{K-i} η)⁻¹ Q_{K-i}(U, Z)` (`towerNewCoordC`, on the curl-aware space of the fine
fields) is holomorphic on the ball of radius `r`, vanishes at `0` and is bounded by `M` there;
hence for every right inverse `h` of `Φ′(0)` with `‖h‖ ≤ η'` the linearising change `D` of
`exists_linearizingChange_of_fderiv` exists on the ball of radius
`min (r / 8) (1 / (4 (24 M / r²) η' + 1))` and straightens the chart: `Φ(B - h D(B)) = Φ′(0) B`,
`‖D(B)‖ ≤ 2 (24 M / r²) ‖B‖²`. The radius and the bound do not depend on the volume, the depth,
the background or the contours; this is the uniform form of
`exists_linearizingChange_towerNewCoordC` (whose `ρ`, `M` come from `AnalyticAt`).

NOT the source statement: the backgrounds of `exists_towerNewCoordC_curlBall` (curl-aware ball
of AVG-X), and the right inverse `h` and its bound `η'` are inputs (the source minimiser `H`,
rs103 §9 (2), is owed). The constants `8`, `24`, `4`, `2` are those of
`exists_linearizingChange_of_fderiv` (ours). -/
theorem exists_linearizingChange_towerNewCoordC_curlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ i ≤ K,
      ∀ (h : (LatticeLink (ι → ZMod (towerSize L N i)) ι → A) →L[ℂ]
          ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) (η' : ℝ),
        (∀ w, fderiv ℂ (fun Z ↦ ((((L : ℝ) ^ (K - i) * η)⁻¹ : ℝ) : ℂ) •
          towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (ScaledSup.toFun Z)) 0
            (h w) = w) → ‖h‖ ≤ η' →
        ∃ D : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →
            LatticeLink (ι → ZMod (towerSize L N i)) ι → A,
          AnalyticOnNhd ℂ D (Metric.ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)))) ∧
          ∀ B ∈ Metric.ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))),
            ((((L : ℝ) ^ (K - i) * η)⁻¹ : ℝ) : ℂ) •
                towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i
                  (ScaledSup.toFun (B - h (D B))) =
              fderiv ℂ (fun Z ↦ ((((L : ℝ) ^ (K - i) * η)⁻¹ : ℝ) : ℂ) •
                towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i
                  (ScaledSup.toFun Z)) 0 B ∧
            ‖D B‖ ≤ 2 * (24 * M / r ^ 2) * ‖B‖ ^ 2 := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_towerNewCoordC_curlBall (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r i hi h η' hh hη' ↦ ?_⟩
  have hσ0 : 0 < (L : ℝ) ^ (K - i) * η :=
    mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hη
  have hball (Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
      (hZ : Z ∈ Metric.ball 0 r) := H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r i hi Z
        (le_of_lt (by simpa using hZ))
  refine exists_linearizingChange_of_fderiv h hr (fun Z hZ ↦ ?_) (fun Z hZ ↦ ?_) ?_ hh hη'
  · have e : (⇑(ScaledSup.equiv (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) :
        ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) = fun Z' ↦ ScaledSup.toFun Z' :=
      funext fun _ ↦ rfl
    have h₂ := (ScaledSup.equiv (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)).analyticAt Z
    rw [e] at h₂
    have h₁ : AnalyticAt ℂ
        (fun Z' : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
          towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (ScaledSup.toFun Z')) Z :=
      (hball Z hZ).2.1.comp h₂
    exact h₁.fun_const_smul
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ0),
      inv_mul_le_iff₀ hσ0, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun c ↦ (hball Z hZ).2.2 c
  · simp only [ScaledSup.toFun_zero, (hball 0 (Metric.mem_ball_self hr)).1, smul_zero]

end Uniform

end LatticeGauge
