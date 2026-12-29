/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Decay
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog

/-!
# Volume-uniform local bounds for the background-field problem

The local inputs of the volume-uniform contraction for the background field
(`BackgroundField/Uniform.lean`), with constants depending on `d = #ι`, `L` and `A` only.

* **Transports near `1`**: for `‖Z(l)‖ ≤ r` on every link, `‖U(w) - 1‖ ≤ e^{|w| r} - 1` along a
  path `w` (`norm_pathHolonomy_expField_sub_one_le`, from `NormedSpace.norm_exp_sub_one_le` and
  `norm_mul_sub_one_le`); a path of length `|w|` from `x` stays within `|w|` of `x`
  (`torusDist_le_of_mem_pathLinks`).
* **The constraint on a uniform ball**: every component of `Z ↦ -i log M(exp (i Z))` is analytic
  and bounded by `1` on the ball of radius `R(d, L, A)` in the supremum norm
  (`exists_ball_coarseLogC`, from `NormedSpace.exists_norm_localLog_le`), and does not see the
  links farther than `2 d L + 2 L` from the centre of its block (`coarseLogC_add_single_of_lt`).
* **The Wilson action near a link**: the sum `f_l` of the Wilson terms of the plaquettes through
  `l` (`localWilson`, `plaquetteTerm`; at most `d² (d + 1)` plaquettes, `card_plaquettesAt_le`),
  analytic, each term bounded by `‖τ‖ (1 + e^{4 r})` (`norm_plaquetteTerm_le`); along `l` the
  action is `f_l`: `f′(Z) δ_l = f_l′(Z) δ_l` and `f″(W) h δ_l = f_l″(W) h δ_l`
  (`fderiv_wilsonActionC_comp_single`, `fderiv_fderiv_wilsonActionC_apply_comp_single`, from
  `fderiv_comp_single_eq_zero`).
-/

@[expose] public section

open Complex Filter Topology NormedSpace Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Transports of exponential fields near `1` -/

section Transport

variable {X : Type*} [AddCommGroup X] (e : ι → X)

theorem norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · exact CStarRing.norm_one.le

theorem norm_stepTransport_expField_sub_one_le (Z : LatticeLink X ι → A) (x : X)
    (s : ι × Bool) {r : ℝ} (hr : ∀ l, ‖Z l‖ ≤ r) :
    ‖((stepTransport e (expField Z) x s : Aˣ) : A) - 1‖ ≤ Real.exp r - 1 := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, coe_expField_inv]
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    gcongr
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact hr _
  · simp only [stepTransport, ↓reduceIte, coe_expField]
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    gcongr
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hr _

/-- **Transports of `exp (i Z)` are close to `1`**: along a path of length `k`, within
`e^{k r} - 1` of `1` if every `‖Z(l)‖ ≤ r`. -/
theorem norm_pathHolonomy_expField_sub_one_le (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) {r : ℝ} (hr : ∀ l, ‖Z l‖ ≤ r) :
    ‖((pathHolonomy e (expField Z) x w : Aˣ) : A) - 1‖ ≤ Real.exp (w.length * r) - 1 := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Units.val_mul]
    refine (norm_mul_sub_one_le _ _).trans ?_
    have h₁ := norm_stepTransport_expField_sub_one_le e Z x s hr
    have h₂ := ih (stepTarget e x s)
    have h₃ : 0 ≤ 1 + ‖((stepTransport e (expField Z) x s : Aˣ) : A) - 1‖ := by positivity
    have h₄ : 0 ≤ 1 + (Real.exp (w.length * r) - 1) := by
      have := Real.exp_pos (w.length * r)
      linarith
    calc (1 + ‖((stepTransport e (expField Z) x s : Aˣ) : A) - 1‖) *
          (1 + ‖((pathHolonomy e (expField Z) (stepTarget e x s) w : Aˣ) : A) - 1‖) - 1
        ≤ (1 + (Real.exp r - 1)) * (1 + (Real.exp (w.length * r) - 1)) - 1 := by
          have := mul_le_mul (add_le_add_left h₁ 1) (add_le_add_left h₂ 1) (by positivity) (by
            linarith [Real.exp_pos r])
          linarith
      _ = Real.exp ((s :: w).length * r) - 1 := by
          rw [List.length_cons, add_sub_cancel, add_sub_cancel, ← Real.exp_add]
          push_cast
          ring_nf

end Transport

/-! ### The links of a path on a torus stay near its start -/

section PathDist

variable {M : ℕ} [NeZero M]

theorem torusDist_le_of_mem_pathLinks [Fintype ι] [LinearOrder ι] {x : ι → ZMod M}
    {w : List (ι × Bool)} {l : LatticeLink (ι → ZMod M) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) x w) : torusDist l.site x ≤ w.length := by
  induction w generalizing x with
  | nil => simp at hl
  | cons s w ih =>
    rw [pathLinks_cons, List.mem_cons] at hl
    rw [List.length_cons]
    push_cast
    rcases hl with rfl | hl
    · obtain ⟨μ, _ | _⟩ := s
      · have := Abelian.torusDist_stepTarget_le x (μ, false)
        simp only [stepLink, Bool.false_eq_true, ↓reduceIte, stepTarget] at this ⊢
        have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
        linarith
      · simp only [stepLink, ↓reduceIte, torusDist_self]
        positivity
    · have h₁ := ih hl
      have h₂ := Abelian.torusDist_stepTarget_le x s
      linarith [torusDist_triangle l.site (stepTarget (Pi.single · 1) x s) x]

end PathDist

/-! ### The constraint on a uniform ball -/

section Constraint

variable [Fintype ι] [LinearOrder ι]

omit [CStarAlgebra A] in
/-- A positive radius on which two continuous quantities vanishing at `0` stay below `η`. -/
theorem exists_pos_forall_lt_of_tendsto {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) (h0 : φ 0 = 0)
    {η : ℝ} (hη : 0 < η) : ∃ R > 0, ∀ r, 0 ≤ r → r ≤ R → φ r < η := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), φ r < η := hφ.eventually (gt_mem_nhds (by rw [h0]; exact hη))
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, half_pos hδ, fun r hr0 hr ↦ hδφ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
  linarith

/-- **The constraint on a uniform ball.** There is `R > 0`, depending on `d`, `L` and `A` only,
such that on every torus and on every coarse link `c`, `Z ↦ -i log M(exp (i Z)) (c)` is
analytic on the ball of radius `R` (in the supremum norm of the fine fields) and bounded by `1`
there. -/
theorem exists_ball_coarseLogC (L : ℕ) [NeZero L] :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
      AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c)
        (ball 0 R) ∧
      ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, ‖coarseLogC L N Z c‖ ≤ 1 := by
  obtain ⟨ρ, hρ, hlogan, hlog⟩ := exists_norm_localLog_le A
  set K : ℝ := 2 * Fintype.card ι * L + 2 * L with hK
  have hK0 : 0 ≤ K := by positivity
  have hLK : (L : ℝ) ≤ K := by
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith
  set φ : ℝ → ℝ := fun r ↦ max (Real.exp (K * r) - 1)
    (Real.exp (2 / ρ * (Real.exp (K * r) - 1) + K * r) - 1) with hφ
  have hφc : ContinuousAt φ 0 := by
    simp only [hφ]
    fun_prop
  have hφ0 : φ 0 = 0 := by simp [hφ]
  obtain ⟨R, hR, hRφ⟩ := exists_pos_forall_lt_of_tendsto hφc hφ0 (half_pos hρ)
  refine ⟨R, hR, fun N _ c ↦ ?_⟩
  set y := torusBlockCenter L N c.site
  set μ := c.dir
  -- the bounds at a field of the ball
  have key : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) (expField Z) y
        (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤ ρ / 2) ∧
      ‖blockAverageC (Pi.single · 1) L Z y μ - 1‖ ≤ ρ / 2 := by
    intro Z hZ
    have hZn : ‖Z‖ < R := mem_ball_zero_iff.1 hZ
    set r := ‖Z‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hZl : ∀ l, ‖Z l‖ ≤ r := fun l ↦ norm_le_pi_norm Z l
    have hφr := hRφ r hr0 hZn.le
    have h₁ : Real.exp (K * r) - 1 < ρ / 2 := (le_max_left _ _).trans_lt hφr
    have h₂ : Real.exp (2 / ρ * (Real.exp (K * r) - 1) + K * r) - 1 < ρ / 2 :=
      (le_max_right _ _).trans_lt hφr
    have hloop (t) (ht : t ∈ loopIndex (ι := ι) L) :
        ‖((pathHolonomy (Pi.single · 1) (expField Z) y
          (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤ Real.exp (K * r) - 1 := by
      obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      refine (norm_pathHolonomy_expField_sub_one_le _ Z y _ hZl).trans ?_
      have hl : ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤ K := by
        rw [hK]
        exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' μ
      gcongr
    refine ⟨fun t ht ↦ (hloop t ht).trans h₁.le, ?_⟩
    have hY : ‖averageLogC (Pi.single · 1) L Z y μ‖ ≤ 2 / ρ * (Real.exp (K * r) - 1) := by
      unfold averageLogC
      refine (norm_sum_le _ _).trans ?_
      have hw (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
          ‖((loopWeight L t : ℂ)) • localLog ℂ A ((pathHolonomy (Pi.single · 1) (expField Z) y
            (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)‖ ≤
            loopWeight L t * (2 / ρ * (Real.exp (K * r) - 1)) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (loopWeight_pos (NeZero.pos L) t)]
        refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos (NeZero.pos L) t).le
        refine (hlog _ ((hloop t ht).trans h₁.le)).trans ?_
        exact mul_le_mul_of_nonneg_left (hloop t ht) (by positivity)
      refine (Finset.sum_le_sum hw).trans_eq ?_
      rw [← Finset.sum_mul, sum_loopWeight (NeZero.pos L), one_mul]
    have hS : ‖((pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (μ, true)) :
        Aˣ) : A) - 1‖ ≤ Real.exp (K * r) - 1 := by
      refine (norm_pathHolonomy_expField_sub_one_le _ Z y _ hZl).trans ?_
      rw [List.length_replicate]
      gcongr
    have hE := NormedSpace.norm_exp_sub_one_le (averageLogC (Pi.single · 1) L Z y μ)
    unfold blockAverageC
    refine (norm_mul_sub_one_le _ _).trans (le_trans ?_ h₂.le)
    have hYe : Real.exp ‖averageLogC (Pi.single · 1) L Z y μ‖ ≤
        Real.exp (2 / ρ * (Real.exp (K * r) - 1)) := Real.exp_le_exp.2 hY
    calc (1 + ‖NormedSpace.exp (averageLogC (Pi.single · 1) L Z y μ) - 1‖) *
          (1 + ‖((pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (μ, true)) :
            Aˣ) : A) - 1‖) - 1
        ≤ Real.exp (2 / ρ * (Real.exp (K * r) - 1)) * Real.exp (K * r) - 1 := by
          have := mul_le_mul (show 1 + ‖NormedSpace.exp (averageLogC (Pi.single · 1) L Z y μ)
            - 1‖ ≤ Real.exp (2 / ρ * (Real.exp (K * r) - 1)) by linarith)
            (show 1 + ‖((pathHolonomy (Pi.single · 1) (expField Z) y
              (List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤ Real.exp (K * r) by linarith)
            (by positivity) (by positivity)
          linarith
      _ = Real.exp (2 / ρ * (Real.exp (K * r) - 1) + K * r) - 1 := by rw [Real.exp_add]
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
  · obtain ⟨hl, hb⟩ := key Z hZ
    have hball (a : A) (ha : ‖a - 1‖ ≤ ρ / 2) : a ∈ ball (1 : A) ρ := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have hY : AnalyticAt ℂ (fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        averageLogC (Pi.single · 1) L W y μ) Z := by
      unfold averageLogC
      refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
      exact AnalyticAt.comp (f := fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        ((pathHolonomy (Pi.single · 1) (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
          A)) (hlogan _ (hball _ (hl t ht)))
        (analyticAt_pathHolonomy_expField _ _ _ Z)
    have hB : AnalyticAt ℂ (fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        blockAverageC (Pi.single · 1) L W y μ) Z := by
      unfold blockAverageC
      exact (AnalyticAt.comp (f := fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        averageLogC (Pi.single · 1) L W y μ) (exp_analytic (𝕂 := ℂ) _) hY).mul
        (analyticAt_pathHolonomy_expField _ _ _ Z)
    have hL := AnalyticAt.comp (g := localLog ℂ A) (f := fun W : LatticeLink (ι → ZMod (L * N))
      ι → A ↦ blockAverageC (Pi.single · 1) L W y μ) (hlogan _ (hball _ hb)) hB
    exact hL.fun_const_smul.fun_neg
  · obtain ⟨-, hb⟩ := key Z hZ
    simp only [coarseLogC, norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (hlog _ hb).trans ?_
    calc 2 / ρ * ‖blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir - 1‖
        ≤ 2 / ρ * (ρ / 2) := by gcongr
      _ = 1 := by field_simp

end Constraint

/-! ### Locality of the constraint -/

section ConstraintLocal

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
theorem expField_add_single_of_ne {X : Type*} [DecidableEq X] [AddCommGroup X]
    (Z : LatticeLink X ι → A) {l l' : LatticeLink X ι} (a : A) (h : l' ≠ l) :
    expField (Z + Pi.single l a) l' = expField Z l' := by
  simp [expField, h]

omit [Fintype ι] in
/-- A transport not passing through `l` does not see a change of the field on `l`. -/
theorem pathHolonomy_expField_add_single {X : Type*} [DecidableEq X] [AddCommGroup X]
    (e : ι → X) (Z : LatticeLink X ι → A) {l : LatticeLink X ι} (a : A) {x : X}
    {w : List (ι × Bool)} (hl : l ∉ pathLinks e x w) :
    pathHolonomy e (expField (Z + Pi.single l a)) x w = pathHolonomy e (expField Z) x w :=
  pathHolonomy_congr fun _ hl' ↦ expField_add_single_of_ne Z a (fun h ↦ hl (h ▸ hl'))

/-- **Locality of the constraint**: the constraint on the coarse link `c` does not see a change
of the field on a link farther than `2 d L + 2 L` from the centre of its block. -/
theorem coarseLogC_add_single_of_lt (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) {l : LatticeLink (ι → ZMod (L * N)) ι} (a : A)
    (hl : (2 * Fintype.card ι * L + 2 * L : ℝ) <
      torusDist l.site (torusBlockCenter L N c.site)) :
    coarseLogC L N (Z + Pi.single l a) c = coarseLogC L N Z c := by
  set y := torusBlockCenter L N c.site
  have hnot (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L) :
      l ∉ pathLinks (Pi.single · 1) y w := fun hm ↦ by
    have := torusDist_le_of_mem_pathLinks hm
    linarith
  have hloop (t) (ht : t ∈ loopIndex (ι := ι) L) :
      pathHolonomy (Pi.single · 1) (expField (Z + Pi.single l a)) y
        (blockLoopWord L c.dir t.2.1 t.2.2) =
      pathHolonomy (Pi.single · 1) (expField Z) y (blockLoopWord L c.dir t.2.1 t.2.2) := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    refine pathHolonomy_expField_add_single _ Z a (hnot _ ?_)
    exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
  have hstraight : pathHolonomy (Pi.single · 1) (expField (Z + Pi.single l a)) y
      (List.replicate L (c.dir, true)) =
      pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (c.dir, true)) := by
    refine pathHolonomy_expField_add_single _ Z a (hnot _ ?_)
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith
  have hY : averageLogC (Pi.single · 1) L (Z + Pi.single l a) y c.dir =
      averageLogC (Pi.single · 1) L Z y c.dir := by
    unfold averageLogC
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hloop t ht]
  simp only [coarseLogC, blockAverageC]
  rw [hY, hstraight]

end ConstraintLocal

/-! ### The Wilson action near a link -/

section WilsonLocal

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (τ : A →L[ℂ] ℂ)

open Classical in
variable (ι) in
/-- The plaquettes whose boundary passes through the link `l`. -/
noncomputable def plaquettesAt (l : LatticeLink X ι) : Finset (LatticePlaquette X ι) :=
  Finset.univ.filter fun p ↦ l ∈ pathLinks e p.site (plaquetteWord p)

/-- The Wilson term of a plaquette, `τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2`. -/
noncomputable def plaquetteTerm (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) : ℂ :=
  τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
    τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2

/-- **The Wilson action near a link**: the sum of the Wilson terms of the plaquettes through
`l`. -/
noncomputable def localWilson (l : LatticeLink X ι) (Z : LatticeLink X ι → A) : ℂ :=
  ∑ p ∈ plaquettesAt ι e l, plaquetteTerm e τ p Z

theorem analyticAt_plaquetteTerm (p : LatticePlaquette X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (plaquetteTerm e τ p) Z₀ := by
  unfold plaquetteTerm
  refine analyticAt_const.sub ((AnalyticAt.add ?_ ?_).div_const)
  · simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_pathHolonomy_expField e _ _ Z₀)
  · simp only [plaquetteHolonomy_inv_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_pathHolonomy_expField e _ _ Z₀)

theorem analyticAt_localWilson (l : LatticeLink X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (localWilson e τ l) Z₀ := by
  unfold localWilson
  exact Finset.analyticAt_fun_sum _ fun p _ ↦ analyticAt_plaquetteTerm e τ p Z₀

theorem wilsonActionC_eq_sum_plaquetteTerm (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z = ∑ p, plaquetteTerm e τ p Z :=
  wilsonActionC_one e τ Z

omit [Fintype X] [Fintype ι] in
/-- A Wilson term is bounded by `‖τ‖ (1 + e^{4 r})` if every `‖Z(l)‖ ≤ r`. -/
theorem norm_plaquetteTerm_le (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) {r : ℝ}
    (hr : ∀ l, ‖Z l‖ ≤ r) : ‖plaquetteTerm e τ p Z‖ ≤ ‖τ‖ * (1 + Real.exp (4 * r)) := by
  have hU (w : List (ι × Bool)) (hw : w.length = 4) (x : X) :
      ‖((pathHolonomy e (expField Z) x w : Aˣ) : A)‖ ≤ Real.exp (4 * r) := by
    have h := norm_pathHolonomy_expField_sub_one_le e Z x w hr
    rw [hw] at h
    have h1 := norm_one_le_one (A := A)
    calc ‖((pathHolonomy e (expField Z) x w : Aˣ) : A)‖
        = ‖(((pathHolonomy e (expField Z) x w : Aˣ) : A) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖((pathHolonomy e (expField Z) x w : Aˣ) : A) - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
      _ ≤ Real.exp (4 * r) := by push_cast at h; linarith
  have h₁ : ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A)‖ ≤ Real.exp (4 * r) := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    exact hU _ rfl _
  have h₂ : ‖(((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)‖ ≤ Real.exp (4 * r) := by
    rw [plaquetteHolonomy_inv_eq_pathHolonomy]
    exact hU _ (by simp [plaquetteWord, FreeGroup.invRev]) _
  unfold plaquetteTerm
  have hτ1 : ‖τ 1‖ ≤ ‖τ‖ := (τ.le_opNorm 1).trans (by
    have := norm_one_le_one (A := A)
    nlinarith [norm_nonneg τ])
  calc ‖τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2‖
      ≤ ‖τ 1‖ + (‖τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A)‖ +
          ‖τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)‖) / 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_div, Complex.norm_two]
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖τ‖ + (‖τ‖ * Real.exp (4 * r) + ‖τ‖ * Real.exp (4 * r)) / 2 := by
        gcongr
        · exact (τ.le_opNorm _).trans (by gcongr)
        · exact (τ.le_opNorm _).trans (by gcongr)
    _ = ‖τ‖ * (1 + Real.exp (4 * r)) := by ring

end WilsonLocal

/-! ### Derivatives along a link -/

section Single

variable {Y E : Type*} [Fintype Y] [DecidableEq Y] [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [CStarAlgebra A] [Fintype Y] in
/-- **A function that does not see the value at `l` has no derivative along `l`.** -/
theorem fderiv_comp_single_eq_zero [Finite Y] [CStarAlgebra A] {g : (Y → A) → E} {Z : Y → A}
    {l : Y} (hg : DifferentiableAt ℂ g Z) (h : ∀ a, g (Z + Pi.single l a) = g Z) :
    fderiv ℂ g Z ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) l = 0 := by
  have := Fintype.ofFinite Y
  have h₁ : HasFDerivAt (fun a : A ↦ g (Z + Pi.single l a))
      (fderiv ℂ g Z ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) l) 0 := by
    have hl : HasFDerivAt (fun a : A ↦ Z + Pi.single l a)
        (ContinuousLinearMap.single ℂ (fun _ ↦ A) l) 0 :=
      ((ContinuousLinearMap.single ℂ (fun _ ↦ A) l).hasFDerivAt).const_add Z
    have hg' : HasFDerivAt g (fderiv ℂ g Z) (Z + Pi.single l (0 : A)) := by
      rw [Pi.single_zero, add_zero]
      exact hg.hasFDerivAt
    exact hg'.comp 0 hl
  have h₂ : HasFDerivAt (fun a : A ↦ g (Z + Pi.single l a)) (0 : A →L[ℂ] E) 0 :=
    (hasFDerivAt_const (g Z) 0).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ h a)
  exact h₁.unique h₂

end Single

section WilsonDeriv

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  (e : ι → X) (τ : A →L[ℂ] ℂ)

omit [Fintype X] [Fintype ι] in
theorem plaquetteTerm_add_single (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A)
    {l : LatticeLink X ι} (a : A) (hl : l ∉ pathLinks e p.site (plaquetteWord p)) :
    plaquetteTerm e τ p (Z + Pi.single l a) = plaquetteTerm e τ p Z := by
  have h : plaquetteHolonomy e (expField (Z + Pi.single l a)) p =
      plaquetteHolonomy e (expField Z) p := by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
      pathHolonomy_expField_add_single e Z a hl]
  simp only [plaquetteTerm, h]

/-- **The Wilson action along a link is the local Wilson action**:
`f′(Z) ∘ δ_l = f_l′(Z) ∘ δ_l`, `f_l` the sum over the plaquettes through `l`. -/
theorem fderiv_wilsonActionC_comp_single (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    fderiv ℂ (wilsonActionC e τ
        (1 : LatticeLink X ι → unitary A)) Z ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) l =
      fderiv ℂ (localWilson e τ l) Z ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) l := by
  classical
  set g : (LatticeLink X ι → A) → ℂ := fun W ↦
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) W - localWilson e τ l W
  have hsplit (W : LatticeLink X ι → A) : g W =
      ∑ p ∈ Finset.univ \ plaquettesAt ι e l, plaquetteTerm e τ p W := by
    have h := Finset.sum_sdiff (f := fun p ↦ plaquetteTerm e τ p W)
      (Finset.subset_univ (plaquettesAt ι e l))
    simp only [g, wilsonActionC_eq_sum_plaquetteTerm, localWilson]
    rw [← h, add_sub_cancel_right]
  have hg : ∀ a, g (Z + Pi.single l a) = g Z := fun a ↦ by
    rw [hsplit, hsplit]
    refine Finset.sum_congr rfl fun p hp ↦ plaquetteTerm_add_single e τ p Z a ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, plaquettesAt,
      Finset.mem_filter] at hp
    exact hp
  have hdiff : DifferentiableAt ℂ g Z :=
    ((analyticAt_wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z).sub
        (analyticAt_localWilson e τ l Z)).differentiableAt
  have h0 := fderiv_comp_single_eq_zero hdiff hg
  have hfd : fderiv ℂ g Z =
      fderiv ℂ (wilsonActionC e τ
          (1 : LatticeLink X ι → unitary A)) Z - fderiv ℂ (localWilson e τ l) Z :=
    fderiv_sub (analyticAt_wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z).differentiableAt
      (analyticAt_localWilson e τ l Z).differentiableAt
  rw [hfd, ContinuousLinearMap.sub_comp, sub_eq_zero] at h0
  exact h0

/-- The second derivative along a link is that of the local Wilson action. -/
theorem fderiv_fderiv_wilsonActionC_apply_comp_single (W h : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A))) W h ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l =
      fderiv ℂ (fderiv ℂ (localWilson e τ l)) W h ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l := by
  set P : (LatticeLink X ι → ℂ →L[ℂ] ℂ) := fun _ ↦ 0
  set S := ContinuousLinearMap.single ℂ (fun _ : LatticeLink X ι ↦ A) l
  set Pre : ((LatticeLink X ι → A) →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ A (LatticeLink X ι → A) ℂ).flip S
  have hfun : (fun V ↦ Pre (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A)) V)) =
      fun V ↦ Pre (fderiv ℂ (localWilson e τ l) V) := by
    funext V
    exact fderiv_wilsonActionC_comp_single e τ V l
  have h₁ : HasFDerivAt (fun V ↦ Pre
      (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A)) V))
      (Pre ∘L fderiv ℂ (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A))) W) W :=
    Pre.hasFDerivAt.comp W (analyticAt_wilsonActionC e τ
        (1 : LatticeLink X ι → unitary A) W).fderiv.differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt (fun V ↦ Pre (fderiv ℂ (localWilson e τ l) V))
      (Pre ∘L fderiv ℂ (fderiv ℂ (localWilson e τ l)) W) W :=
    Pre.hasFDerivAt.comp W (analyticAt_localWilson e τ l W).fderiv.differentiableAt.hasFDerivAt
  rw [hfun] at h₁
  have h := congrArg (fun T ↦ T h) (h₁.unique h₂)
  simpa [Pre] using h

end WilsonDeriv

section Count

variable [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

omit [CStarAlgebra A] [Fintype ι] [NeZero M] in
theorem site_mem_of_mem_pathLinks_plaquetteWord {p : LatticePlaquette (ι → ZMod M) ι}
    {l : LatticeLink (ι → ZMod M) ι} (hl : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p)) :
    p.site = l.site ∨ ∃ ν, p.site = l.site - Pi.single ν 1 := by
  simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, List.mem_cons, List.mem_nil_iff,
    or_false, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨p.dir1, by simp⟩
  · refine Or.inr ⟨p.dir2, ?_⟩
    ext ν
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · left
    ext ν
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

omit [CStarAlgebra A] in
/-- **Few plaquettes pass through a link**: at most `d² (d + 1)`. -/
theorem card_plaquettesAt_le (l : LatticeLink (ι → ZMod M) ι) :
    (plaquettesAt ι (Pi.single · (1 : ZMod M)) l).card ≤
      Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1) := by
  classical
  set S : Finset (ι → ZMod M) :=
    insert l.site (Finset.univ.image fun ν ↦ l.site - Pi.single ν 1)
  have hS : S.card ≤ Fintype.card ι + 1 :=
    (Finset.card_insert_le _ _).trans (by
      have := Finset.card_image_le (s := (Finset.univ : Finset ι))
        (f := fun ν ↦ l.site - Pi.single ν 1)
      simp only [Finset.card_univ] at this
      omega)
  have hmaps : ∀ p ∈ plaquettesAt ι (Pi.single · (1 : ZMod M)) l,
      (p.dir1, p.dir2, p.site) ∈ (Finset.univ ×ˢ Finset.univ ×ˢ S :
        Finset (ι × ι × (ι → ZMod M))) := fun p hp ↦ by
    have hp' : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p) := by
      simpa [plaquettesAt] using hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_image]
    rcases site_mem_of_mem_pathLinks_plaquetteWord hp' with h | ⟨ν, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨ν, h.symm⟩
  have hinj : Set.InjOn (fun p : LatticePlaquette (ι → ZMod M) ι ↦ (p.dir1, p.dir2, p.site))
      (plaquettesAt ι (Pi.single · (1 : ZMod M)) l) := fun p _ q _ h ↦ by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases p
    cases q
    simp_all
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_product, Finset.card_univ] at this
  calc (plaquettesAt ι (Pi.single · (1 : ZMod M)) l).card
      ≤ Fintype.card ι * (Fintype.card ι * S.card) := this
    _ ≤ Fintype.card ι * (Fintype.card ι * (Fintype.card ι + 1)) := by gcongr
    _ = _ := by ring

end Count

end LatticeGauge
