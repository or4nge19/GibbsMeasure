/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# The identity theorem from the real points

A holomorphic function of several complex variables on a connected open set which vanishes at
the real points near one real point vanishes identically: the real points form a set of
uniqueness.

* `AnalyticAt.eventuallyEq_zero_of_eventually_ofReal`: one variable, from the isolated zeros
  (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`): the real points accumulate at a real
  point.
* `AnalyticOnNhd.eqOn_zero_ball_of_real`: on a ball of `Fin m → ℂ` about a real point (sup norm),
  vanishing at the real points of the ball gives vanishing on the ball, by induction on `m`
  (one coordinate complexified at a time; the slices of a ball are balls).
* `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventually_ofReal`: on a preconnected open set,
  vanishing at the real points near one real point of the set gives vanishing on the set
  (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`), and
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal` for two functions.

Searched (pin `d13f23b7`): Mathlib's identity theorems (`Mathlib/Analysis/Analytic/Uniqueness.lean`)
need agreement on a neighbourhood; the isolated-zeros theorem is one-variable; there is no
statement from the real points of `ℂⁿ`.
-/

@[expose] public section

open Filter Topology Metric Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **One variable**: an analytic function at a real point vanishing at the real points near it
vanishes near it. -/
theorem AnalyticAt.eventuallyEq_zero_of_eventually_ofReal {g : ℂ → F} {a : ℝ}
    (hg : AnalyticAt ℂ g a) (h : ∀ᶠ t : ℝ in 𝓝 a, g t = 0) : g =ᶠ[𝓝 (a : ℂ)] 0 := by
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h0
  · exfalso
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun t ht ↦ fun h ↦ ht (Complex.ofReal_injective h)
    have h₁ := ht.eventually hne
    have h₂ := h.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)
    exact (h₁.and h₂).exists.elim fun t ht ↦ ht.1 ht.2

theorem Complex.dist_ofReal_ofReal (x y : ℝ) : dist (x : ℂ) (y : ℂ) = dist x y :=
  (Complex.dist_of_im_eq (by simp)).trans (by simp)

/-- **One variable on a disc**: vanishing at the real points of a disc about a real point gives
vanishing on the disc. -/
theorem AnalyticOnNhd.eqOn_zero_ball_of_real_one {g : ℂ → F} {a r : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (a : ℂ) r))
    (h : ∀ t : ℝ, (t : ℂ) ∈ ball (a : ℂ) r → g t = 0) : EqOn g 0 (ball (a : ℂ) r) := by
  intro z hz
  have hr : 0 < r := pos_of_mem_ball hz
  have hev : ∀ᶠ t : ℝ in 𝓝 a, g t = 0 := by
    filter_upwards [ball_mem_nhds a hr] with t ht
    refine h t ?_
    rw [mem_ball, Complex.dist_ofReal_ofReal]
    exact ht
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self hr) ((hg a (mem_ball_self hr)).eventuallyEq_zero_of_eventually_ofReal hev) hz

/-- The real point `(a i : ℂ)` of `Fin m → ℂ`. -/
abbrev Complex.ofRealPi {m : ℕ} (a : Fin m → ℝ) : Fin m → ℂ :=
  fun i ↦ (a i : ℂ)

theorem Complex.nndist_ofRealPi {m : ℕ} (x y : Fin m → ℝ) :
    nndist (Complex.ofRealPi x) (Complex.ofRealPi y) = nndist x y := by
  simp only [nndist_pi_def, Complex.ofRealPi]
  congr 1
  funext b
  exact NNReal.eq (Complex.dist_ofReal_ofReal _ _)

theorem Complex.dist_ofRealPi {m : ℕ} (x y : Fin m → ℝ) :
    dist (Complex.ofRealPi x) (Complex.ofRealPi y) = dist x y := by
  rw [dist_nndist, dist_nndist, Complex.nndist_ofRealPi]

/-- **On a ball of `Fin m → ℂ`**: vanishing at the real points of a ball about a real point gives
vanishing on the ball. -/
theorem AnalyticOnNhd.eqOn_zero_ball_of_real : ∀ {m : ℕ} {f : (Fin m → ℂ) → F}
    {a : Fin m → ℝ} {r : ℝ}, AnalyticOnNhd ℂ f (ball (Complex.ofRealPi a) r) →
    (∀ y : Fin m → ℝ, Complex.ofRealPi y ∈ ball (Complex.ofRealPi a) r →
      f (Complex.ofRealPi y) = 0) →
    EqOn f 0 (ball (Complex.ofRealPi a) r)
  | 0, f, a, r, _, h => fun w hw ↦ by
    have : w = Complex.ofRealPi a := Subsingleton.elim _ _
    subst this
    exact h a hw
  | m + 1, f, a, r, hf, h => fun w hw ↦ by
    have hr : 0 < r := pos_of_mem_ball hw
    have hmem (z : ℂ) (w' : Fin m → ℂ) (hz : z ∈ ball (a 0 : ℂ) r)
        (hw' : w' ∈ ball (Complex.ofRealPi (Fin.tail a)) r) :
        (Fin.cons z w' : Fin (m + 1) → ℂ) ∈ ball (Complex.ofRealPi a) r := by
      rw [mem_ball, dist_pi_lt_iff hr]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hz
      · rw [mem_ball, dist_pi_lt_iff hr] at hw'
        simpa [Complex.ofRealPi, Fin.tail] using hw' j
    -- the coordinate maps are analytic
    have hcons₁ (w' : Fin m → ℂ) (z : ℂ) :
        AnalyticAt ℂ (fun z : ℂ ↦ (Fin.cons z w' : Fin (m + 1) → ℂ)) z := by
      refine analyticAt_pi_iff.2 fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]
        exact analyticAt_id
      · simp only [Fin.cons_succ]
        exact analyticAt_const
    have hcons₂ (z : ℂ) (w' : Fin m → ℂ) :
        AnalyticAt ℂ (fun w' : Fin m → ℂ ↦ (Fin.cons z w' : Fin (m + 1) → ℂ)) w' := by
      refine analyticAt_pi_iff.2 fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]
        exact analyticAt_const
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).analyticAt w'
    -- step A: the first coordinate complexified, the others real
    have hA (y' : Fin m → ℝ) (hy' : Complex.ofRealPi y' ∈ ball (Complex.ofRealPi (Fin.tail a)) r)
        (z : ℂ) (hz : z ∈ ball (a 0 : ℂ) r) :
        f (Fin.cons z (Complex.ofRealPi y')) = 0 := by
      have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (Fin.cons z (Complex.ofRealPi y')))
          (ball (a 0 : ℂ) r) := fun z hz ↦
        AnalyticAt.comp (f := fun z : ℂ ↦ (Fin.cons z (Complex.ofRealPi y') : Fin (m + 1) → ℂ))
          (hf _ (hmem z _ hz hy')) (hcons₁ _ z)
      refine AnalyticOnNhd.eqOn_zero_ball_of_real_one hg (fun t ht ↦ ?_) hz
      have e : (Fin.cons (t : ℂ) (Complex.ofRealPi y') : Fin (m + 1) → ℂ) =
          Complex.ofRealPi (Fin.cons t y') := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Complex.ofRealPi]
      show f (Fin.cons (t : ℂ) (Complex.ofRealPi y')) = 0
      rw [e]
      exact h _ (e ▸ hmem _ _ ht hy')
    -- step B: the other coordinates complexified, by induction
    have hB (z : ℂ) (hz : z ∈ ball (a 0 : ℂ) r) :
        EqOn (fun w' : Fin m → ℂ ↦ f (Fin.cons z w')) 0
          (ball (Complex.ofRealPi (Fin.tail a)) r) :=
      AnalyticOnNhd.eqOn_zero_ball_of_real (fun w' hw' ↦
        AnalyticAt.comp (f := fun w' : Fin m → ℂ ↦ (Fin.cons z w' : Fin (m + 1) → ℂ))
          (hf _ (hmem z w' hz hw')) (hcons₂ z w')) fun y' hy' ↦ hA y' hy' z hz
    have hw0 : w 0 ∈ ball (a 0 : ℂ) r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hw
      simpa using hw 0
    have hwt : Fin.tail w ∈ ball (Complex.ofRealPi (Fin.tail a)) r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hw ⊢
      intro j
      simpa [Fin.tail, Complex.ofRealPi] using hw j.succ
    have := hB (w 0) hw0 hwt
    simpa only [Fin.cons_self_tail, Pi.zero_apply] using this

/-- **The identity theorem from the real points**: an analytic function on a preconnected open set
of `Fin m → ℂ` which vanishes at the real points near a real point of the set vanishes on the
set. -/
theorem AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventually_ofReal {m : ℕ}
    {f : (Fin m → ℂ) → F} {U : Set (Fin m → ℂ)} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (hUo : IsOpen U) {a : Fin m → ℝ} (ha : Complex.ofRealPi a ∈ U)
    (h : ∀ᶠ y in 𝓝 a, f (Complex.ofRealPi y) = 0) : EqOn f 0 U := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ ha
  obtain ⟨r', hr', hr'h⟩ := Metric.eventually_nhds_iff.1 h
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hball : ball (Complex.ofRealPi a) ρ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hrU
  have h0 := AnalyticOnNhd.eqOn_zero_ball_of_real (hf.mono hball) fun y hy ↦ by
    refine hr'h ?_
    rw [mem_ball, Complex.dist_ofRealPi] at hy
    exact hy.trans_le (min_le_right _ _)
  refine hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU ha ?_
  filter_upwards [ball_mem_nhds _ hρ] with w hw
  exact h0 hw

/-- **The identity theorem from the real points**, for two functions. -/
theorem AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal {m : ℕ}
    {f g : (Fin m → ℂ) → F} {U : Set (Fin m → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (hUo : IsOpen U) {a : Fin m → ℝ}
    (ha : Complex.ofRealPi a ∈ U)
    (h : ∀ᶠ y in 𝓝 a, f (Complex.ofRealPi y) = g (Complex.ofRealPi y)) : EqOn f g U := by
  have := (hf.sub hg).eqOn_zero_of_preconnected_of_eventually_ofReal hU hUo ha
    (h.mono fun y hy ↦ by simp [hy])
  exact fun x hx ↦ sub_eq_zero.1 (this hx)
