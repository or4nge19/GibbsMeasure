/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassMeetsOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricMinimum

/-!
# Complex twists of the barycentric contour variables

Transport estimates in the complex twist chart at an arbitrary unitary background. The
constants read the lengths of the paths and the plaquette bound, independently of the
number of sites. The contour variables are the existing `complexContourMean`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

section Path

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] [Nontrivial A]
  (e : ι → X)

/-- A complex twist changes a transport by at most `exp (length * radius) - 1`, at every
unitary background. No bound on the background links themselves is needed. -/
theorem norm_pathHolonomy_twistedField_sub_le (U : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → A) {ρ : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ ρ)
    (x : X) (w : List (ι × Bool)) :
    ‖((pathHolonomy e (twistedField 1 Z U) x w : Aˣ) : A) -
      ((pathHolonomy e U x w : unitary A) : A)‖ ≤ Real.exp (w.length * ρ) - 1 := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have hs : ‖((stepTransport e (twistedField 1 Z U) x s : Aˣ) : A) -
        ((stepTransport e U x s : unitary A) : A)‖ ≤ Real.exp ρ - 1 := by
      obtain ⟨μ, _ | _⟩ := s
      · have h := (norm_coe_twistedField_sub_le 1 Z U ⟨x - e μ, μ⟩).2
        simp only [abs_one, one_mul] at h
        exact h.trans (sub_le_sub_right (Real.exp_le_exp.2 (hZ ⟨x - e μ, μ⟩)) 1)
      · have h := (norm_coe_twistedField_sub_le 1 Z U ⟨x, μ⟩).1
        simp only [abs_one, one_mul] at h
        exact h.trans (sub_le_sub_right (Real.exp_le_exp.2 (hZ ⟨x, μ⟩)) 1)
    set a := ((stepTransport e (twistedField 1 Z U) x s : Aˣ) : A)
    set b := stepTransport e U x s
    set p := ((pathHolonomy e (twistedField 1 Z U) (stepTarget e x s) w : Aˣ) : A)
    set q := pathHolonomy e U (stepTarget e x s) w
    have hp : ‖p‖ ≤ Real.exp (w.length * ρ) := by
      have h := norm_le_norm_sub_add p (q : A)
      rw [CStarRing.norm_coe_unitary] at h
      linarith [ih (stepTarget e x s)]
    have heq : a * p - (b : A) * q = (a - b) * p + (b : A) * (p - q) := by
      noncomm_ring
    rw [pathHolonomy_cons, pathHolonomy_cons, Units.val_mul, Submonoid.coe_mul, heq]
    calc ‖(a - b) * p + (b : A) * (p - q)‖
        ≤ ‖a - b‖ * ‖p‖ + ‖p - q‖ := by
          simpa only [CStarRing.norm_coe_unitary_mul] using
            (norm_add_le ((a - b) * p) ((b : A) * (p - q))).trans
              (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (Real.exp ρ - 1) * Real.exp (w.length * ρ) +
          (Real.exp (w.length * ρ) - 1) := by
        exact add_le_add (mul_le_mul hs hp (norm_nonneg _) ((norm_nonneg _).trans hs))
          (ih (stepTarget e x s))
      _ = Real.exp ((s :: w).length * ρ) - 1 := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
        ring

/-- The same estimate for two relative transports, allowing arbitrary path lengths. -/
theorem norm_pathHolonomy_twistedField_mul_inv_sub_le
    (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    {ρ : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ ρ) (x : X) (w w' : List (ι × Bool)) :
    ‖((pathHolonomy e (twistedField 1 Z U) x w *
        (pathHolonomy e (twistedField 1 Z U) x w')⁻¹ : Aˣ) : A) -
      ((pathHolonomy e U x w * (pathHolonomy e U x w')⁻¹ : unitary A) : A)‖ ≤
        Real.exp ((w.length + w'.length) * ρ) - 1 := by
  have h₁ := norm_pathHolonomy_twistedField_sub_le e U Z hZ x w
  have h₂ := norm_pathHolonomy_twistedField_sub_le e U Z hZ (pathEnd e x w')
    (FreeGroup.invRev w')
  rw [pathHolonomy_invRev, pathHolonomy_invRev, FreeGroup.invRev_length] at h₂
  set a := ((pathHolonomy e (twistedField 1 Z U) x w : Aˣ) : A)
  set b := pathHolonomy e U x w
  set p := (((pathHolonomy e (twistedField 1 Z U) x w')⁻¹ : Aˣ) : A)
  set q := (pathHolonomy e U x w')⁻¹
  have hp : ‖p‖ ≤ Real.exp (w'.length * ρ) := by
    have h := norm_le_norm_sub_add p (q : A)
    rw [CStarRing.norm_coe_unitary] at h
    linarith
  have heq : a * p - (b : A) * q = (a - b) * p + (b : A) * (p - q) := by
    noncomm_ring
  rw [Units.val_mul, Submonoid.coe_mul, heq]
  calc ‖(a - b) * p + (b : A) * (p - q)‖
      ≤ ‖a - b‖ * ‖p‖ + ‖p - q‖ := by
        simpa only [CStarRing.norm_coe_unitary_mul] using
          (norm_add_le ((a - b) * p) ((b : A) * (p - q))).trans
            (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (Real.exp (w.length * ρ) - 1) * Real.exp (w'.length * ρ) +
        (Real.exp (w'.length * ρ) - 1) :=
      add_le_add (mul_le_mul h₁ hp (norm_nonneg _) ((norm_nonneg _).trans h₁)) h₂
    _ = Real.exp ((w.length + w'.length) * ρ) - 1 := by
      simp only [add_mul, Real.exp_add]
      ring

/-- A twisted transport and its inverse have norm at most `exp (length * radius)`. -/
theorem norm_pathHolonomy_twistedField_le (U : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → A) {ρ : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ ρ)
    (x : X) (w : List (ι × Bool)) :
    ‖((pathHolonomy e (twistedField 1 Z U) x w : Aˣ) : A)‖ ≤
        Real.exp (w.length * ρ) ∧
      ‖(((pathHolonomy e (twistedField 1 Z U) x w)⁻¹ : Aˣ) : A)‖ ≤
        Real.exp (w.length * ρ) := by
  have hb (x : X) (w : List (ι × Bool)) :
      ‖((pathHolonomy e (twistedField 1 Z U) x w : Aˣ) : A)‖ ≤
        Real.exp (w.length * ρ) := by
    have h := norm_le_norm_sub_add
      ((pathHolonomy e (twistedField 1 Z U) x w : Aˣ) : A)
      ((pathHolonomy e U x w : unitary A) : A)
    rw [CStarRing.norm_coe_unitary] at h
    linarith [norm_pathHolonomy_twistedField_sub_le e U Z hZ x w]
  refine ⟨hb x w, ?_⟩
  have h := hb (pathEnd e x w) (FreeGroup.invRev w)
  rwa [pathHolonomy_invRev, FreeGroup.invRev_length] at h

end Path

section Plaquette

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]

/-- The curvature bound changes by at most `exp (4 * radius) - 1` under a complex twist
which is again unitary. This estimate reads only the length of a plaquette boundary. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_twistedField (e : ι → X)
    (U V : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    (hUV : Unitary.toUnits ∘ V = twistedField 1 Z U) {ρ δ : ℝ}
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (q : LatticePlaquette X ι)
    (hU : ‖((plaquetteHolonomy e U q : unitary A) : A) - 1‖ ≤ δ) :
    ‖((plaquetteHolonomy e V q : unitary A) : A) - 1‖ ≤ Real.exp (4 * ρ) - 1 + δ := by
  have h := norm_pathHolonomy_twistedField_sub_le e U Z hZ q.site (plaquetteWord q)
  rw [← hUV, ← map_pathHolonomy V (Unitary.toUnits : unitary A →* Aˣ),
    Unitary.val_toUnits_apply, ← plaquetteHolonomy_eq_pathHolonomy,
    ← plaquetteHolonomy_eq_pathHolonomy] at h
  simp only [plaquetteWord, List.length_cons, List.length_nil] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _
    ((plaquetteHolonomy e U q : unitary A) : A) 1).trans (add_le_add h hU)

end Plaquette

section Contour

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [Nontrivial A] (e : ι → X) {L : ℕ}

/-- Small curvature and a complex twist control the relative diameter of each contour family.
The bound depends on the block side, rather than the size of the lattice. -/
theorem norm_pathHolonomy_twistedField_contour_mul_inv_sub_one_le
    (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) {m : ι → ℤ} (hm : m ∈ blockOffsets L)
    (y : X) (Γ Γ' : contourFamily m) :
    ‖((pathHolonomy e (twistedField 1 Z U) y Γ *
        (pathHolonomy e (twistedField 1 Z U) y Γ')⁻¹ : Aˣ) : A) - 1‖ ≤
      Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
        (Fintype.card ι * L : ℕ) ^ 2 * δ := by
  have h₁ := norm_pathHolonomy_twistedField_mul_inv_sub_le e U Z hZ y Γ Γ'
  have h₂ : ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : unitary A) : A) - 1‖ ≤
      (Fintype.card ι * L : ℕ) ^ 2 * δ := by
    rw [← CStarRing.norm_coe_unitary_sub]
    exact norm_pathHolonomy_sub_le_of_mem_contourFamily hU hδ hm Γ.2 Γ'.2 y
  have hlen : ((Γ : List (ι × Bool)).length + (Γ' : List (ι × Bool)).length : ℝ) ≤
      2 * (Fintype.card ι * L : ℕ) := by
    have h := Nat.add_le_add (length_le_of_mem_contourFamily_blockOffsets hm Γ.2)
      (length_le_of_mem_contourFamily_blockOffsets hm Γ'.2)
    exact_mod_cast (by omega : (Γ : List (ι × Bool)).length +
      (Γ' : List (ι × Bool)).length ≤ 2 * (Fintype.card ι * L))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : unitary A) : A)) 1).trans
      (add_le_add (h₁.trans ?_) h₂)
  exact sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlen hρ)) 1

/-- The contour mean is holomorphic throughout a specified twist ball at every background
with the stated curvature bound. Its two numeric bounds are independent of the volume. -/
theorem analyticOnNhd_complexContourMean_twistedField_of_smallPlaquettes [Fintype X]
    (U : LatticeLink X ι → unitary A) {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδρ : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ < 1 / 40)
    {m : ι → ℤ} (hm : m ∈ blockOffsets L) (y : X) :
    AnalyticOnNhd ℂ (fun Z : LatticeLink X ι → A ↦
      complexContourMean e (twistedField 1 Z U) y m) (Metric.ball 0 ρ) := by
  intro Z hZ
  apply analyticAt_complexContourMean e (fun Z ↦ twistedField 1 Z U)
  · intro l
    have h : AnalyticAt ℂ (fun q : LatticeLink X ι → A ↦
        exp (I • q l) * ((Unitary.toUnits (U l) : Aˣ) : A)) Z :=
      ((exp_analytic (𝕂 := ℂ) (I • Z l)).comp
        (f := fun q : LatticeLink X ι → A ↦ I • q l)
        ((analyticAt_apply_link l Z).fun_const_smul (c := I))).mul analyticAt_const
    simpa only [twistedField, Units.val_mul, Complex.ofReal_one, one_smul, coe_expUnit] using h
  · intro Γ hΓ Γ' hΓ'
    exact (norm_pathHolonomy_twistedField_contour_mul_inv_sub_one_le e U Z hδ hρ hU
      (fun l ↦ (norm_le_pi_norm Z l).trans (mem_ball_zero_iff.1 hZ).le)
      hm y ⟨Γ, hΓ⟩ ⟨Γ', hΓ'⟩).trans_lt hδρ

end Contour

section Uniform

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]

/-- A single positive curvature window and twist radius work for the contour means on every
finite lattice, at every unitary background in that window. -/
theorem exists_analyticOnNhd_complexContourMean_twistedField (L : ℕ) :
    ∃ δ > 0, ∃ ρ > 0, ∀ (X : Type*) [AddCommGroup X] [Fintype X] (e : ι → X)
      (U : LatticeLink X ι → unitary A),
      (∀ p : LatticePlaquette X ι,
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) →
      ∀ m ∈ blockOffsets L, ∀ y : X,
        AnalyticOnNhd ℂ (fun Z : LatticeLink X ι → A ↦
          complexContourMean e (twistedField 1 Z U) y m) (Metric.ball 0 ρ) := by
  have hc : Continuous (fun t : ℝ ↦ Real.exp (2 * (Fintype.card ι * L : ℕ) * t) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * t) := by fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.exp (2 * (Fintype.card ι * L : ℕ) * t) - 1 +
        (Fintype.card ι * L : ℕ) ^ 2 * t < 1 / 40 := by
    have h := (hc.tendsto 0).eventually (gt_mem_nhds (a := (1 / 40 : ℝ)) (by norm_num))
    simpa only [mul_zero, Real.exp_zero, sub_self, zero_add] using
      h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (ht.and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, t, ht0, fun X _ _ e U hU m hm y ↦
    analyticOnNhd_complexContourMean_twistedField_of_smallPlaquettes e U ht0.le ht0.le
      hU ht hm y⟩

end Uniform

end LatticeGauge
