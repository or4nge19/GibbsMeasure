/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.GaugeAverageSecondOrder
import Mathlib.Tactic.Group

/-!
# One step of the pair gauge average at a contour family

The pair gauge average `stepPairGaugeAverage F L M V₀ V h z` of a gauge function `h` is
`exp (-θ(h · V)) h(c) exp θ(V)` at the block centre `c`, `θ` the contour average of the logarithms
of the relative contour variables. If `h(c) = e^{u}`, the relative contour variables of `V` are
`e^{t}` and the transports of `h` from the contour ends are `e^{u + v}`, its logarithm is
`u + avg v` up to `C (σ + ω) ω`, uniformly in the contour choice, the block and the field.

## Main results

* `LatticeGauge.contourAverage_eq_sum_sigma`: a contour average is a weighted sum over the pairs
  (offset, contour), with weights of sum `1` (`LatticeGauge.sum_contourWeight_eq_one`);
* `LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_sub_le`: the one-step estimate.

Host: `LatticeGauge.stepPairGaugeAverage` (`NewAverageNormaliser.lean`) and the abstract estimate
`NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic`; no new object.
-/

@[expose] public section

open Complex Finset Metric NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **A contour average is a weighted sum over the pairs (offset, contour)**, with the weight
`L^{-d} |F n|⁻¹` at `(n, Γ)`. -/
theorem contourAverage_eq_sum_sigma (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (f : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L f = ∑ p ∈ (blockOffsets L).sigma F,
      (((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹) • f p.1 p.2 := by
  rw [contourAverage, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun Γ _ ↦ smul_smul _ _ _

/-- **The weights of a contour average sum to one.** -/
theorem sum_contourWeight_eq_one {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (L : ℕ) [NeZero L] :
    ∑ p ∈ (blockOffsets L).sigma F, ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹ = 1 := by
  have hin (n : ι → ℤ) : ∑ _Γ ∈ F n, ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F n) : ℝ))⁻¹ =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
    have hc : (#(F n) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (hF n).1).ne'
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  calc ∑ p ∈ (blockOffsets L).sigma F, ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹
      = ∑ n ∈ blockOffsets (ι := ι) L, ∑ _Γ ∈ F n,
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F n) : ℝ))⁻¹ := Finset.sum_sigma _ _ _
    _ = ∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ :=
        Finset.sum_congr rfl fun n _ ↦ hin n
    _ = 1 := by
        rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))

omit [Fintype ι] [LinearOrder ι] in
/-- **The relative contour variable of a gauge transform**: at the start `x` of `Γ`,
`(h · V)(Γ) V₀(Γ)⁻¹ = h(x) (V(Γ) V₀(Γ)⁻¹) (V₀(Γ) h(Γ₊) V₀(Γ)⁻¹)⁻¹`. -/
theorem pathHolonomy_gaugeTransform_mul_inv {X G : Type*} [AddGroup X] [Group G] (e : ι → X)
    (V₀ V : LatticeLink X ι → G) (h : X → G) (x : X) (Γ : List (ι × Bool)) :
    pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) h V) x Γ *
        (pathHolonomy e V₀ x Γ)⁻¹ =
      h x * (pathHolonomy e V x Γ * (pathHolonomy e V₀ x Γ)⁻¹) *
        (pathHolonomy e V₀ x Γ * h (pathEnd e x Γ) * (pathHolonomy e V₀ x Γ)⁻¹)⁻¹ := by
  rw [pathHolonomy_gaugeTransform]
  group

/-- **The pair gauge average in the algebra**: on the logarithm branch,
`h′ = exp (-θ(h · V)) h(c) exp θ(V)` with `θ` the logarithmic average `relativeLogAverage`. -/
theorem coe_stepPairGaugeAverage_eq (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} {r : ℝ}
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M)
    (hrel : ∀ X ∈ ({V, gaugeTransform LatticeLink.site
                         (LatticeLink.target (Pi.single · 1)) h V} : Set _),
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) X (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
            1‖ < r) :
    (stepPairGaugeAverage F L M V₀ V h z : A) =
      exp (-relativeLogAverage F L (Pi.single · 1) V₀ (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V) (torusBlockCenter L M z)) *
        (h (torusBlockCenter L M z) : A) *
      exp (relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)) := by
  have key := congrArg Units.val (toUnits_stepPairGaugeAverage F hlog V₀ V h z hrel)
  simp only [Unitary.val_toUnits_apply, Units.val_mul, coe_expUnit,
    relativeLogAverageUnits_toUnits] at key
  exact key

/-- A unitary equal to `exp a` has inverse `exp (-a)`. -/
theorem coe_inv_unitary_eq_exp_neg {x : unitary A} {a : A} (hx : (x : A) = exp a) :
    ((x⁻¹ : unitary A) : A) = exp (-a) := by
  calc ((x⁻¹ : unitary A) : A) = ((x⁻¹ : unitary A) : A) * ((x : A) * exp (-a)) := by
        rw [hx, NormedSpace.exp_mul_exp_neg, mul_one]
    _ = ((x⁻¹ * x : unitary A) : A) * exp (-a) := by rw [Submonoid.coe_mul, mul_assoc]
    _ = exp (-a) := by rw [inv_mul_cancel, OneMemClass.coe_one, one_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- **The relative contour variable of `h · V` in exponential coordinates**: if `h(x) = e^{u}`,
`V(Γ) V₀(Γ)⁻¹ = e^{t}` and `V₀(Γ) h(Γ₊) V₀(Γ)⁻¹ = e^{u + v}`, then
`(h · V)(Γ) V₀(Γ)⁻¹ = e^{u} e^{t} e^{-(u + v)}`. -/
theorem coe_pathHolonomy_gaugeTransform_mul_inv_eq {X : Type*} [AddGroup X] (e : ι → X)
    (V₀ V : LatticeLink X ι → unitary A) (h : X → unitary A) (x : X) (Γ : List (ι × Bool))
    {u t v : A} (hu : (h x : A) = exp u)
    (ht : ((pathHolonomy e V x Γ * (pathHolonomy e V₀ x Γ)⁻¹ : unitary A) : A) = exp t)
    (hv : ((pathHolonomy e V₀ x Γ * h (pathEnd e x Γ) * (pathHolonomy e V₀ x Γ)⁻¹ :
      unitary A) : A) = exp (u + v)) :
    ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) h V) x Γ *
        (pathHolonomy e V₀ x Γ)⁻¹ : unitary A) : A) = exp u * exp t * exp (-(u + v)) := by
  rw [pathHolonomy_gaugeTransform_mul_inv, Submonoid.coe_mul, Submonoid.coe_mul, hu, ht,
    coe_inv_unitary_eq_exp_neg hv]

/-- **The logarithmic average of a gauge transform** in exponential coordinates: under the
premises of `coe_pathHolonomy_gaugeTransform_mul_inv_eq` on the offsets and the chosen contours,
the average of `h · V` is the contour average of `log (e^{u} e^{t} e^{-(u + v)})`. -/
theorem relativeLogAverage_gaugeTransform_eq_contourAverage
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M) {u : A}
    {t v : (ι → ℤ) → List (ι × Bool) → A} (hu : (h (torusBlockCenter L M z) : A) = exp u)
    (ht : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
          exp (t q Γ))
    (hv : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ *
        h (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
          exp (u + v q Γ)) :
    relativeLogAverage F L (Pi.single · 1) V₀ (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V) (torusBlockCenter L M z) =
      contourAverage F L fun q Γ ↦ localLog ℂ A (exp u * exp (t q Γ) * exp (-(u + v q Γ))) :=
  contourAverage_congr fun q hq Γ hΓ ↦ congrArg (localLog ℂ A)
    (coe_pathHolonomy_gaugeTransform_mul_inv_eq _ V₀ V h _ Γ hu (ht q hq Γ hΓ) (hv q hq Γ hΓ))

end LatticeGauge

namespace LatticeGauge

universe uA uι

variable (A : Type uA) [CStarAlgebra A] in
/-- **One step of the pair gauge average at a contour family** (Bałaban, CMP 98 (1985), pp. 31–32,
(89)–(91), (105), with the contour average of `contourAverage`): there are `r > 0`, `C ≥ 0` and
`ρ₁ > 0`, depending on `A` only, such that for every choice of contours, block and fields: if the
gauge function is `e^{u}` at the block centre, `‖u‖ ≤ r`, the relative contour variables of `V` are
`e^{t}`, `‖t‖ ≤ σ ≤ r`, and the transports of the gauge function from the contour ends are
`e^{u + v}`, `‖v‖ ≤ ω ≤ r`, then the pair average `h′` lies within `ρ₁` of `1`, where `log` is
analytic and inverse to `exp`, and `‖log h′ - u - avg v‖ ≤ C (σ + ω) ω`. -/
theorem exists_norm_localLog_stepPairGaugeAverage_sub_le :
    ∃ r > 0, ∃ C ≥ 0, ∃ ρ₁ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ {ι : Type uι} [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))),
      IsContourChoice F → ∀ (L M : ℕ) [NeZero L]
      (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M) (u : A)
      (t v : (ι → ℤ) → List (ι × Bool) → A) (σ ω : ℝ), ‖u‖ ≤ r → σ ≤ r → ω ≤ r →
      (h (torusBlockCenter L M z) : A) = exp u →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            exp (t q Γ) ∧ ‖t q Γ‖ ≤ σ) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ *
          h (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            exp (u + v q Γ) ∧ ‖v q Γ‖ ≤ ω) →
      ‖(stepPairGaugeAverage F L M V₀ V h z : A) - 1‖ < ρ₁ ∧
        exp (localLog ℂ A (stepPairGaugeAverage F L M V₀ V h z)) =
          stepPairGaugeAverage F L M V₀ V h z ∧
        ‖localLog ℂ A (stepPairGaugeAverage F L M V₀ V h z) - u - contourAverage F L v‖ ≤
          C * (σ + ω) * ω := by
  obtain ⟨r₀, hr₀, C, hC, ρ₁, hρ₁, han, H⟩ :=
    NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic.{uA, uι} A
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  obtain ⟨δ, hδ, hδlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨r, hr0, hrr₀, hrδ, hrρ, hr8⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ 2 * r < δ ∧ 16 * r < ρ ∧
      r ≤ 1 / 8 := by
    have h1 : min (min r₀ (δ / 4)) (min (ρ / 32) (1 / 8)) ≤ δ / 4 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : min (min r₀ (δ / 4)) (min (ρ / 32) (1 / 8)) ≤ ρ / 32 :=
      (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨min (min r₀ (δ / 4)) (min (ρ / 32) (1 / 8)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hr₀ (div_pos hδ (by norm_num)))
        (lt_min (div_pos hρ (by norm_num)) (by norm_num))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith
    · linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, C, hC, ρ₁, hρ₁, han, ?_⟩
  intro ι _ _ F hF L M _ V₀ V h z u t v σ ω hu hσ hω hhu ht hv
  have hlog : ∀ x : unitary A, ‖(x : A) - 1‖ < ρ →
      localLog ℂ A x = I • (Unitary.argSelfAdjoint x : A) := fun x hx ↦
    hball (x : A) (by rw [mem_ball, dist_eq_norm]; exact hx) x rfl
  have hexp2 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.exp y - 1 ≤ 2 * y := fun y hy0 hy1 ↦ by
    have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
    rw [abs_of_nonneg hy0] at h
    exact (le_abs_self _).trans h
  have hrelV : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖
          < ρ := fun q hq Γ hΓ ↦ by
    rw [(ht q hq Γ hΓ).1]
    have h1 := norm_exp_sub_one_le (t q Γ)
    have h2 : ‖t q Γ‖ ≤ r := (ht q hq Γ hΓ).2.trans hσ
    have h3 := hexp2 ‖t q Γ‖ (norm_nonneg _) (by linarith)
    linarith
  have hrelhV : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V) (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖
          < ρ := fun q hq Γ hΓ ↦ by
    rw [coe_pathHolonomy_gaugeTransform_mul_inv_eq _ V₀ V h _ Γ hhu (ht q hq Γ hΓ).1
      (hv q hq Γ hΓ).1]
    have h1 := norm_exp_mul_exp_mul_exp_sub_one_le u (t q Γ) (-(u + v q Γ))
    have h2 : ‖t q Γ‖ ≤ r := (ht q hq Γ hΓ).2.trans hσ
    have h3 : ‖v q Γ‖ ≤ r := (hv q hq Γ hΓ).2.trans hω
    have h4 : ‖-(u + v q Γ)‖ ≤ 2 * r := by
      rw [norm_neg]
      linarith [norm_add_le u (v q Γ)]
    have h5 : ‖u‖ + ‖t q Γ‖ + ‖-(u + v q Γ)‖ ≤ 4 * r := by linarith
    have h6 := hexp2 (‖u‖ + ‖t q Γ‖ + ‖-(u + v q Γ)‖) (by positivity) (by linarith)
    linarith
  have hrel : ∀ X ∈ ({V, gaugeTransform LatticeLink.site
                           (LatticeLink.target (Pi.single · 1)) h V} : Set _),
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) X (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
            1‖ < ρ := by
    intro X hX
    rcases hX with rfl | hX
    · exact hrelV
    · rw [Set.mem_singleton_iff] at hX
      subst hX
      exact hrelhV
  have hP := coe_stepPairGaugeAverage_eq F hlog V₀ V h z hrel
  have hV : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) =
      contourAverage F L t := contourAverage_congr fun q hq Γ hΓ ↦ by
    rw [(ht q hq Γ hΓ).1]
    exact hδlog _ (by rw [mem_ball, dist_zero_right]; linarith [(ht q hq Γ hΓ).2])
  have hhV := relativeLogAverage_gaugeTransform_eq_contourAverage F V₀ V h z hhu
    (fun q hq Γ hΓ ↦ (ht q hq Γ hΓ).1) (fun q hq Γ hΓ ↦ (hv q hq Γ hΓ).1)
  rw [hhV, hV, hhu, contourAverage_eq_sum_sigma, contourAverage_eq_sum_sigma] at hP
  have key := H ((blockOffsets L).sigma F)
    (fun p ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹)
    (fun p _ ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))
      (inv_nonneg.2 (Nat.cast_nonneg _)))
    (sum_contourWeight_eq_one hF L) u (fun p ↦ t p.1 p.2) (fun p ↦ v p.1 p.2) σ ω
    (hu.trans hrr₀) (hσ.trans hrr₀) (hω.trans hrr₀)
    (fun p hp ↦ (ht p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2).2)
    (fun p hp ↦ (hv p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2).2) _ hP
  refine ⟨key.1, key.2.1, ?_⟩
  rw [contourAverage_eq_sum_sigma F L v]
  exact key.2.2

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.contourAverage_eq_sum_sigma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contourAverage_eq_sum_sigma

/-- info:
'LatticeGauge.sum_contourWeight_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_contourWeight_eq_one

/-- info:
'LatticeGauge.pathHolonomy_gaugeTransform_mul_inv'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomy_gaugeTransform_mul_inv

/-- info:
'LatticeGauge.coe_stepPairGaugeAverage_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_stepPairGaugeAverage_eq

/-- info:
'LatticeGauge.coe_inv_unitary_eq_exp_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_inv_unitary_eq_exp_neg

/-- info:
'LatticeGauge.coe_pathHolonomy_gaugeTransform_mul_inv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_pathHolonomy_gaugeTransform_mul_inv_eq

/-- info:
'LatticeGauge.relativeLogAverage_gaugeTransform_eq_contourAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.relativeLogAverage_gaugeTransform_eq_contourAverage

/-- info:
'LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_sub_le
