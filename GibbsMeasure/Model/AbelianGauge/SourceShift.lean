/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.SourceShift
public import GibbsMeasure.Mathlib.Analysis.Analytic.IntegralCExp
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
public import GibbsMeasure.Model.AbelianGauge.FluxSector
public import GibbsMeasure.Model.AbelianGauge.Measure
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Sectorwise source shifts for abelian gauge configurations

The quotient measure on abelian gauge configurations is translation invariant.  Translating a
configuration by a real potential `a` preserves its integer flux sector, adds `d a` to its field
strength, and therefore completes the Maxwell square.

`AbelianGauge.integral_indicator_fluxSector_exp_pairing_eq_shift` is the real-source identity in
[RR1, Proposition 3.2 `prop:external-shift`, lines 1333--1348], before specializing the remaining
weight to the chamber determinant and analytically continuing the source.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Set
open scoped Pointwise

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ}

omit [Fintype X] in
/-- Translation on real cochains times integer cocycles is measurable. -/
theorem measurable_add_right_configurationRepresentative
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦ q + p := by
  have hz : Measurable fun q :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦ q.2 + p.2 := by
    apply Measurable.subtype_mk
    change Measurable fun q :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
        (q.2 : CubicalCell X ι (k + 1) → ℤ) + p.2
    fun_prop
  exact (measurable_fst.add measurable_const).prodMk hz

omit [Fintype X] in
/-- Translation by a configuration with a chosen representative is measurable. -/
theorem measurable_add_mk
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Measurable fun c : Configuration e r k ↦ c + (p : Configuration e r k) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    ((q + p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)
  exact measurable_mk.comp (measurable_add_right_configurationRepresentative p)

omit [Fintype X] in
/-- Translation by a configuration with a chosen representative as a measurable equivalence. -/
def addMkMeasurableEquiv
    (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    Configuration e r k ≃ᵐ Configuration e r k where
  toFun c := c + (p : Configuration e r k)
  invFun c := c + ((-p :
    (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)
  left_inv c := by simp
  right_inv c := by simp
  measurable_toFun := measurable_add_mk p
  measurable_invFun := measurable_add_mk (-p)

/-- The quotient measure on gauge configurations is translation invariant when the period is
positive. -/
theorem configuration_volume_isAddRightInvariant (hr : 0 < r) :
    (volume : Measure (Configuration e r k)).IsAddRightInvariant := by
  let ν := (volume : Measure (CubicalCell X ι k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e (k + 1)))
  letI : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  letI : ν.IsAddLeftInvariant := ⟨fun p ↦ by
      simpa only [add_comm] using
        (Measure.IsAddRightInvariant.map_add_right_eq_self (μ := ν) p)⟩
  let t : Set ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :=
    (univ.pi fun _ ↦ Ico 0 r) ×ˢ univ
  refine ⟨fun c ↦ ?_⟩
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    let τ : ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) ≃ᵐ
        ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :=
      { toFun := fun q ↦ q + p
        invFun := fun q ↦ q + -p
        left_inv := fun q ↦ by simp
        right_inv := fun q ↦ by simp
        measurable_toFun := measurable_add_right_configurationRepresentative p
        measurable_invFun := measurable_add_right_configurationRepresentative (-p) }
    have hν : ν.map τ = ν :=
      Measure.IsAddRightInvariant.map_add_right_eq_self p
    have hτt : (ν.restrict t).map τ = ν.restrict (τ '' t) := by
      have h := τ.restrict_map ν (τ '' t)
      rw [hν, τ.injective.preimage_image] at h
      exact h.symm
    have ht := isAddFundamentalDomain (e := e) (k := k) hr
    have hpt := ht.vadd_of_comm p
    have hτt_eq : τ '' t = p +ᵥ t := by
      change (fun q ↦ q + p) '' t = (fun q ↦ p + q) '' t
      congr 1
      funext q
      exact add_comm q p
    have hpt' : IsAddFundamentalDomain (integerShift e r k).range.op (τ '' t) ν := by
      rw [hτt_eq]
      exact hpt
    calc
      Measure.map (· + ((p : Configuration e r k)))
          (volume : Measure (Configuration e r k)) =
          Measure.map (· + ((p : Configuration e r k)))
            ((ν.restrict t).map QuotientAddGroup.mk) := by
              rw [← volume_eq_map_restrict hr ht]
      _ = (ν.restrict t).map
          ((· + ((p : Configuration e r k))) ∘ QuotientAddGroup.mk) := by
            rw [Measure.map_map]
            · exact measurable_add_mk p
            · exact measurable_mk
      _ = (ν.restrict t).map (QuotientAddGroup.mk ∘ τ) := by
            congr 1
      _ = ((ν.restrict t).map τ).map QuotientAddGroup.mk := by
            rw [Measure.map_map]
            · exact measurable_mk
            · fun_prop
      _ = (ν.restrict (τ '' t)).map QuotientAddGroup.mk := by rw [hτt]
      _ = volume := by
            rw [volume_eq_map_restrict hr hpt']

section ProductTorus

variable {n : ι → ℕ} [∀ i, NeZero (n i)]

/-- The flux-sector map is measurable.  On representatives it depends only on the discrete
integer cocycle coordinate. -/
theorem measurable_fluxSector : Measurable (fluxSector n r k (ι := ι)) := by
  refine measurable_from_quotient.2 ?_
  exact (Measurable.of_discrete : Measurable fun z : cocycles ℤ
    (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) ↦
      periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)).comp measurable_snd

/-- The bilinear pairing `⟨d a, F(c)⟩` for a complex source `a` and a real gauge
configuration `c`.  Only the source is complexified. -/
noncomputable def complexSourcePairing
    (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℂ)
    (c : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) : ℂ :=
  ∑ p, coboundary (R := ℂ) (fun i : ι ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) k a p *
      (fieldStrength _ r k c p : ℂ)

/-- The bilinear quadratic form `⟨d a, d a⟩`; it has no complex conjugation. -/
noncomputable def complexSourceEnergy
    (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℂ) : ℂ :=
  ∑ p, coboundary (R := ℂ) (fun i : ι ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) k a p ^ 2

/-- The coefficient of one source coordinate in `⟨d a, F(c)⟩`. -/
noncomputable def sourceCoordinate (b : CubicalCell (∀ i, ZMod (n i)) ι k)
    (c : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) : ℂ :=
  ∑ p, ((coboundary (fun i : ι ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) k
      (Pi.single b 1 : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) p : ℤ) : ℂ) *
        (fieldStrength _ r k c p : ℂ)

/-- The complex source pairing is linear in its source coordinates. -/
theorem complexSourcePairing_eq_sum (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℂ)
    (c : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :
    complexSourcePairing a c = ∑ b, a b * sourceCoordinate b c := by
  classical
  unfold complexSourcePairing
  calc
    ∑ p, coboundary (R := ℂ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k a p *
          (fieldStrength _ r k c p : ℂ) =
        ∑ p, (∑ b, ((coboundary (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k
            (Pi.single b 1 : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) p : ℤ) : ℂ) * a b) *
          (fieldStrength _ r k c p : ℂ) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [coboundary_apply_eq_sum]
    _ =
        ∑ p, ∑ b, a b *
          (((coboundary (fun i : ι ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) k
              (Pi.single b 1 : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) p : ℤ) : ℂ) *
            (fieldStrength _ r k c p : ℂ)) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b, ∑ p, a b *
          (((coboundary (fun i : ι ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) k
              (Pi.single b 1 : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) p : ℤ) : ℂ) *
            (fieldStrength _ r k c p : ℂ)) := Finset.sum_comm
    _ = ∑ b, a b * ∑ p,
          (((coboundary (fun i : ι ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) k
              (Pi.single b 1 : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) p : ℤ) : ℂ) *
            (fieldStrength _ r k c p : ℂ)) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
    _ = ∑ b, a b * sourceCoordinate b c := by
          unfold sourceCoordinate
          rfl

/-- The source-coordinate observable is measurable. -/
theorem measurable_sourceCoordinate
    (b : CubicalCell (∀ i, ZMod (n i)) ι k) :
    Measurable (sourceCoordinate b (n := n) (r := r) (k := k)) := by
  unfold sourceCoordinate
  exact Finset.measurable_sum _ fun p _ ↦ measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply p).comp measurable_fieldStrength))

/-- On a real source the complex pairing is the complexification of the real pairing. -/
theorem complexSourcePairing_ofReal
    (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ)
    (c : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :
    complexSourcePairing (fun b ↦ (a b : ℂ)) c =
      ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) k a p * fieldStrength _ r k c p : ℝ) : ℂ) := by
  have hd := coboundary_map (e := fun i : ι ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) (k := k) Complex.ofRealHom a
  simp only [Complex.ofRealHom_eq_coe] at hd
  unfold complexSourcePairing
  simp_rw [hd]
  push_cast
  rfl

/-- On a real source the complex bilinear energy is the complexification of its real value. -/
theorem complexSourceEnergy_ofReal
    (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    complexSourceEnergy (fun b ↦ (a b : ℂ)) =
      ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) k a p ^ 2 : ℝ) : ℂ) := by
  have hd := coboundary_map (e := fun i : ι ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) (k := k) Complex.ofRealHom a
  simp only [Complex.ofRealHom_eq_coe] at hd
  unfold complexSourceEnergy
  simp_rw [hd]
  push_cast
  rfl

/-- **Sectorwise real source shift** ([RR1, Proposition 3.2, lines 1333--1348]).  For an arbitrary
complex weight `W`, translating by the configuration represented by `(a, 0)` preserves the flux
sector and gives the bilinear Gaussian factor `exp (⟨d a, d a⟩ / 2)`.

Specializing `W` to the zero-source chamber determinant makes `W (c + (a, 0))` the determinant in
the external connection `a`. -/
theorem integral_indicator_fluxSector_exp_pairing_eq_shift (hr : 0 < r)
    (w : Set.powersetCard ι (k + 1) → ℤ) (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ)
    (W : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → ℂ) :
    ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
        (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) k a p * fieldStrength _ r k c p) -
          (∑ p, fieldStrength _ r k c p ^ 2) / 2) : ℂ) * W c) c =
      (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k a p ^ 2) / 2) : ℂ) *
        ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) *
            W (c + ((a, (0 : cocycles ℤ (fun i : ι ↦
              (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1))) :
                Configuration _ r k))) c := by
  letI : (volume : Measure (Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)).IsAddRightInvariant :=
    configuration_volume_isAddRightInvariant hr
  let s : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k :=
    (a, (0 : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)))
  have hs : fluxSector n r k s = 0 := by
    simp [s]
  have hFs : fieldStrength
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k s =
        coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k a := by
    ext p
    simp [s]
  have hsector (c : Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :
      c + s ∈ {c | fluxSector n r k c = w} ↔ c ∈ {c | fluxSector n r k c = w} := by
    simp only [mem_ofPred_eq, map_add, hs, add_zero]
  have h := integral_exp_sum_mul_sub_sum_sq_div_two_mul_eq_shift
    (fieldStrength (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) s
    ({c | fluxSector n r k c = w}.indicator W)
    (addMkMeasurableEquiv
      (a, (0 : cocycles ℤ (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)))).measurableEmbedding
  rw [hFs] at h
  simpa only [s, indicator_apply, hsector, ite_mul, mul_ite, ite_apply, zero_mul, mul_zero]
    using h

/-- **Sectorwise complex source shift** ([RR1, Proposition 3.2, lines 1333--1392]).  Suppose
`Zx` is the entire external partition function whose restriction to real sources is the shifted
integral.  If the zero-source sector weight is integrable and each source-coordinate observable
is bounded on that sector, analytic continuation of the real shift gives

`Z_w[e^{⟨d a,F⟩}] = e^{⟨d a,d a⟩/2} Zx_w(a)`

for every complex cochain `a`.  The configuration remains real; `complexSourcePairing` and
`complexSourceEnergy` complexify only the source and use bilinear, not Hermitian, pairings. -/
theorem integral_indicator_fluxSector_cexp_pairing_eq_entire (hr : 0 < r)
    (w : Set.powersetCard ι (k + 1) → ℤ)
    (W : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → ℂ)
    (Zx : (CubicalCell (∀ i, ZMod (n i)) ι k → ℂ) → ℂ)
    (hZx : Differentiable ℂ Zx)
    (hZx_real : ∀ a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ,
      Zx (fun b ↦ (a b : ℂ)) =
        ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) *
            W (c + ((a, (0 : cocycles ℤ (fun i : ι ↦
              (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1))) :
                Configuration _ r k))) c)
    (hint : Integrable ({c | fluxSector n r k c = w}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) * W c)))
    {C : ℝ} (hC : ∀ b c, fluxSector n r k c = w →
      ‖sourceCoordinate (n := n) (r := r) (k := k) b c‖ ≤ C)
    (a : CubicalCell (∀ i, ZMod (n i)) ι k → ℂ) :
    ∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) * W c *
          Complex.exp (complexSourcePairing a c)) c =
      Complex.exp (complexSourceEnergy a / 2) * Zx a := by
  classical
  let s : Set (Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :=
    {c | fluxSector n r k c = w}
  have hs : MeasurableSet s := by
    exact (measurableSet_singleton w).preimage
      (measurable_fluxSector (n := n) (r := r) (k := k))
  let w₀ : Configuration
      (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → ℂ :=
    s.indicator fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r k c p ^ 2) / 2)) : ℂ) * W c
  let V : CubicalCell (∀ i, ZMod (n i)) ι k →
      Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k → ℂ :=
    fun b ↦ s.indicator (sourceCoordinate (n := n) (r := r) (k := k) b)
  have hVm : ∀ b, AEStronglyMeasurable (V b) := fun b ↦
    ((measurable_sourceCoordinate (n := n) (r := r) (k := k) b).indicator hs).aestronglyMeasurable
  have hVC : ∀ b c, ‖V b c‖ ≤ C := by
    intro b c
    by_cases hc : c ∈ s
    · simpa [V, indicator_apply, hc] using hC b c hc
    · obtain ⟨c₀, hc₀⟩ := fluxSector_surjective (n := n) (r := r) (k := k) w
      have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC b c₀ hc₀)
      simp only [V, indicator_apply, if_neg hc, norm_zero]
      exact hC₀
  let G : (CubicalCell (∀ i, ZMod (n i)) ι k → ℂ) → ℂ := fun z ↦
    Complex.exp (complexSourceEnergy z / 2) * Zx z
  have henergy : Differentiable ℂ
      (complexSourceEnergy (n := n) (k := k) :
        (CubicalCell (∀ i, ZMod (n i)) ι k → ℂ) → ℂ) := by
    have hd := (LinearMap.toContinuousLinearMap
      (coboundary (R := ℂ) (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) k)).differentiable
    unfold complexSourceEnergy
    exact Differentiable.fun_sum fun p _ ↦ ((differentiable_apply p).comp hd).pow 2
  have hG : Differentiable ℂ G :=
    ((henergy.mul_const ((2 : ℂ)⁻¹)).cexp).mul hZx
  have hreal : ∀ z : CubicalCell (∀ i, ZMod (n i)) ι k → ℂ,
      (∀ b, (z b).im = 0) →
      (∫ c, w₀ c * Complex.exp (∑ b, z b * V b c)) = G z := by
    intro z hz
    let aℝ : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ := fun b ↦ (z b).re
    have hza : z = fun b ↦ (aℝ b : ℂ) := by
      ext b
      apply Complex.ext
      · rfl
      · simpa [aℝ] using hz b
    rw [hza]
    have hleft :
        (∫ c, w₀ c * Complex.exp (∑ b, (aℝ b : ℂ) * V b c)) =
          ∫ c, s.indicator (fun c ↦
            (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
                (Pi.single i 1 : ∀ i, ZMod (n i))) k aℝ p *
                fieldStrength _ r k c p) -
              (∑ p, fieldStrength _ r k c p ^ 2) / 2) : ℂ) * W c) c := by
      refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
      by_cases hc : c ∈ s
      · simp only [w₀, V, Set.indicator_of_mem hc]
        rw [← complexSourcePairing_eq_sum, complexSourcePairing_ofReal]
        set P : ℝ := ∑ p, coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k aℝ p * fieldStrength _ r k c p
        set E : ℝ := ∑ p, fieldStrength
          (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k c p ^ 2
        have hexp : Real.exp (-(E / 2)) * Real.exp P = Real.exp (P - E / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (Real.exp (-(E / 2)) : ℂ) * W c * Complex.exp (P : ℂ) =
              ((Real.exp (-(E / 2)) : ℂ) * (Real.exp P : ℂ)) * W c := by
                rw [Complex.ofReal_exp P]
                ring
          _ = (Real.exp (-(E / 2)) * Real.exp P : ℝ) * W c := by push_cast; rfl
          _ = (Real.exp (P - E / 2) : ℂ) * W c := by rw [hexp]
      · simp only [w₀, V, indicator_apply, if_neg hc, zero_mul]
    rw [hleft]
    have hshift := integral_indicator_fluxSector_exp_pairing_eq_shift
      (n := n) hr w aℝ W
    change (∫ c, {c | fluxSector n r k c = w}.indicator (fun c ↦
      (Real.exp ((∑ p, coboundary (R := ℝ) (fun i : ι ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) k aℝ p *
          fieldStrength _ r k c p) -
        (∑ p, fieldStrength _ r k c p ^ 2) / 2) : ℂ) * W c) c) = _
    change _ = Complex.exp (complexSourceEnergy (fun b ↦ (aℝ b : ℂ)) / 2) *
      Zx (fun b ↦ (aℝ b : ℂ))
    rw [hshift, complexSourceEnergy_ofReal, hZx_real, Complex.ofReal_exp]
    congr 2
    push_cast
    rfl
  have hFG := integral_mul_exp_sum_eq_of_eq_on_real hint hVm hVC hG hreal
  have hpoint := congrFun hFG a
  change _ = G a
  rw [← hpoint]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  by_cases hc : c ∈ s
  · have hc' : fluxSector n r k c = w := by simpa [s] using hc
    have hmem : c ∈ {c | fluxSector n r k c = w} := hc'
    simp only [V, Set.indicator_of_mem hc, Set.indicator_of_mem hmem]
    rw [← complexSourcePairing_eq_sum]
  · have hc' : fluxSector n r k c ≠ w := by simpa [s] using hc
    have hnot : c ∉ {c | fluxSector n r k c = w} := hc'
    simp only [V, indicator_apply, if_neg hc, if_neg hnot, zero_mul]

end ProductTorus

end AbelianGauge
