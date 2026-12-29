/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.NewAverageTransfer
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette

/-!
# Gauge covariance of the new averages

The new averages transform by the quotient of their normalisers and the restricted fine
gauge. This file owns that exact covariance and its one-step recursion. Products retain
their order in the possibly noncommutative unitary group.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N K : ℕ} [NeZero L] [NeZero N]
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- The pair gauge average has factors `exp(-i θ(h · V)) h(c) exp(i θ(V))`, in this
order, at the background `V₀`. It is the relative normaliser transformation associated
with the new averages of Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105). -/
noncomputable def stepPairGaugeAverage (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (L M : ℕ) (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M) : unitary A :=
  (selfAdjoint.expUnitary (stepNewGauge F L M V₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) z))⁻¹ *
    h (torusBlockCenter L M z) * selfAdjoint.expUnitary (stepNewGauge F L M V₀ V z)

/-- The quotient `a(w · W)⁻¹ w a(W)` compares the normalisers at a fixed background.
It acts on the new averages of Bałaban, CMP 98 (1985), p. 31, (89)–(91). -/
noncomputable def towerNormalizerQuotient
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    (ι → ZMod (towerSize L N i)) → unitary A :=
  (towerNewNormalizer F U
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i)⁻¹ *
    levelGaugeN A L N K w i * towerNewNormalizer F U W i

omit [NeZero L] [NeZero N] in
/-- On the unitary logarithm branch the correction exponent is the relative logarithmic
average itself, as in Bałaban, CMP 98 (1985), p. 32, (105). -/
theorem I_smul_stepNewGauge_eq_of_localLog {M : ℕ} {r : ℝ}
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (z : ι → ZMod M)
    (hrel : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
          1‖ < r) :
    I • (stepNewGauge F L M V₀ V z : A) =
      relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) := by
  let S : A := contourAverage F L fun _ Γ ↦ (Unitary.argSelfAdjoint
    (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
      (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹) : A)
  have hR : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) = I • S := by
    rw [← contourAverage_smul_complex]
    unfold relativeLogAverage contourAverage
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
    exact congrArg _ (hlog _ (hrel q hq Γ hΓ))
  have hS : S ∈ selfAdjoint A :=
    contourAverage_mem_selfAdjoint fun _ _ ↦ (Unitary.argSelfAdjoint _).2
  have he : -(I • relativeLogAverage F L (Pi.single · 1) V₀ V
      (torusBlockCenter L M z)) = S := by
    rw [hR, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [hR, stepNewGauge, he]
  exact congrArg (I • ·) (congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨S, hS⟩))

omit [NeZero L] [NeZero N] in
/-- On the two relative logarithm branches the unitary pair average is the units-valued
factor used in the complex pair formula. The factors retain their noncommutative order. -/
theorem toUnits_stepPairGaugeAverage {M : ℕ} {r : ℝ}
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M)
    (hrel : ∀ X ∈ ({V, (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V)} : Set _),
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) X (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
            1‖ < r) :
    Unitary.toUnits (stepPairGaugeAverage F L M V₀ V h z) =
      expUnit (-relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀)
        (Unitary.toUnits ∘ gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V) (torusBlockCenter L M z)) *
        Unitary.toUnits (h (torusBlockCenter L M z)) *
      expUnit (relativeLogAverageUnits (Pi.single · 1) F L
        (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) (torusBlockCenter L M z)) := by
  have hθ := I_smul_stepNewGauge_eq_of_localLog F hlog V₀ V z (hrel V (by simp))
  have hθh := I_smul_stepNewGauge_eq_of_localLog F hlog V₀
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) z
    (hrel _ (by simp))
  apply Units.ext
  simp only [stepPairGaugeAverage, Unitary.val_toUnits_apply, Submonoid.coe_mul,
    expUnitary_inv, selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, smul_neg,
    Units.val_mul, coe_expUnit, hθ, hθh, relativeLogAverageUnits_toUnits]

/-- Vanishing root-field corrections force the tower normaliser to be `1` on any family
of regions closed under taking the finer sites of a block. This is the induction in
Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105), for arbitrary contour choices. -/
theorem towerNewNormalizer_eq_one_of_stepNewGauge_eq_zero
    {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (hF : IsContourChoice F)
    (U₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (i : ℕ) → Finset (ι → ZMod (towerSize L N i)))
    (hS : ∀ i < K, ∀ x : ι → ZMod (towerSize L N (i + 1)),
      torusBlockIndex L (towerSize L N i) x ∈ S i → x ∈ S (i + 1))
    (hzero : ∀ i < K, ∀ z ∈ S i,
      stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1))
        (levelFieldN A L N K W (i + 1)) z = 0) :
    ∀ i ≤ K, ∀ z ∈ S i, towerNewNormalizer F U₀ W i z = 1 := by
  intro i hi
  induction hm : K - i generalizing i with
  | zero =>
    intro z _
    rw [towerNewNormalizer_of_le F U₀ W (by omega)]
    rfl
  | succ m ih =>
    intro z hz
    have hiK : i < K := by omega
    have hblk (x : ι → ZMod (towerSize L N (i + 1)))
        (hx : torusBlockIndex L (towerSize L N i) x = z) : x ∈ S (i + 1) :=
      hS i hiK x (hx.symm ▸ hz)
    have havg (b : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι)
        (hs : b.site ∈ S (i + 1)) (ht : b.target (Pi.single · 1) ∈ S (i + 1)) :
        towerNewAverage F U₀ W (i + 1) b = levelFieldN A L N K W (i + 1) b := by
      rw [towerNewAverage_eq_gaugeTransform]
      simp only [gaugeTransform_apply, Pi.inv_apply,
        ih (i + 1) (by omega) (by omega) _ hs,
        ih (i + 1) (by omega) (by omega) _ ht, inv_one, one_mul, mul_one]
    have hθ := stepNewGauge_congr F (levelFieldN A L N K U₀ (i + 1))
      (towerNewAverage F U₀ W (i + 1)) (levelFieldN A L N K W (i + 1)) z
      (fun q hq Γ hΓ ↦ pathHolonomy_congr fun l hl ↦ by
        obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
        obtain ⟨hs, ht⟩ :=
          torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl
        exact havg l (hblk _ hs) (hblk _ ht))
    rw [towerNewNormalizer_of_lt F U₀ W hiK,
      ih (i + 1) (by omega) (by omega) _ (hblk _ (torusBlockIndex_torusBlockCenter z)),
      hθ, hzero i hiK z hz, selfAdjoint.expUnitary_zero, mul_one]


/-- The new average of a gauge transform is obtained by the normaliser quotient acting on
the new average, with factors in the order `a(w · W)⁻¹ w a(W)`.
This follows from the normaliser identity of Bałaban, CMP 98 (1985), p. 31, (89)–(91).
There are no quantitative constants or smallness assumptions. -/
theorem towerNewAverage_gaugeTransform
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i ≤ K) :
    towerNewAverage F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        ((towerNewNormalizer F U
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i)⁻¹ *
          levelGaugeN A L N K w i * towerNewNormalizer F U W i)
        (towerNewAverage F U W i) := by
  rw [towerNewAverage_eq_gaugeTransform, levelFieldN_gaugeTransform w W hi,
    towerNewAverage_eq_gaugeTransform, ← gaugeTransform_mul, ← gaugeTransform_mul]
  congr 1
  group

omit [NeZero L] [NeZero N] in
/-- At the finest level the normaliser quotient is the original gauge transformation.
This is the initial condition for the recursion of Bałaban, CMP 98 (1985), p. 31, (89)–(91). -/
theorem towerNormalizerQuotient_self
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    towerNormalizerQuotient F U w W K = w := by
  simp [towerNormalizerQuotient, towerNewNormalizer_of_le F U _ (le_refl K)]

/-- Each coarser normaliser quotient is the pair gauge average of the next quotient.
The order follows the normaliser recursion of Bałaban, CMP 98 (1985), p. 31, (89)–(91).
There are no quantitative constants or smallness assumptions. -/
theorem towerNormalizerQuotient_succ
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i < K) :
    towerNormalizerQuotient F U w W i =
      stepPairGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerNewAverage F U W (i + 1)) (towerNormalizerQuotient F U w W (i + 1)) := by
  funext z
  simp only [towerNormalizerQuotient, stepPairGaugeAverage, Pi.mul_apply, Pi.inv_apply]
  rw [towerNewNormalizer_of_lt F U _ hi, towerNewNormalizer_of_lt F U W hi,
    towerNewAverage_gaugeTransform F U w W (show i + 1 ≤ K by omega),
    levelGaugeN_succ w hi z]
  change _ = (selfAdjoint.expUnitary _)⁻¹ *
    ((towerNewNormalizer F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) (i + 1)
        (torusBlockCenter L (towerSize L N i) z))⁻¹ *
      levelGaugeN A L N K w (i + 1) (torusBlockCenter L (towerSize L N i) z) *
      towerNewNormalizer F U W (i + 1) (torusBlockCenter L (towerSize L N i) z)) * _
  group
  rfl

omit [NeZero L] [NeZero N] in
/-- The pair average at equal fields is the ordinary gauge average of Bałaban,
CMP 98 (1985), p. 30, (78). The logarithm radius is chosen before the block factor, torus,
contour family, background and gauge transformation. -/
theorem stepPairGaugeAverage_self :
    ∃ ρ > 0, ∀ (L M : ℕ) [NeZero L] [NeZero M]
      (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M),
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ V) (Unitary.toUnits ∘ h)
          (torusBlockCenter L M z) Γ : Aˣ) : A) - 1‖ < ρ) →
      Unitary.toUnits (stepPairGaugeAverage F L M V V h z) =
        gaugeTransformAverage F L M (Unitary.toUnits ∘ V) (Unitary.toUnits ∘ h) z := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρu, hρu, -, hu⟩ := exists_ball_localLog_unitary A
  obtain ⟨ρc, hρc, C, hC, hc⟩ := exists_localLog_conj A
  obtain ⟨ρi, hρi, hi⟩ := Metric.eventually_nhds_iff.1 (eventually_localLog_inv ℂ A)
  refine ⟨min ρu (min ρc ρi), lt_min hρu (lt_min hρc hρi), ?_⟩
  intro L M _ _ F V h z hsmall
  let c := torusBlockCenter L M z
  let R (Γ : List (ι × Bool)) : unitary A :=
    (h c)⁻¹ * pathHolonomy (Pi.single · 1) V c Γ *
      h (pathEnd (Pi.single · 1) c Γ) * (pathHolonomy (Pi.single · 1) V c Γ)⁻¹
  have hR (Γ : List (ι × Bool)) : Unitary.toUnits (R Γ) =
      relTransport (Pi.single · 1) (Unitary.toUnits ∘ V) (Unitary.toUnits ∘ h) c Γ := by
    simp only [R, relTransport, map_mul, map_inv, map_pathHolonomy, Function.comp_apply]
  have hsmall' (q : ι → ℤ) (hq : q ∈ blockOffsets L) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ F q) : ‖(R Γ : A) - 1‖ < min ρu (min ρc ρi) := by
    have hs := hsmall q hq Γ hΓ
    change ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ V)
      (Unitary.toUnits ∘ h) c Γ : Aˣ) : A) - 1‖ < _ at hs
    rwa [← hR Γ, Unitary.val_toUnits_apply] at hs
  have hp (Γ : List (ι × Bool)) :
      pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) c Γ *
        (pathHolonomy (Pi.single · 1) V c Γ)⁻¹ = h c * (R Γ)⁻¹ * (h c)⁻¹ := by
    rw [pathHolonomy_gaugeTransform]
    dsimp only [R]
    group
  have hrel (q : ι → ℤ) (hq : q ∈ blockOffsets L) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ F q) :
      ‖((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) c Γ *
        (pathHolonomy (Pi.single · 1) V c Γ)⁻¹ : unitary A) : A) - 1‖ < ρu := by
    rw [hp]
    have hn := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (h c)⁻¹ (R Γ)⁻¹
    simp only [inv_inv, CStarRing.norm_coe_unitary_inv_sub_one] at hn
    rw [hn]
    exact (hsmall' q hq Γ hΓ).trans_le (min_le_left _ _)
  have hterm (q : ι → ℤ) (hq : q ∈ blockOffsets L) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ F q) :
      localLog ℂ A ((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) c Γ *
        (pathHolonomy (Pi.single · 1) V c Γ)⁻¹ : unitary A) : A) =
        -((h c : A) * localLog ℂ A (R Γ : A) * ((h c)⁻¹ : unitary A)) := by
    have hn := hsmall' q hq Γ hΓ
    have hni : ‖(R Γ : A) - 1‖ < ρi :=
      hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hnc : ‖((R Γ)⁻¹ : unitary A) - (1 : A)‖ < ρc := by
      rw [CStarRing.norm_coe_unitary_inv_sub_one]
      exact hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hprod : ‖(h c : A)‖ * ‖(((h c)⁻¹ : unitary A) : A)‖ ≤ 1 :=
      (mul_le_mul (norm_coe_unitary_le_one _) (norm_coe_unitary_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hconj := (hc _ hnc).2.2 (Unitary.toUnits (h c))
      ((mul_le_of_le_one_left (norm_nonneg _) hprod).trans_lt hnc)
    have hinv := hi (y := (R Γ : A)) (by rwa [dist_eq_norm]) (Unitary.toUnits (R Γ)) rfl
    simp only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply] at hconj hinv
    rw [hp]
    simp only [Submonoid.coe_mul] at ⊢
    rw [hconj, hinv, mul_neg, neg_mul]
  have hav : relativeLogAverage F L (Pi.single · 1) V
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) c =
      -((h c : A) * gaugeTransformAverageLog F L M
        (Unitary.toUnits ∘ V) (Unitary.toUnits ∘ h) z * ((h c)⁻¹ : unitary A)) := by
    unfold relativeLogAverage gaugeTransformAverageLog
    rw [mul_contourAverage_mul]
    simp only [contourAverage, ← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
    rw [hterm q hq Γ hΓ, ← hR Γ, Unitary.val_toUnits_apply]
  have hθ := I_smul_stepNewGauge_eq_of_localLog F hu V
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) z hrel
  apply Units.ext
  simp only [stepPairGaugeAverage, stepNewGauge_self, selfAdjoint.expUnitary_zero, mul_one,
    Unitary.val_toUnits_apply, Submonoid.coe_mul, expUnitary_inv,
    selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, smul_neg]
  have hexp := exp_units_conj (Unitary.toUnits (h c))
    (gaugeTransformAverageLog F L M (Unitary.toUnits ∘ V) (Unitary.toUnits ∘ h) z)
  simp only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply] at hexp
  rw [hθ, hav, neg_neg, hexp, coe_gaugeTransformAverage]
  change (h c : A) * _ * (((h c)⁻¹ : unitary A) : A) * (h c : A) = (h c : A) * _
  rw [mul_assoc, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
    mul_one]

end LatticeGauge

/-- info:
'LatticeGauge.towerNewAverage_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_gaugeTransform

/-- info:
'LatticeGauge.I_smul_stepNewGauge_eq_of_localLog' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.I_smul_stepNewGauge_eq_of_localLog

/-- info:
'LatticeGauge.towerNormalizerQuotient_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNormalizerQuotient_self

/-- info:
'LatticeGauge.towerNormalizerQuotient_succ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNormalizerQuotient_succ

/-- info:
'LatticeGauge.stepPairGaugeAverage_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPairGaugeAverage_self

/-- info:
'LatticeGauge.towerNewNormalizer_eq_one_of_stepNewGauge_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewNormalizer_eq_one_of_stepNewGauge_eq_zero

/-- info:
'LatticeGauge.toUnits_stepPairGaugeAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toUnits_stepPairGaugeAverage

/-- info:
'LatticeGauge.stepPairGaugeAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPairGaugeAverage

/-- info:
'LatticeGauge.towerNormalizerQuotient' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNormalizerQuotient
