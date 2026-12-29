/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepPairFunction
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog

/-!
# Pair identities for the YM3 shift substitution

YM3_main.tex @5d883a6, L40043–40046 and II-50-42 (L40949–40955). On its logarithm domain,
the pair of `P ∔ (A, K)` is `(exp(i η A) U(P), J(P) + K)`. The logarithm is the existing
Banach-algebra series, whose exponential is the original matrix on the unit ball.
The logarithm-domain estimates for the actual shifted source core are separate obligations.
-/

@[expose] public section

noncomputable section

namespace LatticeGauge.LargeField

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι n X : Type*} [Fintype n] [DecidableEq n] [AddCommGroup X]

/-- The logarithms used by the source shift substitution lie in the unit balls of the
existing series (YM3 L40043–40046). This names only the logarithm domain. -/
def shiftTripleLogDefined (η : ℝ) (P : Triple ι n X)
    (S : Form ι n X × Form ι n X) : Prop :=
  ∀ l, ‖(expField (fun l ↦ (η : ℂ) • (S.1 l : Matrix n n ℂ)) l *
    expField (fun l ↦ (η : ℂ) • (P.2.1 l : Matrix n n ℂ)) l : Matrix n n ℂ) - 1‖ < 1

omit [AddCommGroup X] in
/-- The source logarithm domain contains the zero shift at every unperturbed real field. -/
theorem shiftTripleLogDefined_zero (η : ℝ)
    (U : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ) (J : Form ι n X) :
    shiftTripleLogDefined η (U, 0, J) 0 := by
  intro l
  simp [expField, expUnit_zero]

omit [AddCommGroup X] in
/-- A pointwise size check suffices for the substitution logarithms (YM3 L40043–40046).
The threshold is the exact exponential unit-ball estimate: the two exponent norms sum
to less than `log 2`. This does not assume or assert a bound on the constructed shift. -/
theorem shiftTripleLogDefined_of_norm (η : ℝ) (P : Triple ι n X)
    (S : Form ι n X × Form ι n X)
    (h : ∀ l, |η| * (‖S.1 l‖ + ‖P.2.1 l‖) < Real.log 2) :
    shiftTripleLogDefined η P S := by
  intro l
  have he : Real.exp (|η| * (‖S.1 l‖ + ‖P.2.1 l‖)) < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr (h l)
  have hb := norm_exp_mul_exp_sub_one_le
    (Complex.I • (η : ℂ) • (S.1 l : Matrix n n ℂ))
    (Complex.I • (η : ℂ) • (P.2.1 l : Matrix n n ℂ))
  simp only [norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hb
  rw [← mul_add] at hb
  change Real.exp (|η| * (‖(S.1 l : Matrix n n ℂ)‖ + ‖(P.2.1 l : Matrix n n ℂ)‖)) < 2 at he
  exact hb.trans_lt (by linarith)

/-- The pair of the shifted triple is the shifted pair (YM3 L40043–40046), provided the
matrix logarithms are in their unit balls. At most three colours makes these logarithms
traceless; the source has two colours. This is an identity on the substitution domain,
not an assertion that the source core is contained in that domain. -/
theorem triplePair_shiftTriple (η : ℝ) (hn : Fintype.card n < 4)
    (P : Triple ι n X) (S : Form ι n X × Form ι n X)
    (hlog : shiftTripleLogDefined η P S) :
    triplePair η (shiftTriple n η P S) =
      (expField (fun l ↦ (η : ℂ) • (S.1 l : Matrix n n ℂ)) * (triplePair η P).1,
        (triplePair η P).2 + fun l ↦ (S.2 l : Matrix n n ℂ)) := by
  by_cases hη : η = 0
  · subst η
    apply Prod.ext
    · funext l
      simp [triplePair, twistedField, shiftTriple, expField, expUnit_zero]
    · rfl
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ rfl)
  let W := expField (fun l ↦ (η : ℂ) • (S.1 l : Matrix n n ℂ)) l *
    expField (fun l ↦ (η : ℂ) • (P.2.1 l : Matrix n n ℂ)) l
  have htrS : (S.1 l : Matrix n n ℂ).trace = 0 := (S.1 l).2
  have htrP : (P.2.1 l : Matrix n n ℂ).trace = 0 := (P.2.1 l).2
  have hdet : (W : Matrix n n ℂ).det = 1 := by
    simp only [W, Units.val_mul, coe_expField, Matrix.det_mul, Matrix.det_exp_l2Op,
      Matrix.trace_smul, htrS, htrP, smul_zero, Complex.exp_zero, mul_one]
  have htr : (seriesLog ℂ (W : Matrix n n ℂ)).trace = 0 :=
    Matrix.trace_seriesLog_eq_zero_of_det_eq_one (hlog l) hdet hn
  have hc : (toTraceless n ((Complex.I * (η : ℂ))⁻¹ • seriesLog ℂ (W : Matrix n n ℂ)) :
      Matrix n n ℂ) = (Complex.I * (η : ℂ))⁻¹ • seriesLog ℂ (W : Matrix n n ℂ) := by
    rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero]
    rw [Matrix.trace_smul, htr, smul_zero]
  have hi : (η : ℂ) * Complex.I * (Complex.I * (η : ℂ))⁻¹ = 1 := by
    rw [mul_comm (η : ℂ), mul_inv_cancel₀]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hη)
  apply Units.ext
  simp only [triplePair, twistedField, shiftTriple, Pi.mul_apply, Units.val_mul, coe_expUnit]
  change exp ((η : ℂ) • Complex.I •
      (toTraceless n ((Complex.I * (η : ℂ))⁻¹ • seriesLog ℂ (W : Matrix n n ℂ)) :
        Matrix n n ℂ)) * _ = _
  rw [hc, smul_smul, smul_smul, hi, one_smul]
  rw [exp_seriesLog (b := (W : Matrix n n ℂ)) (hlog l)]
  simp only [W, Units.val_mul, expField, coe_expUnit, smul_smul, mul_comm (η : ℂ), mul_assoc]

/-- Substitution preserves equality of represented pairs on its logarithm domain.
Both representations retain their own domain check (YM3 L40043–40046). -/
theorem triplePair_shiftTriple_congr (η : ℝ) (hn : Fintype.card n < 4)
    {P P' : Triple ι n X} (S : Form ι n X × Form ι n X)
    (hP : triplePair η P = triplePair η P')
    (hlog : shiftTripleLogDefined η P S) (hlog' : shiftTripleLogDefined η P' S) :
    triplePair η (shiftTriple n η P S) = triplePair η (shiftTriple n η P' S) := by
  rw [triplePair_shiftTriple η hn P S hlog, triplePair_shiftTriple η hn P' S hlog', hP]

omit [AddCommGroup X] in
/-- "The logarithm and the substitution are locally holomorphic" (YM3 L40049).
The substitution is jointly holomorphic in the perturbation, current and shift on its
logarithm domain, on every fixed-real-field slice. Holomorphy of the constructed shift
and the actual rays is separate. -/
theorem analyticAt_shiftTriple [Fintype ι] [Fintype X] (η : ℝ)
    (U : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ)
    (T : (Form ι n X × Form ι n X) × (Form ι n X × Form ι n X))
    (hlog : shiftTripleLogDefined η (U, T.1) T.2) :
    AnalyticAt ℂ (fun Q : (Form ι n X × Form ι n X) × (Form ι n X × Form ι n X) ↦
      (shiftTriple n η (U, Q.1) Q.2).2) T := by
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro l
    have hP : AnalyticAt ℂ (fun Q :
        (Form ι n X × Form ι n X) × (Form ι n X × Form ι n X) ↦
        (Q.1.1 l : Matrix n n ℂ)) T :=
      ((tracelessSubmodule n).subtypeL.analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink X ι ↦ tracelessSubmodule n) l).analyticAt _).comp
          (analyticAt_fst.comp analyticAt_fst))
    have hS : AnalyticAt ℂ (fun Q :
        (Form ι n X × Form ι n X) × (Form ι n X × Form ι n X) ↦
        (Q.2.1 l : Matrix n n ℂ)) T :=
      ((tracelessSubmodule n).subtypeL.analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink X ι ↦ tracelessSubmodule n) l).analyticAt _).comp
          (analyticAt_fst.comp analyticAt_snd))
    have heP := (exp_analytic (𝕂 := ℂ) _).comp
      ((hP.const_smul (c := (η : ℂ))).const_smul (c := Complex.I))
    have heS := (exp_analytic (𝕂 := ℂ) _).comp
      ((hS.const_smul (c := (η : ℂ))).const_smul (c := Complex.I))
    have hl := (analyticOnNhd_seriesLog ℂ _ (by
      simpa only [Metric.mem_ball, dist_eq_norm, expField, coe_expUnit,
        Function.comp_apply, Pi.mul_apply, Pi.smul_apply] using hlog l)).comp
        (heS.mul heP)
    exact ((toTraceless n).analyticAt _).comp
      (hl.const_smul (c := (Complex.I * (η : ℂ))⁻¹))
  · exact (analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.comp analyticAt_snd)

section Actual

variable [Fintype ι] [LinearOrder ι] (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N]

/-- The logarithm domain at the exact arguments of the actual local-term substitution
(II-50-42, L40949–40955): the restricted triple, the constructed shift, both scale factors
and the restriction of that shift. It asserts no source-core admission estimate. -/
def actualSubstitutionLogDefined (j : ℕ) (X : Region ι D.L N K D.M j)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) (a : ℂ) : Prop :=
  shiftTripleLogDefined (levelSpacing D.L j)
    (restrictTriple D N K (k + 1) j (domainSites (towerSize D.L N K) D.M D.L j X) P)
    (restrictShift (domainSites (towerSize D.L N K) D.M D.L j X)
      ((a * (levelSpacing D.L (k - j) : ℂ)) • (actualShift D N K k Y P 𝒜 s).1,
        (a * ((levelSpacing D.L (k - j) ^ 3 : ℝ) : ℂ)) •
          (actualShift D N K k Y P 𝒜 s).2))

/-- The actual substituted term preserves the represented pair wherever its two logarithms
are defined (II-50-42). This applies to every local term, including each octet-evaluated
term of the narrow families, without any premise about that term. -/
theorem substitutedTerm_actualShift_congr (hn : Fintype.card n < 4)
    (j : ℕ) (hj : j ≤ k + 1) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) (a : ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hlog : actualSubstitutionLogDefined D N K k j X Y P 𝒜 s a)
    (hlog' : actualSubstitutionLogDefined D N K k j X Y P' 𝒜 s a) :
    substitutedTerm D N K k j (actualShift D N K k) X f Y P 𝒜 s a =
      substitutedTerm D N K k j (actualShift D N K k) X f Y P' 𝒜 s a := by
  have hs := actualShift_congr D N K k Y 𝒜 s hP
  unfold actualSubstitutionLogDefined at hlog hlog'
  rw [← hs] at hlog'
  unfold substitutedTerm
  rw [← hs]
  exact congrArg f (triplePair_shiftTriple_congr _ hn _
    (triplePair_restrictTriple_congr D N K hj _ hP) hlog hlog')

open Classical in
/-- The logarithm domain at all reads of a rooted one-term difference (II-50-43,
L40982–40987): its Boolean vertices and its subtracted value at zero. -/
def actualTermDifferenceLogDefined (j : ℕ) (X : Region ι D.L N K D.M j)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : Prop :=
  actualSubstitutionLogDefined D N K k j X Y P 𝒜 0 1 ∧
    ∀ S ∈ (Y \ liftRegion D.L N K D.M j k X).powerset,
      actualSubstitutionLogDefined D N K k j X Y P 𝒜
        (Set.indicator (↑(S ∪ liftRegion D.L N K D.M j k X)) 1) 1

open Classical in
/-- The actual one-term potential preserves the pair if its logarithms are in the source
balls at exactly the vertices read by its rooted difference and at zero (II-50-43,
L40982–40987). No unbounded parameter-domain hypothesis is imposed. -/
theorem termDifferencePotential_actualShift_congr (hn : Fintype.card n < 4)
    (j : ℕ) (hj : j ≤ k + 1) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hlog : ∀ Q ∈ ({P, P'} : Set (Triple ι n (BareSite ι D.L N K))),
      actualTermDifferenceLogDefined D N K k j X Y Q 𝒜) :
    termDifferencePotential D N K k j (actualShift D N K k) X f Y P 𝒜 =
      termDifferencePotential D N K k j (actualShift D N K k) X f Y P' 𝒜 := by
  have h0 := substitutedTerm_actualShift_congr D N K k hn j hj X f Y 𝒜 0 1 hP
    (hlog P (by simp)).1 (hlog P' (by simp)).1
  simp only [termDifferencePotential, starredRootedDifference, rootedDifference_eq]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [substitutedTerm_actualShift_congr D N K k hn j hj X f Y 𝒜 _ 1 hP
    ((hlog P (by simp)).2 S hS) ((hlog P' (by simp)).2 S hS), h0]

open Classical in
/-- The logarithm domains of the four source families of the actual fourth potential
(II-52-79, L41143–41154). Each clause retains exactly that family's level, domain,
pointing, width and lift conditions. No estimate or existence theorem is stored here. -/
def actualFourthPotentialLogDefined (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : Prop :=
  (∀ j ∈ Finset.Icc 1 k, ∀ z : ι → ZMod (towerSize D.L N (K - j)),
    ∀ X : Region ι D.L N K D.M j,
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
        z ∈ domainPoints D.L N K D.M j X ∧ ¬ IsNarrowAt D.L N K D.M k j z X ∧
          liftRegion D.L N K D.M j k X ⊆ Y →
        actualTermDifferenceLogDefined D N K k j X Y P 𝒜) ∧
  (∀ j ∈ Finset.Ico 1 k, ∀ z : ι → ZMod (towerSize D.L N (K - j)),
    liftRegion D.L N K D.M k k (octetDomain D.L N K D.M k j z) ⊆ Y →
      actualTermDifferenceLogDefined D N K k k (octetDomain D.L N K D.M k j z) Y P 𝒜) ∧
  (∀ j ∈ Finset.Icc 1 k, ∀ X : Region ι D.L N K D.M j,
    IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
      ¬ IsNarrow D.L N K D.M k j X ∧ liftRegion D.L N K D.M j k X ⊆ Y →
        actualTermDifferenceLogDefined D N K k j X Y P 𝒜) ∧
  (∀ j ∈ Finset.Ico 1 k, ∀ X : Region ι D.L N K D.M j,
    IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
      IsNarrow D.L N K D.M k j X ∧
        liftRegion D.L N K D.M k k
          (octetDomain D.L N K D.M k j (regionFirstSite D.L N K D.M j X)) ⊆ Y →
      actualTermDifferenceLogDefined D N K k k
        (octetDomain D.L N K D.M k j (regionFirstSite D.L N K D.M j X)) Y P 𝒜)

/-- At height zero all four logarithm-domain obligations are empty, as are the source
families (L41166). This witnesses the domain at the actual first step. -/
theorem actualFourthPotentialLogDefined_zero (Y : Region ι D.L N K D.M 0)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (0 + 1)))) :
    actualFourthPotentialLogDefined D N K 0 Y P 𝒜 := by
  simp [actualFourthPotentialLogDefined]

open Classical in
/-- All four source families of the fourth potential preserve the represented pair at
the constructed shift, on their exact logarithm domains (II-52-78/79, L41143–41162).
The estimates putting the full source core in these domains are not assumed proved. -/
theorem fourthPotentialAt_actualShift_congr (hn : Fintype.card n < 4)
    (oc : List ι) (aorb rB r : ℝ)
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i)
    (old : EarlierArray ι n D.L N K D.M k) (Y : Region ι D.L N K D.M k)
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hlog : actualFourthPotentialLogDefined D N K k Y P 𝒜)
    (hlog' : actualFourthPotentialLogDefined D N K k Y P' 𝒜) :
    fourthPotentialAt D oc aorb rB r N K A k old (actualShift D N K k) Y P 𝒜 =
      fourthPotentialAt D oc aorb rB r N K A k old (actualShift D N K k) Y P' 𝒜 := by
  have ht (j : ℕ) (hj : j ≤ k + 1) (X : Region ι D.L N K D.M j)
      (f : Pair ι n (BareSite ι D.L N K) → ℂ)
      (h : actualTermDifferenceLogDefined D N K k j X Y P 𝒜)
      (h' : actualTermDifferenceLogDefined D N K k j X Y P' 𝒜) :
      termDifferencePotential D N K k j (actualShift D N K k) X f Y P 𝒜 =
        termDifferencePotential D N K k j (actualShift D N K k) X f Y P' 𝒜 := by
    apply termDifferencePotential_actualShift_congr D N K k hn j hj X f Y 𝒜 hP
    intro Q hQ
    rcases Set.mem_insert_iff.1 hQ with rfl | hQ
    · exact h
    · simpa only [Set.mem_singleton_iff.1 hQ] using h'
  simp only [fourthPotentialAt]
  apply congrArg₂ (fun a b : ℂ ↦ a + b)
  · apply congrArg₂ (fun a b : ℂ ↦ a + b)
    · apply congrArg₂ (fun a b : ℂ ↦ a + b)
      · unfold widePointedPotential
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        apply finsum_congr
        intro X
        apply finsum_congr
        intro hX
        exact ht j (by have := (Finset.mem_Icc.1 hj).2; omega) X _
          (hlog.1 j hj z X hX) (hlog'.1 j hj z X hX)
      · unfold narrowPointedPotential
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        split
        next hz => exact ht k (Nat.le_succ k) _ _ (hlog.2.1 j hj z hz) (hlog'.2.1 j hj z hz)
        next => rfl
    · unfold wideUnpointedPotential
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      apply finsum_congr
      intro X
      apply finsum_congr
      intro hX
      exact ht j (by have := (Finset.mem_Icc.1 hj).2; omega) X _
        (hlog.2.2.1 j hj X hX) (hlog'.2.2.1 j hj X hX)
  · unfold narrowUnpointedPotential
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    apply finsum_congr
    intro X
    apply finsum_congr
    intro hX
    exact ht k (Nat.le_succ k) _ _ (hlog.2.2.2 j hj X hX) (hlog'.2.2.2 j hj X hX)

/-- The fourth potential in the actual scalar coordinates preserves the pair on the
four families' logarithm domains (II-52-78 at `𝒜 = g B`). -/
theorem fourthPotential_actualShift_congr {κ : Type*} [Fintype κ]
    (hn : Fintype.card n < 4) (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (Y : Region ι D.L N K D.M k)
    {P P' : Triple ι n (BareSite ι D.L N K)} (B : NonpivotCoord κ D N K k Y → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hlog : actualFourthPotentialLogDefined D N K k Y P
      (potentialCoupling t • coordinateField D N K k b Y B))
    (hlog' : actualFourthPotentialLogDefined D N K k Y P'
      (potentialCoupling t • coordinateField D N K k b Y B)) :
    fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
        (stepMean D N) k t b old (actualShift D N K k) Y P B =
      fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
        (stepMean D N) k t b old (actualShift D N K k) Y P' B :=
  fourthPotentialAt_actualShift_congr D N K k hn _ _ _ _ _ old Y _ hP hlog hlog'

/-- On any set whose actual substitutions lie in the logarithm domain, the actual fourth
potential is a function of the pair. Applying this lemma to the full source core still
requires its source-domain estimate; the set is not replaced by a smaller core. -/
theorem isPairFunction_fourthPotential_of_logDefined {κ : Type*} [Fintype κ]
    (hn : Fintype.card n < 4) (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (Y : Region ι D.L N K D.M k)
    (B : NonpivotCoord κ D N K k Y → ℂ) (𝒰 : Set (Triple ι n (BareSite ι D.L N K)))
    (hlog : ∀ P ∈ 𝒰, actualFourthPotentialLogDefined D N K k Y P
      (potentialCoupling t • coordinateField D N K k b Y B)) :
    IsPairFunction ι n 𝒰 (levelSpacing D.L (k + 1))
      (fun P ↦ fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
        (stepMean D N) k t b old (actualShift D N K k) Y P B) :=
  fun _ h _ h' hP ↦ fourthPotential_actualShift_congr D N K k hn t b old Y B hP
    (hlog _ h) (hlog _ h')

end Actual

end LatticeGauge.LargeField
