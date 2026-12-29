/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Faithful
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Injective

/-!
# The trivial triple in the analytic cores

`YM3/YM3_main.tex` (upstream `5d883a6`), L59291–59293: "Let the real local families `E^{(j)}` of
the progression be defined on their analytic cores, including the trivial triple". The cores
`𝒰°_j(X; b₀, b₁, c₀)` (II-16-12, `analyticCoreTriple`) are cut from the simple domains by the tower
condition (`IsTowerBackground`) for the datum of `𝐔` and of `U`; at the trivial triple both
fields are the flat field `1`.

* `lieMeanExtendedBlockAverageMap_one`, `ConstructionData.stepMean_one`: the one-step map `𝓜` of
  (I-3-49)–(I-3-50) fixes the flat field (every intrinsic logarithm is that of `1`, i.e. `0`);
* `ConstructionData.finestAverage_stepMean_one`, `finestComplexAverage_one`,
  `finestComplexAverageDefined_one`: the real and the complex averaged data of the flat field are
  flat and defined;
* `axialCritical_flat`: over the flat datum YM3's axial critical representative is the flat field
  (the flat field satisfies the defining conditions; on the domain the solution is unique, off it
  the value is `1`);
* `trivialTriple_mem_analyticCoreTriple_of_isBackgroundContinuation`: **reduction of "the trivial
  triple lies in every analytic core" (L59291–59293) to the existence half of Theorem I-58-22 at the
  flat datum** (a continuation `Φ_{V₀}` at `V₀ = 1` on some row ball of positive radius, for every
  truncated tower of the core): every other clause of the core at `(1, 0, 0)` is proved, at every
  level `j` and region `Ξ`, for positive radii, `𝔬`, `B^{(cg)}` and `a_orb`.

NOT here (owed, lgt Divergences YM3-CRITICAL-BACKGROUND): the existence half of Theorem I-58-22
(L30266–30269), the only premise of the reduction (witness at the empty tower:
`isBackgroundContinuation_one_empty`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge.LargeField

section Flat

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- The intrinsic logarithm of `1` is `0`. -/
theorem _root_.Matrix.intrinsicLog_one :
    Matrix.intrinsicLog (1 : Matrix n n ℂ) = 0 := by
  have h := Matrix.intrinsicLog_exp_of_mem (Matrix.zero_mem_intrinsicLogDomain n)
  simpa using h

/-- **The loop on the means of the flat field is `1`** (every contour mean of the constant
family `1` is `1`, `lieExpMean_const`). -/
theorem lieMeanBlockLoop_one {X : Type*} [AddCommGroup X] (e : ι → X) (L : ℕ) (y : X) (μ : ι)
    (m : ι → ℤ) :
    lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule e L
      (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) y μ m = 1 := by
  have hc (y' : X) (m' : ι → ℤ) : contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule e
      (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) y' m' = 1 := by
    have : Nonempty (contourFamily m') := ⟨⟨_, axialWord_mem_contourFamily m'⟩⟩
    unfold contourLieMean
    simp only [pathHolonomy_one, OneMemClass.coe_one]
    exact NormedSpace.lieExpMean_const ℂ (ι := contourFamily m') _ isUnit_one
  unfold lieMeanBlockLoop
  rw [hc, hc]
  simp

/-- **The one-step map `𝓜` fixes the flat field** (every exponent of (I-3-49)–(I-3-50) at the flat
field is a sum of intrinsic logarithms of `1`), at every threshold and rank. -/
theorem lieMeanExtendedBlockAverageMap_one [NeZero L] [NeZero N] (ω : ℝ) :
    lieMeanExtendedBlockAverageMap (ι := ι) (n := n) ω L N 1 = 1 := by
  classical
  have h1 : (toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ)) = 1 := funext fun _ ↦ map_one _
  have hgen (c : LatticeLink (ι → ZMod N) ι) : lieMeanBlockGenerator L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) c = 0 := by
    unfold lieMeanBlockGenerator
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [h1, lieMeanBlockLoop_one, Matrix.intrinsicLog_one, ZeroMemClass.coe_zero, smul_zero]
  have hgen' (c : LatticeLink (ι → ZMod N) ι) : intrinsicBlockAverageGenerator L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) c = 0 := by
    unfold intrinsicBlockAverageGenerator
    simp [Matrix.intrinsicLog_one]
  have hexp (X : selfAdjoint (Matrix n n ℂ)) (hX : (X : Matrix n n ℂ) = 0) :
      Matrix.specialUnitaryGroup.expTracelessPart X = 1 := by
    have hX0 : X = 0 := Subtype.ext hX
    subst hX0
    apply Subtype.ext
    simp [Matrix.specialUnitaryGroup.coe_expTracelessPart]
  funext c
  simp only [lieMeanExtendedBlockAverageMap, pathHolonomy_one, mul_one, Pi.one_apply]
  split_ifs
  · exact hexp _ (hgen c)
  · exact hexp _ (hgen' c)
  · rfl

namespace ConstructionData

/-- **The construction's one-step maps fix the flat field.** -/
theorem stepMean_one (D : ConstructionData ι n) [NeZero D.L] (N : ℕ) [NeZero N] (i : ℕ) :
    stepMean D N i 1 = 1 :=
  lieMeanExtendedBlockAverageMap_one _

/-- **The real averaged data of the flat field are flat** at the construction's one-step maps. -/
theorem finestAverage_stepMean_one (D : ConstructionData ι n) [NeZero D.L] {N K : ℕ} [NeZero N]
    (i : ℕ) (b : LatticeLink (ι → ZMod (towerSize D.L N i)) ι) :
    finestAverage D.L N i (1 : LevelField ι n D.L N K) b (stepMean D N) = 1 :=
  finestAverage_one_of_map_one (fun j ↦ D.stepMean_one N j) i b

end ConstructionData

/-- **The complex averaged data of the flat field are flat** (`complexLevelAverage_one`). -/
theorem finestComplexAverage_one {K : ℕ} (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    finestComplexAverage L N K i (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      (Matrix n n ℂ)ˣ) b = 1 := by
  unfold finestComplexAverage
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' h).symm⟩
    have key : ∀ (k' : ℕ) (hk : i + k = i + k'),
        complexLevelAverage L N i k' (cast (congrArg (fun s : ℕ ↦
          LatticeLink (ι → ZMod (towerSize L N s)) ι → (Matrix n n ℂ)ˣ) hk)
          (1 : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → (Matrix n n ℂ)ˣ)) b = 1 := by
      intro k' hk
      obtain rfl : k = k' := Nat.add_left_cancel hk
      rw [cast_eq, complexLevelAverage_one]
      rfl
    exact key _ (Nat.add_sub_cancel' h).symm
  · rfl

/-- **The complex averaged data of the flat field are defined**
(`complexLevelAverageDefined_one`). -/
theorem finestComplexAverageDefined_one {K : ℕ} (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    finestComplexAverageDefined L N K i (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      (Matrix n n ℂ)ˣ) b := by
  unfold finestComplexAverageDefined
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' h).symm⟩
    have key : ∀ (k' : ℕ) (hk : i + k = i + k'),
        complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast (congrArg (fun s : ℕ ↦
          LatticeLink (ι → ZMod (towerSize L N s)) ι → (Matrix n n ℂ)ˣ) hk)
          (1 : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → (Matrix n n ℂ)ˣ)) b := by
      intro k' hk
      obtain rfl : k = k' := Nat.add_left_cancel hk
      rw [cast_eq]
      exact complexLevelAverageDefined_one i k b
    exact key _ (Nat.add_sub_cancel' h).symm

end Flat

/-! ### The flat datum: the axial representative, the continuation, the tower condition -/

section Tower

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] [NeZero L] [NeZero N] in
/-- `rowFieldOfReal 0 = 0`. -/
theorem rowFieldOfReal_zero {R : RowFamily ι L N K} :
    rowFieldOfReal (0 : RowIndex R → Matrix.tracelessSelfAdjoint n) = 0 :=
  funext fun _ ↦ Subtype.ext (by simp)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The perturbed datum at `B = 0` is the datum** (`e^{i0} V₀ = V₀`). -/
theorem realRowExp_zero {R : RowFamily ι L N K} (V₀ : RealDatum n R) : realRowExp V₀ 0 = V₀ := by
  funext c
  have h0 : Matrix.specialUnitaryGroup.expI (0 : Matrix.tracelessSelfAdjoint n) = 1 :=
    Subtype.ext (by simp)
  simp only [realRowExp, Pi.zero_apply, h0, one_mul]

/-- **The quotient of the averaged data of the flat field is `1`** at one-step maps fixing it. -/
theorem towerQuotient_one_one {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j, A j 1 = 1) (Ω : ℕ → Finset (BareSite ι L N K))
    (r : RowIndex (reducedRows L N K Ω)) : towerQuotient L N K A Ω 1 1 r = 1 := by
  unfold towerQuotient
  rw [finestComplexAverage_one, finestAverage_one_of_map_one hA, map_one, map_one, inv_one,
    mul_one]

/-- **The logarithmic perturbation of the flat field vanishes**: `B = i⁻¹ log 1 = 0`. -/
theorem towerLog_one_one {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j, A j 1 = 1) (Ω : ℕ → Finset (BareSite ι L N K)) :
    towerLog L N K A Ω 1 1 = rowFieldOfReal 0 := by
  funext r
  apply Subtype.ext
  have hq : (towerQuotient L N K A Ω 1 1 r : Matrix n n ℂ) = 1 := by
    rw [towerQuotient_one_one hA Ω r, Units.val_one]
  change (toTraceless n ((-Complex.I) •
    NormedSpace.seriesLog ℂ (towerQuotient L N K A Ω 1 1 r : Matrix n n ℂ)) : Matrix n n ℂ) = _
  rw [hq, NormedSpace.seriesLog_one, smul_zero, map_zero]
  simp

variable [Nonempty n]

/-- **The flat field satisfies the defining conditions of the axial critical representative over
the flat datum** (YM3 Theorem I-58-22 at `V = 1`, `B = 0`: it is critical over its own averages,
lies in `𝔘′_k(a_orb)` and in the free-node axial gauge), for one-step maps fixing the flat field
and `a_orb > 0`. -/
theorem isAxialCritical_one_flat (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) :
    IsAxialCritical L N K o Ω A aorb (fun _ ↦ 1) 1 := by
  refine ⟨fun _ _ ↦ rfl, ?_, one_mem_regularCriticalDomain _ haorb,
    isFreeNodeAxial_self o _ _ A 1⟩
  have h := one_mem_reducedCriticalSet (L := L) (N := N) (K := K) Ω A
  have hV : (fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦
      finestAverage L N i (1 : LevelField ι n L N K) b.1 A) =
        fun (_ : Fin (K + 1)) (_ : ↥(reducedRows L N K Ω _)) ↦ 1 :=
    funext fun i ↦ funext fun b ↦ finestAverage_one_of_map_one hA i b.1
  rw [hV] at h
  exact h

/-- **Over the flat datum the axial critical representative is the flat field**: on the domain it
is the unique solution of the defining conditions, which the flat field satisfies
(`isAxialCritical_one_flat`); off the domain it is `1` by definition. -/
theorem axialCritical_flat (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) :
    axialCritical L N K o Ω A aorb (fun _ ↦ 1) = 1 := by
  by_cases h : axialCriticalDefined L N K o Ω A aorb (fun _ ↦ 1)
  · exact (eq_axialCritical h (isAxialCritical_one_flat o Ω hA haorb)).symm
  · exact axialCritical_of_not h

/-- **The tower condition of the analytic core holds for the flat field over the flat field**
(YM3 II-16-12, L37172–37197, at `W = U = 1`) on every region sequence `Ω`, for one-step maps
fixing the flat field, `a_orb > 0` and positive bounds, **if a continuation `Φ_{V₀}` exists at the
flat datum** on a row ball of positive radius (the existence half of Theorem I-58-22 at `V₀ = 1`,
L30266–30269): the complex averages are defined and `1`, the quotients are `1`, `B = 0` lies in
the ball, and `Φ_{V₀}(0) = U°(0)` is the flat field (`axialCritical_flat`), whose plaquettes are
`1` and whose current vanishes (`towerBounds_of_flat`). -/
theorem isTowerBackground_one_one (o : List ι)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) (Ω : ℕ → Finset (BareSite ι L N K)) {ρ : ℝ} (hρ : 0 < ρ)
    (hex : ∃ Φ, IsBackgroundContinuation L N K o Ω A aorb ρ
      (fun r ↦ finestAverage L N r.1 (1 : LevelField ι n L N K) r.2.1 A) Φ)
    (η : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (Y : Set (BareSite ι L N K)) :
    IsTowerBackground L N K o A aorb Ω 1 1 η c₁ c₂ Y := by
  have hB : towerLog L N K A Ω 1 1 = rowFieldOfReal 0 := towerLog_one_one hA Ω
  have hball : rowFieldOfReal (0 : RowIndex (reducedRows L N K Ω) → Matrix.tracelessSelfAdjoint n)
      ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) ρ := by
    rw [rowFieldOfReal_zero]
    exact Metric.mem_ball_self hρ
  have hV : (fun r : RowIndex (reducedRows L N K Ω) ↦
      finestAverage L N r.1 (1 : LevelField ι n L N K) r.2.1 A) = fun _ ↦ 1 :=
    funext fun r ↦ finestAverage_one_of_map_one hA r.1 r.2.1
  have hΦ : backgroundContinuation L N K o Ω A aorb ρ
      (fun r ↦ finestAverage L N r.1 (1 : LevelField ι n L N K) r.2.1 A)
      (towerLog L N K A Ω 1 1) = 1 := by
    funext l
    refine Units.ext ?_
    rw [hB, (isBackgroundContinuation_backgroundContinuation hex).2.2 0 hball l, realRowExp_zero,
      hV, axialCritical_flat o Ω hA haorb]
    simp
  refine ⟨fun r ↦ ⟨finestComplexAverageDefined_one r.1 r.2.1, ?_⟩, ρ,
    ⟨by rw [hB]; exact hball, hex⟩, ?_⟩
  · rw [towerQuotient_one_one hA Ω r, Units.val_one, sub_self, norm_zero]
    exact one_pos
  · rw [hΦ]
    exact towerBounds_of_flat _ _ hc₁ hc₂ fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy]

end Tower

/-! ### The trivial triple in the analytic cores (L59291–59293) -/

section Core

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Reduction of "the trivial triple lies in the analytic core" (YM3_main L59291–59293: the real
local families "defined on their analytic cores, including the trivial triple") to the existence
half of Theorem I-58-22 at the flat datum**: at every level `j`, on every bare-site region `Ξ`, for
positive radii `b₀, b₁, c₀` and positive `𝔬`, `B^{(cg)}`, the trivial triple `(1, 0, 0)` lies in
`𝒰°_j(X; b₀, b₁, c₀)` (`analyticCoreTriple` at the construction's one-step maps `stepMean` and
`a_orb`) provided that for every truncated core tower `coreTower N K D r (p - 1) Z m` of the
core (`1 ≤ p ≤ j`, `Z ∈ 𝒟_{p-1}` inside `Ξ`, both rules, `1 ≤ m ≤ p`) a continuation `Φ_{V₀}` exists
at the flat datum `V₀ = M^R_{𝐁'}(1) = 1` on a row ball of positive radius. The simple-domain
clauses hold at the trivial triple (`trivialTriple_mem_simpleDomain`); both data of the tower
condition are the flat field, and the condition is `isTowerBackground_one_one`. -/
theorem trivialTriple_mem_analyticCoreTriple_of_isBackgroundContinuation
    {D : ConstructionData ι n} [NeZero D.L] (oc : List ι) {N K : ℕ} [NeZero N] (j : ℕ)
    (Ξ : Set (BareSite ι D.L N K)) (ho : 0 < D.boxRatio) (hB : 0 < D.cubeGaugeBound)
    {b₀ b₁ c₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hc₀ : 0 < c₀)
    (hex : ∀ p, 1 ≤ p → p ≤ j → ∀ Z : Region ι D.L N K D.M (p - 1),
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (p - 1)) Z →
      domainSites (towerSize D.L N K) D.M D.L (p - 1) Z ⊆ Ξ →
      ∀ (r : TowerRule) (m : ℕ), 1 ≤ m → m ≤ p → ∃ ρ : ℝ, 0 < ρ ∧ ∃ Φ,
        IsBackgroundContinuation D.L N K oc (coreTower N K D r (p - 1) Z m) (stepMean D N) D.aorb ρ
          (fun r' ↦ finestAverage D.L N r'.1 (1 : LevelField ι n D.L N K) r'.2.1 (stepMean D N))
          Φ) :
    ((1, 0, 0) : Triple ι n (BareSite ι D.L N K)) ∈
      analyticCoreTriple D oc D.aorb N K (stepMean D N) j Ξ b₀ b₁ c₀ := by
  have hL : 0 < D.L := Nat.pos_of_ne_zero (NeZero.ne D.L)
  refine ⟨trivialTriple_mem_simpleDomain hL ho hB hb₀ hb₁ hc₀,
    fun p hp hpj Z hZ hZΞ r m hm hmp W hW ↦ ?_⟩
  obtain ⟨ρ, hρ, hΦ⟩ := hex p hp hpj Z hZ hZΞ r m hm hmp
  have hW1 : W = 1 := by
    rcases hW with hW | hW
    · rw [hW, triplePair_one_zero_zero]
    · rw [Set.mem_singleton_iff] at hW
      rw [hW]
      funext l
      simp
  rw [hW1]
  have hc₁ : 0 < b₀ * levelSpacing D.L (j - p) * levelSpacing D.L p ^ 2 :=
    mul_pos (mul_pos hb₀ (levelSpacing_pos hL _)) (pow_pos (levelSpacing_pos hL _) 2)
  have hc₂ : 0 < b₀ * levelSpacing D.L (j - p) * levelSpacing D.L (p - m) ^ 2 :=
    mul_pos (mul_pos hb₀ (levelSpacing_pos hL _)) (pow_pos (levelSpacing_pos hL _) 2)
  exact isTowerBackground_one_one oc (D.stepMean_one N) D.aorb_pos _ hρ hΦ _ hc₁ hc₂ _

end Core

end LatticeGauge.LargeField
