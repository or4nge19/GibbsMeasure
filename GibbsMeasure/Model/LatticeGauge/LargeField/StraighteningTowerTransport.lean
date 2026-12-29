/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningComposition
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerBranch

/-!
# The transported tower at the averaged contour variable

The general double-bar coordinate tower is the existing straightened iterate at the
backgrounds `finestComplexAverage`. The identification includes the native traceless
projection at every step and retains the straighteningAngle order of logarithm and mean.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- CMP 98 (90)-(91) at 𝓜, through its actual averaged contour transports. The
supplied background tower is the existing plain complex tower. All depths, volumes
and matrix ranks are included; no domain or determinant premise is needed for this
identity of total coordinate formulas. -/
theorem towerNewCoordOf_eq_straightenedIterate
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N K))) {i : ℕ} (hi : i ≤ K) :
    towerNewCoordOf L N K (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ))
        (toTraceless n) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
        (fun _ _ ↦ [complexContourTransport L])
        (fun j c ↦ finestComplexAverage L N K j U c) a i =
      straightenedIterate L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
        (cast (by rw [Nat.add_sub_cancel' hi]) a) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerNewCoordOf_self, straightenedIterate_congr_height (Nat.sub_self K)
      (cast_heq _ _) (cast_heq _ _) (U' := U) (a' := a)]
    rfl
  | of_succ i hi ih =>
    rw [towerNewCoordOf_of_lt _ _ _ _ _ _ _ hi, ih]
    erw [stepNewCoordOf_complexContourTransport]
    let U₀ : LatticeLink (ι → ZMod (towerSize L N (i + (K - (i + 1) + 1)))) ι →
        (Matrix n n ℂ)ˣ := cast (by rw [show i + (K - (i + 1) + 1) = K by omega]) U
    let a₀ : Form ι n (ι → ZMod (towerSize L N (i + (K - (i + 1) + 1)))) :=
      cast (by rw [show i + (K - (i + 1) + 1) = K by omega]) a
    rw [straightenedIterate_congr_height (show K - i = K - (i + 1) + 1 by omega)
      ((cast_heq _ _).trans (cast_heq _ _).symm)
      ((cast_heq _ _).trans (cast_heq _ _).symm) (U' := U₀) (a' := a₀),
      straightenedIterate_succ_left L N i (K - (i + 1)) U₀
        (cast (levelFieldUnits_cast_eq L N (Nat.succ_le_of_lt hi)) U) a₀
        (cast (by rw [Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)]) a)
        ((cast_heq _ _).trans (cast_heq _ _).symm)
        ((cast_heq _ _).trans (cast_heq _ _).symm)]
    congr 1
    funext c
    exact dite_eq_left (Nat.succ_le_of_lt hi)

omit [NeZero L] [NeZero N] in
/-- A background sequence and its straightened perturbation sequence supply the native
recursive domain of every iterate. The hypotheses are exactly the two recursions and the
one-step domain clauses; the determining links introduce no further conditions. -/
theorem straightenedIterateDefined_of_sequence
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (a : (j : ℕ) → Form ι n (ι → ZMod (towerSize L N j)))
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (ha : ∀ j < K, a j = straighteningStep L (towerSize L N j) (W (j + 1)) (a (j + 1)))
    (hd : ∀ j < K, ∀ c,
      straighteningStepDefined L (towerSize L N j) (W (j + 1)) (a (j + 1)) c) :
    ∀ m k, m + k ≤ K → ∀ c,
      straightenedIterateDefined L N m k (W (m + k)) (a (m + k)) c
  | _, 0, _, _ => trivial
  | m, k + 1, hmk, c => by
    change (∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k))
          (W (m + k + 1)) (a (m + k + 1)) l) ∧ _
    refine ⟨fun l _ ↦ hd (m + k) (by omega) l, ?_⟩
    erw [← hW (m + k) (by omega), ← ha (m + k) (by omega)]
    exact straightenedIterateDefined_of_sequence W a hW ha hd m k (by omega) c

/-- At the flat background the sharp linear part and quadratic remainder discharge the
scaled one-step premise. The radius and normalized bound are independent of depth and
volume. Every matrix rank is included, with no determinant or branch premise. -/
theorem analyticOnNhd_smul_straightenedIterate_one (hL : 2 ≤ L)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ straighteningRadius (Fintype.card ι) L) :
    let C := Real.exp
      (straighteningRemainderConstant (Fintype.card ι) L * r / (L * (L - 1)))
    ∀ i (hi : i ≤ K),
      let f := fun a : Form ι n (ι → ZMod (towerSize L N K)) ↦
        straightenedIterate (ι := ι) (n := n) L N i (K - i) 1
          (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a))
      AnalyticOnNhd ℂ (fun a ↦ ((L : ℝ) ^ i) • f a) (Metric.ball 0 (r / C)) ∧
        ∀ a ∈ Metric.ball 0 (r / C), ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  intro C
  by_cases hn : Nonempty n
  · let := hn
    have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hL₀ : (0 : ℝ) < L := by positivity
    have hgeom : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ hL₀).2 (by linarith)
    let θ := fun j : ℕ ↦ ((L : ℝ) ^ j)⁻¹
    let ε := fun j : ℕ ↦ ((L : ℝ)⁻¹) ^ (j + 1)
    have hθ (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
    have hθle (j : ℕ) : θ j ≤ 1 := by
      dsimp only [θ]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
    have hε : Summable ε :=
      (summable_geometric_of_lt_one (inv_nonneg.2 hL₀.le) hgeom).comp_injective
        (fun a b h ↦ Nat.add_right_cancel h)
    have hsum : ∑' j, ε j = (L * (L - 1) : ℝ)⁻¹ * L := by
      dsimp only [ε]
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.2 hL₀.le) hgeom]
      field_simp
    have hH : 0 ≤ straighteningRemainderConstant (Fintype.card ι) L := by
      unfold straighteningRemainderConstant
      positivity
    have hcast {a b : ℕ} (h : a = b) :
        cast (congrArg (fun k ↦ LatticeLink (ι → ZMod (towerSize L N k)) ι →
          (Matrix n n ℂ)ˣ) h) 1 = 1 := by
      subst h
      rfl
    have hfinest (j : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
        finestComplexAverage L N K j (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          (Matrix n n ℂ)ˣ) b = 1 := by
      unfold finestComplexAverage
      split_ifs with hj
      · have hc : cast (levelFieldUnits_cast_eq L N hj)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) = 1 :=
          hcast (Nat.add_sub_cancel' hj).symm
        rw [hc, complexLevelAverage_one]
        rfl
      · rfl
    have H := analyticOnNhd_smul_towerNewCoordOf (𝕜 := ℂ)
      (ι := ι) (A := Matrix n n ℂ) (E := tracelessSubmodule n)
      (L := L) (N := N) (K := K)
      (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ)) (toTraceless n) (seriesLog ℂ)
      (fun M ↦ complexBlockAverage L M) (fun _ _ ↦ [complexContourTransport L])
      (fun j b ↦ finestComplexAverage L N K j 1 b) θ (fun j _ ↦ hθ j) hr
      (div_nonneg (mul_nonneg hH hr.le) hL₀.le)
      (fun j ↦ by dsimp [ε]; positivity) hε (by
        intro j hj
        dsimp only
        simp only [hfinest]
        erw [stepNewCoordOf_complexContourTransport]
        have hnorm {a : Form ι n (ι → ZMod (towerSize L N (j + 1)))}
            (ha : a ∈ Metric.ball 0 r) :
            ‖θ (j + 1) • a‖ < straighteningRadius (Fintype.card ι) L := by
          rw [norm_smul, Real.norm_of_nonneg (hθ _).le]
          exact ((mul_le_of_le_one_left (norm_nonneg a) (hθle _)).trans_lt
            (mem_ball_zero_iff.1 ha)).trans_le hrr
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · apply AnalyticAt.fun_const_smul
          refine analyticAt_pi_iff.2 fun c ↦ ?_
          apply analyticAt_straighteningStep L
            (fun _ ↦ 1) (fun a ↦ θ (j + 1) • a)
            (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_smul_self _ l a)
          have hd := (straighteningStep_one_step (n := n) L
            (N := N) j (θ (j + 1) • a) (hnorm ha)).1 c
          exact hd
        · have hs := norm_straighteningStep_one_le (ι := ι) (n := n)
            (N := towerSize L N j) (a := θ (j + 1) • a) L (hnorm ha)
          have he : θ (j + 1) = ε j := by simp [θ, ε, inv_pow]
          have hna : ‖θ (j + 1) • a‖ = θ (j + 1) * ‖a‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hθ _).le]
          rw [hna] at hs
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ _).le)]
          refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (hθ _).le)).trans ?_
          have har : ‖a‖ ≤ r := (mem_ball_zero_iff.1 ha).le
          calc (θ j)⁻¹ * (L * (θ (j + 1) * ‖a‖) +
                straighteningRemainderConstant (Fintype.card ι) L *
                  (θ (j + 1) * ‖a‖) ^ 2) =
              (1 + straighteningRemainderConstant (Fintype.card ι) L / L *
                θ (j + 1) * ‖a‖) * ‖a‖ := by
                  dsimp [θ]
                  rw [pow_succ]
                  field_simp
            _ ≤ (1 + straighteningRemainderConstant (Fintype.card ι) L / L *
                θ (j + 1) * r) * ‖a‖ :=
                  mul_le_mul_of_nonneg_right
                    (add_le_add le_rfl (mul_le_mul_of_nonneg_left har
                      (mul_nonneg (div_nonneg hH hL₀.le) (hθ _).le))) (norm_nonneg a)
            _ = (1 + straighteningRemainderConstant (Fintype.card ι) L * r / L *
                ε j) * ‖a‖ := by rw [← he]; ring)
    have hC : Real.exp
        (straighteningRemainderConstant (Fintype.card ι) L * r / L * ∑' j, ε j) = C := by
      rw [hsum]
      congr 1
      field_simp
    intro i hi
    have Hi := H i hi
    let F := (fun a : Form ι n (ι → ZMod (towerSize L N K)) ↦
        towerNewCoordOf L N K (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ))
          (toTraceless n) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
          (fun _ _ ↦ [complexContourTransport L])
          (fun j b ↦ finestComplexAverage L N K j 1 b) (θ K • a) i)
    let G := (fun a : Form ι n (ι → ZMod (towerSize L N K)) ↦
      straightenedIterate (ι := ι) (n := n) L N i (K - i) 1
          (cast (by rw [Nat.add_sub_cancel' hi]) (θ K • a)))
    have heq : F = G := by
      funext a
      have hc : cast (levelFieldUnits_cast_eq L N hi)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) = 1 :=
        hcast (Nat.add_sub_cancel' hi).symm
      simpa only [hc] using towerNewCoordOf_eq_straightenedIterate
        (ι := ι) (n := n) (L := L) (N := N) (K := K)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (θ K • a) hi
    rw [hC] at Hi
    change AnalyticOnNhd ℂ (fun a ↦ (θ i)⁻¹ • F a) (Metric.ball 0 (r / C)) ∧
      ∀ a ∈ Metric.ball 0 (r / C), ‖F a‖ ≤ θ i * C * ‖a‖ at Hi
    rw [heq] at Hi
    simpa only [G, θ, inv_inv] using Hi
  · have : IsEmpty n := not_nonempty_iff.mp hn
    intro i hi
    refine ⟨?_, fun a _ ↦ ?_⟩
    · have heq : (fun a : Form ι n (ι → ZMod (towerSize L N K)) ↦
          ((L : ℝ) ^ i) • straightenedIterate (ι := ι) (n := n) L N i (K - i) 1
            (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a))) =
          fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [heq]
      exact analyticOnNhd_const
    · dsimp only
      rw [show straightenedIterate (ι := ι) (n := n) L N i (K - i) 1
          (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a)) = 0 from
        Subsingleton.elim _ _, norm_zero]
      dsimp only [C]
      positivity

end LatticeGauge.LargeField
