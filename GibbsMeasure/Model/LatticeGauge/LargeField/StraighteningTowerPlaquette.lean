/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTransport

/-!
# Depth independent transported composition on a plaquette class

The existing transported tower composes the sharp estimates on positive levels and a
fixed estimate at the terminal step. Both curvature and quadratic defects are summable
in the physical coordinates of the tower. Constants precede the volume and depth.
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

/-- Normalizing the sharp estimate gives a geometric defect; a fixed estimate at
level zero is admitted in the same factor. This is a theorem about the existing step,
not an additional step or tower carrier. -/
theorem analyticOnNhd_smul_straighteningStep_of_bounds
    (hL : 2 ≤ L) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (j : ℕ)
    (U : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
      Matrix.specialUnitaryGroup n ℂ)
    {δ t D : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hD : 1 ≤ D)
    (htr : t ≤ straighteningRadius (Fintype.card ι) L)
    (hsmall : Real.pi / 2 *
      (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * δ <
      min (straighteningRadius (Fintype.card ι) L)
        (2 * Real.pi / (Fintype.card n + 1)))
    (hfixed : AnalyticOnNhd ℂ
      (straighteningStep L (towerSize L N j)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U)) (Metric.ball 0 t) ∧
      ∀ a ∈ Metric.ball 0 t,
        ‖straighteningStep L (towerSize L N j)
          (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U) a‖ ≤ D * ‖a‖)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          δ / (L : ℝ) ^ (2 * (j + 1))) :
    let c := D + (straighteningKernelConstant (Fintype.card ι) L *
      (Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ)) * δ +
        straighteningRemainderConstant (Fintype.card ι) L * t) / L
    let f := fun a : Form ι n (ι → ZMod (L * towerSize L N j)) ↦
      ((L : ℝ) ^ j) • straighteningStep L (towerSize L N j)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U)
        (((L : ℝ) ^ (j + 1))⁻¹ • a)
    AnalyticOnNhd ℂ f (Metric.ball 0 t) ∧
      ∀ a ∈ Metric.ball 0 t, ‖f a‖ ≤ (1 + c * ((L : ℝ)⁻¹) ^ (j + 1)) * ‖a‖ := by
  let B := Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ)
  let R := min (straighteningRadius (Fintype.card ι) L)
    (2 * Real.pi / (Fintype.card n + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLp : (0 : ℝ) < L := by positivity
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let θ := fun j : ℕ ↦ ((L : ℝ) ^ j)⁻¹
  let ε := fun j : ℕ ↦ ((L : ℝ)⁻¹) ^ (j + 1)
  have hθ (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
  have hθ₁ (j : ℕ) : θ j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)
  have heθ (j : ℕ) : ε j = θ (j + 1) := by simp [ε, θ, inv_pow]
  let H := straighteningRemainderConstant (Fintype.card ι) L
  let A := straighteningKernelConstant (Fintype.card ι) L * B
  have hH : 0 ≤ H := by unfold H straighteningRemainderConstant; positivity
  have hA : 0 ≤ A := by unfold A straighteningKernelConstant; positivity
  let c := D + (A * δ + H * t) / L
  dsimp only
  simp only [show (L : ℝ) ^ j = (θ j)⁻¹ by simp only [θ, inv_inv]]
  change AnalyticOnNhd ℂ
      (fun a ↦ (θ j)⁻¹ • straighteningStep L (towerSize L N j)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U) (θ (j + 1) • a))
      (Metric.ball 0 t) ∧
    ∀ a ∈ Metric.ball 0 t,
      ‖(θ j)⁻¹ • straighteningStep L (towerSize L N j)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U) (θ (j + 1) • a)‖ ≤
          (1 + c * ε j) * ‖a‖
  let V : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
      Matrix.specialUnitaryGroup n ℂ := U
  let α := δ / (L : ℝ) ^ (2 * (j + 1))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hαδ : α ≤ δ := div_le_self hδ.le (one_le_pow₀ hL₁)
  have hαθ : α ≤ δ * θ (j + 1) := by
    dsimp only [α, θ]
    rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add]
    rw [div_eq_mul_inv, mul_inv]
    have hp := inv_le_one_of_one_le₀ (one_le_pow₀ hL₁ (n := j + 1))
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg hLp.le (j + 1))) hp) hδ.le
  have haθ {a : Form ι n (ι → ZMod (L * towerSize L N j))}
      (ha : a ∈ Metric.ball 0 t) : ‖θ (j + 1) • a‖ < t := by
    rw [norm_smul, Real.norm_of_nonneg (hθ _).le]
    exact (mul_le_of_le_one_left (norm_nonneg a) (hθ₁ _)).trans_lt
      (mem_ball_zero_iff.1 ha)
  have hnorm (a : Form ι n (ι → ZMod (L * towerSize L N j))) :
      ‖θ (j + 1) • a‖ = θ (j + 1) * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hθ _).le]
  let F := fun a : Form ι n (ι → ZMod (L * towerSize L N j)) ↦
    (θ j)⁻¹ • straighteningStep L (towerSize L N j)
      (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ V) (θ (j + 1) • a)
  change AnalyticOnNhd ℂ F (Metric.ball 0 t) ∧
    ∀ a ∈ Metric.ball 0 t, ‖F a‖ ≤ (1 + c * ε j) * ‖a‖
  by_cases hj₀ : j = 0
  · subst j
    have H₀' := hfixed
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · exact ((H₀'.1 _ (mem_ball_zero_iff.2
        (haθ ha))).comp
        (analyticAt_id.fun_const_smul (c := θ 1))).fun_const_smul
    · have hb := H₀'.2 _ (mem_ball_zero_iff.2 (haθ ha))
      rw [hnorm a] at hb
      change ‖(θ 0)⁻¹ • straighteningStep L (towerSize L N 0)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ V) (θ 1 • a)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ 0).le)]
      have hcD : D ≤ c := le_add_of_nonneg_right
        (div_nonneg (by positivity) hLp.le)
      simp only [θ, ε, Nat.zero_add, pow_zero, pow_one, inv_one, one_mul] at hb ⊢
      rw [← mul_assoc] at hb
      have hcoef : D * (L : ℝ)⁻¹ ≤ 1 + c * (L : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right hcD (inv_nonneg.2 hLp.le)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact hb.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg a))
  · have hside : 4 ≤ towerSize L N j := by
      rw [towerSize_eq]
      have hp : L ^ 1 ≤ L ^ j := pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
      simp only [pow_one] at hp
      nlinarith
    have HS := analyticOnNhd_straighteningStep_of_plaquette_le hside V hα
      (by simpa only [B, mul_assoc] using
        (mul_le_mul_of_nonneg_left hαδ hB).trans_lt hsmall)
      hU
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · exact ((HS.1 _ (mem_ball_zero_iff.2
        ((haθ ha).trans_le htr))).comp
        (analyticAt_id.fun_const_smul (c := θ (j + 1)))).fun_const_smul
    · have hb := HS.2 _ (mem_ball_zero_iff.2
        ((haθ ha).trans_le htr))
      rw [hnorm a] at hb
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ _).le)]
      have hb' : ‖straighteningStep L (towerSize L N j)
          (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ V)
          (θ (j + 1) • a)‖ ≤
          (L + A * α) * (θ (j + 1) * ‖a‖) + H * (θ (j + 1) * ‖a‖) ^ 2 := by
        simpa only [A, B, H, mul_assoc] using hb
      refine (mul_le_mul_of_nonneg_left hb' (inv_nonneg.2 (hθ _).le)).trans ?_
      have heq : (θ j)⁻¹ *
          ((L + A * α) * (θ (j + 1) * ‖a‖) + H * (θ (j + 1) * ‖a‖) ^ 2) =
          (1 + (A * α + H * θ (j + 1) * ‖a‖) / L) * ‖a‖ := by
        dsimp [θ]
        rw [pow_succ]
        field_simp
        ring
      change (θ j)⁻¹ *
        ((L + A * α) * (θ (j + 1) * ‖a‖) + H * (θ (j + 1) * ‖a‖) ^ 2) ≤ _
      rw [heq, heθ]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg a)
      have har := (mem_ball_zero_iff.1 ha).le
      have hprod := mul_le_mul_of_nonneg_left hαθ hA
      have hrem := mul_le_mul_of_nonneg_left har (mul_nonneg hH (hθ (j + 1)).le)
      have hD₀ : 0 ≤ D := zero_le_one.trans hD
      dsimp only [c]
      rw [add_mul, div_mul_eq_mul_div]
      have hdiv : (A * α + H * θ (j + 1) * ‖a‖) / L ≤
          ((A * δ + H * t) * θ (j + 1)) / L := by
        apply (div_le_div_iff_of_pos_right hLp).2
        nlinarith
      nlinarith [mul_nonneg hD₀ (hθ (j + 1)).le]

/-- The normalized one-step estimates have summable defects. A single fixed estimate
handles level zero; positive levels use the sharp plaquette estimate. The constants
precede every torus, scale and background. -/
theorem exists_analyticOnNhd_smul_straighteningStep_of_plaquette_le (hL : 2 ≤ L) :
    ∃ δ > 0, ∃ t > 0, ∃ c ≥ 0, ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ j : ℕ,
      ∀ U : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
        Matrix.specialUnitaryGroup n ℂ,
        (∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N j)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
              δ / (L : ℝ) ^ (2 * (j + 1))) →
        let f := fun a : Form ι n (ι → ZMod (L * towerSize L N j)) ↦
          ((L : ℝ) ^ j) • straighteningStep L (towerSize L N j)
            (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U)
            (((L : ℝ) ^ (j + 1))⁻¹ • a)
        AnalyticOnNhd ℂ f (Metric.ball 0 t) ∧
          ∀ a ∈ Metric.ball 0 t,
            ‖f a‖ ≤ (1 + c * ((L : ℝ)⁻¹) ^ (j + 1)) * ‖a‖ := by
  obtain ⟨δ₀, hδ₀, r₀, hr₀, D, hD, H₀⟩ :=
    exists_analyticOnNhd_straighteningStep_of_plaquette_le (ι := ι) (n := n) (L := L)
  let B := Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ)
  let R := min (straighteningRadius (Fintype.card ι) L)
    (2 * Real.pi / (Fintype.card n + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 < R := lt_min (straighteningRadius_pos _ L) (by positivity)
  let δ := min δ₀ (R / (2 * (B + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hR (by positivity))
  have hsmall : B * δ < R := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).1
      (min_le_right δ₀ (R / (2 * (B + 1))))
    change δ * (2 * (B + 1)) ≤ R at hb
    nlinarith [hδ]
  let t := min r₀ (straighteningRadius (Fintype.card ι) L)
  have ht : 0 < t := lt_min hr₀ (straighteningRadius_pos _ L)
  let c := D + (straighteningKernelConstant (Fintype.card ι) L * B * δ +
    straighteningRemainderConstant (Fintype.card ι) L * t) / L
  have hc : 0 ≤ c := by
    dsimp [c, B]
    unfold straighteningKernelConstant straighteningRemainderConstant
    positivity
  refine ⟨δ, hδ, t, ht, c, hc, fun N _ hN j U hU ↦ ?_⟩
  have hαδ : δ / (L : ℝ) ^ (2 * (j + 1)) ≤ δ :=
    div_le_self hδ.le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)))
  have hbound := H₀ (towerSize L N j) (Matrix.specialUnitaryGroup.toUnitary ∘ U)
    (fun p ↦ by
      have hp := map_plaquetteHolonomy (e := (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary (n := n)) U p
      exact (congrArg (fun u : unitary (Matrix n n ℂ) ↦
        ‖(u : Matrix n n ℂ) - 1‖) hp).symm.trans_le
        ((hU p).trans (hαδ.trans (min_le_left _ _))))
  exact analyticOnNhd_smul_straighteningStep_of_bounds hL N hN j U hδ ht hD
    (min_le_right _ _) hsmall
    ⟨hbound.1.mono (Metric.ball_subset_ball (min_le_left _ _)), fun a ha ↦
      (hbound.2 a (Metric.ball_subset_ball (min_le_left _ _) ha)).2⟩ hU

/-- Small scale-dependent plaquettes give a depth independent holomorphic ball for the
actual transported tower. The bottom step uses a fixed estimate, so base side two is
included. No one-step analytic premise remains. -/
theorem exists_analyticOnNhd_smul_towerNewCoordOf_of_plaquette_le (hL : 2 ≤ L) :
    ∃ δ > 0, ∃ r > 0, ∃ C ≥ 1, ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι →
        Matrix.specialUnitaryGroup n ℂ,
        (∀ j < K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (W (j + 1)) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
              δ / (L : ℝ) ^ (2 * (j + 1))) →
        ∀ i ≤ K,
          let f := fun a : Form ι n (ι → ZMod (towerSize L N K)) ↦
            towerNewCoordOf L N K (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ))
              (toTraceless n) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L])
              (fun j ↦ Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ W j)
              (((L : ℝ) ^ K)⁻¹ • a) i
          AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
            ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  obtain ⟨δ, hδ, t, ht, c, hc, H⟩ :=
    exists_analyticOnNhd_smul_straighteningStep_of_plaquette_le (ι := ι) (n := n) hL
  have hLp : (0 : ℝ) < L := by positivity
  have hLg : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ hLp).2 (by exact_mod_cast hL)
  let θ := fun j : ℕ ↦ ((L : ℝ) ^ j)⁻¹
  let ε := fun j : ℕ ↦ ((L : ℝ)⁻¹) ^ (j + 1)
  have hθ (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
  have hε : Summable ε :=
    (summable_geometric_of_lt_one (inv_nonneg.2 hLp.le) hLg).comp_injective
      (fun a b h ↦ Nat.add_right_cancel h)
  let C := Real.exp (c * ∑' j, ε j)
  have hC : 1 ≤ C := Real.one_le_exp
    (mul_nonneg hc (tsum_nonneg (fun j ↦ by dsimp [ε]; positivity)))
  refine ⟨δ, hδ, t / C, div_pos ht (Real.exp_pos _), C, hC,
    fun N K _ hN W hW ↦ ?_⟩
  have HT := analyticOnNhd_smul_towerNewCoordOf (𝕜 := ℂ)
    (ι := ι) (A := Matrix n n ℂ) (E := tracelessSubmodule n)
    (L := L) (N := N) (K := K)
    (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ)) (toTraceless n) (seriesLog ℂ)
    (fun M ↦ complexBlockAverage L M) (fun _ _ ↦ [complexContourTransport L])
    (fun j ↦ Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ W j)
    θ (fun j _ ↦ hθ j) ht hc (fun j ↦ by dsimp [ε]; positivity) hε (by
      intro j hj
      let V : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
          (Matrix n n ℂ)ˣ :=
        Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ W (j + 1)
      have heq : stepNewCoordOf L (towerSize L N j)
          (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ)) (toTraceless n) (seriesLog ℂ)
          (complexBlockAverage L (towerSize L N j)) (fun _ ↦ [complexContourTransport L])
          V = straighteningStep L (towerSize L N j) V :=
        stepNewCoordOf_complexContourTransport V
      have hj' := H N hN j (W (j + 1)) (hW j hj)
      exact (congrArg (fun f ↦ AnalyticOnNhd ℂ
        (fun a ↦ (θ j)⁻¹ • f (θ (j + 1) • a)) (Metric.ball 0 t) ∧
          ∀ a ∈ Metric.ball 0 t,
            ‖(θ j)⁻¹ • f (θ (j + 1) • a)‖ ≤ (1 + c * ε j) * ‖a‖) heq).mpr
        (by simpa only [V, θ, inv_inv, ε] using hj'))
  intro i hi
  simpa only [θ, inv_inv] using HT i hi

end LatticeGauge.LargeField
