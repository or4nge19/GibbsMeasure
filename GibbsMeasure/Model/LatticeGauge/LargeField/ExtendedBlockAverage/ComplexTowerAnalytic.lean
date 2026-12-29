/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistChart
public import Mathlib.Analysis.Complex.Schwarz
public import GibbsMeasure.Mathlib.Analysis.Analytic.ScaledComposition

/-!
# Uniform complex neighbourhoods of the barycentric tower at the flat field

The existing `complexLevelAverage` is composed through its logarithmic coordinates.
The exponential reconstruction is in the ambient Banach algebra, and all radii
are chosen before the torus side and the starting level.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-- The existing complex twist reconstructs a unit field from its small logarithm. -/
theorem twistedField_neg_I_smul_seriesLog (V : LatticeLink X ι → Aˣ)
    (hV : ∀ l, ‖(V l : A) - 1‖ < 1) :
    twistedField 1 (fun l ↦ (-I) • seriesLog ℂ (V l : A)) 1 = V := by
  funext l
  apply Units.ext
  change exp ((1 : ℂ) • I • ((-I) • seriesLog ℂ (V l : A))) * 1 = (V l : A)
  rw [one_smul, smul_smul, show I * (-I) = 1 by simp, one_smul, mul_one,
    exp_seriesLog (hV l)]

variable [Fintype ι] [LinearOrder ι] [Nontrivial A] {L : ℕ} [NeZero L]

/-- At the flat field the one-step complex logarithm has a common holomorphic ball,
a Schwarz bound, and a coarse value within `1/4` of the identity, at every volume. -/
theorem exists_analyticOnNhd_seriesLog_complexBlockAverage_one :
    ∃ R > 0, ∃ C ≥ 1, ∀ (N : ℕ) [NeZero N],
      let f := fun (Z : LatticeLink (ι → ZMod (L * N)) ι → A) c ↦
        (-I) • seriesLog ℂ (complexBlockAverage L N (twistedField 1 Z 1) c : A)
      AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
        ∀ Z ∈ Metric.ball 0 R, ‖f Z‖ ≤ 1 ∧ ‖f Z‖ ≤ C * ‖Z‖ ∧
          ∀ c, ‖(complexBlockAverage L N (twistedField 1 Z 1) c : A) - 1‖ < 1 / 4 := by
  obtain ⟨δ, hδ, R, hR, H⟩ :=
    exists_analyticOnNhd_seriesLog_complexBlockAverage_twistedField (A := A) (ι := ι) L
  refine ⟨R, hR, max R⁻¹ 1, le_max_right _ _, fun N _ ↦ ?_⟩
  have hflat : ∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) 1 q : unitary A) : A) - 1‖ ≤ δ := by
    intro q
    simpa [plaquetteHolonomy, squareHolonomy] using hδ.le
  obtain ⟨han, hb⟩ := H N 1 hflat
  have h1 : Unitary.toUnits ∘
      (1 : LatticeLink (ι → ZMod (L * N)) ι → unitary A) = 1 := by
    funext l
    exact map_one Unitary.toUnits
  rw [h1] at han hb
  simp only [complexBlockAverage_one, inv_one, mul_one] at han hb
  let f := fun (Z : LatticeLink (ι → ZMod (L * N)) ι → A) c ↦
    (-I) • seriesLog ℂ (complexBlockAverage L N (twistedField 1 Z 1) c : A)
  have hf0 : f 0 = 0 := by
    funext c
    simp only [f, twistedField_zero, h1, complexBlockAverage_one,
      Units.val_one, seriesLog_one, smul_zero, Pi.zero_apply]
  refine ⟨han, fun Z hZ ↦ ⟨(hb Z hZ).1, ?_, (hb Z hZ).2⟩⟩
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := f) han.differentiableOn
    (fun W hW ↦ by
      rw [Metric.mem_closedBall, hf0, dist_zero_right]
      exact (hb W hW).1) hZ
  have h' : ‖f Z‖ ≤ R⁻¹ * ‖Z‖ := by
    simpa only [hf0, dist_zero_right, one_div] using h
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg Z))

/-- Every positive iterate of the native complex average has a bounded holomorphic
logarithm on a volume independent ball. After `k + 1` steps the radius is `R / C ^ k`.
The constants are chosen before the torus, the starting level, and the number of steps. -/
theorem exists_analyticOnNhd_seriesLog_complexLevelAverage_one :
    ∃ R > 0, ∃ C ≥ 1, ∀ (k N : ℕ) [NeZero N] (m : ℕ),
      let f := fun (Z : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → A) c ↦
        (-I) • seriesLog ℂ (complexLevelAverage L N m (k + 1) (twistedField 1 Z 1) c : A)
      AnalyticOnNhd ℂ f (Metric.ball 0 (R / C ^ k)) ∧
        ∀ Z ∈ Metric.ball 0 (R / C ^ k),
          ‖f Z‖ ≤ 1 ∧ ‖f Z‖ ≤ C ^ (k + 1) * ‖Z‖ ∧ ∀ c,
            ‖(complexLevelAverage L N m (k + 1) (twistedField 1 Z 1) c : A) - 1‖ < 1 / 4 := by
  obtain ⟨R, hR, C, hC, H⟩ :=
    exists_analyticOnNhd_seriesLog_complexBlockAverage_one (A := A) (ι := ι) (L := L)
  have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨R / C, div_pos hR hC₀, C, hC, fun k N _ m ↦ ?_⟩
  let T := fun j (Z : LatticeLink (ι → ZMod (towerSize L N (m + (j + 1)))) ι → A) c ↦
    (-I) • seriesLog ℂ
      (complexBlockAverage L (towerSize L N (m + j)) (twistedField 1 Z 1) c : A)
  let G := fun t ↦ composeSteps
    (E := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → A) T t
  have ht (t : ℕ) := analyticOnNhd_composeSteps_of_norm_le (𝕜 := ℂ)
    (E := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → A)
    T t hR (fun _ ↦ C) (fun _ _ ↦ hC)
    (fun j _ ↦ ⟨(H (towerSize L N (m + j))).1, fun Z hZ ↦
      ((H (towerSize L N (m + j))).2 Z hZ).2.1⟩)
  have ht' (t : ℕ) : AnalyticOnNhd ℂ (G t) (Metric.ball 0 (R / C ^ t)) ∧
      ∀ Z ∈ Metric.ball 0 (R / C ^ t),
        ‖G t Z‖ ≤ C ^ t * ‖Z‖ := by
    simpa only [Finset.prod_const, Finset.card_range] using ht t
  have hid : ∀ t : ℕ,
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N (m + (t + 1)))) ι → A,
        Z ∈ Metric.ball 0 (R / C ^ (t + 1)) →
        (fun c ↦ (-I) • seriesLog ℂ
          (complexLevelAverage L N m (t + 1) (twistedField 1 Z 1) c : A)) =
            G (t + 1) Z ∧
        ‖G (t + 1) Z‖ ≤ 1 ∧
        ∀ c, ‖(complexLevelAverage L N m (t + 1) (twistedField 1 Z 1) c : A) - 1‖ <
          1 / 4 := by
    intro t
    induction t with
    | zero =>
      intro Z hZ
      have hz : Z ∈ Metric.ball 0 R := Metric.ball_subset_ball
        ((div_le_iff₀ hC₀).2 (le_mul_of_one_le_right hR.le hC)) (by simpa using hZ)
      exact ⟨rfl, ((H (towerSize L N m)).2 Z hz).1,
        ((H (towerSize L N m)).2 Z hz).2.2⟩
    | succ t ih =>
      intro Z hZ
      have hrad : R / C ^ (t + 1 + 1) ≤ R :=
        (div_le_iff₀ (pow_pos hC₀ _)).2
          (le_mul_of_one_le_right hR.le (one_le_pow₀ hC))
      have hz : Z ∈ Metric.ball 0 R := Metric.ball_subset_ball hrad hZ
      have hb := (H (towerSize L N (m + (t + 1)))).2 Z hz
      have htz : T (t + 1) Z ∈ Metric.ball 0 (R / C ^ (t + 1)) := by
        rw [mem_ball_zero_iff]
        calc ‖T (t + 1) Z‖ ≤ C * ‖Z‖ := hb.2.1
          _ < C * (R / C ^ (t + 1 + 1)) :=
            mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hZ) hC₀
          _ = R / C ^ (t + 1) := by rw [pow_succ]; field_simp
      have hfield : twistedField 1 (T (t + 1) Z) 1 =
          complexBlockAverage L (towerSize L N (m + (t + 1))) (twistedField 1 Z 1) :=
        twistedField_neg_I_smul_seriesLog _ (fun c ↦ (hb.2.2 c).trans (by norm_num))
      have hmap : complexLevelAverage L N m (t + 1 + 1) (twistedField 1 Z 1) =
          complexLevelAverage L N m (t + 1) (twistedField 1 (T (t + 1) Z) 1) :=
        congrArg (complexLevelAverage L N m (t + 1)) hfield.symm
      obtain ⟨hi, hn, hc⟩ := ih _ htz
      exact ⟨(congrArg (fun V ↦ fun c ↦ (-I) • seriesLog ℂ (V c : A)) hmap).trans hi,
        hn, fun c ↦ (congrArg (fun V ↦ ‖(V c : A) - 1‖) hmap).trans_lt (hc c)⟩
  have hradius : R / C / C ^ k = R / C ^ (k + 1) := by rw [pow_succ]; field_simp
  simp only [hradius]
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ⟨?_, ?_, (hid k Z hZ).2.2⟩⟩
  · apply ((ht' (k + 1)).1 Z hZ).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hZ] with W hW
    exact (hid k W hW).1.symm
  · rw [(hid k Z hZ).1]
    exact (hid k Z hZ).2.1
  · rw [(hid k Z hZ).1]
    exact (ht' (k + 1)).2 Z hZ

end LatticeGauge
