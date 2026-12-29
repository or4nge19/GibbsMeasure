/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Holomorphic freezing on finite Lipschitz balls

A finite metric source set carries its usual function space. A simultaneous supremum and
Lipschitz constraint is an open subset of that space. The complex line from a constant source
to a source with a smaller Lipschitz constant has an explicit interpolation radius. Schwarz's
lemma then bounds the change of any bounded holomorphic map, with the diameter of the actual
source set retained in the estimate.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped NNReal

namespace Function

variable {P : Type*} [Fintype P] [MetricSpace P]

/-- The open supremum and Lipschitz ball on a finite metric source set. -/
def lipschitzBall (r s : ℝ) : Set (P → ℂ) :=
  {w | ‖w‖ < r ∧ ∃ c : ℝ≥0, (c : ℝ) < s ∧ LipschitzWith c w}

/-- On a finite metric set the strict Lipschitz constraint is a finite family of strict
pairwise inequalities. Positivity includes the empty and singleton source sets. -/
theorem mem_lipschitzBall_iff {r s : ℝ} {w : P → ℂ} :
    w ∈ lipschitzBall r s ↔ ‖w‖ < r ∧ 0 < s ∧
      ∀ p q, p ≠ q → dist (w p) (w q) < s * dist p q := by
  classical
  constructor
  · rintro ⟨hw, c, hc, hl⟩
    refine ⟨hw, c.coe_nonneg.trans_lt hc, fun p q hpq ↦ ?_⟩
    exact (hl.dist_le_mul p q).trans_lt (mul_lt_mul_of_pos_right hc (dist_pos.mpr hpq))
  · rintro ⟨hw, hs, hl⟩
    let v : Option (P × P) → ℝ
      | none => 0
      | some (p, q) => dist (w p) (w q) / dist p q
    let c := Finset.univ.sup' (by simp : (Finset.univ : Finset (Option (P × P))).Nonempty) v
    have hc0 : 0 ≤ c := Finset.le_sup' (s := Finset.univ) (f := v) (Finset.mem_univ none)
    have hcs : c < s := by
      apply (Finset.sup'_lt_iff _).mpr
      intro a _
      cases a with
      | none => exact hs
      | some a =>
        obtain ⟨p, q⟩ := a
        by_cases hpq : p = q
        · simpa [v, hpq] using hs
        · exact (div_lt_iff₀ (dist_pos.mpr hpq)).mpr (hl p q hpq)
    refine ⟨hw, ⟨c, hc0⟩, hcs, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    by_cases hpq : p = q
    · simp [hpq]
    · have hq : dist (w p) (w q) / dist p q ≤ c :=
        Finset.le_sup' (s := Finset.univ) (f := v) (Finset.mem_univ (some (p, q)))
      exact (div_le_iff₀ (dist_pos.mpr hpq)).mp hq

/-- Both source constraints are open in the native finite function space. -/
theorem isOpen_lipschitzBall (r s : ℝ) : IsOpen (lipschitzBall (P := P) r s) := by
  classical
  by_cases hs : 0 < s
  · have he : lipschitzBall (P := P) r s = {w : P → ℂ | ‖w‖ < r} ∩
        ⋂ p : P, ⋂ q : P, {w | p ≠ q → dist (w p) (w q) < s * dist p q} := by
      ext w
      simp [mem_lipschitzBall_iff, hs]
    rw [he]
    refine (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ ?_)
    by_cases hpq : p = q
    · simp [hpq]
    · have ho : IsOpen {w : P → ℂ | dist (w p) (w q) < s * dist p q} :=
        isOpen_lt ((continuous_apply p : Continuous (fun w : P → ℂ ↦ w p)).dist
          (continuous_apply q)) continuous_const
      simpa [hpq] using ho
  · have he : lipschitzBall (P := P) r s = ∅ := by
      ext w
      simp [mem_lipschitzBall_iff, hs]
    rw [he]
    exact isOpen_empty

/-- Enlarging either radius preserves the same source functions. -/
theorem lipschitzBall_mono {r s r' s' : ℝ} (hr : r ≤ r') (hs : s ≤ s') :
    lipschitzBall (P := P) r s ⊆ lipschitzBall r' s' := by
  rintro w ⟨hw, c, hc, hl⟩
  exact ⟨hw.trans_le hr, c, hc.trans_le hs, hl⟩

/-- The interpolation disc stays in the larger source class. Its radius pays the supremum
increment and Lipschitz increment simultaneously, including a zero-diameter source set. -/
theorem add_smul_sub_const_mem_lipschitzBall {r r' s a η : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hη : 0 < η) (hr : r' + a ≤ r) {w : P → ℂ}
    (hw : w ∈ lipschitzBall r' (s * η)) (c : P) {t : ℂ}
    (ht : ‖t‖ < (η * (1 + Metric.diam (univ : Set P) * s / a))⁻¹) :
    (Function.const P (w c) + t • (w - Function.const P (w c))) ∈ lipschitzBall r s := by
  obtain ⟨hwn, K, hK, hl⟩ := hw
  let D := Metric.diam (univ : Set P)
  let B := D * s / a
  let R := (η * (1 + B))⁻¹
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have htR : ‖t‖ < R := ht
  have hReq : R * η * (1 + B) = 1 := by
    dsimp [R]
    field_simp
  have hRg0 : 0 ≤ R * η := by positivity
  have hRg : R * η ≤ 1 := by nlinarith [mul_nonneg hRg0 hB]
  have hRB : R * η * B ≤ 1 := by nlinarith
  have hBa : B * a = D * s := by dsimp [B]; field_simp
  have hRa : R * (D * s * η) ≤ a := by
    calc
      _ = a * (R * η * B) := by rw [← hBa]; ring
      _ ≤ a := by nlinarith
  have htg : ‖t‖ * η < 1 := (mul_lt_mul_of_pos_right htR hη).trans_le hRg
  have htc : ‖t‖ * (K : ℝ) < s := by
    calc
      _ ≤ ‖t‖ * (s * η) := mul_le_mul_of_nonneg_left hK.le (norm_nonneg t)
      _ = s * (‖t‖ * η) := by ring
      _ < s := by nlinarith
  have hδ (p : P) : ‖w p - w c‖ ≤ D * s * η := by
    have hd : dist p c ≤ D := Metric.dist_le_diam_of_mem (Set.finite_univ.isBounded)
      (mem_univ p) (mem_univ c)
    calc
      _ = dist (w p) (w c) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist p c := hl.dist_le_mul p c
      _ ≤ (s * η) * D := mul_le_mul hK.le hd (dist_nonneg : 0 ≤ dist p c)
        (by positivity)
      _ = _ := by ring
  have hr0 : 0 < r := (norm_nonneg w).trans_lt (hwn.trans_le (by linarith))
  refine ⟨(pi_norm_lt_iff hr0).mpr fun p ↦ ?_, ‖t‖₊ * K, by simpa using htc,
    LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  · change ‖w c + t * (w p - w c)‖ < r
    calc
      _ ≤ ‖w c‖ + ‖t‖ * ‖w p - w c‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖w c‖ + R * (D * s * η) :=
        add_le_add le_rfl (mul_le_mul htR.le (hδ p) (norm_nonneg _) hR.le)
      _ ≤ ‖w c‖ + a := by linarith
      _ < r := by linarith [(norm_le_pi_norm w c).trans_lt hwn]
  · have he : (w c + t * (w p - w c)) - (w c + t * (w q - w c)) =
        t * (w p - w q) := by ring
    rw [dist_eq_norm]
    change ‖(w c + t * (w p - w c)) - (w c + t * (w q - w c))‖ ≤
      ((‖t‖₊ * K : ℝ≥0) : ℝ) * dist p q
    rw [he, norm_mul, NNReal.coe_mul]
    simpa only [coe_nnNorm, dist_eq_norm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hl.dist_le_mul p q) (norm_nonneg t)

/-- Quantitative freezing of a bounded holomorphic map on a finite Lipschitz ball.
The two endpoint case covers interpolation radii at most one; no analytic extension beyond
the given source class is assumed. -/
theorem norm_sub_const_le_of_mem_lipschitzBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : (P → ℂ) → E} {r r' s a η N : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hr : r' + a ≤ r)
    (hF : AnalyticOnNhd ℂ F (lipschitzBall r s))
    (hN : ∀ w ∈ lipschitzBall r s, ‖F w‖ ≤ N)
    {w : P → ℂ} (hw : w ∈ lipschitzBall r' (s * η)) (c : P) :
    ‖F w - F (Function.const P (w c))‖ ≤
      2 * N * η * (1 + Metric.diam (univ : Set P) * s / a) := by
  let B := Metric.diam (univ : Set P) * s / a
  let R := (η * (1 + B))⁻¹
  let v := Function.const P (w c)
  let f : ℂ → E := fun t ↦ F (v + t • (w - v))
  have hB : 0 ≤ B := by dsimp [B]; positivity [Metric.diam_nonneg (s := (univ : Set P))]
  have hR : 0 < R := by dsimp [R]; positivity
  have hcw : v ∈ lipschitzBall r s := by
    refine ⟨(pi_norm_lt_iff (by linarith [(norm_nonneg w).trans_lt hw.1])).mpr
      (fun p ↦ (norm_le_pi_norm w c).trans_lt (hw.1.trans_le (by linarith))),
      0, hs, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    simp [v]
  have hwj : w ∈ lipschitzBall r s :=
    lipschitzBall_mono (by linarith) (by nlinarith) hw
  have hN0 : 0 ≤ N := (norm_nonneg (F v)).trans (hN v hcw)
  have hend : ‖F w - F v‖ ≤ 2 * N :=
    (norm_sub_le _ _).trans (by linarith [hN w hwj, hN v hcw])
  have hfinish : 2 * N / R = 2 * N * η * (1 + B) := by dsimp [R]; rw [div_inv_eq_mul]; ring
  change ‖F w - F v‖ ≤ 2 * N * η * (1 + B)
  rw [← hfinish]
  by_cases hR1 : R ≤ 1
  · exact hend.trans ((le_div_iff₀ hR).mpr (by nlinarith))
  · have hdiff : DifferentiableOn ℂ f (ball 0 R) := by
      intro t ht
      have hm : v + t • (w - v) ∈ lipschitzBall r s :=
        add_smul_sub_const_mem_lipschitzBall ha hs hη hr hw c (mem_ball_zero_iff.mp ht)
      have hl : AnalyticAt ℂ (fun t : ℂ ↦ v + t • (w - v)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact (AnalyticAt.comp (f := fun t : ℂ ↦ v + t • (w - v)) (x := t)
        (hF _ hm) hl).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo f (ball 0 R) (closedBall (f 0) (2 * N)) := by
      intro t ht
      have hm := add_smul_sub_const_mem_lipschitzBall ha hs hη hr hw c
        (mem_ball_zero_iff.mp ht)
      change dist (F (v + t • (w - v))) (F (v + (0 : ℂ) • (w - v))) ≤ 2 * N
      simp only [zero_smul, add_zero, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hN _ hm, hN v hcw])
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
      (show (1 : ℂ) ∈ ball 0 R by simpa using lt_of_not_ge hR1)
    simpa only [f, zero_smul, add_zero, one_smul, add_sub_cancel, dist_eq_norm,
      sub_zero, norm_one, mul_one] using h

end Function
