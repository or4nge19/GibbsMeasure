/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Mathlib.Analysis.Analytic.ScaledComposition

/-!
# Analytic composition of the native straightened iterates

At an arbitrary base level, the normalized native iterates consume the shared host
sequence theorem. The background at each step is its actual plain complex average.
A varying background parameter is retained in a product normed space to give joint
estimates, with the same host theorem and an arbitrary analytic scalar field.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- The depth independent scaled composition bound at any base level of the actual
averaged contour tower. The one-step premise concerns the native straightening step at
the plain background averages. -/
theorem analyticOnNhd_smul_straightenedIterate (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + K))) ι → (Matrix n n ℂ)ˣ)
    (θ : ℕ → ℝ) (hθ : ∀ j ≤ K, 0 < θ j) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hs : Summable ε)
    (hstep : ∀ j (hj : j < K),
      let U' : LatticeLink (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) ι →
          (Matrix n n ℂ)ˣ :=
        cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) U
      let f := fun a ↦ (θ j)⁻¹ • straighteningStep L (towerSize L N (m + j))
        (complexLevelAverage L N (m + j + 1) (K - (j + 1)) U') (θ (j + 1) • a)
      AnalyticOnNhd ℂ f (Metric.ball 0 r) ∧
        ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ (1 + c * ε j) * ‖a‖) :
    ∀ i (hi : i ≤ K),
      let U' : LatticeLink (ι → ZMod (towerSize L N (m + i + (K - i)))) ι →
          (Matrix n n ℂ)ˣ :=
        cast (by rw [show m + i + (K - i) = m + K by omega]) U
      let f := fun a : Form ι n (ι → ZMod (towerSize L N (m + K))) ↦
        straightenedIterate L N (m + i) (K - i) U'
          (cast (by rw [show m + i + (K - i) = m + K by omega]) (θ K • a))
      AnalyticOnNhd ℂ (fun a ↦ (θ i)⁻¹ • f a)
          (Metric.ball 0 (r / Real.exp (c * ∑' j, ε j))) ∧
        ∀ a ∈ Metric.ball 0 (r / Real.exp (c * ∑' j, ε j)),
          ‖f a‖ ≤ θ i * Real.exp (c * ∑' j, ε j) * ‖a‖ := by
  let E := fun j ↦ Form ι n (ι → ZMod (towerSize L N (m + j)))
  let F : (j : ℕ) → E (j + 1) → E j := fun j ↦ if hj : j < K then
    fun a ↦ (θ j)⁻¹ • straighteningStep L (towerSize L N (m + j))
      (complexLevelAverage L N (m + j + 1) (K - (j + 1))
        (cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) U))
      (θ (j + 1) • a) else fun _ ↦ 0
  let g : (j : ℕ) → E K → E j := fun j ↦ if hj : j ≤ K then
    fun a ↦ (θ j)⁻¹ • straightenedIterate L N (m + j) (K - j)
      (cast (by rw [show m + j + (K - j) = m + K by omega]) U)
      (cast (by rw [show m + j + (K - j) = m + K by omega]) (θ K • a))
    else fun _ ↦ 0
  have hgK : g K = id := by
    funext a
    dsimp only [g]
    rw [dite_eq_left le_rfl]
    erw [straightenedIterate_congr_height (Nat.sub_self K)
      (cast_heq _ _) (cast_heq _ _) (U' := U) (a' := θ K • a)]
    exact inv_smul_smul₀ (hθ K le_rfl).ne' a
  have hcomp (j : ℕ) (hj : j < K) (a : E K) : g j a = F j (g (j + 1) a) := by
    have hj₁ : j + 1 ≤ K := by omega
    let U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j + (K - (j + 1) + 1)))) ι →
        (Matrix n n ℂ)ˣ := cast (by rw [show m + j + (K - (j + 1) + 1) = m + K by omega]) U
    let U₁ : LatticeLink (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) ι →
        (Matrix n n ℂ)ˣ := cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) U
    let a₀ : Form ι n (ι → ZMod (towerSize L N (m + j + (K - (j + 1) + 1)))) :=
      cast (by rw [show m + j + (K - (j + 1) + 1) = m + K by omega]) (θ K • a)
    let a₁ : Form ι n (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) :=
      cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) (θ K • a)
    dsimp only [g, F]
    rw [dite_eq_left hj.le, dite_eq_left hj, dite_eq_left hj₁]
    rw [smul_inv_smul₀ (hθ _ hj₁).ne']
    congr 1
    exact (straightenedIterate_congr_height (show K - j = K - (j + 1) + 1 by omega)
      ((cast_heq _ _).trans (cast_heq _ _).symm)
      ((cast_heq _ _).trans (cast_heq _ _).symm) (U' := U₀) (a' := a₀)).trans
      (straightenedIterate_succ_left L N (m + j) (K - (j + 1)) U₀ U₁ a₀ a₁
        ((cast_heq _ _).trans (cast_heq _ _).symm)
        ((cast_heq _ _).trans (cast_heq _ _).symm))
  have H := analyticOnNhd_of_sequence_of_summable (𝕜 := ℂ) (E := E) (K := K)
    F g (fun _ _ ↦ True) hr (L := 1) le_rfl hc hε hs
    (fun j hj ↦ by
      dsimp only [F]
      rw [dite_eq_left hj]
      simp only [one_mul]
      refine ⟨?_, fun a ha ↦ ?_⟩
      · exact (hstep j hj).1
      · exact (hstep j hj).2 a ha)
    (by rw [hgK]; exact ⟨analyticOnNhd_id, fun a _ ↦ ⟨le_rfl, trivial⟩⟩)
    (fun j hj a _ _ ↦ ⟨hcomp j hj a, trivial⟩)
  intro i hi U' f
  have Hi := H i hi
  simp only [one_pow, one_mul] at Hi
  have heq : g i = fun a ↦ (θ i)⁻¹ • f a := dite_eq_left hi
  rw [heq] at Hi
  refine ⟨Hi.1, fun a ha ↦ ?_⟩
  have hb := (Hi.2 a ha).1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ i hi).le)] at hb
  calc ‖f a‖ = θ i * ((θ i)⁻¹ * ‖f a‖) := by rw [← mul_assoc, mul_inv_cancel₀
        (hθ i hi).ne', one_mul]
    _ ≤ θ i * (Real.exp (c * ∑' j, ε j) * ‖a‖) :=
      mul_le_mul_of_nonneg_left hb (hθ i hi).le
    _ = _ := by ring

/-- The normalized native iterates in a varying background family. The parameter is
retained in a product normed space, so the common sequence theorem gives joint analyticity. -/
theorem analyticOnNhd_smul_straightenedIterate_family
    {𝕜 P : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedSpace 𝕜 (tracelessSubmodule n)] (m : ℕ)
    (U : P → LatticeLink (ι → ZMod (towerSize L N (m + K))) ι → (Matrix n n ℂ)ˣ)
    (θ : ℕ → ℝ) (hθ : ∀ j ≤ K, 0 < θ j) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hs : Summable ε)
    (hstep : ∀ j (hj : j < K),
      let U' : P → LatticeLink (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) ι →
          (Matrix n n ℂ)ˣ := fun x ↦
        cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) (U x)
      let f := fun p : P × Form ι n (ι → ZMod (towerSize L N (m + j + 1))) ↦
        (p.1, (θ j)⁻¹ • straighteningStep L (towerSize L N (m + j))
          (complexLevelAverage L N (m + j + 1) (K - (j + 1)) (U' p.1)) (θ (j + 1) • p.2))
      AnalyticOnNhd 𝕜 f (Metric.ball 0 r) ∧
        ∀ p ∈ Metric.ball 0 r, ‖f p‖ ≤ (1 + c * ε j) * ‖p‖) :
    ∀ i (hi : i ≤ K),
      let U' : P → LatticeLink (ι → ZMod (towerSize L N (m + i + (K - i)))) ι →
          (Matrix n n ℂ)ˣ := fun x ↦
        cast (by rw [show m + i + (K - i) = m + K by omega]) (U x)
      let f := fun p : P × Form ι n (ι → ZMod (towerSize L N (m + K))) ↦
        straightenedIterate L N (m + i) (K - i) (U' p.1)
          (cast (by rw [show m + i + (K - i) = m + K by omega]) (θ K • p.2))
      AnalyticOnNhd 𝕜 (fun p ↦ (θ i)⁻¹ • f p)
          (Metric.ball 0 (r / Real.exp (c * ∑' j, ε j))) ∧
        ∀ p ∈ Metric.ball 0 (r / Real.exp (c * ∑' j, ε j)),
          ‖f p‖ ≤ θ i * Real.exp (c * ∑' j, ε j) * ‖p‖ := by
  let E := fun j ↦ P × Form ι n (ι → ZMod (towerSize L N (m + j)))
  let F : (j : ℕ) → E (j + 1) → E j := fun j ↦ if hj : j < K then
    fun p ↦ (p.1, (θ j)⁻¹ • straighteningStep L (towerSize L N (m + j))
      (complexLevelAverage L N (m + j + 1) (K - (j + 1))
        (cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) (U p.1)))
      (θ (j + 1) • p.2)) else fun _ ↦ 0
  let g : (j : ℕ) → E K → E j := fun j ↦ if hj : j ≤ K then
    fun p ↦ (p.1, (θ j)⁻¹ • straightenedIterate L N (m + j) (K - j)
      (cast (by rw [show m + j + (K - j) = m + K by omega]) (U p.1))
      (cast (by rw [show m + j + (K - j) = m + K by omega]) (θ K • p.2)))
    else fun _ ↦ 0
  have hgK : g K = id := by
    funext p
    dsimp only [g]
    rw [dite_eq_left le_rfl]
    apply Prod.ext
    · rfl
    · erw [straightenedIterate_congr_height (Nat.sub_self K)
        (cast_heq _ _) (cast_heq _ _) (U' := U p.1) (a' := θ K • p.2)]
      exact inv_smul_smul₀ (hθ K le_rfl).ne' p.2
  have hcomp (j : ℕ) (hj : j < K) (p : E K) : g j p = F j (g (j + 1) p) := by
    have hj₁ : j + 1 ≤ K := by omega
    let U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j + (K - (j + 1) + 1)))) ι →
        (Matrix n n ℂ)ˣ :=
      cast (by rw [show m + j + (K - (j + 1) + 1) = m + K by omega]) (U p.1)
    let U₁ : LatticeLink (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) ι →
        (Matrix n n ℂ)ˣ :=
      cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) (U p.1)
    let a₀ : Form ι n (ι → ZMod (towerSize L N (m + j + (K - (j + 1) + 1)))) :=
      cast (by rw [show m + j + (K - (j + 1) + 1) = m + K by omega]) (θ K • p.2)
    let a₁ : Form ι n (ι → ZMod (towerSize L N (m + j + 1 + (K - (j + 1))))) :=
      cast (by rw [show m + j + 1 + (K - (j + 1)) = m + K by omega]) (θ K • p.2)
    dsimp only [g, F]
    rw [dite_eq_left hj.le, dite_eq_left hj, dite_eq_left hj₁]
    apply Prod.ext
    · rfl
    · dsimp only
      rw [smul_inv_smul₀ (hθ _ hj₁).ne']
      congr 1
      exact (straightenedIterate_congr_height (show K - j = K - (j + 1) + 1 by omega)
        ((cast_heq _ _).trans (cast_heq _ _).symm)
        ((cast_heq _ _).trans (cast_heq _ _).symm) (U' := U₀) (a' := a₀)).trans
        (straightenedIterate_succ_left L N (m + j) (K - (j + 1)) U₀ U₁ a₀ a₁
          ((cast_heq _ _).trans (cast_heq _ _).symm)
          ((cast_heq _ _).trans (cast_heq _ _).symm))
  have H := analyticOnNhd_of_sequence_of_summable (𝕜 := 𝕜) (E := E) (K := K)
    F g (fun _ _ ↦ True) hr (L := 1) le_rfl hc hε hs
    (fun j hj ↦ by
      dsimp only [F]
      rw [dite_eq_left hj]
      simp only [one_mul]
      refine ⟨?_, fun p hp ↦ ?_⟩
      · exact (hstep j hj).1
      · exact (hstep j hj).2 p hp)
    (by rw [hgK]; exact ⟨analyticOnNhd_id, fun p _ ↦ ⟨le_rfl, trivial⟩⟩)
    (fun j hj p _ _ ↦ ⟨hcomp j hj p, trivial⟩)
  intro i hi U' f
  have Hi := H i hi
  simp only [one_pow, one_mul] at Hi
  have heq : g i = fun p ↦ (p.1, (θ i)⁻¹ • f p) := dite_eq_left hi
  rw [heq] at Hi
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact ((ContinuousLinearMap.snd 𝕜 P
      (Form ι n (ι → ZMod (towerSize L N (m + i))))).analyticAt _).comp (Hi.1 p hp)
  · have hb := (le_max_right ‖p.1‖ ‖(θ i)⁻¹ • f p‖).trans (Hi.2 p hp).1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hθ i hi).le)] at hb
    calc ‖f p‖ = θ i * ((θ i)⁻¹ * ‖f p‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hθ i hi).ne', one_mul]
      _ ≤ θ i * (Real.exp (c * ∑' j, ε j) * ‖p‖) :=
          mul_le_mul_of_nonneg_left hb (hθ i hi).le
      _ = _ := by ring

end LatticeGauge.LargeField
