/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.LipschitzFreezing
public import GibbsMeasure.Model.LatticeGauge.CellGeometry
public import GibbsMeasure.Model.LatticeGauge.TorusMirror
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.GridCells
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Scale-dependent local source classes and quantitative freezing

The supremum radii retain the complete finite tail of half-scale powers. The Lipschitz radii
are measured in level coordinates, while the source functions remain on the same bare
barycentres. Their interpolation disc gives the half-scale freezing gain, with the diameter
of the actual source read set. Coincident plaquette barycentres are represented by one point
of the finite metric image, so no independent source values are assigned to those labels.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Real

namespace LatticeGauge.LargeField

/-- The supremum radius with its full finite half-scale tail. -/
def sourceRadius (L ρ : ℝ) (K' j : ℕ) : ℝ :=
  ρ * (1 + (1 / 4) * ∑ i ∈ Finset.Ico j (K' + 1), L ^ (((i : ℝ) - K') / 2))

/-- The Lipschitz radius in level-`j` units. -/
def sourceLipschitzRadius (L ρ M : ℝ) (K' j : ℕ) : ℝ :=
  ρ / (40 * M) * L ^ (((j : ℝ) - K') / 2)

/-- The local class on a finite metric read set in bare coordinates. Multiplication by
`L^(j-K)` converts a bare Lipschitz constant to level-`j` units. -/
def sourceClass {P : Type*} [Fintype P] [MetricSpace P]
    (L ρ M : ℝ) (K K' j : ℕ) : Set (P → ℂ) :=
  Function.lipschitzBall (sourceRadius L ρ K' j)
    (L ^ ((K : ℝ) - j) * sourceLipschitzRadius L ρ M K' j)

/-- Identification with the level-coordinate constraint: the source function and its
Lipschitz constant are in bare coordinates, and only the scalar unit conversion changes. -/
theorem mem_sourceClass_iff {P : Type*} [Fintype P] [MetricSpace P]
    {L : ℝ} (hL : 0 < L) (ρ M : ℝ) (K K' j : ℕ) {w : P → ℂ} :
    w ∈ sourceClass L ρ M K K' j ↔ ‖w‖ < sourceRadius L ρ K' j ∧
      ∃ c : NNReal, L ^ ((j : ℝ) - K) * (c : ℝ) < sourceLipschitzRadius L ρ M K' j ∧
        LipschitzWith c w := by
  have hm : L ^ ((j : ℝ) - K) * L ^ ((K : ℝ) - j) = 1 := by
    rw [← Real.rpow_add hL, show ((j : ℝ) - K) + ((K : ℝ) - j) = 0 by ring,
      Real.rpow_zero]
  have hm' : L ^ ((K : ℝ) - j) * L ^ ((j : ℝ) - K) = 1 := by
    simpa only [mul_comm] using hm
  simp only [sourceClass, Function.lipschitzBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, c, hc, hl⟩
    refine ⟨hw, c, ?_, hl⟩
    simpa only [← mul_assoc, hm, one_mul] using
      mul_lt_mul_of_pos_left hc (Real.rpow_pos_of_pos hL ((j : ℝ) - K))
  · rintro ⟨hw, c, hc, hl⟩
    refine ⟨hw, c, ?_, hl⟩
    simpa only [← mul_assoc, hm', one_mul] using
      mul_lt_mul_of_pos_left hc (Real.rpow_pos_of_pos hL ((K : ℝ) - j))

/-- Local source classes are open in the native finite function space. -/
theorem isOpen_sourceClass {P : Type*} [Fintype P] [MetricSpace P]
    (L ρ M : ℝ) (K K' j : ℕ) : IsOpen (sourceClass (P := P) L ρ M K K' j) :=
  Function.isOpen_lipschitzBall _ _

/-- The exact radius loss between two scales, before estimating any term of the tail. -/
theorem sourceRadius_sub (L ρ : ℝ) {K' j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K' + 1) :
    sourceRadius L ρ K' j - sourceRadius L ρ K' k =
      ρ / 4 * ∑ i ∈ Finset.Ico j k, L ^ (((i : ℝ) - K') / 2) := by
  dsimp only [sourceRadius]
  rw [← Finset.sum_Ico_consecutive (fun i : ℕ ↦ L ^ (((i : ℝ) - K') / 2)) hjk hk]
  ring

/-- The first omitted term alone pays the interpolation in the supremum radius. -/
theorem sourceRadius_gap_le {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ)
    {K' j k : ℕ} (hjk : j < k) (hk : k ≤ K') :
    ρ / 4 * L ^ (((j : ℝ) - K') / 2) ≤
      sourceRadius L ρ K' j - sourceRadius L ρ K' k := by
  rw [sourceRadius_sub L ρ hjk.le (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum (f := fun i : ℕ ↦ L ^ (((i : ℝ) - K') / 2))
    (fun i _ ↦ (Real.rpow_pos_of_pos hL _).le)
    (show j ∈ Finset.Ico j k by simp [hjk])

/-- The level Lipschitz radii are strictly positive in the source regime. -/
theorem sourceLipschitzRadius_pos {L ρ M : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hM : 0 < M)
    (K' j : ℕ) : 0 < sourceLipschitzRadius L ρ M K' j := by
  exact mul_pos (div_pos hρ (by positivity)) (Real.rpow_pos_of_pos hL _)

/-- The bare-coordinate Lipschitz bounds contract by the exact half-scale factor. -/
theorem source_scaled_lipschitzRadius_eq {L : ℝ} (hL : 0 < L) (ρ M : ℝ)
    (K K' j k : ℕ) :
    L ^ ((K : ℝ) - k) * sourceLipschitzRadius L ρ M K' k =
      (L ^ ((K : ℝ) - j) * sourceLipschitzRadius L ρ M K' j) *
        L ^ (((j : ℝ) - k) / 2) := by
  dsimp only [sourceLipschitzRadius]
  calc
    _ = ρ / (40 * M) *
        (L ^ ((K : ℝ) - k) * L ^ (((k : ℝ) - K') / 2)) := by ring
    _ = ρ / (40 * M) *
        (L ^ ((K : ℝ) - j) * L ^ (((j : ℝ) - K') / 2) *
          L ^ (((j : ℝ) - k) / 2)) := by
      congr 1
      rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ = _ := by ring

/-- The coarser source class is contained in the finer source class on the same read set. -/
theorem sourceClass_mono {P : Type*} [Fintype P] [MetricSpace P] {L ρ M : ℝ}
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hM : 0 < M) (K : ℕ)
    {K' j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K') :
    sourceClass (P := P) L ρ M K K' k ⊆ sourceClass L ρ M K K' j := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rcases lt_or_eq_of_le hjk with hjk | rfl
  · apply Function.lipschitzBall_mono
    · have hgap := sourceRadius_gap_le hLp hρ.le hjk hk
      have ha : 0 ≤ ρ / 4 * L ^ (((j : ℝ) - K') / 2) := by positivity
      linarith
    · rw [source_scaled_lipschitzRadius_eq hLp ρ M K K' j k]
      apply mul_le_of_le_one_right (by positivity [sourceLipschitzRadius_pos hLp hρ hM K' j])
      apply Real.rpow_le_one_of_one_le_of_nonpos hL
      have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
      linarith
  · exact Subset.rfl

/-- The quantitative freezing estimate with the complete scale radii and the diameter in
level-`j` units. The same source function is used at both scales. -/
theorem norm_sub_le_of_sourceClass {P E : Type*} [Fintype P] [MetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {L ρ M : ℝ}
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hM : 0 < M) (K : ℕ)
    {K' j k : ℕ} (hjk : j < k) (hk : k ≤ K')
    {F : (P → ℂ) → E} {N : ℝ}
    (hF : AnalyticOnNhd ℂ F (sourceClass L ρ M K K' j))
    (hN : ∀ w ∈ sourceClass L ρ M K K' j, ‖F w‖ ≤ N)
    {w : P → ℂ} (hw : w ∈ sourceClass L ρ M K K' k) (c : P) :
    ‖F w - F (Function.const P (w c))‖ ≤
      2 * N * L ^ (((j : ℝ) - k) / 2) *
        (1 + (L ^ ((K : ℝ) - j) * Metric.diam (univ : Set P)) / (10 * M)) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let a := ρ / 4 * L ^ (((j : ℝ) - K') / 2)
  let s := L ^ ((K : ℝ) - j) * sourceLipschitzRadius L ρ M K' j
  let η := L ^ (((j : ℝ) - k) / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hLp _)
    (sourceLipschitzRadius_pos hLp hρ hM K' j)
  have hη : 0 < η := Real.rpow_pos_of_pos hLp _
  have hη1 : η ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hL
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
    linarith
  have hr : sourceRadius L ρ K' k + a ≤ sourceRadius L ρ K' j := by
    have hgap : a ≤ sourceRadius L ρ K' j - sourceRadius L ρ K' k :=
      sourceRadius_gap_le hLp hρ.le hjk hk
    linarith
  have hscale : L ^ ((K : ℝ) - k) * sourceLipschitzRadius L ρ M K' k = s * η :=
    source_scaled_lipschitzRadius_eq hLp ρ M K K' j k
  have hw' : w ∈ Function.lipschitzBall (sourceRadius L ρ K' k) (s * η) := by
    rw [← hscale]
    exact hw
  have h := Function.norm_sub_const_le_of_mem_lipschitzBall ha hs hη hη1 hr hF hN hw' c
  have hp : L ^ (((j : ℝ) - K') / 2) ≠ 0 := (Real.rpow_pos_of_pos hLp _).ne'
  have hpay : Metric.diam (univ : Set P) * s / a =
      (L ^ ((K : ℝ) - j) * Metric.diam (univ : Set P)) / (10 * M) := by
    dsimp [s, a, sourceLipschitzRadius]
    field_simp [hρ.ne', hM.ne', hp]
    ring
  rw [hpay] at h
  exact h

open scoped Classical in
/-- Freezing on the printed enlarged plaquette reader set. The map `q` may be the quotient
map to a continuum torus; its finite metric image identifies coincident source points.
The diameter is the diameter in that point space, before conversion to level units. -/
theorem norm_sub_le_of_sourceClass_barycentres {B E : Type*} [MetricSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {d N ℓ Q : ℕ} [NeZero N] [NeZero ℓ]
    (q : EuclideanSpace ℝ (Fin (d + 1)) → B) (ε σ : ℝ)
    (X : Finset (Fin (d + 1) → ZMod Q)) {L ρ M : ℝ}
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hM : 0 < M) (K : ℕ)
    {K' j k : ℕ} (hjk : j < k) (hk : k ≤ K') :
    let S : Finset B := (Finset.univ.filter fun p :
        LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ↦
          p ∈ plaquettesMeeting (N := N) (ℓ := ℓ) ε (EuclideanSpace.cubeHull σ X)).image
      (fun p ↦ q (WithLp.toLp 2
        (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * ℓ)) ε p)))
    ∀ {F : (S → ℂ) → E} {A : ℝ},
      AnalyticOnNhd ℂ F (sourceClass L ρ M K K' j) →
      (∀ w ∈ sourceClass L ρ M K K' j, ‖F w‖ ≤ A) →
      ∀ {w : S → ℂ}, w ∈ sourceClass L ρ M K K' k → ∀ c : S,
        ‖F w - F (Function.const S (w c))‖ ≤
          2 * A * L ^ (((j : ℝ) - k) / 2) *
            (1 + (L ^ ((K : ℝ) - j) * Metric.diam (univ : Set S)) / (10 * M)) := by
  dsimp only
  intro F A hF hA w hw c
  exact norm_sub_le_of_sourceClass hL hρ hM K hjk hk hF hA hw c

end LatticeGauge.LargeField
