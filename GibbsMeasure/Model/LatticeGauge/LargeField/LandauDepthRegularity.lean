/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageMajorants

/-!
# Regularity of a twist from its weighted jet and curl

Use the entire stencil at a crossing of layers. The divergence estimate
acts directly on the algebra, so no change of colour space or projection
of the current is required.
-/

@[expose] public section

open Finset ScaledSup

namespace LatticeGauge.LargeField

open Multiscale

/-- The uniform norm bound for the unscaled covariant curl adjoint curl,
using the four edges of each of the two squares in each transverse direction. -/
theorem norm_curlAdjointCurl_le_of_bound {X ι A : Type*} [AddCommGroup X]
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)
    (W : LatticeLink X ι → unitary A) {Y : LatticeLink X ι → A} {t : ℝ}
    (ht : ∀ l, ‖Y l‖ ≤ t) (l : LatticeLink X ι) :
    ‖curlAdjointCurl e W 1 Y l‖ ≤ Fintype.card ι * (8 * t) := by
  have hs (x μ ν) : ‖covariantSquareCurl e W Y x μ ν‖ ≤ 4 * t := by
    rw [covariantSquareCurl_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_))
    rw [norm_unitaryConj_apply, norm_unitaryConj_apply]
    exact (add_le_add (add_le_add (add_le_add (ht _) (ht _)) (ht _)) (ht _)).trans_eq (by ring)
  rw [curlAdjointCurl_eq, one_pow, inv_one, one_smul, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ (norm_sub_le _ _).trans ?_)
  rw [norm_unitaryConj_apply]
  exact (add_le_add (hs _ _ _) (hs _ _ _)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)

/-- The plaquette and divergence thresholds grow linearly in the background,
the weighted first jet and the weighted curl adjoint curl, uniformly in depth. -/
theorem twistField_mem_domainRegularSet_of_curlAdjointCurl {A : Type*} [CStarAlgebra A]
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    {W : LatticeLink X ι → unitary A} {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ)
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l)
    {v : LatticeLink X ι × ι → ℝ} (hv : ∀ d, 0 ≤ v d)
    (hw' : ∀ l, layerScale L K Ω l.site ≤ w l)
    (hv' : ∀ d, layerScale L K Ω d.1.site ^ 2 ≤ v d)
    (Y : FineField ι A L N K) {t E : ℝ}
    (ht : ‖ofFun (covariantGradScaling (Pi.single · 1) W w hw v hv) (fun l ↦ (Y l : A))‖ ≤ t)
    (hsmall : 4 * (L * t) ≤ 1)
    (hc : ∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l‖ ≤
      E * levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3) :
    twistField W Y ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ 3 * α + 18 * (L : ℝ) ^ 2 * t)
      (fun _ ↦ α + E + 96 * Fintype.card ι * (L : ℝ) ^ 3 * t) Ω K Set.univ := by
  let S := covariantGradScaling (Pi.single · 1) W w hw v hv
  let Z := ofFun S (fun l ↦ (Y l : A))
  have ht₀ := (norm_nonneg _).trans ht
  have hL : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (NeZero.pos L)
  have ht₁ : t ≤ 1 := by linarith only [hsmall, le_mul_of_one_le_left ht₀ hL, ht₀]
  let Ξ := fun j : ℕ ↦ {z : X | (L : ℝ) ^ j ≤ L * layerScale L K Ω z}
  have hzero (z) : z ∈ Ξ 0 := by
    change (L : ℝ) ^ 0 ≤ L * layerScale L K Ω z
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hL (one_le_layerScale NeZero.one_le _)
  have hS : ∀ l, layerScale L K Ω l.site ≤ S.weight l := hw'
  have hy (j) (l : LatticeLink X ι) (hl : l.site ∈ Ξ j) :
      ‖(Y l : A)‖ ≤ L * t * levelSpacing L j :=
    (norm_toFun_le_of_pow_le_mul_layerScale hS Z (l := l) (j := j) hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
        (levelSpacing_pos (NeZero.pos L) j).le)
  have hg (j) (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ Ξ j) :
      |(1 : ℝ)| * ‖covariantGrad (Pi.single · 1) 1 W (fun l ↦ (Y l : A)) ν l‖ ≤
        (L : ℝ) ^ 2 * t * levelSpacing L j ^ 2 :=
    (norm_covariantGrad_one_le_of_pow_le_mul_layerScale W hw hv hv' Z (j := j) ν
      (l := l) hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (sq_nonneg _))
  constructor
  · intro p hp
    let j := plaquetteLayer (Pi.single · 1) K Ω p
    have hj : j ≤ K := plaquetteLayer_le _ _ _ _
    have hs : p.site ∈ Ξ j ∧ p.site + Pi.single p.dir1 1 ∈ Ξ j ∧
        p.site + Pi.single p.dir2 1 ∈ Ξ j := by
      by_cases hj₀ : j = 0
      · rw [hj₀]
        exact ⟨hzero _, hzero _, hzero _⟩
      have hh : p.Meets (Pi.single · 1) (Ω j : Set X) :=
        mem_of_plaquetteLayer_ne_zero _ hj₀
      by_cases h : (LatticeLink.mk p.site p.dir1).Meets (Pi.single · 1) (Ω j : Set X)
      · obtain ⟨hx, hμ, hν, -⟩ := pow_le_mul_layerScale_stencil_of_meets hΩ hϱ hj h p.dir2
        exact ⟨hx, hμ, hν⟩
      have h' : (LatticeLink.mk (p.site + Pi.single p.dir2 1) p.dir1).Meets
          (Pi.single · 1) (Ω j : Set X) := by
        rcases hh with h₁ | h₂ | h₃ | h₄
        · exact (h (Or.inl h₁)).elim
        · exact (h (Or.inr h₂)).elim
        · exact Or.inl h₃
        · exact Or.inr (by rwa [add_right_comm] at h₄)
      obtain ⟨hν, -, -, hx, hμ⟩ := pow_le_mul_layerScale_stencil_of_meets hΩ hϱ hj h' p.dir2
      dsimp only at hx hμ
      rw [add_sub_cancel_right] at hx
      rw [add_right_comm, add_sub_cancel_right] at hμ
      exact ⟨hx, hμ, hν⟩
    let q := levelSpacing L j
    have hq : 0 < q := levelSpacing_pos (NeZero.pos L) j
    have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    have hr : 4 * (L * t * q) ≤ 1 := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) hq₁).trans hsmall
    have hb : ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ < α * q ^ 2 :=
      hW.1 p hp
    refine (norm_plaquetteHolonomy_twistField_sub_one_le_of_covariantGrad (Pi.single · 1)
      W Y p hs.1 hs.2.1 hs.2.2 hr (hy j) (fun ν l hl ↦ by
        simpa only [abs_one, one_mul] using hg j ν l hl) hb.le).trans_lt ?_
    have hcross := mul_le_of_le_one_right (mul_nonneg hα (sq_nonneg q)) hr
    have hsq := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht₀ ht₁)
      (show 0 ≤ (L : ℝ) ^ 2 * q ^ 2 by positivity)
    change _ < (3 * α + 18 * (L : ℝ) ^ 2 * t) * q ^ 2
    have hh := (norm_nonneg _).trans_lt hb
    linarith only [hcross, hsq, hh]
  · intro l hl
    let j := linkLayer (Pi.single · 1) K Ω l
    have hj : j ≤ K := linkLayer_le _ _ _ _
    have hs (ν : ι) : l.site ∈ Ξ j ∧ l.site + Pi.single l.dir 1 ∈ Ξ j ∧
        l.site + Pi.single ν 1 ∈ Ξ j ∧ l.site - Pi.single ν 1 ∈ Ξ j ∧
        l.site + Pi.single l.dir 1 - Pi.single ν 1 ∈ Ξ j := by
      by_cases hj₀ : j = 0
      · rw [hj₀]
        exact ⟨hzero _, hzero _, hzero _, hzero _, hzero _⟩
      exact pow_le_mul_layerScale_stencil_of_meets hΩ hϱ hj
        (mem_of_linkLayer_ne_zero _ hj₀) ν
    let q := levelSpacing L j
    have hq : 0 < q := levelSpacing_pos (NeZero.pos L) j
    have hp := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
    have he := norm_plaquetteDivergence_twistField_sub_sub_le (Pi.single · 1) W Y
      one_pos l hs (show 0 ≤ (L : ℝ) ^ 2 * α * q ^ 2 by positivity) (hy j) (hg j)
      (fun p h ↦ norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale W hα hp
        (j := j) (p := p) h)
    have hb : 36 * t * t + 50 * t ^ 3 + 10 * t * α ≤ 96 * t := by
      nlinarith only [mul_le_of_le_one_right ht₀ ht₁,
        mul_le_of_le_one_right (sq_nonneg t) ht₁, mul_le_of_le_one_right ht₀ hα₁]
    have hmul := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ 3 * q ^ 3 by positivity)
    have herr := (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)
    refine (norm_le_norm_sub_add _ (plaquetteDivergence (Pi.single · 1) 1 W l)).trans_lt
      ((add_lt_add_of_le_of_lt herr (hW.2 l hl)).trans_le ?_)
    · rw [norm_smul, Complex.norm_I, one_mul, one_pow, one_smul, inv_one, one_mul]
      change _ + α * q ^ 3 ≤ (α + E + 96 * Fintype.card ι * (L : ℝ) ^ 3 * t) * q ^ 3
      have hcl : ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l‖ ≤ E * q ^ 3 :=
        hc l
      linarith only [hmul, hcl]

end LatticeGauge.LargeField
