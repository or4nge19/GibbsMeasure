/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverse
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeBlockSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeSupply
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Quadratic error on retained bonds

On the entire backward cone of a retained bond the value bound loses at most
one layer. The same cone supports both the comparison of unitary and complex
averages and the estimate against the derivative at zero.
-/

@[expose] public section

open Finset Complex NormedSpace Filter Topology

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Type*) [CStarAlgebra A]
  [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L]

/-- At every retained row the continued average and its logarithm agree with
the unitary average and its principal argument on a common weighted ball.
Exponentiation recovers the group ratio. The error in replacing
the logarithm by the block sum is quadratic. -/
theorem exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ C ≥ 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Y : FineField ι A L N K) (S : ℝ), 0 ≤ S → S ≤ τ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ S) →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
    let Z := fun l ↦ (Y l : A)
    Unitary.toUnits (towerNewAverage contourFamily W (twistField W Y) i b.1) =
      towerNewAverageUnits contourFamily W (expField Z * (Unitary.toUnits ∘ W)) i b.1 ∧
    towerNewCoordC contourFamily W i Z b.1 = (towerNewCoord contourFamily W i Y b.1 : A) ∧
    ‖towerNewCoordC contourFamily W i Z b.1 -
      (towerBlockSumAverage contourFamily W i Y b.1 : A)‖ ≤ C * S ^ 2 ∧
    ((towerNewAverage contourFamily W (twistField W Y) i b.1 *
      (levelFieldN A L N K W i b.1)⁻¹ : unitary A) : A) =
        exp (I • towerNewCoordC contourFamily W i Z b.1) := by
  obtain ⟨a₁, ha₁, δ, hδ, HU⟩ :=
    exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball (ι := ι) A hL
  obtain ⟨a₂, ha₂, HD⟩ :=
    exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball (ι := ι) A hL
  obtain ⟨r, hr, B, hB, α, hα, C, hC, ρ, hρ, a₃, ha₃, HQ⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨r', hr', B', hB', α', hα', C', hC', ρ', hρ', a₄, ha₄, δ', hδ', HE⟩ :=
    exists_norm_relativeLogAverageUnits_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨σ, hσ, -, harg⟩ := exists_ball_localLog_unitary A
  have hc₀ : ContinuousAt (fun z : A ↦ ‖exp (I • z) - 1‖) 0 :=
    (((exp_analytic (𝕂 := ℂ) _).continuousAt.comp
      (continuousAt_const.smul continuousAt_id)).sub continuousAt_const).norm
  obtain ⟨s, hs₀, hσ'⟩ := Metric.eventually_nhds_iff.mp
    (hc₀.eventually (gt_mem_nhds (show ‖exp (I • (0 : A)) - 1‖ < σ by simpa using hσ)))
  let R : ℝ := 6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L
  let ν := 4 + 2 * (coarsePlaquetteRadius ι L + 1)
  have hν : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * ν :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left ν (NeZero.pos L))
  have h4 : 4 ≤ ν := Nat.le_add_right _ _
  let Γ := Real.exp (2 * Fintype.card ι * C * α / (L * ((L : ℝ) ^ 2 - 1)))
  let c := 8 * (8 * B / r ^ 2)
  let Γ' := Real.exp (2 * Fintype.card ι * C' * α' / (L * ((L : ℝ) ^ 2 - 1)))
  let c' := 8 * (8 * B' / r' ^ 2)
  let a := min a₁ (min a₂ (min a₃ a₄))
  have ha : 0 < a := lt_min ha₁ (lt_min ha₂ (lt_min ha₃ ha₄))
  have hc' : 0 ≤ c' := by unfold c'; positivity
  have hΓ' : 0 < Γ' := Real.exp_pos _
  have hc : 0 ≤ c := by unfold c; positivity
  have hΓ : 0 < Γ := Real.exp_pos _
  have hL0 : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL1 : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (NeZero.pos L)
  have hR : 0 ≤ R := by unfold R; positivity
  let d : ℝ := Fintype.card ι * (L : ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  let τ := min ((L : ℝ) / (c' * Γ' + 1))
    (min (min r' (4 * δ' / (d + 1)) / (8 * Γ' * L + 1)) (ρ' / (2 * L)))
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨ν, max L (2 * (R * L) * L), a / ((L : ℝ) ^ 2) ^ 2, by positivity,
    min (min τ (s / (2 * Γ * L + 1))) (min (δ / L)
      (min ((L : ℝ) / (c * Γ + 1)) (min (r / (8 * Γ * L + 1)) (ρ / (2 * L))))),
    by positivity, 2 * (8 * B / r ^ 2) * (Γ * L) ^ 2, by positivity, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ W Y S hS hS₀ hW hY i b Z
  have hSτ := hS₀.trans (min_le_right _ _)
  have hSτ' : S ≤ τ := hS₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSs := (le_div_iff₀ (by positivity : 0 < 2 * Γ * L + 1)).mp
    (hS₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
  let j := K - (i : ℕ)
  let y := towerCorner L N K i b.1.site
  have hs (x) (hx : towerIndex L N K i x = b.1.site ∨
      towerIndex L N K i x = b.1.site + Pi.single b.1.dir 1) :
      (L : ℝ) ^ j ≤ L * layerScale L K Ω x := by
    have hh := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ
      ((le_max_left _ _).trans hϱ) b.2 hx
    exact (pow_le_pow_right₀ hL1 hh).trans_eq (by rw [pow_succ', layerScale])
  have hy := hs y (Or.inl (towerIndex_towerCorner i.is_le _))
  have hp (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (h : torusDist p.site y ≤ R * (L : ℝ) ^ j) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        a * ((L : ℝ) ^ (i : ℕ) * ((L : ℝ) ^ K)⁻¹) ^ 2 := by
    have hh : torusDist y p.site ≤ R * L * layerScale L K Ω y := by
      rw [torusDist_comm, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left hy hR)
    refine (hW p).trans ((div_layerScale_sq_le_of_torusDist_le (NeZero.pos L)
      hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le (by positivity)
      ((le_max_right _ _).trans hϱ) hh (by positivity)).trans ?_)
    have hl := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) y
    have hpow : (L : ℝ) ^ K = (L : ℝ) ^ (i : ℕ) * (L : ℝ) ^ j := by
      rw [← pow_add, Nat.add_sub_cancel' i.is_le]
    rw [hpow]
    calc _ = a / (L * layerScale L K Ω y) ^ 2 := by field_simp
      _ ≤ a / ((L : ℝ) ^ j) ^ 2 := div_le_div_of_nonneg_left ha.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hy _)
      _ = _ := by field_simp
  let e := S * (L * levelSpacing L j)
  have he : 0 ≤ e := mul_nonneg hS (mul_nonneg hL0.le (levelSpacing_nonneg _ _))
  have heq : (L : ℝ) ^ j * e = S * L := by
    unfold e levelSpacing
    field_simp
  have hZ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hx : towerIndex L N K i l.site = b.1.site ∨
        towerIndex L N K i l.site = b.1.site + Pi.single b.1.dir 1) : ‖Z l‖ ≤ e := by
    apply le_of_mul_le_mul_left _ (pow_pos hL0 j)
    rw [heq, mul_comm S]
    exact (mul_le_mul_of_nonneg_right (hs _ hx) (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hY l) hL0.le)
  obtain ⟨h₁, h₂, h₃⟩ := mul_pow_mul_levelSpacing_le_of_le_min (NeZero.pos L) i.is_le
    hΓ hc hρ hS (hSτ.trans (min_le_right _ _))
  have ht := (le_div_iff₀ hL0).mp (hSτ.trans (min_le_left _ _))
  have hb : (towerIndex L N i i b.1.site = b.1.site ∨
      towerIndex L N i i b.1.site = b.1.site + Pi.single b.1.dir 1) ∧
      (towerIndex L N i i (b.1.site + Pi.single b.1.dir 1) = b.1.site ∨
       towerIndex L N i i (b.1.site + Pi.single b.1.dir 1) = b.1.site + Pi.single b.1.dir 1) :=
    ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
  have hU := HU ν hν h4 N K hN W i b.1 a _ ha.le (min_le_left _ _) (pow_pos hL0 _) le_rfl hp
    Y e he (fun l hl _ ↦ hZ l hl) (heq.trans_le ht) i le_rfl i.is_le b.1 hb
  have hD := HD ν hν h4 N K hN W i b.1 a _ ha.le ((min_le_right _ _).trans (min_le_left _ _))
    (pow_pos hL0 _) le_rfl hp i le_rfl i.is_le b.1 hb Y
  have ha' : a ≤ min a₃ a₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hQ := HQ ν hν h4 N K hN W i b.1 a _ ha.le (ha'.trans (min_le_left _ _))
    (pow_pos hL0 _) le_rfl hp Z e he (fun l hl _ ↦ ⟨hZ l hl, (hZ l hl).trans_lt h₃⟩)
    h₁ h₂ i le_rfl i.is_le b.1 hb
  suffices h :
      towerNewCoordC contourFamily W i Z b.1 = (towerNewCoord contourFamily W i Y b.1 : A) ∧
      ((towerNewAverage contourFamily W (twistField W Y) i b.1 *
        (levelFieldN A L N K W i b.1)⁻¹ : unitary A) : A) =
          exp (I • towerNewCoordC contourFamily W i Z b.1) by
    refine ⟨hU, h.1, ?_, h.2⟩
    rw [← hD]
    refine hQ.2.2.trans_eq ?_
    change 2 * (8 * B / r ^ 2) * ((L : ℝ) ^ j * Γ) ^ 2 * e ^ 2 = _
    rw [mul_assoc, ← mul_pow, mul_right_comm _ Γ, heq]
    ring
  · obtain ⟨h₁', h₂', h₃'⟩ := mul_pow_mul_levelSpacing_le_of_le_min (NeZero.pos L)
      i.is_le hΓ' hc' hρ' hS hSτ'
    let t := 2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e
    have ht' : t ≤ r' / 4 := h₂'.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have htδ : t ≤ δ' / (d + 1) := by
      refine h₂'.trans ((div_le_div_of_nonneg_right (min_le_right _ _)
        (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_)
      ring
    have hδt : d * t ≤ δ' := by
      have ht₀ : 0 ≤ t := by unfold t; positivity
      linarith only [ht₀, (le_div_iff₀ (by positivity)).mp htδ]
    have hE := (HE ν hν h4 N K hN W i b.1 a _ ha.le (ha'.trans (min_le_right _ _))
      (pow_pos hL0 _) le_rfl hp Z e he (fun l hl _ ↦ ⟨hZ l hl, (hZ l hl).trans_lt h₃'⟩)
      h₁' ht' hδt).1 i le_rfl i.is_le b.1 hb
    let z := towerNewCoordC contourFamily W i Z b.1
    have hz : ‖z‖ < s := by
      refine hQ.2.1.trans_lt ?_
      change 2 * ((L : ℝ) ^ j * Γ) * e < s
      rw [mul_assoc, mul_right_comm _ Γ, heq]
      rcases hS.eq_or_lt with h | h
      · rw [← h]
        simpa using hs₀
      · linarith only [h, hSs]
    let u := towerNewAverage contourFamily W (twistField W Y) i b.1
    let v := levelFieldN A L N K W i b.1
    have he' : ((u * v⁻¹ : unitary A) : A) = exp (I • z) := by
      have hh : Unitary.toUnits (u * v⁻¹) = expField (towerNewCoordC contourFamily W i Z) b.1 := by
        rw [map_mul, map_inv, show Unitary.toUnits u = _ from hU.trans hE, mul_inv_cancel_right]
      exact (congrArg (fun w : Aˣ ↦ (w : A)) hh).trans (coe_expField _ _)
    refine ⟨?_, he'⟩
    have hlog := harg (u * v⁻¹) (by rw [he']; exact hσ' (by simpa using hz))
    have hu : towerNewAverageUnits contourFamily W (expField Z * (Unitary.toUnits ∘ W)) i b.1 =
        Unitary.toUnits u := hU.symm
    rw [towerNewCoordC, hu]
    change -(I • localLog ℂ A ((u * v⁻¹ : unitary A) : A)) =
      (Unitary.argSelfAdjoint (u * v⁻¹) : A)
    rw [hlog, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- At every retained row the continued average agrees with the unitary average
and its coordinate differs from the block sum by at most a constant times the
square of the weighted value bound. No gradient bound enters the radius. -/
theorem exists_norm_towerNewCoordC_sub_towerBlockSumAverage_le_of_retained (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ C ≥ 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Y : FineField ι A L N K) (S : ℝ), 0 ≤ S → S ≤ τ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ S) →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
    let Z := fun l ↦ (Y l : A)
    Unitary.toUnits (towerNewAverage contourFamily W (twistField W Y) i b.1) =
      towerNewAverageUnits contourFamily W (expField Z * (Unitary.toUnits ∘ W)) i b.1 ∧
    ‖towerNewCoordC contourFamily W i Z b.1 -
      (towerBlockSumAverage contourFamily W i Y b.1 : A)‖ ≤ C * S ^ 2 := by
  obtain ⟨ν, ϱ, ε, hε, τ, hτ, C, hC, h⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  refine ⟨ν, ϱ, ε, hε, τ, hτ, C, hC, ?_⟩
  intro N K M _ ϱ' Ω hN hϱ hΩ W Y S hS hSτ hW hY i b
  obtain ⟨hu, -, hq, -⟩ := h hN hϱ hΩ W Y S hS hSτ hW hY i b
  exact ⟨hu, hq⟩

end LatticeGauge.LargeField
