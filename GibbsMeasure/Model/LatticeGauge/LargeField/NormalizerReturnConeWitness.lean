/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved

/-!
# Witness of the weighted cone growth of the unitary new averages

At a curved background `U = exp (i X)` (a single link field, a plaquette `≠ 1`) with the level
plaquette rates of `exists_levelLogCN_levelHypothesis` and a nonzero constant twist `Y`, every
premise of `IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone` holds at the
contour family `contourFamily`, on every torus above a threshold, at every depth and link, and the
new averages of `twistField U Y` are as close as wished to the root averages of `U` on the cone.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **Witness of the weighted cone growth at a curved background with a nonzero twist.**
Exercises: (iii) NON-DEGENERACY: the background `U = exp (i X)` has a plaquette `≠ 1` (a single
link field, `exists_single_link_plaquetteHolonomy_ne_one`) and the twist `Y ≠ 0`; every premise of
`norm_coe_towerNewAverage_twistField_sub_le_of_cone` (contour family `contourFamily`, the instances
of `IsStepChartAtPlaquette` and `IsStepChartAt`, level plaquettes, loops, the cone bound of `Y`,
the smallness of `e`) holds at these data, at every torus `N ≥ M₀`, depth `K`, link `c₀` and every
`δ > 0`. The smallness of `s` and `e` is regime-dependent and is chosen in the proof. -/
theorem exists_curved_norm_coe_towerNewAverage_twistField_sub_lt [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν) {H : selfAdjoint A}
    (hH : H ≠ 0) :
    ∃ M₀ : ℕ, ∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ (j : ℕ)
      (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (δ : ℝ), 0 < δ →
      ∃ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K),
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ Y ≠ 0 ∧
        ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
          ‖((towerNewAverage contourFamily U (twistField U Y) m c : unitary A) : A) -
            levelFieldN A L N K U m c‖ < δ := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', HS⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨_r', _, _B', _, _r₀', _, _C', _, HS'⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨C, hC, ρ, hρ, harg, s₀, hs₀, Hlev⟩ := exists_levelLogCN_levelHypothesis (ι := ι) A hL
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨2 * (coarsePlaquetteRadius ι L + 1) + 4, fun N K _ hN j c₀ δ hδ ↦ ?_⟩
  have hM₀ : 2 * (coarsePlaquetteRadius ι L + 1) ≤
      L * (2 * (coarsePlaquetteRadius ι L + 1) + 4) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hS := HS _ hM₀ (by omega)
  have hS' := HS' _ hM₀ (by omega)
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := hM₀.trans (Nat.mul_le_mul_left L hN)
  have hT : 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact le_trans (by omega : 2 ≤ N) (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  -- the size `s` of the curved background
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ / 2 / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) :=
    ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos (half_pos hρ) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min s₀ 1) (min (α₀ / 34) (q / 68)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact lt_min (lt_min hs₀ one_pos)
      (lt_min (div_pos hα₀ (by norm_num)) (div_pos hq0 (by norm_num)))
  have hss₀ : s ≤ s₀ := by rw [hs]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 := by rw [hs]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hsα : s ≤ α₀ / 34 := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hsq : s ≤ q / 68 := by rw [hs]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ha34 : 2 * (s + 16 * s ^ 2) ≤ 34 * s := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 hs0.le]
  -- the curved field
  have hi0 : (0 : ℝ) ≤ ((L : ℝ) ^ K)⁻¹ := by positivity
  have hi1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hi2 : ((L : ℝ) ^ K)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
  have ha1 : ((L : ℝ) ^ K)⁻¹ ^ 2 * s / 4 ≤ 1 := by
    linarith [mul_le_mul hi2 hs1 hs0.le zero_le_one]
  obtain ⟨X, hXl, hXc, hXp⟩ := exists_single_link_plaquetteHolonomy_ne_one (A := A)
    (M := towerSize L N K) hT hμν hH (a := ((L : ℝ) ^ K)⁻¹ ^ 2 * s / 4)
    (div_pos (mul_pos (pow_pos (inv_pos.2 (pow_pos hL0 K)) 2) hs0) four_pos) ha1
  have hXl' : ∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s := fun l ↦ (hXl l).trans (by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi1 hi0) hs0.le,
      mul_nonneg (pow_nonneg hi0 2) hs0.le])
  have hXc' : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s :=
    fun p ↦ (hXc p).trans (le_of_eq (by ring))
  obtain ⟨hlevX, hloopsX⟩ := Hlev N K hN' X s hs0 hss₀ hXl' hXc'
  -- the level plaquette rates
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ,
      α = fun m ↦ 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hs16 : 0 ≤ 2 * (s + 16 * s ^ 2) := mul_nonneg zero_le_two (add_nonneg hs0.le (by positivity))
  have hα0 : ∀ m, 0 ≤ α m := fun m ↦ by rw [hα]; dsimp only; exact mul_nonneg hs16 (sq_nonneg _)
  have hα34 : ∀ m, α m ≤ 34 * s := fun m ↦ by
    rw [hα]
    dsimp only
    refine (mul_le_of_le_one_right hs16 (pow_le_one₀ (by positivity)
      (pow_sub_mul_inv_pow_le_one hL1 K m))).trans ha34
  have hplaq : ∀ m, m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m) p : unitary A) : A) -
          1‖ ≤ α m := by
    intro m hm p
    rw [← val_plaquetteHolonomy_toUnits_comp, (hlevX m hm).1, hα]
    exact (hlevX m hm).2.2.2 p
  have hloopsH : ∀ i, i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ / 2 := by
    intro i hi c t ht
    refine norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_le _ (a₀ := 34 * s)
      (by linarith) (fun p ↦ (hplaq (i + 1) hi p).trans (hα34 _)) (ρ := ρ / 2) ?_ c ht
    rw [← hq]
    linarith
  -- the products and the size `e` of the twist
  have hf1 : ∀ l, 1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l ↦ by
    have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι) hC₁')
      (hα0 (l + 1))
    linarith
  have hΛ1 : ∀ a, 1 ≤ ∏ l ∈ Finset.Ico a K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    fun a ↦ Finset.one_le_prod₀ fun l _ ↦ hf1 l
  have hΛle : ∀ a, j ≤ a →
      ∏ l ∈ Finset.Ico a K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        ∏ l ∈ Finset.Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    fun a ha ↦ Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Ico_subset_Ico_left ha)
      (fun l _ ↦ zero_le_one.trans (hf1 l)) (fun l _ _ ↦ hf1 l)
  obtain ⟨P, hP⟩ : ∃ P : ℝ,
      P = ∏ l ∈ Finset.Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ hΛ1 j
  have hP0 : 0 < P := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min (1 / 2) (r / 8))
      (min ((L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) + 1))
        (min (ρ / (16 * ((Fintype.card ι + 1 : ℝ) * L))) (δ / 8))) := ⟨_, rfl⟩
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hdL : (0 : ℝ) < 16 * ((Fintype.card ι + 1 : ℝ) * L) :=
    mul_pos (by norm_num) (mul_pos (by positivity) hL0)
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (lt_min (by norm_num) (div_pos hr (by norm_num)))
      (lt_min (div_pos (pow_pos hL0 2) (by linarith))
        (lt_min (div_pos hρ hdL) (div_pos hδ (by norm_num))))
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ r / 8 := by rw [ht]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ (L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) + 1) := by
    rw [ht]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ht4 : t ≤ ρ / (16 * ((Fintype.card ι + 1 : ℝ) * L)) := by
    rw [ht]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht5 : t ≤ δ / 8 := by
    rw [ht]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min (ρ₁ / 2) (t / P) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min (by linarith) (div_pos ht0 hP0)
  have heρ₁ : e < ρ₁ := by rw [he]; exact (min_le_left _ _).trans_lt (by linarith)
  have hPe : P * e ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ hP0).1 (by rw [he]; exact min_le_right _ _)
  have hexp : ∀ y : ℝ, 0 ≤ y → y ≤ P → Real.exp (2 * y * e) - 1 ≤ 4 * (P * e) := by
    intro y hy0 hyP
    have hye : y * e ≤ P * e := mul_le_mul_of_nonneg_right hyP he0.le
    have h0 : 0 ≤ 2 * y * e := mul_nonneg (mul_nonneg zero_le_two hy0) he0.le
    have h1 : 2 * y * e ≤ 1 := by linarith only [hye, hPe, ht1]
    have hb := Real.abs_exp_sub_one_le (x := 2 * y * e) (by rw [abs_of_nonneg h0]; exact h1)
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h0))] at hb
    linarith only [hb, hye]
  -- the twist
  have hHn : 0 < ‖(H : A)‖ := norm_pos_iff.2 fun h ↦ hH (Subtype.ext h)
  obtain ⟨Y, hY⟩ : ∃ Y : FineField ι A L N K, Y = fun _ ↦ (e / ‖(H : A)‖) • H := ⟨_, rfl⟩
  have hYn : ∀ l, ‖((Y l : selfAdjoint A) : A)‖ = e := fun l ↦ by
    rw [hY]
    change ‖(((e / ‖(H : A)‖) • H : selfAdjoint A) : A)‖ = e
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (div_pos he0 hHn).le,
      div_mul_cancel₀ e hHn.ne']
  refine ⟨fun l ↦ selfAdjoint.expUnitary (X l), Y, fun h1 ↦ hXp ?_, fun h0 ↦ ?_, ?_⟩
  · have hE : expField (fun l ↦ (X l : A)) =
        Unitary.toUnits ∘ (fun l ↦ selfAdjoint.expUnitary (X l)) := by
      funext l
      refine Units.ext ?_
      rw [coe_expField, Function.comp_apply, Unitary.val_toUnits_apply,
        selfAdjoint.expUnitary_coe]
    refine Units.ext ?_
    rw [hE, val_plaquetteHolonomy_toUnits_comp, h1, Units.val_one, OneMemClass.coe_one]
  · have h := hYn ⟨0, μ⟩
    rw [h0] at h
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero] at h
    linarith
  · intro m hjm hmK c hc
    have hΛj1 := hΛle (j + 1) (by omega)
    have hΛj1' : ∏ l ∈ Finset.Ico (j + 1) K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤ P := hP ▸ hΛj1
    have hΛm' : ∏ l ∈ Finset.Ico m K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤ P := hP ▸ hΛle m hjm
    have hE1 := hexp _ (zero_le_one.trans (hΛ1 (j + 1))) hΛj1'
    have hc4 := (le_div_iff₀ hdL).1 (hPe.trans ht4)
    have hloop2 : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (Real.exp (2 * (∏ l ∈
        Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1) ≤
          ρ / 2 := by
      have h := mul_le_mul_of_nonneg_left hE1
        (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card ι + 1) * L)
      push_cast
      linarith only [h, hc4]
    have hε' : ((Fintype.card ι * L : ℕ) : ℝ) * (Real.exp (2 * (∏ l ∈
        Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1) <
          ρ := by
      have h := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ Fintype.card ι * L)
      have hpos : 0 < (L : ℝ) * (P * e) := mul_pos hL0 (mul_pos hP0 he0)
      have hnn : 0 ≤ (Fintype.card ι : ℝ) * L * (P * e) :=
        mul_nonneg (by positivity) (mul_nonneg hP0.le he0.le)
      push_cast
      linarith only [h, hc4, hpos, hnn]
    have h1' : 8 * (8 * B / r ^ 2) * (∏ l ∈ Finset.Ico j K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 := by
      have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < 8 * (8 * B / r ^ 2) + 1)).1
        (hPe.trans ht3)
      rw [← hP]
      linarith only [h3, mul_nonneg hP0.le he0.le]
    have h2' : 2 * (∏ l ∈ Finset.Ico (j + 1) K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ r / 4 := by
      have h := mul_le_mul_of_nonneg_right hΛj1' he0.le
      linarith only [h, hPe, ht2]
    have hb := hS.norm_coe_towerNewAverage_twistField_sub_le_of_cone isContourChoice_contourFamily
      hC₁' hL hN (fun l ↦ selfAdjoint.expUnitary (X l)) Y c₀
      (hS'.towerNewAverageUnits_toUnits_apply_of_cone hN (fun l ↦ selfAdjoint.expUnitary (X l))
        hρ harg c₀ fun i _ hi c _ t ht ↦ hloopsX i hi c t ht)
      α (fun m _ hm ↦ ⟨hα0 m, (hα34 m).trans (by linarith), fun p _ ↦ hplaq m hm p⟩)
      hlog' he0.le (fun l _ _ ↦ ⟨(hYn l).le, (hYn l).trans_lt heρ₁⟩) h1' h2' harg
      (fun i _ hi c _ t ht ↦ by linarith only [hloopsH i hi c t ht, hloop2]) hε' hjm hmK c hc
    have hEm := hexp _ (zero_le_one.trans (hΛ1 m)) hΛm'
    have h5 : 4 * (P * e) < δ := by linarith only [hPe, ht5, hδ]
    exact hb.trans_lt (hEm.trans_lt h5)

end LatticeGauge

/-- info:
'LatticeGauge.exists_curved_norm_coe_towerNewAverage_twistField_sub_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_curved_norm_coe_towerNewAverage_twistField_sub_lt
