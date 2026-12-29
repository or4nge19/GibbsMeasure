/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainWitness

/-!
# Witness of the weighted cone growth at the regularity class

A curved `SU(2)` class member and a nonzero constant twist meet every premise of
`exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet` together.
-/

@[expose] public section

open Finset
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **Joint witness of the weighted cone growth at the class** on the `SU(2)` tower `d = L = 2`,
`K = 1`, `Ω_j` the torus: for the constants of
`exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet`, on every torus
`N ≥ ν`, a curved class member at a threshold `α ≤ α₁` and the constant twist `Y = (θ / 2) H/‖H‖`
(`H ≠ 0` self-adjoint, `θ = θ₀`) meet all its premises together; the last conjunct applies it.
Exercises: (i) premise satisfiability; (iii) the background has a plaquette `≠ 1` and `Y ≠ 0`.
Regime-dependent: `α ≤ α₁`, `θ ≤ θ₀`, `N ≥ ν`; the separation holds at every `ϱ` here (no site
lies outside `Ω_j`). -/
theorem exists_curved_norm_coe_towerNewAverage_twistField_sub_le
    {H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} (hH : H ≠ 0) :
    ∃ ν : ℕ, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], ν ≤ N →
      ∃ (α θ : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 N 1)
        (V₀ : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ))
        (Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1),
        0 < α ∧ 0 < θ ∧ toUnitaryLevelField U₀ = V₀ ∧
        V₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α) (fun _ ↦ 1)
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) 1 Set.univ ∧
        plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧ Y ≠ 0 ∧
        (∀ l, ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ = θ / 2) ∧
        ∀ (j : ℕ) (c₀ : LatticeLink (Fin 2 → ZMod (towerSize 2 N j)) (Fin 2)) (m : ℕ),
          j ≤ m → m ≤ 1 → ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 N m)) (Fin 2),
          ((towerIndex 2 N m j c.site = c₀.site ∨
              towerIndex 2 N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex 2 N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex 2 N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
          ‖((towerNewAverage contourFamily V₀ (twistField V₀ Y) m c :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
              levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1 V₀ m c‖ ≤
            C * θ * (((2 : ℕ) : ℝ) ^ (m - j))⁻¹ := by
  obtain ⟨ν, α₁, hα₁, θ₀, hθ₀, C, hC, HC⟩ :=
    exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet (ι := Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl
  refine ⟨ν, C, hC, fun N _ hN ↦ ?_⟩
  obtain ⟨α, s, hα0, hCα, -, -, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants (1 / α₁) 1 (by positivity) one_pos
  have hαα₁ : α ≤ α₁ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hα₁] at hCα
    linarith only [hCα, hα₁]
  have hΩ : ∀ ϱ : ℝ, IsDomainSequence 2 N 1 1 ϱ
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) := fun _ ↦
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  have hU₀ := toUnitaryLevelField_pauliChar_mem_domainRegularSet (L := 2) (N := N) (K := 1)
    (by norm_num) hs0 hs1 hα0.le (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) 1
    Set.univ (by rw [hls]; exact hsα)
  have hHn : 0 < ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖ := norm_pos_iff.2 fun h ↦ hH (Subtype.ext h)
  obtain ⟨Y, hY⟩ : ∃ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1,
      Y = fun _ ↦ (θ₀ / 2 / ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖) • H := ⟨_, rfl⟩
  have hYn : ∀ l, ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ = θ₀ / 2 := fun l ↦ by
    rw [hY]
    change ‖(((θ₀ / 2 / ‖(H : Matrix (Fin 2) (Fin 2) ℂ)‖) • H :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ = θ₀ / 2
    rw [selfAdjoint.val_smul, norm_smul,
      Real.norm_of_nonneg (div_pos (half_pos hθ₀) hHn).le, div_mul_cancel₀ _ hHn.ne']
  refine ⟨α, θ₀, _, _, Y, hα0, hθ₀, rfl, hU₀, plaquetteHolonomy_pauliChar_ne_one _ hsin 0,
    fun h0 ↦ ?_, hYn, fun j c₀ m hjm hm c hc ↦ ?_⟩
  · have h := hYn ⟨0, 0⟩
    rw [h0] at h
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero] at h
    linarith only [h, hθ₀]
  · have hj : 1 - Multiscale.layer 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1))))
        (towerCorner 2 N 1 j c₀.site) ≤ j := by
      have h := ((hΩ 0).mem_iff_le_layer le_rfl (mem_univ (towerCorner 2 N 1 j c₀.site))).1
        (mem_univ _)
      omega
    refine HC N 1 hN (hΩ _) rfl le_rfl hα0.le hαα₁ (Set.subset_univ _) hU₀ j c₀ hj θ₀ hθ₀.le
      le_rfl Y (fun l _ _ ↦ ?_) m hjm hm c hc
    rw [hYn l]
    have h2 : ((2 : ℕ) : ℝ) ^ (1 - j) ≤ 2 := by
      calc ((2 : ℕ) : ℝ) ^ (1 - j) ≤ ((2 : ℕ) : ℝ) ^ 1 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 := by norm_num
    have h3 : (1 : ℝ) / 2 ≤ (((2 : ℕ) : ℝ) ^ (1 - j))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2
    have h4 := mul_le_mul_of_nonneg_left h3 hθ₀.le
    linarith only [h4]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_curved_norm_coe_towerNewAverage_twistField_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_norm_coe_towerNewAverage_twistField_sub_le
