/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageSecondInequality
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquetteWitness

/-!
# A witness of CMP 99b (3.81) at one row, every hypothesis shown, at the algebra `ℂ`

Said first: AT THE COMMUTATIVE ALGEBRA `ℂ` THE LEFT SIDE OF (3.81) IS `0` (by hand, not compiled
here): the block-sum averages conjugate along their contours, the conjugations of `ℂ` are trivial,
and the averages at `exp (i Y) U` and at `U` agree where the arguments are differentiable. The
witness shows that every hypothesis of the one-row theorem holds together at one datum with a
non-trivial plaquette; neither side of its conclusion is shown non-zero (the right side carries the
factor `C ≥ 0`), and the second inequality holds with its left side `0` (a constant twist). Not
shown: a non-commutative algebra, where the left side can be non-zero; more than one datum (`d = 2`
with `Fin 2`, `L = 2`, `N = 56`, `K = 2`, level `1`).

* `norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_witness`: the witness
  of `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` (CMP 99b
  (3.81) at one row, PDF p. 406, under both inequalities of (3.37), PDF p. 396).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- Said first: at the commutative algebra `ℂ` the left side of the conclusion is `0` (by hand, not
compiled: the conjugations inside the block-sum averages are trivial), so this shows only that the
hypotheses hold together; neither side is shown non-zero (`C ≥ 0` only); the second inequality
holds with its left side `0` (a constant twist); one datum; the twist is the constant field `e 1`.

**A witness, in the form that names the constants and shows every hypothesis, of CMP 99b (3.81) at
one row under both inequalities of (3.37)** (PDF pp. 396, 406): with `ε`, `c₀`, `C` the constants
of `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` (its own
choices, named by the equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`, `A = ℂ`, `N = 56`,
`K = 2`, level `1`, and the datum displayed by the equations `hU`, `he`, `hY`, `hZ`, `hc`: the
background `U = exp (i θ 1)` with `θ = min ε 1 / 16` on the link `⟨0, 0⟩` and `0` elsewhere, the
twist `Y = e 1` with `e = min c₀ 1 / 4`, `Z = 1`, the row `c = ⟨towerIndex 0, 0⟩` of level `1` and
the fine site `y = 0`: the plaquette `⟨0; 0, 1⟩` of `U` is not `1`; the three volume conditions,
`1 ≤ 2`, `towerIndex y = c₋`, the plaquette bound (52) at `ε` on the ball of radius `ρ 2`, `0 ≤ e`,
the first and the second inequality on the links within `ρ 2 + 1` of `y`, and `e 2 ≤ c₀` hold; and
the conclusion holds at `Z`. -/
theorem norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_witness
    (ε c₀ C : ℝ)
    (hε : ε = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose)
    (U : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → unitary ℂ)
    (hU : U = lineField (1 : selfAdjoint ℂ)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨0, 0⟩ then min ε 1 / 16 else 0))
    (e : ℝ) (he : e = min c₀ 1 / 4) (Y Z : FineField (Fin 2) ℂ 2 56 2)
    (hY : Y = fun _ ↦ e • (1 : selfAdjoint ℂ)) (hZ : Z = fun _ ↦ (1 : selfAdjoint ℂ))
    (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
    (hc : c = ⟨towerIndex 2 56 2 1 0, 0⟩) :
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
    2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 ∧
    12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 ∧
    2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 56 ∧ 1 ≤ 2 ∧
    towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) = c.site ∧
    (∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      torusDist p.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2) ∧
    0 ≤ e ∧
    (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      torusDist l.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) + 1 → ‖(Y l : ℂ)‖ ≤ e) ∧
    (∀ (ν : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      torusDist l.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) + 1 →
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : ℂ)) ν l‖ ≤
        e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹) ∧
    e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ ∧
    ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) 1 Z c : ℂ) -
        towerBlockSumAverageNormalized contourFamily U 1 Z c‖ ≤
      C * (e * ((2 : ℕ) : ℝ) ^ (2 - 1)) *
        ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 1)))⁻¹ *
          blockPairSum (towerIndex 2 56 2 1) (fun l ↦ ‖Z l‖) c) := by
  have H0 := (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
    (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  have hε0 : 0 < ε := by
    rw [hε]
    exact (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hC, ← hc₀, ← hε] at H0
  clear hC hc₀ hε
  obtain ⟨-, H⟩ := H0
  subst hZ hc
  have : Fact (1 < towerSize 2 56 2) := ⟨by decide⟩
  have hone : ‖(1 : selfAdjoint ℂ)‖ = 1 := by
    change ‖((1 : selfAdjoint ℂ) : ℂ)‖ = 1
    rw [selfAdjoint.val_one, norm_one]
  have ht0 : 0 < min ε 1 / 16 := div_pos (lt_min hε0 one_pos) (by norm_num)
  have ht1 : min ε 1 / 16 ≤ 1 := by
    have := min_le_right ε 1
    linarith
  have he0 : 0 < e := by
    rw [he]
    exact div_pos (lt_min hc₀0 one_pos) (by norm_num)
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have hec : e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3, he]
    have := min_le_left c₀ 1
    linarith
  -- the plaquettes of a field along `1`: `|curl θ| ≤ 4 t` when `|θ| ≤ t`
  have hlf : ∀ (θ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → ℝ) (t : ℝ),
      (∀ l, |θ l| ≤ t) → ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ) θ) p : unitary ℂ) :
        ℂ) - 1‖ ≤ 4 * t := by
    intro θ t hθ p
    rw [plaquetteHolonomy_lineField]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, Abelian.curl_apply]
    have key : ∀ a b c d : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t → |d| ≤ t →
        |a + b - c - d| ≤ 4 * t := by
      intro a b c d ha hb hc hd
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact key _ _ _ _ (hθ _) (hθ _) (hθ _) (hθ _)
  have hθ : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      |(if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)| ≤ min ε 1 / 16 := by
    intro l
    split_ifs
    · exact (abs_of_pos ht0).le
    · rw [abs_zero]
      exact ht0.le
  have e2 : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 = 1 / 4 := by norm_num
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    rw [hU]
    refine (hlf _ _ hθ p).trans ?_
    rw [e2]
    have := min_le_left ε 1
    linarith
  -- the twist is the constant `e` of `ℂ`
  have hYl : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ((Y l : selfAdjoint ℂ) : ℂ) = (e : ℂ) := by
    intro l
    rw [hY]
    change ((e • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ) = (e : ℂ)
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one]
  have hYn : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2), ‖(Y l : ℂ)‖ ≤ e := by
    intro l
    rw [hYl l, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0]
  -- the covariant difference of a constant twist of `ℂ` is `0`
  have hgrad : ∀ (ν : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : ℂ)) ν l‖ ≤
        e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ := by
    intro ν l
    have key : ∀ (u : unitary ℂ) (z : ℂ), (u : ℂ) * z * star (u : ℂ) - z = 0 := by
      intro u z
      rw [mul_comm (u : ℂ) z, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one, sub_self]
    simp only [covariantGrad_apply, hYl, key, smul_zero, norm_zero]
    exact mul_nonneg he0.le (by positivity)
  have hv1 : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 := by
    norm_num [coarsePlaquetteRadius]
  have hv2 : 12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 := by
    norm_num
  have hv3 : 2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 56 := by
    norm_num
  -- the plaquette `⟨0; 0, 1⟩` carries the angle `min ε 1 / 16`
  have hne : (Pi.single (1 : Fin 2) (1 : ZMod (towerSize 2 56 2)) :
      Fin 2 → ZMod (towerSize 2 56 2)) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  have hcurl : Abelian.curl (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨0, 0⟩ then min ε 1 / 16 else 0) ⟨0, 0, 1, Fin.zero_lt_one⟩ = min ε 1 / 16 := by
    rw [Abelian.curl_apply]
    simp [hne]
  refine ⟨fun h ↦ ?_, hv1, hv2, hv3, by norm_num, rfl, fun p _ ↦ h52 p, he0.le,
    fun l _ ↦ hYn l, fun ν l _ ↦ hgrad ν l, hec, ?_⟩
  · rw [hU, plaquetteHolonomy_lineField, hcurl] at h
    have h2 := norm_expUnitary_smul_one_sub_one_pos ht0 ht1
    rw [h] at h2
    simp at h2
  · exact H 56 2 hv1 hv2 hv3 U 1 (by norm_num) _ 0 rfl (fun p _ ↦ h52 p) Y e he0.le
      (fun l _ ↦ hYn l) (fun ν l _ ↦ hgrad ν l) hec _

end LatticeGauge
