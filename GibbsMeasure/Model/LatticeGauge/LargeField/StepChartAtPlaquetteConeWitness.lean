/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeSupply

/-!
# Joint witnesses of the cone theorems at plaquette-bounded backgrounds

The premises of `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette` hold jointly at the
flat background with the zero field and the zero chain; those of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette` (hence of
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate`, which it applies) hold jointly at a
background with a plaquette that is not `1` and a non-zero field.

* `towerNewCoordC_one_zero_apply_eq_zero_of_cone` — premise satisfiability.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_curved` — a curved background, `Z ≠ 0`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The premises of `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette` hold jointly**
at its constants, for every threshold, torus, depth and link `c₀`: at `U = 1`, `α = 0`, `Z = 0`,
`e = 0` and the chain `b = 0`; its growth gives `z_m(0)(c) = 0` on the cone.
Exercises: (i) premise satisfiability only. -/
theorem towerNewCoordC_one_zero_apply_eq_zero_of_cone [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (M₀ : ℕ) (hM₀ : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀) (hM₀4 : 4 ≤ M₀)
    (N K : ℕ) [NeZero N] (hN : M₀ ≤ N) (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m 0
      c = 0 := by
  obtain ⟨r, hr, _B, -, α₀, hα₀, _C₁', -, ρ₁, hρ₁, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette (ι := ι) A hL
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  have hpl : ∀ i (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i) p : unitary A) : A) -
          1‖ ≤ 0 := fun i p ↦ by
    rw [levelFieldN_one]
    simp [plaquetteHolonomy, squareHolonomy]
  have g := H M₀ hM₀ hM₀4 N K hN 1 ρ hρ harg j c₀
    (fun i _ _ c' _ t ht ↦
      norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_eq_one 1 (hpl (i + 1)) hρ c' ht)
    (fun _ ↦ 0) (fun m' _ _ ↦ ⟨le_rfl, hα₀.le, fun p _ ↦ hpl m' p⟩) 0 0 le_rfl
    (fun l _ _ ↦ ⟨by simp, by simpa using hρ₁⟩) (by rw [mul_zero]; positivity)
    (by rw [mul_zero]; exact (div_pos hr (by norm_num)).le) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ (ContinuousLinearMap.map_zero _).symm) m hjm hmK c hc
  exact norm_le_zero_iff.1 (g.2.1.trans_eq (mul_zero _))

variable (A) in
/-- **A joint witness of `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette` at a
curved background**, at its constants, on every torus and depth: for directions `μ < ν` the
background `U = exp (i X)`, `X` the field of one link of
`exists_single_link_plaquetteHolonomy_ne_one` at size `a η² / 8`, `a = min a₀ 1`, `η = L^{-K}`,
has all plaquettes within `a₀ η²` of `1` and the plaquette `⟨0, μ, ν⟩` different from `1`; for
every link `c₀` there is `e > 0` meeting the two smallness premises and a field `Z ≠ 0` with
`‖Z‖ ≤ e`, and every field with `‖Z‖ ≤ e` has the growth and the closeness on the cone of `c₀`.
Exercises: (iii) non-degeneracy: a plaquette of the background is not `1`, the field is not `0`. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_curved [FiniteDimensional ℂ A]
    [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (μ ν : ι) (hμν : μ < ν), ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι), ∃ e > 0,
          (∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, Z ≠ 0 ∧ ‖Z‖ ≤ e) ∧
          ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ ≤ e →
          ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
            ‖towerNewCoordC contourFamily U m Z c‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
              Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
            ‖towerNewCoordC contourFamily U m Z c -
                fderiv ℂ (towerNewCoordC contourFamily U m) 0 Z c‖ ≤ 2 * (8 * B / r ^ 2) *
              ((L : ℝ) ^ (K - m) *
                Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 *
                  e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₀, ha₀, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_fine_plaquette (ι := ι) A hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', a₀, ha₀, fun M₀ hM₀ hM₀4 N K _ hN μ ν hμν ↦ ?_⟩
  have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
  have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hq0 : 0 < min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 :=
    mul_pos (lt_min ha₀ one_pos) (pow_pos hη0 2)
  have hq1 : min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 :=
    (mul_le_mul (min_le_right _ _) (pow_le_one₀ hη0.le hη1) (pow_nonneg hη0.le 2)
      zero_le_one).trans_eq (one_mul 1)
  have hq2 : min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ a₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hη0.le 2)
  have hM2 : 2 ≤ towerSize L N K := by
    have h := Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
    rw [towerSize_eq]
    exact le_trans (by omega : 2 ≤ N) h
  have hone : (1 : selfAdjoint A) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun x : selfAdjoint A ↦ (x : A)) h
  obtain ⟨X, hXl, hXc, hne⟩ := exists_single_link_plaquetteHolonomy_ne_one (A := A) hM2 hμν
    hone (a := min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 / 8) (div_pos hq0 (by norm_num)) (by linarith)
  have hUX : (Unitary.toUnits ∘ fun l ↦ selfAdjoint.expUnitary (X l)) =
      expField fun l ↦ (X l : A) := by
    funext l
    exact Units.ext (by simp only [Function.comp_apply, Unitary.val_toUnits_apply,
      selfAdjoint.expUnitary_coe, coe_expField])
  have hval : ∀ p, ((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ selfAdjoint.expUnitary (X l)) p : unitary A) : A) =
        ((plaquetteHolonomy (Pi.single · 1) (expField fun l ↦ (X l : A)) p : Aˣ) : A) := by
    intro p
    rw [← hUX, val_plaquetteHolonomy_toUnits_comp]
  have hplaq : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ selfAdjoint.expUnitary (X l)) p : unitary A) : A) - 1‖ ≤
        a₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 := fun p ↦ by
    rw [hval p]
    refine (norm_plaquetteHolonomy_expField_sub_one_le_of_curlC_le _ hXl (by linarith) p
      (hXc p)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hq1 hq0.le]
  have hne' : plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (X l))
      ⟨0, μ, ν, hμν⟩ ≠ 1 := fun h ↦ hne (Units.ext (by
    rw [← hval, h, OneMemClass.coe_one, Units.val_one]))
  refine ⟨fun l ↦ selfAdjoint.expUnitary (X l), hplaq, hne', fun j c₀ ↦ ?_⟩
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  obtain ⟨e, he0, heρ, hem⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (a := 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
      Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))))
    (b := 2 * ((L : ℝ) ^ (K - (j + 1)) *
      Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))))
    (c := (L : ℝ) ^ 2) (d := r / 4)
    (mul_nonneg (mul_nonneg (by norm_num) hK₂) (by positivity)) (by positivity) (pow_pos hL0 2)
    (div_pos hr (by norm_num))
  have he := hem e he0.le le_rfl
  have : Nonempty ι := ⟨μ⟩
  refine ⟨e, he0, exists_field_ne_zero_norm_le (towerSize L N K) he0,
    fun Z hZ m hjm hmK c hc ↦ ?_⟩
  have g := H M₀ hM₀ hM₀4 N K hN (fun l ↦ selfAdjoint.expUnitary (X l)) a₀ ha₀.le le_rfl hplaq
    j c₀ Z e he0.le (fun l _ _ ↦ ⟨(norm_le_pi_norm Z l).trans hZ,
      ((norm_le_pi_norm Z l).trans hZ).trans_lt (by linarith)⟩) he.1 he.2 m hjm hmK c hc
  exact ⟨g.2.1, g.2.2⟩

end LatticeGauge

/-- info:
'LatticeGauge.towerNewCoordC_one_zero_apply_eq_zero_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoordC_one_zero_apply_eq_zero_of_cone

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_curved' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_curved
