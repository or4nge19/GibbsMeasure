/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerReadCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation

/-!
# The cover-cube bound on `B_n` at its own constants: a witness

Said first, the scale: it inherits THE SCALE `L^K η ≤ 1` of the statement it applies (here
`2^1 · 1/2 = 1`), the fine spacing of the whole tower, not the print's scale `L^{K-i} η ≤ 1` of a
cube of index `K - i`. What this does NOT show: ONE datum (`d = 2` (any index type of cardinality
2), `L = 2`,
`A = ℂ`, `M = 48`, `N = 96`,
depth `K = 1`, spacing `η = 1/2`); the whole torus as the domain sequence (ONE layer, every site
of layer `K`); the flat background `U₀ = 1` with the gauge `u = 1` and `Z₀ = 0`; a CONSTANT
Hermitian field `Y′ = (η r) 1` (curl `0`). It does not show the bound at a curved background, at
a field with non-zero curl, at a domain sequence with more than one layer, or any rate in `M`.

What it shows: the hypotheses of `exists_norm_levelFieldN_twistField_sub_le_of_coverCube`
(CMP 99b (3.35) on every cube of the cover `𝒟_{K-i}`, both inequalities of (3.37), the conditions
on `M`, `N`, `η`) hold JOINTLY at the theorem's own constants `r`, `C_B` (the ones chosen by its
proof, `Exists.choose`), at a NON-ZERO field, and the theorem then bounds every link of every
level of the torus.

* `norm_levelFieldN_twistField_sub_le_of_coverCube_witness`
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- Said first: it inherits THE SCALE `L^K η ≤ 1` of the statement it applies (here
`2^1 · 1/2 = 1`), the fine spacing of the whole tower, not the print's scale `L^{K-i} η ≤ 1` of a
cube of index `K - i`; ONE datum (`d = 2`, `L = 2`, `A = ℂ`, `M = 48`, `N = 96`, `K = 1`,
`η = 1/2`), the
whole torus as the domain sequence (one layer), the flat background `U₀ = 1` (`u = 1`, `Z₀ = 0`)
and a constant field; it does not show the bound at a curved background or at a field with
non-zero curl.

**The cover-cube bound on `B_n` applied at its own constants** (CMP 99b p. 406 with (3.35) on
every cube of the cover): with `r`, `C_B` the constants of
`exists_norm_levelFieldN_twistField_sub_le_of_coverCube` (taken from the theorem itself), the
constant Hermitian field `Y′ = (r / 2) 1` is non-zero and every link `c′` of the levels `n ≤ 1`
has `‖Ūⁿ(exp (i Y′))(c′) - Ūⁿ(1)(c′)‖ ≤ C_B r 2^{1-n} / 2` — the theorem applied at the row
`⟨c′ read on level 0, c′.dir⟩` (every row of level `0` lies in `Λ_K` here). -/
theorem norm_levelFieldN_twistField_sub_le_of_coverCube_witness {ι : Type*} [Fintype ι]
    [LinearOrder ι] (hι : Fintype.card ι = 2) :
    (fun _ ↦ ((1 / 2 : ℝ) * (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι)
        (A := ℂ) (L := 2) le_rfl).choose) • (1 : selfAdjoint ℂ) : FineField (ι) ℂ 2 96 1) ≠ 0 ∧
    ∀ n, n ≤ 1 → ∀ c' : LatticeLink (ι → ZMod (towerSize 2 96 n)) (ι),
      ‖((levelFieldN ℂ 2 96 1 (twistField 1 (fun _ ↦ ((1 / 2 : ℝ) *
          (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι) (A := ℂ) (L := 2)
            le_rfl).choose) • (1 : selfAdjoint ℂ) : FineField (ι) ℂ 2 96 1)) n c' :
          unitary ℂ) : ℂ) - levelFieldN ℂ 2 96 1 1 n c'‖ ≤
        (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι) (A := ℂ) (L := 2)
          le_rfl).choose_spec.2.choose *
          (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι) (A := ℂ) (L := 2)
            le_rfl).choose * ((2 : ℝ) ^ (1 - n) * (1 / 2)) := by
  obtain ⟨CB, hCBe⟩ : ∃ CB : ℝ, CB = (exists_norm_levelFieldN_twistField_sub_le_of_coverCube
      (ι := ι) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose := ⟨_, rfl⟩
  have H0 := (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι) (A := ℂ)
    (L := 2) le_rfl).choose_spec.2.choose_spec
  rw [← hCBe] at H0 ⊢
  obtain ⟨r, hre⟩ : ∃ r : ℝ, r = (exists_norm_levelFieldN_twistField_sub_le_of_coverCube
      (ι := ι) (A := ℂ) (L := 2) le_rfl).choose := ⟨_, rfl⟩
  have hr := (exists_norm_levelFieldN_twistField_sub_le_of_coverCube (ι := ι) (A := ℂ)
    (L := 2) le_rfl).choose_spec.1
  rw [← hre] at H0 hr ⊢
  obtain ⟨-, H⟩ := H0
  obtain ⟨Y', hY'⟩ : ∃ Y' : FineField (ι) ℂ 2 96 1,
      Y' = fun _ ↦ ((1 / 2 : ℝ) * r) • (1 : selfAdjoint ℂ) := ⟨_, rfl⟩
  rw [← hY']
  have hY'l : ∀ l, ((Y' l : selfAdjoint ℂ) : ℂ) = (((1 / 2 : ℝ) * r : ℝ) : ℂ) := by
    intro l
    rw [hY']
    simp only [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one]
  refine ⟨fun h ↦ ?_, fun n hn c' ↦ ?_⟩
  · obtain ⟨μ₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have h1 := hY'l ⟨0, μ₀⟩
    rw [h, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    have h2 : ((1 / 2 : ℝ) * r : ℝ) = 0 := by exact_mod_cast h1.symm
    linarith
  · have hZ : ∀ l : LatticeLink (ι → ZMod (towerSize 2 96 1)) (ι),
        ‖(((0 : FineField (ι) ℂ 2 96 1) l : selfAdjoint ℂ) : ℂ)‖ ≤ 1 / 2 * r := fun l ↦ by
      rw [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]
      linarith
    have hYn : ∀ l : LatticeLink (ι → ZMod (towerSize 2 96 1)) (ι),
        ‖((Y' l : selfAdjoint ℂ) : ℂ)‖ ≤ 1 / 2 * r := fun l ↦ by
      rw [hY'l l, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 / 2 * r)]
    have hg : ∀ l : LatticeLink (ι → ZMod (towerSize 2 96 1)) (ι),
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (1 : (ι → ZMod (towerSize 2 96 1)) → unitary ℂ) 1 l =
          selfAdjoint.expUnitary ((0 : FineField (ι) ℂ 2 96 1) l) := fun l ↦ by
      rw [gaugeTransform_one, Pi.zero_apply, selfAdjoint.expUnitary_zero, Pi.one_apply]
    have hf : ∀ l : LatticeLink (ι → ZMod (towerSize 2 96 1)) (ι),
        Y' l = frameConjInv (1 : (ι → ZMod (towerSize 2 96 1)) → unitary ℂ) Y' l := fun l ↦ by
      refine Subtype.ext ?_
      rw [coe_frameConjInv_apply]
      simp
    have hcz : ∀ p : LatticePlaquette (ι → ZMod (towerSize 2 96 1)) (ι),
        ‖curlC (Pi.single · 1)
          (fun l ↦ (((0 : FineField (ι) ℂ 2 96 1) l : selfAdjoint ℂ) : ℂ)) p‖ ≤
          (1 / 2) ^ 2 * r := fun p ↦ by
      simp only [curlC, curl_apply, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero, sub_zero,
        norm_zero]
      exact mul_nonneg (by norm_num) hr.le
    have hcy : ∀ p : LatticePlaquette (ι → ZMod (towerSize 2 96 1)) (ι),
        ‖curlC (Pi.single · 1) (fun l ↦ ((Y' l : selfAdjoint ℂ) : ℂ)) p‖ ≤
          (1 / 2) ^ 2 * r := fun p ↦ by
      simp only [curlC, curl_apply, hY'l, add_sub_cancel_right, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) hr.le
    have hΩ := LargeField.isDomainSequence_univ (ι := ι) (L := 2) (N := 96) 1 48 0
    have h := H 96 (by norm_num [coarsePlaquetteRadius, hι]) 1 (1 / 2) (by norm_num) (by norm_num)
      48 0 (fun _ ↦ univ) hΩ (by norm_num) (by norm_num) (by norm_num) (by norm_num [hι])
      (by omega) ⟨towerIndex 2 96 n 0 c'.site, c'.dir⟩ (by
        have hx := (mem_levelSites_towerIndex_iff hΩ (i := 0) (by omega)
          (towerCorner 2 96 1 0 (towerIndex 2 96 n 0 c'.site))).2
          ⟨mem_univ _, Nat.findGreatest_eq (mem_univ _)⟩
        rwa [towerIndex_towerCorner (by omega)] at hx) 1 Y' r hr le_rfl
      (fun _ _ ↦ ⟨1, 0, Y', fun l _ ↦ ⟨hZ l, hYn l, hg l, hf l⟩, fun p _ ↦ ⟨hcz p, hcy p⟩⟩)
      n (by omega) hn c' (mem_insert_self _ _)
    simpa only [Nat.cast_ofNat] using h

end LatticeGauge
