/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopComposition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness
public import GibbsMeasure.Model.AbelianGauge.ProbeSampledPotential
public import GibbsMeasure.Model.AbelianGauge.ProbeSobolev
public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeRatio

/-!
# The placed free ratio at a non-zero source, at a datum

QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log (l.18195–18200) at
the probe of eq:interacting-marked-connections (l.17155–17159): the statement
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` at its constants named by
choice and at a datum whose periodized source is not zero, every hypothesis shown.

* `five_dvd_pow_and_odd_div_and_lt`, `le_pow_ceil_add_two`, `levelData_one_two`,
  `chamberFlowSide_five_add_three`,
  `four_le_pow_mul_chamberFlowSide_five`, `eight_le_pow_mul_chamberFlowSide_five`,
  `forall_mem_box_of_round_placement`, `two_mul_mul_mul_rpow_le_half_of_le_pow`: the arithmetic
  of the datum, at variables.
* `analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_at_datum`: the statement at the datum.

## References

* QED3.tex 31a47c5: l.948–949, l.17133–17138, l.17155–17159, l.18186–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

section FreeRatioPlacedDatum

/-- **The cube exponent at `L = 5`**: for `m ≥ 2`, `5 ∣ 5^m`, `5^m / 5` is odd and
`4 · 5 < 5^m`. -/
theorem five_dvd_pow_and_odd_div_and_lt (m : ℕ) (hm : 2 ≤ m) :
    5 ∣ 5 ^ m ∧ Odd (5 ^ m / 5) ∧ 4 * 5 < 5 ^ m := by
  have hd := Nat.pow_div (show 1 ≤ m by omega) (show 0 < 5 by norm_num)
  rw [pow_one] at hd
  refine ⟨dvd_pow_self 5 (by omega), ?_, ?_⟩
  · rw [hd]
    exact Odd.pow (⟨2, rfl⟩ : Odd (5 : ℕ))
  · calc 4 * 5 < 5 ^ 2 := by norm_num
      _ ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- **The displayed exponent `⌈x⌉₊ + 2` is beyond the threshold `x`**: `x ≤ 5^{⌈x⌉₊ + 2}`. -/
theorem le_pow_ceil_add_two (x : ℝ) : x ≤ ((5 ^ (⌈x⌉₊ + 2) : ℕ) : ℝ) := by
  have hlt : ⌈x⌉₊ + 2 < 5 ^ (⌈x⌉₊ + 2) := Nat.lt_pow_self (by norm_num)
  exact (Nat.le_ceil x).trans (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans hlt.le))

/-- **The level data at `k = 1`, `K = 2`, `T = m + 3`**: below the level `1` the two flow
conditions hold. -/
theorem levelData_one_two (m : ℕ) : ∀ j, j < 1 → j + 1 ≤ 2 ∧ m + 2 ≤ m + 3 + (2 - (j + 1)) :=
  fun _ _ ↦ ⟨by omega, by omega⟩

/-- **The flow side at level one of the data `T = m + 3`, `K = 2` is `5³`**. -/
theorem chamberFlowSide_five_add_three (m : ℕ) : chamberFlowSide 5 m (m + 3) 2 1 = 5 ^ 3 := by
  unfold chamberFlowSide
  have h : m + 3 + (2 - 1) - m - 1 = 3 := by omega
  rw [h]

/-- **The fine torus side of the datum is at least `4`**. -/
theorem four_le_pow_mul_chamberFlowSide_five (m : ℕ) :
    4 ≤ 5 ^ 1 * (5 * (5 ^ m * chamberFlowSide 5 m (m + 3) 2 1)) := by
  rw [chamberFlowSide_five_add_three]
  have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by norm_num)
  calc 4 ≤ 5 ^ 1 * (5 * (1 * 5 ^ 3)) := by norm_num
    _ ≤ 5 ^ 1 * (5 * (5 ^ m * 5 ^ 3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1))

/-- **The cell side of the datum is at least `8`**: `p η / 2 ≥ 8` at `p = 5 · 5^m · 5³`,
`η = 1/25` and `m ≥ 2`. -/
theorem eight_le_pow_mul_chamberFlowSide_five (m : ℕ) (hm : 2 ≤ m) :
    8 ≤ ((5 ^ 1 * (5 ^ m * chamberFlowSide 5 m (m + 3) 2 1) : ℕ) : ℝ) * (1 / 25 / 2) := by
  rw [chamberFlowSide_five_add_three]
  have h25 : (25 : ℝ) ≤ (5 : ℝ) ^ m :=
    calc (25 : ℝ) = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have e : ((5 ^ 1 * (5 ^ m * 5 ^ 3) : ℕ) : ℝ) * (1 / 25 / 2) = (5 : ℝ) ^ m * (25 / 2) := by
    push_cast
    ring
  rw [e]
  linarith

/-- **The rounded placement fits the cell box** (the rounding of `exists_placement`, displayed):
for `0 < η ≤ 1` and `ℓ ≥ 8`, every point within sup distance `η/4 + 2` of `z + η w`,
`w_i = round((ℓ/2 - z_i)/η)`, lies in `[ℓ/8, 7ℓ/8]³`. -/
theorem forall_mem_box_of_round_placement {z : ProbeSpace} {η ℓ : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hℓ : 8 ≤ ℓ) (y : ProbeSpace)
    (hy : ‖y - (z + latticePoint η (fun i ↦ round ((ℓ / 2 - z i) / η)))‖ ≤ η / 4 + 2)
    (μ : Fin 3) : ℓ / 8 ≤ y μ ∧ y μ ≤ 7 * ℓ / 8 := by
  have hyμ :=
    (norm_le_pi_norm (y - (z + latticePoint η (fun i ↦ round ((ℓ / 2 - z i) / η)))) μ).trans hy
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply] at hyμ
  have hx : |latticePoint η (fun i ↦ round ((ℓ / 2 - z i) / η)) μ + z μ - ℓ / 2| ≤ η / 2 := by
    have h := abs_sub_round ((ℓ / 2 - z μ) / η)
    have he : latticePoint η (fun i ↦ round ((ℓ / 2 - z i) / η)) μ + z μ - ℓ / 2 =
        -(η * ((ℓ / 2 - z μ) / η - round ((ℓ / 2 - z μ) / η))) := by
      simp only [latticePoint]
      field_simp
      ring
    rw [he, abs_neg, abs_mul, abs_of_pos hη]
    nlinarith
  obtain ⟨a1, a2⟩ := abs_le.1 hyμ
  obtain ⟨b1, b2⟩ := abs_le.1 hx
  constructor <;> linarith

/-- **The first clause of eq:interacting-one-cell-conditions from a charge bound** (QED3.tex
31a47c5 l.18190 at `2ε = 1/100`): if `0 < g`, `0 < s` and `0 ≤ x ≤ ((4 g s)⁻¹)^{100}`, then
`2 g s x^{2ε} ≤ 1/2`. -/
theorem two_mul_mul_mul_rpow_le_half_of_le_pow {g s x ε : ℝ} (hg : 0 < g) (hs : 0 < s)
    (hε : 2 * ε = 1 / 100) (hx0 : 0 ≤ x) (hx : x ≤ ((4 * g * s)⁻¹) ^ 100) :
    2 * g * s * x ^ (2 * ε) ≤ 1 / 2 := by
  have h4 : 0 < 4 * g * s := by positivity
  have h1 : x ^ (2 * ε) ≤ (4 * g * s)⁻¹ := by
    rw [hε]
    calc x ^ (1 / 100 : ℝ) ≤ (((4 * g * s)⁻¹) ^ 100) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow hx0 hx (by norm_num)
      _ = (4 * g * s)⁻¹ := by
          rw [show (1 / 100 : ℝ) = ((100 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (inv_nonneg.2 h4.le) (by norm_num)
  calc 2 * g * s * x ^ (2 * ε) ≤ 2 * g * s * (4 * g * s)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 2 := by
        rw [mul_inv_eq_iff_eq_mul₀ h4.ne']
        ring

/-- **The placed free ratio at a non-zero source, at a datum** (QED3.tex 31a47c5
prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200 at `θ = 0`, at the
probe of eq:interacting-marked-connections l.17155–17159): the statement
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` in the form that names
its constants by choice and shows every hypothesis at a datum. SAID FIRST, THE KERNEL TEST: the
periodized source of the placed form is shown non-zero (first conjunct) and so is the stop probe
`ĉ` (second conjunct), so the phase connection `B_t = t √η â_c` is not zero for `t ≠ 0`. The
conclusion (`ℓ₀` analytic, `N₀ = e^{ℓ₀}`) does not see a pure gauge, and that `â_c` is not a
pure gauge (a non-zero lattice curl) is NOT shown, nor `N₀(t) ≠ 1`, nor `ℓ₀(t) ≠ 0` at any `t`;
the side `e^{ℓ₀(t)}` is non-zero at every `t`, which carries no information. NAMED BY CHOICE,
NOT DISPLAYED: the constants `a'`, `ē₀`, `𝒮`, `M₀` of the statement; the source `β` and its
centre `z` (`exists_smoothForm_periodizedSource_ne_zero`: a smooth bump in the component
`(0, 1)` vanishing off the cube of half-side `η/4` about `z`); the two derivative bounds whose
maximum with `1` is `B` (`exists_abs_partialDeriv_le`,
`exists_abs_partialDeriv_partialDeriv_le`). WEAKER THAN THE PRINT as that statement (its
docstring): l.18190 at the statement's `𝒮`, not the calibrated one of l.17440. THE DATUM, every
other component by an equation: `ρ = 1`, `L = 5`, `ε = 1/200`, `α_h = 1/2`; the cube
exponent `m` is EVERY `m ≥ 2` with `max(M₀, F) ≤ 5^m` (`F` the fermion threshold at `a'`), and
the first conjunct shows that the displayed `m₀ = ⌈max M₀ F⌉₊ + 2` is one; `T = m + 3`, `K = 2`,
`k = 1`;
`m̄ = 1`; `μ₋ = 5 μ̂_2` (`depthMass 5 1 2`); `q_j = 5^{j/2} q₀` with
`q₀ = min (min ē₀ (1/5)) (Z^{100}/5^{1/2})`, `Z = (4 g_1 · 1328 𝒮²)⁻¹`,
`g_1 = (1 - 1/5)⁻¹ + 4/μ₋`; `α_j = 5^{-j/2} π/q₀` in every direction (antiperiodic at level
zero, l.948–949); `η = 1/25`, `r = η/4`; `p = 5 · 5^m · s_1` with `s_1 = 5³` the flow side at
level one (`n = L p`); the placement `v = η w` with `w_i = round((ℓ_c/2 - z_i)/η)`,
`ℓ_c = p η/2`, a lattice point as in l.17135; the cell `c = 0`; `h = 1`; `e = q_1/√(5η)`;
`ĉ = e⁻¹ 5^{-1/2} â_0`. CONCLUSION: `m₀` beyond the threshold; then for every such `m`: the
source non-zero, `ĉ ≠ 0`, the conditions on the constants, every hypothesis of the statement at
the datum in its binder order, then its conclusion there. -/
theorem analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_at_datum :
    let ρ : ℝ := 1
    let L : ℕ := 5
    let iL : NeZero L := ⟨Nat.succ_ne_zero 4⟩
    let hL : Odd L := (⟨2, rfl⟩ : Odd (5 : ℕ))
    let hL5 : 5 ≤ L := le_rfl
    let ε : ℝ := 1 / 200
    let αh : ℝ := 1 / 2
    let H := exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp (ρ := ρ)
      (ε := ε) (αh := αh) one_pos le_rfl L hL hL5 (by norm_num : (0 : ℝ) < 1 / 200)
      (by norm_num : (1 / 200 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let a' : ℝ := H.choose
    let ē₀ : ℝ := H.choose_spec.2.choose
    let 𝒮 : ℝ := H.choose_spec.2.choose_spec.2.choose
    let M₀ : ℝ := H.choose_spec.2.choose_spec.2.choose_spec.2.choose
    let F : ℝ := fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2
    (2 ≤ ⌈max M₀ F⌉₊ + 2 ∧ max M₀ F ≤ ((L ^ (⌈max M₀ F⌉₊ + 2) : ℕ) : ℝ)) ∧
    ∀ m : ℕ, 2 ≤ m → max M₀ F ≤ ((L ^ m : ℕ) : ℝ) →
    let T : ℕ := m + 3
    let K : ℕ := 2
    let k : ℕ := 1
    let hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)) := levelData_one_two m
    let mbar : ℝ := 1
    let μm : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let Z : ℝ := (4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2))⁻¹
    let q₀ : ℝ := min (min ē₀ (1 / 5)) (Z ^ 100 / (L : ℝ) ^ (1 / 2 : ℝ))
    let q : ℕ → ℝ := fun j ↦ ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀
    let αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ := fun j _ ↦
      ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j * (Real.pi / q₀)
    let η : ℝ := 1 / 25
    let Hβ := exists_smoothForm_periodizedSource_ne_zero
      (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
      (four_le_pow_mul_chamberFlowSide_five m) (η := η) (by norm_num : (0 : ℝ) < 1 / 25)
    let β : Fin 3 → Fin 3 → ProbeSpace → ℝ := Hβ.choose
    let z : ProbeSpace := Hβ.choose_spec.choose
    let r : ℝ := η / 4
    let hβc : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν) := fun μ ν ↦
      ⟨Hβ.choose_spec.choose_spec.1 μ ν,
        hasCompactSupport_of_norm_sub_le (Hβ.choose_spec.choose_spec.2.1 μ ν)⟩
    let B : ℝ := max (max (exists_abs_partialDeriv_le hβc).choose
      (exists_abs_partialDeriv_partialDeriv_le hβc).choose) 1
    let p : ℕ := L ^ k * (L ^ m * chamberFlowSide L m T K k)
    let v : ProbeSpace := latticePoint η (fun i ↦ round (((p : ℝ) * (η / 2) / 2 - z i) / η))
    let c : Fin 3 → ℕ := 0
    let h : ℝ := 1
    let e : ℝ := q k / √(η * ((L ^ k : ℕ) : ℝ))
    let ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ := fun l ↦ e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)
    periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) ≠ 0 ∧ ĉ ≠ 0 ∧
      0 ≤ a' ∧ 0 < ē₀ ∧ 1 ≤ 𝒮 ∧
      L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) ∧
      M₀ ≤ ((L ^ m : ℕ) : ℝ) ∧ 1 ≤ k ∧
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧ 0 < mbar ∧
      (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) ∧
      (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) ∧
      (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) ∧
      (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) ∧
      0 < η ∧ η ≤ 1 ∧ 0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧ (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      0 < e ∧ q k ≤ 1 ∧ q k = e * √(η * ((L ^ k : ℕ) : ℝ)) ∧ η * ((L ^ k : ℕ) : ℝ) ≤ h ∧
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ∧
      0 < μm ∧ μm ≤ (L : ℝ) ^ k * depthMass L mbar K ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 ∧
    (let N₀ : ℂ → ℂ := fun t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : ℂ → ℂ := fun t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    AnalyticOnNhd ℂ ℓ₀
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ t = Complex.exp (ℓ₀ t)) := by
  intro ρ L iL hL hL5 ε αh H a' ē₀ 𝒮 M₀ F
  refine ⟨⟨Nat.le_add_left 2 _, le_pow_ceil_add_two (max M₀ F)⟩, fun m hm2 hmM ↦ ?_⟩
  intro T K k hlev mbar μm Z q₀ q αχ η Hβ β z r hβc B p v c h e ĉ
  have HA := H.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec
  have ha' : 0 ≤ a' := H.choose_spec.1
  have hē₀ : 0 < ē₀ := H.choose_spec.2.choose_spec.1
  have h𝒮 : 1 ≤ 𝒮 := H.choose_spec.2.choose_spec.2.choose_spec.1
  have hm := five_dvd_pow_and_odd_div_and_lt m hm2
  have hFT : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) :=
    (le_max_right _ _).trans hmM
  have hM : M₀ ≤ ((L ^ m : ℕ) : ℝ) := (le_max_left _ _).trans hmM
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.succ_pos 4)
  have hLr : (L : ℝ) = 5 := Nat.cast_ofNat
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (Nat.succ_pos 4) _)
  have hdm : 0 < depthMass L mbar K := by
    unfold depthMass
    exact mul_pos one_pos (zpow_pos hL0 _)
  have hμm : 0 < μm := mul_pos (pow_pos hL0 k) hdm
  have hg : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    rw [hLr]
    exact add_pos (by norm_num) (div_pos (by norm_num) hμm)
  have hs : 0 < 1328 * 𝒮 ^ 2 := by positivity
  have hZ : 0 < Z := inv_pos.2 (mul_pos (mul_pos (by norm_num) hg) hs)
  have hsq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hq₀ : 0 < q₀ := lt_min (lt_min hē₀ (by norm_num)) (div_pos (pow_pos hZ 100) hsq)
  have hq1 : q k = (L : ℝ) ^ (1 / 2 : ℝ) * q₀ := by
    change ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 1 * q₀ = _
    rw [pow_one]
  have hqk0 : 0 < q k := by
    rw [hq1]
    exact mul_pos hsq hq₀
  have hsq5 : (L : ℝ) ^ (1 / 2 : ℝ) ≤ 5 := by
    rw [hLr]
    calc (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 5 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 5 := Real.rpow_one 5
  have hqk1 : q k ≤ 1 := by
    rw [hq1]
    calc (L : ℝ) ^ (1 / 2 : ℝ) * q₀ ≤ 5 * (1 / 5) :=
          mul_le_mul hsq5 ((min_le_left _ _).trans (min_le_right _ _)) hq₀.le (by norm_num)
      _ = 1 := by norm_num
  have hqZ : q k ≤ Z ^ 100 := by
    rw [hq1]
    calc (L : ℝ) ^ (1 / 2 : ℝ) * q₀ ≤
          (L : ℝ) ^ (1 / 2 : ℝ) * (Z ^ 100 / (L : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hsq.le
      _ = Z ^ 100 := mul_div_cancel₀ _ hsq.ne'
  have h18190 : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 :=
    two_mul_mul_mul_rpow_le_half_of_le_pow hg hs (by norm_num : (2 : ℝ) * (1 / 200) = 1 / 100)
      hqk0.le hqZ
  have hlevel : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₀ := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have e0 : q 0 = q₀ := by
      change ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * q₀ = q₀
      rw [pow_zero, one_mul]
    rw [e0]
    exact ⟨hq₀, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hqs : ∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j := fun j _ ↦ by
    change ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (j + 1) * q₀ =
      (L : ℝ) ^ (1 / 2 : ℝ) * (((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀)
    ring
  have hαs : ∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j := fun j _ ↦ by
    funext I
    change ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ (j + 1) * (Real.pi / q₀) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) * (((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j * (Real.pi / q₀))
    ring
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 :=
    fun j hj I ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      have hq0' : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq₀.ne'
      have e0 : q 0 = q₀ := by
        change ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 0 * q₀ = q₀
        rw [pow_zero, one_mul]
      have eα : αχ 0 I = Real.pi / q₀ := by
        change ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ 0 * (Real.pi / q₀) = Real.pi / q₀
        rw [pow_zero, one_mul]
      have e1 : Complex.I * (q₀ : ℂ) * ((Real.pi / q₀ : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
        rw [mul_assoc, mul_comm (q₀ : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hq0', mul_comm]
      rw [e0, eα, e1, Complex.exp_pi_mul_I]
      norm_num
  have hη : 0 < η := (by norm_num : (0 : ℝ) < 1 / 25)
  have hη1 : η ≤ 1 := (by norm_num : (1 / 25 : ℝ) ≤ 1)
  have hr : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 25 / 4)
  have hB : 0 < B := lt_max_of_lt_right one_pos
  have hβs : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) := Hβ.choose_spec.choose_spec.1
  have hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r := Hβ.choose_spec.choose_spec.2.1
  have hB1 : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B := fun i μ ν y ↦
    ((exists_abs_partialDeriv_le hβc).choose_spec i μ ν y).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hB2 : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B :=
    fun i i' μ ν y ↦ ((exists_abs_partialDeriv_partialDeriv_le hβc).choose_spec i i' μ ν y).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hn : L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p :=
    Nat.mul_left_comm (L ^ k) L (L ^ m * chamberFlowSide L m T K k)
  have hℓ : 8 ≤ (p : ℝ) * (η / 2) :=
    eight_le_pow_mul_chamberFlowSide_five m hm2
  have hplace : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 := fun y hy μ ↦
    forall_mem_box_of_round_placement (ℓ := (p : ℝ) * (η / 2)) hη hη1 hℓ y hy μ
  have hηL : η * ((L ^ k : ℕ) : ℝ) = 1 / 5 := by
    change (1 / 25 : ℝ) * ((5 ^ 1 : ℕ) : ℝ) = 1 / 5
    norm_num
  have hsqrt : 0 < √(η * ((L ^ k : ℕ) : ℝ)) := Real.sqrt_pos.2 (by rw [hηL]; norm_num)
  have he : 0 < e := div_pos hqk0 hsqrt
  have hqk : q k = e * √(η * ((L ^ k : ℕ) : ℝ)) := (div_mul_cancel₀ _ hsqrt.ne').symm
  have hηh : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rw [hηL]
    exact (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have hS0 : periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η β
      (LatticeLink.equivCubicalCell (⟨0, 1⟩ : LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3))) ≠ 0 :=
    Hβ.choose_spec.choose_spec.2.2.2
  have hSne : periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
      β ≠ 0 := fun h0 ↦ hS0 (by simp [h0])
  have e0 : referenceCellForm p η v β c = translateForm v β := referenceCellForm_zero p η v β
  have hsrc : ∃ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (Fin 3), periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) ≠ 0 := by
    rw [e0]
    exact exists_periodizedSource_translateForm_ne_zero _ hSne
  have hsrc0 : periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
      (referenceCellForm p η v β c) ≠ 0 := fun h0 ↦ hsrc.choose_spec (by simp [h0])
  have hĉne : ĉ hsrc.choose ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hsrc.choose_spec
  have hĉ : ĉ ≠ 0 := fun h0 ↦ hĉne (congrFun h0 hsrc.choose)
  exact ⟨hsrc0, hĉ, ha', hē₀, h𝒮, hm.1, hm.2.1, hm.2.2, hFT, hM, le_rfl, hlev, one_pos,
    hlevel, hqs, hαs, hχ, hη, hη1, hr, hB, hβs, hβz, hB1, hB2, hn, hplace, he, hqk1, hqk, hηh,
    fun _ ↦ rfl, hμm, le_rfl, h18190,
    HA m T K k hm.1 hm.2.1 hm.2.2 hFT hM le_rfl hlev mbar one_pos q αχ hlevel hqs hαs hχ β z η
      r B hη hη1 hr hB hβs hβz hB1 hB2 p v c hn hplace h e he hqk1 hqk hηh ĉ (fun _ ↦ rfl) μm hμm
      le_rfl h18190⟩

end FreeRatioPlacedDatum

end AbelianGauge
