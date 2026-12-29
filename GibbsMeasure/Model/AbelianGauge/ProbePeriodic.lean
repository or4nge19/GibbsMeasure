/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeSampledPotential
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Periodise

/-!
# The periodized probe and the sampled periodic probe

For a smooth compactly supported two-form `β` and a period `R > 0`, the `R`-periodization
`β^R_{μν} = periodise R β_{μν}` (`β^R(y) = ∑_{z ∈ ℤ³} β(y + Rz)`) is smooth
(`contDiff_periodise`), periodic for the torus `(ℤ/n)³` of spacing `η = R/n`
(`isTorusPeriodic_periodise`), and has bounded second partial derivatives
(`exists_abs_partialDeriv_partialDeriv_periodise_le`). The probe objects commute with the
periodization: `δ_{η,μ}`, `J_η` and `∂_μ` (`centeredDiff_periodise`, `cubeAverage_periodise`,
`partialDeriv_periodise`), hence `a'_{η}[β^R] = (a'_{η}[β])^R` (`probePotential_periodise`) and
`a[β^R] = a^R` (`continuumPotential_periodise`).

* `tsum_probePotential_cubeAverage_eq`: [QED3] eq:response-periodic-probe (L15883) — the printed
  sampled periodic probe `A_{η,ν}(c) = ∑_z a^0_{η,ν}(ηc + ηe_ν/2 + Rz)`, with
  `a^0_{η,ν} = -∑_{μ≠ν} δ_{η,μ} J_η β_{μν}` (eq:response-lattice-probe, L15877), is the cube
  average of the mesh potential of `β^R` at the bond midpoint;
* `torusProbeSource_periodise_link`: hence the torus probe source of `β^R` is `√η A_{η,ν}` — the
  charge convention `â = √η A_η` of L15893;
* `abs_continuumPotential_sub_le`: `a = d^*β` is `6B`-Lipschitz (sup norm) if the second partial
  derivatives of `β` are bounded by `B`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), §`subsec:response-conventions` (L15866–15893) and
  proof of `prop:response-fourth` (L16010–16012).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory CubicalCochain
open scoped ContDiff

namespace AbelianGauge

variable {R : ℝ}

/-! ### The probe objects commute with the periodization -/

theorem periodise_add_vec (R : ℝ) (g : ProbeSpace → ℝ) (y v : ProbeSpace) :
    periodise R g (y + v) = ∑' n : Fin 3 → ℤ, g ((fun i ↦ y i + R * n i) + v) := by
  unfold periodise
  congr 1
  funext n
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

theorem summable_periodise_add_vec (hR : 0 < R) {g : ProbeSpace → ℝ} (hg : HasCompactSupport g)
    (y v : ProbeSpace) : Summable fun n : Fin 3 → ℤ ↦ g ((fun i ↦ y i + R * n i) + v) := by
  convert summable_periodise_of_hasCompactSupport hR hg (y + v) using 3 with n
  funext i
  simp only [Pi.add_apply]
  ring

/-- **The centred difference commutes with the periodization.** -/
theorem centeredDiff_periodise (hR : 0 < R) {g : ProbeSpace → ℝ} (hg : HasCompactSupport g)
    (η : ℝ) (μ : Fin 3) (y : ProbeSpace) :
    centeredDiff η μ (periodise R g) y = periodise R (centeredDiff η μ g) y := by
  rw [centeredDiff, sub_eq_add_neg y, periodise_add_vec, periodise_add_vec,
    ← (summable_periodise_add_vec hR hg y _).tsum_sub (summable_periodise_add_vec hR hg y _),
    ← tsum_div_const]
  unfold periodise
  simp only [centeredDiff, sub_eq_add_neg]

/-- **The partial derivative commutes with the periodization.** -/
theorem partialDeriv_periodise (hR : 0 < R) {g : ProbeSpace → ℝ} (hgd : Differentiable ℝ g)
    (hg : HasCompactSupport g) (i : Fin 3) :
    partialDeriv i (periodise R g) = periodise R (partialDeriv i g) := by
  funext y
  exact fderiv_periodise_apply hR hgd hg y (unitVec i)

/-- **The cube average commutes with the periodization.** -/
theorem cubeAverage_periodise (hR : 0 < R) {g : ProbeSpace → ℝ} (hgc : Continuous g)
    (hg : HasCompactSupport g) (η : ℝ) (y : ProbeSpace) :
    cubeAverage η (periodise R g) y = periodise R (cubeAverage η g) y := by
  obtain ⟨S, hS⟩ := exists_finset_apply_add_eq_zero hR hg (‖y‖ + |η|)
  have hz : ∀ z ∈ meshCube η, ‖y + z‖ ≤ ‖y‖ + |η| := fun z hz ↦ by
    have hz' : ‖z‖ ≤ |η| := (pi_norm_le_iff_of_nonneg (abs_nonneg η)).2 fun i ↦ by
      have h := hz i (Set.mem_univ i)
      rw [Real.norm_eq_abs]
      refine (abs_le.2 ⟨h.1, h.2⟩).trans ?_
      cases abs_cases η <;> linarith
    linarith [norm_add_le y z]
  have e : ∀ n : Fin 3 → ℤ, ∀ z : ProbeSpace,
      g (fun i ↦ (y + z) i + R * n i) = g ((fun i ↦ y i + R * n i) + z) := fun n z ↦ by
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring
  have hmeas : MeasurableSet (meshCube η) := (isCompact_meshCube η).isClosed.measurableSet
  have hL : cubeAverage η (periodise R g) y =
      (η ^ 3)⁻¹ * ∑ n ∈ S, ∫ z in meshCube η, g ((fun i ↦ y i + R * n i) + z) := by
    rw [cubeAverage, ← integral_finsetSum (f := fun n z ↦ g ((fun i ↦ y i + R * n i) + z)) S
      fun n _ ↦ integrableOn_meshCube hgc η _]
    congr 1
    refine setIntegral_congr_fun hmeas fun z hzc ↦ ?_
    rw [periodise_eq_sum hS (hz z hzc)]
    exact Finset.sum_congr rfl fun n _ ↦ e n z
  rw [hL, periodise, tsum_eq_sum (s := S) fun n hn ↦ ?_, Finset.mul_sum]
  · rfl
  · change cubeAverage η g (fun i ↦ y i + R * n i) = 0
    rw [cubeAverage, setIntegral_eq_zero_of_forall_eq_zero fun z hzc ↦ ?_, mul_zero]
    rw [← e]
    exact hS _ (hz z hzc) n hn

theorem neg_sum_periodise (hR : 0 < R) {s : Finset (Fin 3)} {g : Fin 3 → ProbeSpace → ℝ}
    (hg : ∀ μ ∈ s, HasCompactSupport (g μ)) (y : ProbeSpace) :
    -∑ μ ∈ s, periodise R (g μ) y = periodise R (fun w ↦ -∑ μ ∈ s, g μ w) y := by
  unfold periodise
  rw [tsum_neg, Summable.tsum_finsetSum fun μ hμ ↦
    summable_periodise_of_hasCompactSupport hR (hg μ hμ) y]

/-- **The mesh potential of `β^R` is the periodization of the mesh potential.** -/
theorem probePotential_periodise (hR : 0 < R) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, HasCompactSupport (β μ ν)) (η : ℝ) (ν : Fin 3) :
    probePotential η (fun μ ν ↦ periodise R (β μ ν)) ν = periodise R (probePotential η β ν) := by
  funext y
  simp only [probePotential, centeredDiff_periodise hR (hβ _ _)]
  exact neg_sum_periodise hR (fun μ _ ↦ hasCompactSupport_centeredDiff (hβ μ ν) η μ) y

/-- **The continuum potential of `β^R` is the periodization `a^R` of `a = d^*β`.** -/
theorem continuumPotential_periodise (hR : 0 < R) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (ν : Fin 3) :
    continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν =
      periodise R (continuumPotential β ν) := by
  funext y
  simp only [continuumPotential,
    partialDeriv_periodise hR ((hβ _ _).1.differentiable (by simp)) (hβ _ _).2]
  exact neg_sum_periodise hR (fun μ _ ↦ hasCompactSupport_partialDeriv (hβ μ ν).2 μ) y

/-! ### The periodized two-form -/

/-- **`β^R` is periodic for the torus** `(ℤ/n)³` of spacing `η` with `ηn = R`. -/
theorem isTorusPeriodic_periodise {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {n : ℕ} {η : ℝ}
    (hηn : η * n = R) : IsTorusPeriodic (m := fun _ ↦ n) η fun μ ν ↦ periodise R (β μ ν) := by
  intro μ ν y z
  dsimp only
  rw [← periodise_add R (β μ ν) y z]
  congr 1
  funext i
  simp only [Pi.add_apply, latticePoint, periodVec, Int.cast_mul, Int.cast_natCast, ← hηn]
  ring

/-- **`β^R` has bounded second partial derivatives.** -/
theorem exists_abs_partialDeriv_partialDeriv_periodise_le (hR : 0 < R)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    ∃ B, ∀ a b μ ν y, |partialDeriv a (partialDeriv b (periodise R (β μ ν))) y| ≤ B := by
  have hk : ∀ k : Fin 3 × Fin 3 × Fin 3 × Fin 3, ∃ C, ∀ y,
      |partialDeriv k.1 (partialDeriv k.2.1 (periodise R (β k.2.2.1 k.2.2.2))) y| ≤ C :=
    fun k ↦ by
      have h1 := contDiff_hasCompactSupport_partialDeriv k.2.1 _ (hβ k.2.2.1 k.2.2.2)
      have h2 := contDiff_hasCompactSupport_partialDeriv k.1 _ h1
      rw [partialDeriv_periodise hR ((hβ _ _).1.differentiable (by simp)) (hβ _ _).2,
        partialDeriv_periodise hR (h1.1.differentiable (by simp)) h1.2]
      exact exists_abs_periodise_le hR h2.1.continuous h2.2
  choose C hC using hk
  exact ⟨∑ k, C k, fun a b μ ν y ↦ (hC (a, b, μ, ν) y).trans (Finset.single_le_sum (f := C)
    (fun k _ ↦ (abs_nonneg _).trans (hC k 0)) (Finset.mem_univ _))⟩

/-! ### The printed sampled periodic probe -/

/-- `a^0_{η,ν} = -∑_{μ≠ν} δ_{η,μ} J_η β_{μν}` is `J_η a'_{η,ν}`: the cube average commutes with
the centred differences. -/
theorem probePotential_cubeAverage {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) (η : ℝ) (ν : Fin 3) :
    probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν =
      cubeAverage η (probePotential η β ν) := by
  funext y
  have h1 : probePotential η β ν =
      fun w ↦ -∑ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (β μ ν) w := rfl
  rw [h1, cubeAverage_neg, cubeAverage_sum _ (fun μ _ ↦ continuous_centeredDiff η μ (hβ μ ν)) η y]
  simp only [probePotential, cubeAverage_centeredDiff (hβ _ _)]

/-- **The printed sampled periodic probe** ([QED3] eq:response-lattice-probe,
eq:response-periodic-probe, L15877–15885): `∑_z a^0_{η,ν}(y + Rz) = (J_η a'_{η,ν}[β^R])(y)`,
`a^0_{η,ν} = -∑_{μ≠ν} δ_{η,μ} J_η β_{μν}`, for a continuous compactly supported two-form. -/
theorem tsum_probePotential_cubeAverage_eq (hR : 0 < R) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν) ∧ HasCompactSupport (β μ ν)) (η : ℝ) (ν : Fin 3)
    (y : ProbeSpace) :
    ∑' z : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν
        (fun i ↦ y i + R * z i) =
      cubeAverage η (probePotential η (fun μ ν ↦ periodise R (β μ ν)) ν) y := by
  rw [probePotential_periodise hR (fun μ ν ↦ (hβ μ ν).2),
    cubeAverage_periodise hR (continuous_probePotential η (fun μ ν ↦ (hβ μ ν).1) ν)
      (hasCompactSupport_neg_sum _ fun μ _ ↦ hasCompactSupport_centeredDiff (hβ μ ν).2 η μ),
    probePotential_cubeAverage (fun μ ν ↦ (hβ μ ν).1)]
  rfl

/-- **The torus probe source of `β^R` is `√η A_{η,ν}`** ([QED3] L15883 and the charge
convention `â = √η A_η`, L15893): at the link `(c, ν)` of `(ℤ/n)³`,
`â(c, ν) = √η ∑_z a^0_{η,ν}(ηc + ηe_ν/2 + Rz)`, `ηc` the lattice point of the representative
`ZMod.torusLift c`. -/
theorem torusProbeSource_periodise_link (hR : 0 < R) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν) ∧ HasCompactSupport (β μ ν)) {n : ℕ} (η : ℝ)
    (c : Fin 3 → ZMod n) (ν : Fin 3) :
    torusProbeSource (fun _ ↦ n) η (fun μ ν ↦ periodise R (β μ ν))
        (CubicalCell.linkEquiv (c, ν)) =
      √η * ∑' z : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν
        (fun i ↦ (latticePoint η (ZMod.torusLift c) + (η / 2) • unitVec ν) i + R * z i) := by
  rw [tsum_probePotential_cubeAverage_eq hR hβ]
  exact probeSource_link η _ (ZMod.torusLift c) ν

/-! ### The continuum potential is Lipschitz -/

/-- **`a = d^*β` is `6B`-Lipschitz** (sup norm) if the second partial derivatives of `β` are
bounded by `B`: the mesh potentials `a'_η` are `6B`-Lipschitz and `Bη`-close to `a`. -/
theorem abs_continuumPotential_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {B : ℝ}
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (ν : Fin 3)
    (w y : ProbeSpace) :
    |continuumPotential β ν w - continuumPotential β ν y| ≤ 6 * B * ‖w - y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hb : 0 < 2 * |B| + 1 := by positivity
  set η := ε / (2 * |B| + 1) with hη_def
  have hη : 0 < η := div_pos hε hb
  have h1 := abs_probePotential_sub_continuumPotential_le hβ hη hB ν w
  have h2 := abs_probePotential_sub_continuumPotential_le hβ hη hB ν y
  have h3 := abs_probePotential_sub_le hβ hη hB ν w y
  have h4 : 2 * (B * η) ≤ ε := by
    have : 2 * |B| * η ≤ ε := by
      rw [hη_def, mul_div_assoc', div_le_iff₀ hb]
      nlinarith [abs_nonneg B]
    nlinarith [le_abs_self B]
  calc |continuumPotential β ν w - continuumPotential β ν y|
      = |(continuumPotential β ν w - probePotential η β ν w) +
          (probePotential η β ν w - probePotential η β ν y) +
          (probePotential η β ν y - continuumPotential β ν y)| := by congr 1; ring
    _ ≤ |continuumPotential β ν w - probePotential η β ν w| +
          |probePotential η β ν w - probePotential η β ν y| +
          |probePotential η β ν y - continuumPotential β ν y| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ B * η + 6 * B * ‖w - y‖ + B * η := by
        rw [abs_sub_comm (continuumPotential β ν w)]
        exact add_le_add (add_le_add h1 h3) h2
    _ ≤ 6 * B * ‖w - y‖ + ε := by linarith

end AbelianGauge
