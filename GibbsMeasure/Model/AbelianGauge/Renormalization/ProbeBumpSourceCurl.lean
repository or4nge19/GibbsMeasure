/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopComposition

/-!
# The probe source of the bump two-form is not a pure gauge

The lattice curl of the covering probe source `â = probeSource η β` (QED3.tex 31a47c5
l.17155–17159, `d â = (f^η)_{[η]}`) of the bump two-form of
`exists_smoothForm_periodizedSource_ne_zero` (`β_{01} = φ`, a smooth bump at
`z = η e_1/2 + η e_0/2` with radii `η/8` and `η/4`, the other components `0`), DISPLAYED: at the
plaquette `(0; 1, 2)` the curl equals the source at the link `(0, e_1)`, which is not zero. So the
source is not a pure gauge on the covering lattice.

* `coboundary_probeSource_bumpForm_eq_and_ne_zero`: for every `η > 0`.
* `coboundary_probeSource_bumpForm_eq_and_ne_zero_at_datum`: at `η = 1/25`.

## References

* QED3.tex 31a47c5: l.17128–17129, l.17155–17159.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **The probe source of the displayed bump two-form has a non-zero lattice curl** (QED3.tex
31a47c5 l.17128–17129, `β` real and non-zero, and the source `â` of l.17155–17159). SAID FIRST,
THE KERNEL TEST: the curl `d â` is the gauge-invariant part of `â`; a non-zero value at one
plaquette shows that `â` is not a pure gauge, on the covering lattice `ℤ³`. NOT shown: the curl
of the periodized source on the torus, of its lattice translate or of its wall copies (the placed
probe); that the free ratio `N₀(t)` differs from `1`. The two-form is DISPLAYED (`β_{01} = φ`, the
other components `0`, `φ` the smooth bump at `z = η e_1/2 + η e_0/2` with radii `η/8`, `η/4`);
the source named by choice in a datum built on `exists_smoothForm_periodizedSource_ne_zero` is not
covered, since the clauses of that statement do not determine its curl. STATEMENT: for `η > 0`,
`(d â)(0; 1, 2) = â(0, e_1)` and `â(0, e_1) ≠ 0`. -/
theorem coboundary_probeSource_bumpForm_eq_and_ne_zero {η : ℝ} (hη : 0 < η) :
    let z : ProbeSpace := latticePoint η 0 + (η / 2) • unitVec 1 + (η / 2) • unitVec 0
    let φ : ContDiffBump z := ⟨η / 8, η / 4, by linarith, by linarith⟩
    let g : Fin 3 → Fin 3 → ProbeSpace → ℝ := fun μ ν y ↦ if μ = 0 ∧ ν = 1 then φ y else 0
    coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1 (probeSource η g)
        (CubicalCell.plaquetteEquiv ((0 : ProbeLattice), ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩)) =
      probeSource η g (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) ∧
    probeSource η g (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) ≠ 0 := by
  intro z φ g
  have hz : z = latticePoint η 0 + (η / 2) • unitVec 1 + (η / 2) • unitVec 0 := rfl
  have hφr : φ.rOut = η / 4 := rfl
  have hφs : ∀ y, φ y ≠ 0 → ‖y - z‖ < η / 4 := fun y hy ↦ by
    have hm : y ∈ Function.support φ := hy
    rwa [φ.support_eq, Metric.mem_ball, dist_eq_norm, hφr] at hm
  have hg01 : g 0 1 = φ := funext fun y ↦ by simp [g]
  have hg21 : g 2 1 = fun _ ↦ 0 := funext fun y ↦ by simp [g]
  have hg02 : g 0 2 = fun _ ↦ 0 := funext fun y ↦ by simp [g]
  have hg12 : g 1 2 = fun _ ↦ 0 := funext fun y ↦ by simp [g]
  have hpot1 : probePotential η g 1 = fun y ↦ -centeredDiff η 0 φ y := by
    funext y
    simp [probePotential, Finset.sum_filter, Fin.sum_univ_three, hg01, hg21, centeredDiff]
  have hpot2 : probePotential η g 2 = fun _ ↦ 0 := by
    funext y
    simp [probePotential, Finset.sum_filter, Fin.sum_univ_three, hg02, hg12, centeredDiff]
  have hz2 : z 2 = 0 := by simp [hz, latticePoint, unitVec]
  have hfar : ∀ y : ProbeSpace, y 2 = η → cubeAverage η φ y = 0 := by
    intro y hy
    unfold cubeAverage
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun w hw ↦ ?_), mul_zero]
    by_contra h0
    have h1 := hφs _ h0
    have h2 := (norm_le_pi_norm (y + w - z) 2).trans h1.le
    have hc : (y + w - z) 2 = η + w 2 := by
      change y 2 + w 2 - z 2 = η + w 2
      rw [hy, hz2]
      ring
    rw [hc, Real.norm_eq_abs] at h2
    have hw2 := (Set.mem_univ_pi.1 hw) 2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    linarith [hw2.1]
  have h2 : ∀ x : ProbeLattice, probeSource η g (CubicalCell.linkEquiv (x, (2 : Fin 3))) = 0 := by
    intro x
    rw [probeSource_link, hpot2]
    simp [cubeAverage]
  have h21 : ∀ x : ProbeLattice, x 2 = 1 →
      probeSource η g (CubicalCell.linkEquiv (x, (1 : Fin 3))) = 0 := by
    intro x hx
    rw [probeSource_link, hpot1, cubeAverage_neg, cubeAverage_centeredDiff φ.continuous,
      centeredDiff]
    have e1 := hfar (latticePoint η x + (η / 2) • unitVec 1 + (η / 2) • unitVec 0)
      (by simp [latticePoint, unitVec, hx])
    have e2 := hfar (latticePoint η x + (η / 2) • unitVec 1 - (η / 2) • unitVec 0)
      (by simp [latticePoint, unitVec, hx])
    rw [e1, e2]
    simp
  have hJz : 0 < cubeAverage η φ z := by
    have hzero : ∀ w, w ∉ meshCube η → φ (z + w) = 0 := by
      intro w hw
      by_contra h0
      have h1 := hφs _ h0
      rw [add_sub_cancel_left] at h1
      refine hw (Set.mem_univ_pi.2 fun i ↦ ?_)
      have h2 := (norm_le_pi_norm w i).trans h1.le
      rw [Real.norm_eq_abs] at h2
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      constructor <;> linarith
    unfold cubeAverage
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      MeasureTheory.integral_add_left_eq_self (⇑φ) z]
    exact mul_pos (inv_pos.2 (pow_pos hη 3)) φ.integral_pos
  have hJ0 : cubeAverage η φ (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0) =
      0 := by
    unfold cubeAverage
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun w hw ↦ ?_), mul_zero]
    by_contra h0
    have h1 := hφs _ h0
    have h2 := (norm_le_pi_norm
      (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0 + w - z) 0).trans h1.le
    have hc : (latticePoint η 0 + (η / 2) • unitVec 1 - (η / 2) • unitVec 0 + w - z) 0 =
        w 0 - η := by
      rw [hz]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVec,
        Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      ring
    rw [hc, Real.norm_eq_abs] at h2
    have hw0 := (Set.mem_univ_pi.1 hw) 0
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    linarith [hw0.2]
  have hne : probeSource η g (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) ≠ 0 := by
    rw [probeSource_link, hpot1, cubeAverage_neg, cubeAverage_centeredDiff φ.continuous,
      centeredDiff, ← hz, hJ0, sub_zero]
    exact mul_ne_zero (Real.sqrt_pos.2 hη).ne' (neg_ne_zero.2 (div_ne_zero hJz.ne' hη.ne'))
  have hc := coboundary_one_apply (e := fun i ↦ (Pi.single i 1 : ProbeLattice)) (probeSource η g)
    (0 : ProbeLattice) (show (1 : Fin 3) < 2 by decide)
  simp only [zero_add] at hc
  refine ⟨?_, hne⟩
  linarith [hc, h2 0, h2 (Pi.single 1 1), h21 (Pi.single 2 1) (by simp)]

/-- **The probe source of the displayed bump two-form has a non-zero lattice curl, at `η = 1/25`**
(the mesh of the datum of `analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_at_datum`): the
case `η = 1/25` of `coboundary_probeSource_bumpForm_eq_and_ne_zero`, every component displayed.
SAID FIRST: as that statement (covering lattice; not the placed periodized source; not the
source named by choice in that datum; `N₀(t) ≠ 1` not shown). -/
theorem coboundary_probeSource_bumpForm_eq_and_ne_zero_at_datum :
    let z : ProbeSpace :=
      latticePoint (1 / 25) 0 + (1 / 25 / 2 : ℝ) • unitVec 1 + (1 / 25 / 2 : ℝ) • unitVec 0
    let φ : ContDiffBump z := ⟨1 / 25 / 8, 1 / 25 / 4, by norm_num, by norm_num⟩
    let g : Fin 3 → Fin 3 → ProbeSpace → ℝ := fun μ ν y ↦ if μ = 0 ∧ ν = 1 then φ y else 0
    coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1 (probeSource (1 / 25) g)
        (CubicalCell.plaquetteEquiv ((0 : ProbeLattice), ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩)) =
      probeSource (1 / 25) g (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) ∧
    probeSource (1 / 25) g (CubicalCell.linkEquiv ((0 : ProbeLattice), (1 : Fin 3))) ≠ 0 :=
  coboundary_probeSource_bumpForm_eq_and_ne_zero (η := 1 / 25) (by norm_num)

end AbelianGauge
