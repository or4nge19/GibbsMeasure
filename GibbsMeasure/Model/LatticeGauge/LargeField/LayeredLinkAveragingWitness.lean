/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapWitness

/-!
# T2 with differentiability, and T2, `hC′`, (73) at two populated levels

Review RV103 (findings 6, 7; Ruling 12 E6), at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background forms are owed (T2′).

* `isLayeredLinkAveraging_towerStepUnits_and_differentiableAt` — **T2 with the differentiability
  of the rows exported**: the predicate `IsLayeredLinkAveraging` alone is satisfied by affine and by
  nowhere-differentiable families (their `fderiv` is `0`); for the composite of any normalised step
  with the one-step bundle, every retained row is differentiable at every field of the same ball on
  which (72) holds (the same constants as `isLayeredLinkAveraging_towerStepUnits`, by the same
  proof: the per-row lemmas `IsStepChart.exists_towerStepChart_cone` and
  `exists_towerStepUnits_last`).
* `isLayeredLinkAveraging_structureNewCoordC_two_levels`,
  `exists_norm_fderiv_sub_structureNewCoordC_apply_le_two_levels`,
  `exists_norm_fderiv_towerFlatLinearizingMap_single_le_two_levels` — **the (0.4) instances at a
  domain sequence with two populated levels** under the guard `2 (R + 1) ≤ L N`
  (`towerFlatLinearizingMap_spec_hypotheses_two_levels`: depth `1`, sites of layers `0` and `1`,
  retained rows of both levels nonempty, a complete axial order), where the `_univ` witnesses are
  unlayered (every site of layer `K`). The separation of that sequence is vacuous (depth `1`), so
  every `ϱ` is allowed; a sequence with a non-vacuous separation at `ϱ ≥ ϱ₀` is not compiled.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **T2 with the differentiability of the rows** (RV103 finding 6, Ruling 12 E6 (a)): the
constants of `isLayeredLinkAveraging_towerStepUnits` (`ρ`, `C = C₃ L`, `ϱ₀ = (d (d + 3) + 2) L`,
chosen before `M₀`, the step, the volume, the depth and the domain sequence), and on the same ball
every retained row `z ↦ -i log towerStepUnits S (exp (i z)) j c` is differentiable, so the
derivatives in (72) are genuine. At the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed (T2′). -/
theorem isLayeredLinkAveraging_towerStepUnits_and_differentiableAt (hL : 2 ≤ L) {r B : ℝ}
    (hr : 0 < r)
    (hB : 0 ≤ B) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
            (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) ρ C ∧
        ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ, ∀ (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j), DifferentiableAt ℂ
            (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) z := by
  obtain ⟨ρlog, hρlog0, hlog'⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y :=
    fun y hy ↦ hlog' y (mem_ball_zero_iff.2 hy)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ((L : ℝ) ^ Fintype.card ι)⁻¹ * L := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * K₂ * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hK₂0) (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ,
      ρT = min (min (r / 8) (1 / (4 * K₂ + 1))) (min (1 / (C₃ + 1)) ρlog) := ⟨_, rfl⟩
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (by linarith) (one_div_pos.2 (by linarith)))
      (lt_min (one_div_pos.2 (by linarith)) hρlog0)
  have hρT1 : ρT ≤ r / 8 := by
    rw [hρT]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hρT2 : 4 * K₂ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (4 * K₂ + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 4 * K₂ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT3 : C₃ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (C₃ + 1) := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ C₃ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT4 : ρT ≤ ρlog := by
    rw [hρT]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρT, hρT0, C₃ * L, mul_nonneg hC₃0 hL0.le,
    ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L,
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN ↦ ?_⟩
  have hrow : ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
      ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j'), DifferentiableAt ℂ
        (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j' c' : A))) z₀ := by
    intro z₀ hz₀ j' c'
    rcases Nat.lt_or_ge (j' : ℕ) K with hj' | hj'
    · obtain ⟨ψ, h1, -⟩ := hS.exists_towerStepChart_cone hL hN hΩ hϱ hK₂ hρ hC₃ hρT0 hρT1
        hρT2 hρT3 hj' c' (mem_retainedBonds.1 c'.2).1
      exact (h1 z₀ hz₀).2.congr_of_eventuallyEq (h1 z₀ hz₀).1
    · have hjK : j' = Fin.last K := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 j'.2) hj')
      subst hjK
      obtain ⟨ψ, h1, -⟩ := exists_towerStepUnits_last S Ω hlog c'.1
      exact (h1 z₀ (hz₀.trans_le hρT4)).2.congr_of_eventuallyEq (h1 z₀ (hz₀.trans_le hρT4)).1
  refine ⟨?_, fun z hz j c ↦ hrow z (mem_ball_zero_iff.1 hz) j c⟩
  unfold IsLayeredLinkAveraging
  intro z hz j c l u
  have hz' : ‖z‖ < ρT := mem_ball_zero_iff.1 hz
  have h0 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  have hcomp : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j'),
      ∃ ψ : ScaledSup (layerCurlScaling A L K N Ω) → A,
        (∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
          (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j' c' : A)))
              =ᶠ[𝓝 z₀] ψ ∧ DifferentiableAt ℂ ψ z₀) ∧
        ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
          ‖fderiv ℂ ψ z₀ (ScaledSup.ofFun _ (Pi.single l u)) -
              fderiv ℂ ψ 0 (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
            C₃ * L * ‖z₀‖ * ((L : ℝ) ^ (K - (j' : ℕ)) /
              (L : ℝ) ^ ((K - (j' : ℕ)) * Fintype.card ι)) * ‖u‖ := by
    intro j' c'
    rcases Nat.lt_or_ge (j' : ℕ) K with hj' | hj'
    · obtain ⟨ψ, h1, h2⟩ := hS.exists_towerStepChart_cone hL hN hΩ hϱ hK₂ hρ hC₃ hρT0 hρT1
        hρT2 hρT3 hj' c' (mem_retainedBonds.1 c'.2).1
      exact ⟨ψ, h1, fun z₀ hz₀ ↦ h2 z₀ hz₀ l u⟩
    · have hjK : j' = Fin.last K := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 j'.2) hj')
      subst hjK
      obtain ⟨ψ, h1, h2⟩ := exists_towerStepUnits_last S Ω hlog c'.1
      refine ⟨ψ, fun z₀ hz₀ ↦ h1 z₀ (hz₀.trans_le hρT4), fun z₀ _ ↦ ?_⟩
      rw [h2 z₀, sub_self, norm_zero]
      have hτ : 0 ≤ (L : ℝ) ^ (K - ((Fin.last K : Fin (K + 1)) : ℕ)) /
          (L : ℝ) ^ ((K - ((Fin.last K : Fin (K + 1)) : ℕ)) * Fintype.card ι) := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₃0 hL0.le) (norm_nonneg _)) hτ)
        (norm_nonneg _)
  have hdiff (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT)
      (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j') :
      DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j' c' : A))) z₀ := by
    obtain ⟨ψ, h1, -⟩ := hcomp j' c'
    exact (h1 z₀ hz₀).2.congr_of_eventuallyEq (h1 z₀ hz₀).1
  obtain ⟨ψ, hψ1, hψ2⟩ := hcomp j c
  rw [fderiv_apply_apply_of_differentiableAt (hdiff z hz'),
    fderiv_apply_apply_of_differentiableAt (hdiff 0 h0), (hψ1 z hz').1.fderiv_eq,
    (hψ1 0 h0).1.fderiv_eq]
  exact hψ2 z hz'

/-- **T2 at (0.4) at two populated levels** (RV103 finding 7, Ruling 12 E6 (b)): the constants of
`isLayeredLinkAveraging_structureNewCoordC` and a domain sequence of depth `1` under the guard
`2 (R + 1) ≤ L N` with sites of both layers `0` and `1` and nonempty retained rows of both levels,
at which the rows satisfy (72). At the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed (T2′). -/
theorem isLayeredLinkAveraging_structureNewCoordC_two_levels [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
      ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
        IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
        (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
        (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (retainedBonds L N 1 Ω) (ScaledSup.toFun Z)) ρ C := by
  obtain ⟨ρ, hρ, C, hC, ϱ₀, H⟩ := isLayeredLinkAveraging_structureNewCoordC (ι := ι) (A := A) hL
  obtain ⟨N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, -⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_two_levels (ι := ι) (by omega : 1 ≤ L) ϱ₀
  exact ⟨ρ, hρ, C, hC, ϱ₀, N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, H ϱ₀ le_rfl N 1 1 Ω hΩ hNg⟩

/-- **`hC′` at (0.4) at two populated levels** (Ruling 12 E6 (b) for
`exists_norm_fderiv_sub_structureNewCoordC_apply_le`): the kernel bound of the derivative of the
nonlinear part in layered units at a domain sequence of depth `1` with both levels populated. At
the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_two_levels [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
      ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
        IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
        (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
        (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
        ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L 1 N Ω)) ρ,
        ∀ (w : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) (j : Fin (1 + 1))
          (c : retainedBonds L N 1 Ω j),
          ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (retainedBonds L N 1 Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (retainedBonds L N 1 Ω) (ScaledSup.toFun Z)) 0)
              (ScaledSup.ofFun _ fun l ↦
                (((Multiscale.layerScale L 1 Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
            2 * Fintype.card ι * L * C * ‖z‖ *
              ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
                  (towerIndex L N 1 j l.site = c.1.site ∨
                    towerIndex L N 1 j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N 1 j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N 1 j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
                (2 * Fintype.card ι * (L : ℝ) ^ ((1 - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
                ‖w l‖ := by
  obtain ⟨ρ, hρ, C, hC, ϱ₀, H⟩ :=
    exists_norm_fderiv_sub_structureNewCoordC_apply_le (ι := ι) (A := A) hL
  obtain ⟨N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, -⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_two_levels (ι := ι) (by omega : 1 ≤ L) ϱ₀
  exact ⟨ρ, hρ, C, hC, ϱ₀, N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, H ϱ₀ le_rfl N 1 1 Ω hΩ hNg⟩

/-- **CMP 102b (73) at (0.4) at two populated levels with the rate `δ₀ / 4`, WEAKER than the
print's `½ δ₀`** (the print's rate:
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_two_levels`; Ruling 12 E6 (b) for
`exists_norm_fderiv_towerFlatLinearizingMap_single_le`): the kernel of the derivative of the
linearising map at a domain sequence of depth `1` with both levels populated, a complete axial
order, every `A′` of the ball. At the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_two_levels [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ δ > 0, ∃ ϱ : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
      ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
        IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
        (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
        (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
        ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A) (j : Fin (1 + 1))
          (c : retainedBonds L N 1 Ω j),
          ‖fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site /
              Multiscale.layerScale L 1 Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N 1)) (L : ℝ) 1 Ω
              (if Multiscale.layer 1 Ω (towerCorner L N 1 j c.1.site) = 1 - j then
                towerCorner L N 1 j c.1.site
              else towerCorner L N 1 j c.1.site + (L ^ (1 - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N 1)))
              (Multiscale.layerCorner L 1 Ω l.site))) * ‖u‖ := by
  obtain ⟨a, ha, K₄, hK₄, δ, hδ, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le (ι := ι) (A := A) hL
  obtain ⟨N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_two_levels (ι := ι) (by omega : 1 ≤ L) ϱ₀
  exact ⟨a, ha, K₄, hK₄, δ, hδ, ϱ₀, N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o, ho, ho',
    H ϱ₀ le_rfl N 1 1 Ω hΩ hNg o ho ho'⟩

end LatticeGauge
