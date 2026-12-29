/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistAnalytic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMeanSL
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuitySpecialUnitary

/-!
# The real restriction of the complex barycentric average

On a volume independent curvature window the carrier's barycentric average agrees with
the existing complex branch. The statement includes every matrix rank and dimension.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

section Unitary

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]
  {L : ℕ}

/-- At small curvature the real barycentric average is the restriction of the complex
average, with every tolerance and curvature window chosen before the torus size. -/
theorem eventually_coe_torusBarycentricBlockAverageMap_eq_complexBlockAverage :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) → ∀ c,
          (torusBarycentricBlockAverageMap r ε L N U c : A) =
            (complexBlockAverage L N (Unitary.toUnits ∘ U) c : A) := by
  have hm := eventually_eventually_all_finset (blockOffsets L : Finset (ι → ℤ))
    fun m _ ↦ eventually_unitaryExpBarycenter_eq_lieExpMean_top
      (A := A) (ι := contourFamily m)
  filter_upwards [hm] with r hr
  filter_upwards [hr, self_mem_nhdsWithin] with ε hmean hε
  let K : ℝ := (Fintype.card ι * L : ℕ)
  let C : ℝ := ((Fintype.card ι + 1) * L : ℕ) ^ 2
  have hK : 0 ≤ K := by positivity
  have hdiam : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K ^ 2 * δ < min ε (1 / 40) := by
    have hc : Continuous (fun t : ℝ ↦ K ^ 2 * t) := by fun_prop
    have h := (hc.tendsto 0).eventually
      (gt_mem_nhds (a := min ε (1 / 40)) (by simp only [mul_zero]; exact lt_min hε (by norm_num)))
    exact h.filter_mono nhdsWithin_le_nhds
  have hloop : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.exp (4 * (K ^ 2 * δ)) - 1 + C * δ < 1 / 4 := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (4 * (K ^ 2 * t)) - 1 + C * t) := by fun_prop
    have h := (hc.tendsto 0).eventually (gt_mem_nhds (a := (1 / 4 : ℝ)) (by norm_num))
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hdiam, hloop, self_mem_nhdsWithin] with δ hd hl hδ N _ U hU c
  let e : ι → (ι → ZMod (L * N)) := (Pi.single · 1)
  have hcmean (m : ι → ℤ) (hm : m ∈ blockOffsets L) (y : ι → ZMod (L * N)) :
      (contourBarycenter r ε e U y m : A) =
        complexContourMean e (Unitary.toUnits ∘ U) y m := by
    change (contourBarycenter r ε e U y m : A) =
      complexContourMean e (fun l ↦ Unitary.toUnits (U l)) y m
    rw [complexContourMean_toUnits]
    apply hmean m hm
    intro Γ Γ'
    exact (norm_pathHolonomy_sub_le_of_mem_contourFamily hU hδ.le hm Γ.2 Γ'.2 y).trans_lt
      (hd.trans_le (min_le_left _ _))
  have hP (y : ι → ZMod (L * N)) (w : List (ι × Bool)) :
      pathHolonomy e (Unitary.toUnits ∘ U) y w = Unitary.toUnits (pathHolonomy e U y w) :=
    (map_pathHolonomy U (Unitary.toUnits : unitary A →* Aˣ) y w).symm
  have hi (u : unitary A) : Ring.inverse (u : A) = ((u⁻¹ : unitary A) : A) := by
    rw [← Unitary.val_toUnits_apply u, Ring.inverse_unit]
    exact Unitary.val_inv_toUnits_apply u
  have heq (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      complexBlockLoop e L (Unitary.toUnits ∘ U) (torusBlockCenter L N c.site) c.dir m =
        (barycentricBlockLoop r ε e L U (torusBlockCenter L N c.site) c.dir m : A) := by
    simp only [complexBlockLoop, ← hcmean m hm, hP, Unitary.val_toUnits_apply,
      Unitary.val_inv_toUnits_apply, hi, barycentricBlockLoop, Submonoid.coe_mul]
  have hnorm (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖(barycentricBlockLoop r ε e L U (torusBlockCenter L N c.site) c.dir m : A) - 1‖ ≤
        2 / 5 := by
    have h := norm_complexBlockLoop_twistedField_sub_one_le e U 0 hδ.le
      (le_refl 0) hU (fun _ ↦ by simp) (hd.trans_le (min_le_right _ _)).le
      (d := K ^ 2 * δ) (ρ := 0) (by simp [K]) hm (torusBlockCenter L N c.site) c.dir
    simp only [twistedField_zero, mul_zero, add_zero, heq m hm] at h
    exact (h.trans_lt hl).le.trans (by norm_num)
  simp only [torusBarycentricBlockAverageMap, barycentricBlockAverage, Submonoid.coe_mul,
    selfAdjoint.expUnitary_coe, complexBlockAverage, Units.val_mul, coe_expUnit]
  rw [hP _ _, Unitary.val_toUnits_apply]
  congr 2
  simp only [barycentricBlockAverageGenerator, neg_I_smul_cfc_log_coe_unitary, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [heq m hm, Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint (hnorm m hm),
    smul_comm]

end Unitary

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

/-- On a sufficiently small curvature window inside branch (a), the actual extended map
is the restriction of the complex barycentric average, in every rank and on every torus. -/
theorem eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_eq_complexBlockAverage :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
            ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ κ) → ∀ c,
            (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c : Matrix n n ℂ) =
              (complexBlockAverage L N (Unitary.toUnits ∘ toUnitaryField U) c : Matrix n n ℂ) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ fun _ _ ↦
      Eventually.of_forall fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _
  filter_upwards [eventually_coe_torusBarycentricBlockAverageMap_eq_complexBlockAverage
    (A := Matrix n n ℂ) (ι := ι) (L := L),
    eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_uniform
      (ι := ι) (n := n) (L := L)] with r hreal hsu
  filter_upwards [hreal, hsu] with ε hreal hsu ω hω
  obtain ⟨δ, hsu, hδ⟩ := (hsu.and self_mem_nhdsWithin).exists
  filter_upwards [hreal, Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hω]
    with κ hreal hκδ hκω N _ U hU c
  rw [torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le hκω.2 hU]
  have hUs : toUnitaryField U ∈ smallPlaquetteSet (A := Matrix n n ℂ)
      (Pi.single · (1 : ZMod (L * N))) δ := fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact (hU p).trans_lt hκδ.2
  have h₁ := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ)) (hsu N U hUs c)
  exact h₁.trans (hreal N (toUnitaryField U) (fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]; exact hU p) c)

end SpecialUnitary

end LatticeGauge
