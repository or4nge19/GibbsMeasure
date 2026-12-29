/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataNormaliser
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwist
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryPerturbation

/-!
# The correction of a gauge supported at a block centre

A gauge supported at the centre of one three by three block contributes the same
logarithm at its eight other offsets. The one-step correction is exactly eight ninths
of its generator, at an arbitrary background.

## Main results

* `stepNewGauge_gaugeTransform_mulSingle`, `towerNewNormalizer_gaugeTransform_mulSingle`: the
  correction and the depth-one normalizer of the gauge `Pi.mulSingle c g` at the centre `c`.
* `norm_towerNewAverage_gaugeTransform_mul_inv_sub_one_le`: the new averages of a gauge
  transform of the background stay near the averages of the background.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- The normalizer correction of a gauge supported at the centre of the block of `0`, at an
arbitrary background: `(8 / 9) • H` on that block and `0` on the others. -/
theorem stepNewGauge_gaugeTransform_mulSingle (H : selfAdjoint A)
    (hlog : localLog ℂ A (selfAdjoint.expUnitary H : A) = I • (H : A))
    (V₀ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A) (z : Fin 2 → ZMod 3) :
    stepNewGauge contourFamily 3 3 V₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)) V₀) z =
      if z = 0 then (8 / 9 : ℝ) • H else 0 := by
  let g := selfAdjoint.expUnitary H
  have hterm (q : Fin 2 → ℤ) (hq : q ∈ blockOffsets (ι := Fin 2) 3)
      (Γ : List (Fin 2 × Bool)) (hΓ : Γ ∈ contourFamily q) :
      localLog ℂ A ((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Pi.mulSingle (torusBlockCenter 3 3 0) g) V₀) (torusBlockCenter 3 3 z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter 3 3 z) Γ)⁻¹ : unitary A) : A) =
        if z = 0 then (if q = 0 then 0 else I • (H : A)) else 0 := by
    have hend : pathEnd (Pi.single · 1) (torusBlockCenter 3 3 z) Γ =
        torusBlockCenter 3 3 z + fun ν ↦ (q ν : ZMod (3 * 3)) := by
      erw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one]
    have hb := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hq)
    have hroot : torusBlockCenter 3 3 z = torusBlockCenter 3 3 0 ↔ z = 0 := by
      constructor
      · intro he
        have := congrArg (torusBlockIndex 3 3) he
        simpa only [torusBlockIndex_torusBlockCenter] using this
      · rintro rfl; rfl
    have heq : pathEnd (Pi.single · 1) (torusBlockCenter 3 3 z) Γ =
        torusBlockCenter 3 3 0 ↔ z = 0 ∧ q = 0 := by
      constructor
      · intro he
        have hi := congrArg (torusBlockIndex 3 3) he
        have ho := congrArg (torusBlockOffset 3 3) he
        erw [hend, hb.1, torusBlockIndex_torusBlockCenter] at hi
        erw [hend, hb.2, torusBlockOffset_torusBlockCenter] at ho
        exact ⟨hi, ho⟩
      · rintro ⟨rfl, rfl⟩
        erw [hend]
        ext ν
        simp
    by_cases hz : z = 0
    · by_cases hq0 : q = 0
      · obtain ⟨o, _, _, rfl⟩ := mem_contourFamily.1 hΓ
        subst q
        simp only [axialWord_zero, pathHolonomy_nil, inv_one, mul_one,
          OneMemClass.coe_one, (localLog_spec ℂ A).2.1, hz, ↓reduceIte]
      · erw [pathHolonomy_gaugeTransform]
        have hr : (Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary A)
            (torusBlockCenter 3 3 z) = g := by
          erw [Pi.mulSingle_apply, ite_eq_left (hroot.2 hz)]
        have ht : (Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary A)
            (pathEnd (Pi.single · 1) (torusBlockCenter 3 3 z) Γ) = 1 := by
          erw [Pi.mulSingle_apply, ite_eq_right (fun he ↦ hq0 (heq.1 he).2)]
        erw [hr, ht]
        simp only [inv_one, mul_one, mul_inv_cancel_right, hz, hq0, ↓reduceIte]
        exact hlog
    · erw [pathHolonomy_gaugeTransform]
      have hr : (Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary A)
          (torusBlockCenter 3 3 z) = 1 := by
        erw [Pi.mulSingle_apply, ite_eq_right (by simpa only [hroot] using hz)]
      have ht : (Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary A)
          (pathEnd (Pi.single · 1) (torusBlockCenter 3 3 z) Γ) = 1 := by
        erw [Pi.mulSingle_apply,
          ite_eq_right (by simp only [heq, hz, false_and, not_false_eq_true])]
      simp only [hr, ht, inv_one, mul_one, one_mul, mul_inv_cancel, OneMemClass.coe_one,
        (localLog_spec ℂ A).2.1, hz, ↓reduceIte]
  have hav : relativeLogAverage contourFamily 3 (Pi.single · 1) V₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Pi.mulSingle (torusBlockCenter 3 3 0) g) V₀)
      (torusBlockCenter 3 3 z) =
      if z = 0 then (8 / 9 : ℝ) • (I • (H : A)) else 0 := by
    unfold relativeLogAverage contourAverage
    have hin (q : Fin 2 → ℤ) (hq : q ∈ blockOffsets (ι := Fin 2) 3) :
        ∑ Γ ∈ contourFamily q, ((contourFamily q).card : ℝ)⁻¹ •
          localLog ℂ A ((pathHolonomy (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (Pi.mulSingle (torusBlockCenter 3 3 0) g) V₀) (torusBlockCenter 3 3 z) Γ *
            (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter 3 3 z) Γ)⁻¹ : unitary A) : A) =
          if z = 0 then (if q = 0 then 0 else I • (H : A)) else 0 := by
      erw [Finset.sum_congr rfl fun Γ hΓ ↦
        congrArg (fun x : A ↦ ((contourFamily q).card : ℝ)⁻¹ • x) (hterm q hq Γ hΓ)]
      erw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast (Abelian.card_contourFamily_pos q).ne'),
        one_smul]
    erw [Finset.sum_congr rfl fun q hq ↦ congrArg _ (hin q hq)]
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte]
      erw [← Finset.smul_sum]
      have hq0 : (0 : Fin 2 → ℤ) ∈ blockOffsets (ι := Fin 2) 3 := by decide
      have hs : ∑ q ∈ blockOffsets (ι := Fin 2) 3, (if q = 0 then (0 : A) else I • (H : A)) =
          (8 : ℝ) • (I • (H : A)) := by
        erw [← Finset.sum_erase_add _ _ hq0]
        simp only [ite_true, add_zero]
        erw [Finset.sum_congr rfl fun q hq ↦ ite_eq_right (Finset.ne_of_mem_erase hq),
          Finset.sum_const, Finset.card_erase_of_mem hq0, card_blockOffsets]
        norm_num [← Nat.cast_smul_eq_nsmul ℝ]
      erw [hs, smul_smul]
      norm_num
    · simp only [hz, ↓reduceIte, smul_zero, Finset.sum_const_zero]
  dsimp only [g] at hav
  by_cases hz : z = 0
  · have he : -(I • relativeLogAverage contourFamily 3 (Pi.single · 1) V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Pi.mulSingle (torusBlockCenter 3 3 0) g) V₀) (torusBlockCenter 3 3 z)) =
          ((8 / 9 : ℝ) • H : selfAdjoint A) := by
      erw [hav, ite_eq_left hz, smul_comm I, smul_smul, I_mul_I, neg_one_smul, smul_neg, neg_neg]
      rfl
    erw [stepNewGauge, he, ite_eq_left hz]
    exact selfAdjointPartL_coe ((8 / 9 : ℝ) • H)
  · simp only [stepNewGauge, hav, hz, ↓reduceIte, smul_zero, neg_zero, map_zero]

/-- The depth-one normalizer of a gauge supported at the centre of the block of `0`:
`exp(i (8 / 9) H)` on that block and `1` on the others. -/
theorem towerNewNormalizer_gaugeTransform_mulSingle (H : selfAdjoint A)
    (hlog : localLog ℂ A (selfAdjoint.expUnitary H : A) = I • (H : A))
    (V₀ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A) (z : Fin 2 → ZMod 3) :
    towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)) V₀) 0 z =
      selfAdjoint.expUnitary (if z = 0 then (8 / 9 : ℝ) • H else 0) := by
  let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)) V₀
  have hbase : towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ W
      1 (torusBlockCenter 3 3 z) = 1 :=
    congrFun (towerNewNormalizer_of_le (L := 3) (N := 3) (K := 1) contourFamily V₀ W le_rfl) _
  have hav : towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily V₀ W 1 = W :=
    (towerNewAverage_of_le (L := 3) (N := 3) (K := 1) contourFamily V₀ W le_rfl).trans
      (levelFieldN_self (A := A) (L := 3) (N := 3) (K := 1) W)
  have hv : levelFieldN A 3 3 1 V₀ 1 = V₀ := levelFieldN_self (A := A) (L := 3) (N := 3) (K := 1) V₀
  refine (towerNewNormalizer_of_lt (L := 3) (N := 3) (K := 1)
    contourFamily V₀ W (by decide : 0 < 1) z).trans ?_
  change towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ W
      1 (torusBlockCenter 3 3 z) *
    selfAdjoint.expUnitary (stepNewGauge contourFamily 3 3
      (levelFieldN A 3 3 1 V₀ 1) (towerNewAverage
        (L := 3) (N := 3) (K := 1) contourFamily V₀ W 1) z) = _
  erw [hbase, one_mul, hv, hav]
  exact congrArg selfAdjoint.expUnitary (stepNewGauge_gaugeTransform_mulSingle H hlog V₀ z)

private theorem plaquetteHolonomy_origin_single {G : Type*} [Group G] (g : G) :
    plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) ↦ if l = ⟨0, 0⟩ then g else 1)
      ⟨0, 0, 1, by decide⟩ = g := by
  have h₂ : (⟨Pi.single 0 1, 1⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2)) ≠ ⟨0, 0⟩ :=
    by decide
  have h₃ : (⟨Pi.single 1 1, 0⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2)) ≠ ⟨0, 0⟩ :=
    by decide
  have h₄ : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2)) ≠ ⟨0, 0⟩ := by decide
  simp [plaquetteHolonomy, squareHolonomy, h₂, h₃, h₄]

/-- Exercises: (iii) the retained group-data equivalence at a nonflat pair with a
nonidentity normalizer. Both fields have a nonidentity plaquette on the actual lattice;
the normalizer at the origin is `exp(i (8/9) σ)`. The proof discharges every premise of
the group bridge on the full depth-one domain. -/
theorem exists_nonflat_nontrivialNormalizer_group_fibre :
    let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
    ∃ (U₀ W : LatticeLink (Fin 2 → ZMod (towerSize 3 3 1)) (Fin 2) → unitary ℂ)
      (v : (Fin 2 → ZMod (towerSize 3 3 1)) → unitary ℂ)
      (V : (i : Fin 2) → ↥(retainedBonds 3 3 1 Ω i) → unitary ℂ),
      (∃ p : LatticePlaquette (Fin 2 → ZMod (3 * 3)) (Fin 2),
        plaquetteHolonomy (Pi.single · 1) U₀ p ≠ 1 ∧
          plaquetteHolonomy (Pi.single · 1) W p ≠ 1) ∧
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily U₀ W 0 0 ≠ 1 ∧
      (∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
        levelGaugeN ℂ 3 3 1 v i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily U₀ W i z = 1) ∧
      (∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
        levelFieldN ℂ 3 3 1
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b.1 =
            V i b) ∧
      (∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
        Unitary.toUnits (towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily U₀ W i b.1) =
          expUnit (-(if b.1.site ∈ levelSites 3 3 1 Ω i then 0 else
            retainedNormaliser contourFamily U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
          expUnit (if b.1.target (Pi.single · 1) ∈ levelSites 3 3 1 Ω i then 0 else
            retainedNormaliser contourFamily U₀ Ω V i (b.1.target (Pi.single · 1)))) := by
  dsimp only
  let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
  obtain ⟨r, hr, _, hlog⟩ := exists_ball_localLog_unitary ℂ
  obtain ⟨δ, hδ, hlexp⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ ℂ).2.2.2.1
  let σ : ℝ := min (δ / 2) (1 / 2)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hσδ : σ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hσ1 : σ ≤ 1 / 2 := min_le_right _ _
  let H : selfAdjoint ℂ := σ • (1 : selfAdjoint ℂ)
  let g := selfAdjoint.expUnitary H
  have him (t : ℝ) : ((selfAdjoint.expUnitary (t • (1 : selfAdjoint ℂ)) : unitary ℂ) : ℂ).im =
      Real.sin t := by
    simp [selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, Complex.exp_im]
  have hg : g ≠ 1 := by
    intro he
    have := him σ
    change (g : ℂ).im = Real.sin σ at this
    erw [he, OneMemClass.coe_one, Complex.one_im] at this
    exact (Real.sin_pos_of_pos_of_lt_pi hσ (by linarith [Real.pi_gt_three])).ne' this.symm
  have halpha : selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) ≠ 1 := by
    intro he
    have := him ((8 / 9 : ℝ) * σ)
    erw [← smul_smul] at this
    change ((selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) : unitary ℂ) : ℂ).im = _ at this
    erw [he, OneMemClass.coe_one, Complex.one_im] at this
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_gt_three])).ne' this.symm
  have hHlog : localLog ℂ ℂ (g : ℂ) = I • (H : ℂ) := by
    have hn : ‖I • (H : ℂ)‖ < δ := by
      simpa [H, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] using hσδ
    erw [show (g : ℂ) = NormedSpace.exp (I • (H : ℂ)) from selfAdjoint.expUnitary_coe H]
    exact hlexp _ (mem_ball_zero_iff.2 hn)
  let U₀ : LatticeLink (Fin 2 → ZMod (towerSize 3 3 1)) (Fin 2) → unitary ℂ :=
    fun l ↦ if l = ⟨0, 0⟩ then g else 1
  let W : LatticeLink (Fin 2 → ZMod (towerSize 3 3 1)) (Fin 2) → unitary ℂ :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (Pi.mulSingle (torusBlockCenter 3 3 0) g) U₀
  let v : (Fin 2 → ZMod (towerSize 3 3 1)) → unitary ℂ := fun x ↦
    (towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily U₀ W 0 (towerIndex 3 3 1 0 x))⁻¹
  let V (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)) := levelFieldN ℂ 3 3 1
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) i b.1
  have hΩ : IsDomainSequence 3 3 1 1 12 Ω := {
    antitone := fun _ _ ↦ subset_rfl
    cubes := fun _ _ _ y _ _ ↦ Finset.mem_univ y
    separated := fun _ _ x hx ↦ absurd (Finset.mem_univ x) hx }
  have hsites : ∀ x : Fin 2 → ZMod (3 * 3), x ∉ levelSites 3 3 1 Ω 1 := by
    intro x hx
    obtain ⟨y, hy, _⟩ := Finset.mem_image.1 hx
    obtain ⟨_, hl⟩ := Finset.mem_filter.1 hy
    have he : Multiscale.layer 1 Ω y = 1 := Nat.findGreatest_eq (Finset.mem_univ _)
    omega
  have hNC : ∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
      levelGaugeN ℂ 3 3 1 v i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily U₀ W i z = 1 := by
    intro i hi z hz
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · erw [levelGaugeN_eq (L := 3) (N := 3) (K := 1) _ (by omega)]
      change (towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily U₀ W 0
        (towerIndex 3 3 1 0 (levelEmbedN 3 3 1 0 z)))⁻¹ * _ = 1
      erw [towerIndex_levelEmbedN (by omega), inv_mul_cancel]
    · obtain rfl : i = 1 := by omega
      exact (hsites z hz).elim
  have hrel : ∀ j < 1, ∀ y : Fin 2 → ZMod (towerSize 3 3 j),
      (∀ x, towerIndex 3 3 (j + 1) j x = y → x ∈ levelSites 3 3 1 Ω (j + 1)) →
      ∀ q ∈ blockOffsets (ι := Fin 2) 3, ∀ Γ ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverage (L := 3) (N := 3) (K := 1)
          contourFamily U₀ W (j + 1))
          (torusBlockCenter 3 (towerSize 3 3 j) y) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN ℂ 3 3 1 U₀ (j + 1))
            (torusBlockCenter 3 (towerSize 3 3 j) y) Γ)⁻¹ : unitary ℂ) : ℂ) - 1‖ < r := by
    intro j hj y hall
    obtain rfl : j = 0 := by omega
    have he : towerIndex 3 3 1 0 (torusBlockCenter 3 3 y) = y := by
      exact (towerIndex_succ_self_eq_torusBlockIndex (L := 3) (N := 3) 0 _).trans
        (torusBlockIndex_torusBlockCenter y)
    exact (hsites _ (hall _ he)).elim
  have hE : ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = 1 →
      z ∉ levelSites 3 3 1 Ω i → levelGaugeN ℂ 3 3 1 v i z = 1 := by
    intro i b z _ hi _
    have hb := b.2
    simp only [Ω, retainedBonds_univ, hi, one_ne_zero, ↓reduceIte,
      Finset.notMem_empty] at hb
  refine ⟨U₀, W, v, V, ?_, ?_, hNC, fun _ _ ↦ rfl, ?_⟩
  · have hp : plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, by decide⟩ = g :=
      plaquetteHolonomy_origin_single g
    have hu : (Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary ℂ)
        (0 : Fin 2 → ZMod (3 * 3)) = 1 := by
      have he : (0 : Fin 2 → ZMod (3 * 3)) ≠ torusBlockCenter 3 3 0 := by decide
      simp only [Pi.mulSingle_apply, he, ↓reduceIte]
    have hpW : plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, by decide⟩ = g := by
      have he := plaquetteHolonomy_gaugeTransform (Pi.single · 1)
        (Pi.mulSingle (torusBlockCenter 3 3 0) g) U₀
        (⟨0, 0, 1, by decide⟩ : LatticePlaquette (Fin 2 → ZMod (3 * 3)) (Fin 2))
      apply he.trans
      erw [hu, one_mul, inv_one, mul_one]
      exact hp
    exact ⟨⟨0, 0, 1, by decide⟩, fun h ↦ hg (hp.symm.trans h),
      fun h ↦ hg (hpW.symm.trans h)⟩
  · have he := towerNewNormalizer_gaugeTransform_mulSingle H hHlog U₀ 0
    simp only at he
    exact fun h ↦ halpha (he.symm.trans h)
  · exact (levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq contourFamily U₀ hΩ
      (by norm_num) isContourChoice_contourFamily hlog v W V hNC hrel hE).1 (fun _ _ ↦ rfl)

/-- If `W` is the gauge transform of the background `B` by `w` and every quotient
`N_i(z)⁻¹ w_i(z)` of the normalizer is within `β` of `1`, then each new average at level `i`
is within `2 β` of the level-`i` average of `B`, in the distance of the quotient to `1`. -/
theorem norm_towerNewAverage_gaugeTransform_mul_inv_sub_one_le
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (B W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (hw : W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w B)
    {i : ℕ} (hi : i ≤ K) {β : ℝ}
    (hβ : ∀ z, ‖(((towerNewNormalizer F B W i z)⁻¹ *
      levelGaugeN A L N K w i z : unitary A) : A) - 1‖ ≤ β)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖((towerNewAverage F B W i b * (levelFieldN A L N K B i b)⁻¹ : unitary A) : A) - 1‖ ≤
      2 * β := by
  subst W
  let q := (towerNewNormalizer F B
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w B) i)⁻¹ *
      levelGaugeN A L N K w i
  have he : towerNewAverage F B
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w B) i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) q
        (levelFieldN A L N K B i) := by
    simpa only [towerNewNormalizer_self, towerNewAverage_self, mul_one] using
      towerNewAverage_gaugeTransform F B w B hi
  erw [← CStarRing.norm_coe_unitary_sub, he, gaugeTransform_apply]
  have hq (z : ι → ZMod (towerSize L N i)) : ‖(q z : A) - 1‖ ≤ β := by
    simpa only [q, Pi.mul_apply, Pi.inv_apply] using hβ z
  exact (CStarRing.norm_coe_unitary_mul_mul_inv_sub_le _ _ _).trans
    ((add_le_add (hq b.site) (hq (b.target (Pi.single · 1)))).trans_eq (by ring))

/-- At depth one, the level-`0` new averages of the gauge transform of `B` by `exp(iH)` at the
centre of the block of `0`, `‖H‖ ≤ σ`, are within `4 σ` of the averages of `B`. -/
theorem norm_towerNewAverage_gaugeTransform_mulSingle_mul_inv_sub_one_le {σ : ℝ}
    (hσ : 0 ≤ σ) (H : selfAdjoint A) (hH : ‖H‖ ≤ σ)
    (hlog : localLog ℂ A (selfAdjoint.expUnitary H : A) = I • (H : A))
    (g : unitary A) (hg : g = selfAdjoint.expUnitary H)
    (B W : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A)
    (hW : W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Pi.mulSingle (torusBlockCenter 3 3 0) g) B) (b : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) :
    ‖((towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily B W 0 b *
      (levelFieldN A 3 3 1 B 0 b)⁻¹ : unitary A) : A) - 1‖ ≤ 4 * σ := by
  have hn (z : Fin 2 → ZMod 3) :
      ‖(towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B W 0 z : A) - 1‖ ≤ σ := by
    have hw : W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)) B := by
      simpa only [hg] using hW
    erw [hw, towerNewNormalizer_gaugeTransform_mulSingle H hlog B z]
    split_ifs
    · have he := Unitary.norm_expUnitary_sub_one_le ((8 / 9 : ℝ) • H)
      erw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 9)] at he
      nlinarith [norm_nonneg H]
    · simpa only [selfAdjoint.expUnitary_zero, OneMemClass.coe_one, sub_self, norm_zero]
        using hσ
  have hu (z : Fin 2 → ZMod 3) :
      ‖(levelGaugeN A 3 3 1 (Pi.mulSingle (torusBlockCenter 3 3 0) g) 0 z : A) - 1‖ ≤ σ := by
    have hp (x : Fin 2 → ZMod (3 * 3)) :
        ‖((Pi.mulSingle (torusBlockCenter 3 3 0) g : _ → unitary A) x : A) - 1‖ ≤ σ := by
      rw [Pi.mulSingle_apply]
      split_ifs
      · erw [hg]
        exact (Unitary.norm_expUnitary_sub_one_le H).trans hH
      · simpa only [OneMemClass.coe_one, sub_self, norm_zero] using hσ
    erw [levelGaugeN_eq (L := 3) (N := 3) (K := 1) _ (by omega)]
    exact hp _
  have hq (z : Fin 2 → ZMod 3) :
      ‖(((towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B W 0 z)⁻¹ *
        levelGaugeN A 3 3 1 (Pi.mulSingle (torusBlockCenter 3 3 0) g) 0 z :
          unitary A) : A) - 1‖ ≤ 2 * σ := by
    have he := CStarRing.norm_coe_unitary_mul_sub_mul_le
      ((towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B W 0 z)⁻¹) 1
      (levelGaugeN A 3 3 1 (Pi.mulSingle (torusBlockCenter 3 3 0) g) 0 z) 1
    simp only [mul_one, OneMemClass.coe_one, CStarRing.norm_coe_unitary_inv_sub_one] at he
    exact he.trans (by linarith [hn z, hu z])
  exact (norm_towerNewAverage_gaugeTransform_mul_inv_sub_one_le contourFamily B W
    (Pi.mulSingle (torusBlockCenter 3 3 0) g) hW
    (by decide : 0 ≤ 1) (β := 2 * σ) hq b).trans_eq (by ring)

private theorem norm_blockLoop_lt_one_of_norm_sub_one_le {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : 1000 * σ ≤ 1)
    (B : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A)
    (hB : ∀ l, ‖(B l : A) - 1‖ ≤ σ)
    (y : Fin 2 → ZMod (3 * 3)) (μ : Fin 2) (t : _)
    (ht : t ∈ loopIndex (ι := Fin 2) 3) :
    ‖((pathHolonomy (Pi.single · 1) B y (blockLoopWord 3 μ t.2.1 t.2.2) :
      unitary A) : A) - 1‖ < 1 := by
  have hp := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
    (V₀ := 1) (V₁ := B) (x := y) (w := blockLoopWord 3 μ t.2.1 t.2.2)
    (β := σ) (fun l _ ↦ hB l)
  erw [pathHolonomy_one, OneMemClass.coe_one] at hp
  obtain ⟨hq, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hlen : (blockLoopWord 3 μ t.2.1 t.2.2).length ≤ 18 := by
    simpa using Abelian.length_blockLoopWord_le hq hΓ hΓ' μ
  exact hp.trans_lt (by
    have hn := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen :
      ((blockLoopWord 3 μ t.2.1 t.2.2).length : ℝ) ≤ 18) hσ
    linarith)

private theorem pointGauge_gaugeTransform_eq_twistField (H : selfAdjoint A)
    (g : unitary A) (hg : g = selfAdjoint.expUnitary H)
    (B : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A)
    (hB : ∀ l, B l = g ∨ B l = 1) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Pi.mulSingle (torusBlockCenter 3 3 0) g) B =
      twistField B (fun l ↦
        ((if l.site = torusBlockCenter 3 3 0 then 1 else 0 : ℤ) -
          (if l.target (Pi.single · 1) = torusBlockCenter 3 3 0 then 1 else 0 : ℤ)) • H) := by
  funext l
  erw [gaugeTransform_apply]
  simp only [Pi.mulSingle_apply]
  dsimp only [twistField]
  rcases hB l with hb | hb <;>
    by_cases h₁ : l.site = torusBlockCenter 3 3 0 <;>
    by_cases h₂ : l.target (Pi.single · 1) = torusBlockCenter 3 3 0 <;>
    simp only [h₁, h₂, hb, ↓reduceIte, sub_self, sub_zero, zero_sub, zero_smul,
      one_smul, neg_smul, selfAdjoint.expUnitary_zero, hg,
      ← expUnitary_inv, inv_one, one_mul, mul_one] <;> group

private theorem norm_loop_levelFieldN_gauge_eq
    (B U : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary A)
    (w : (Fin 2 → ZMod (towerSize 3 3 1)) → unitary A)
    (hU : U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w B)
    (c : LatticeLink (Fin 2 → ZMod 3) (Fin 2))
    (t : _) (ht : t ∈ loopIndex (ι := Fin 2) 3) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A 3 3 1 U 1)
      (torusBlockCenter 3 3 c.site) (blockLoopWord 3 c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ =
    ‖((pathHolonomy (Pi.single · 1) B (torusBlockCenter 3 3 c.site)
      (blockLoopWord 3 c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ := by
  erw [levelFieldN_self (L := 3) (N := 3) (K := 1), hU,
    norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one _ _ _ _ ht]
  rfl

open scoped Matrix.Norms.L2Operator

private theorem correctedCoord_of_group_fibre
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N] {r s : ℝ}
    (hlog : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (hexp : ∀ a ∈ Metric.ball (1 : A) s,
      exp (localLog ℂ A a) = a)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (B' W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
    (Y : FineField ι A L N K) (htwist : W' = twistField B' Y)
    (hgroup : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      Unitary.toUnits (towerNewAverage (L := L) (N := N) (K := K)
        F B' W' i b.1) =
      expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F B' Ω
          V i b.1.site)) *
      Unitary.toUnits (V i b) *
      expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F B' Ω
          V i
            (b.1.target (Pi.single · 1))))
    (hnew : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖((towerNewAverage (L := L) (N := N) (K := K) F B' W' i b.1 *
          (levelFieldN A L N K B' i b.1)⁻¹ :
            unitary A) : A) - 1‖ < min r s) :
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        (towerNewCoord (L := L) (N := N) (K := K) F B' i Y b.1 :
          A) =
        correctedDatum (L := L) (N := N) (K := K) F B' Ω V i b := by
  have hdata (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
      ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F B' Ω
            V i b.1.site)) :
              A) *
        (V i b : A) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F B' Ω
            V i
              (b.1.target (Pi.single · 1))) : A) *
        (((levelFieldN A L N K B' i b.1)⁻¹ :
          unitary A) : A) - 1‖ < s := by
    have he := congrArg (fun x : Aˣ ↦
      (x : A) *
        (((levelFieldN A L N K B' i b.1)⁻¹ :
          unitary A) : A)) (hgroup i b).symm
    simp only [Units.val_mul, Unitary.val_toUnits_apply, ← Submonoid.coe_mul] at he
    erw [he]
    exact (hnew i b).trans_le (min_le_right _ _)
  intro i b
  exact (coe_towerNewCoord_eq_correctedDatum_iff F B'
    V Y i b hlog
    (fun a ha ↦ hexp a (mem_ball_iff_norm.2 ha))
    (by simpa only [htwist] using hnew i b) (hdata i b)).2
      (by simpa only [htwist] using hgroup i b)

private theorem mixed_pointGauge_correctedCoord
    {n : Type*} [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {r s : ℝ}
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < r →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (hexp : ∀ a ∈ Metric.ball (1 : Matrix n n ℂ) s,
      exp (localLog ℂ (Matrix n n ℂ) a) = a)
    (B' W' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) → unitary (Matrix n n ℂ))
    (g' : unitary (Matrix n n ℂ))
    (v' : (Fin 2 → ZMod (towerSize 3 3 1)) → unitary (Matrix n n ℂ))
    (U : LevelField (Fin 2) n 3 3 1) (Y : FineField (Fin 2) (Matrix n n ℂ) 3 3 1)
    (hW : W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Pi.mulSingle (torusBlockCenter 3 3 0) g') B')
    (hU : toUnitaryLevelField (L := 3) (N := 3) (m := 1) U =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v' W')
    (htwist : W' = twistField B' Y)
    (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)))
    (hΩ : IsDomainSequence 3 3 1 1 12 Ω)
    (hsites : ∀ x : Fin 2 → ZMod (3 * 3), x ∉ levelSites 3 3 1 Ω 1)
    (hfinest : ∀ (i : Fin 2), (i : ℕ) = 1 →
      ∀ _ : ↥(retainedBonds 3 3 1 Ω i), False)
    (hNC : ∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
      levelGaugeN (Matrix n n ℂ) 3 3 1 v' i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' i z = 1)
    (hnew : ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
      ‖((towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily B' W' i b.1 *
          (levelFieldN (Matrix n n ℂ) 3 3 1 B' i b.1)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < min r s)
    (hbase : ∀ (y : Fin 2 → ZMod (3 * 3)) (μ : Fin 2) (t : _),
      t ∈ loopIndex (ι := Fin 2) 3 →
      ‖((pathHolonomy (Pi.single · 1) B' y (blockLoopWord 3 μ t.2.1 t.2.2) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 1) :
    ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
        (towerNewCoord (L := 3) (N := 3) (K := 1) contourFamily B' i Y b.1 :
          Matrix n n ℂ) =
        correctedDatum (L := 3) (N := 3) (K := 1) contourFamily B' Ω
          (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary
            (LargeField.mixedData (L := 3) (N := 3) (K := 1) Ω U j c)) i b := by
  have hE : ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = 1 →
      z ∉ levelSites 3 3 1 Ω i → levelGaugeN (Matrix n n ℂ) 3 3 1 v' i z = 1 := by
    intro i b z _ hi _
    exact (hfinest i hi b).elim
  have hrel : ∀ j < 1, ∀ y : Fin 2 → ZMod (towerSize 3 3 j),
      (∀ x, towerIndex 3 3 (j + 1) j x = y → x ∈ levelSites 3 3 1 Ω (j + 1)) →
      ∀ q ∈ blockOffsets (ι := Fin 2) 3, ∀ Γ ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverage (L := 3) (N := 3) (K := 1)
          contourFamily B' W' (j + 1))
          (torusBlockCenter 3 (towerSize 3 3 j) y) Γ *
          (pathHolonomy (Pi.single · 1)
            (levelFieldN (Matrix n n ℂ) 3 3 1 B' (j + 1))
            (torusBlockCenter 3 (towerSize 3 3 j) y) Γ)⁻¹ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r := by
    intro j hj y hall
    obtain rfl : j = 0 := by omega
    have he : towerIndex 3 3 1 0 (torusBlockCenter 3 3 y) = y := by
      exact (towerIndex_succ_self_eq_torusBlockIndex (L := 3) (N := 3) 0 _).trans
        (torusBlockIndex_torusBlockCenter y)
    exact (hsites _ (hall _ he)).elim
  let wcombined : (Fin 2 → ZMod (towerSize 3 3 1)) →
      unitary (Matrix n n ℂ) := fun x ↦
    v' x * (Pi.mulSingle (torusBlockCenter 3 3 0) g' : _ → unitary (Matrix n n ℂ)) x
  have hfull : toUnitaryLevelField (L := 3) (N := 3) (m := 1) U =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        wcombined B' := by
    erw [hU, hW, ← gaugeTransform_mul]
    rfl
  have hloop (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)) j (hij : (i : ℕ) ≤ j)
      (hj : j < 1) (c : LatticeLink (Fin 2 → ZMod (towerSize 3 3 j)) (Fin 2))
      (_ : towerIndex 3 3 j i c.site = b.1.site ∨
        towerIndex 3 3 j i c.site = b.1.site + Pi.single b.1.dir 1)
      (_ : towerIndex 3 3 j i (c.site + Pi.single c.dir 1) = b.1.site ∨
        towerIndex 3 3 j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1)
      t (ht : t ∈ loopIndex (ι := Fin 2) 3) :
      ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) 3 3 1
            (toUnitaryLevelField (L := 3) (N := 3) (m := 1) U) (j + 1))
          (torusBlockCenter 3 (towerSize 3 3 j) c.site)
          (blockLoopWord 3 c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ < 2 / Fintype.card n := by
    obtain rfl : j = 0 := by omega
    have he := norm_loop_levelFieldN_gauge_eq B'
      (toUnitaryLevelField (L := 3) (N := 3) (m := 1) U) wcombined hfull c t ht
    exact he.trans_lt ((hbase _ c.dir t ht).trans_le (by norm_num [hcard]))
  let Φ := LargeField.mixedData (L := 3) (N := 3) (K := 1) Ω U
  have hgroup : ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
      Unitary.toUnits (towerNewAverage (L := 3) (N := 3) (K := 1)
        contourFamily B' W' i b.1) =
      expUnit (-(if b.1.site ∈ levelSites 3 3 1 Ω i then 0 else
        retainedNormaliser contourFamily B' Ω
          (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i b.1.site)) *
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Φ i b)) *
      expUnit (if b.1.target (Pi.single · 1) ∈ levelSites 3 3 1 Ω i then 0 else
        retainedNormaliser contourFamily B' Ω
          (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) i
            (b.1.target (Pi.single · 1))) := by
    exact (LargeField.mixedData_gaugeTransform_eq_iff_towerNewAverage_eq
      (L := 3) (N := 3) (K := 1) (M := 1) (ϱ := 12) (r := r) (Ω := Ω)
      contourFamily B' hΩ (by norm_num) isContourChoice_contourFamily hlog v' W' U hU
      Φ hNC hrel hE hloop).1 rfl
  exact correctedCoord_of_group_fibre hlog hexp contourFamily B' W' Ω
    (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (Φ j c)) Y htwist hgroup hnew

private theorem mixed_coordinate_fibre_of_small_generator
    {n : Type*} [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {r s σ : ℝ}
    (hσ : 0 < σ) (hσr : 1000 * σ ≤ r) (hσs : 1000 * σ ≤ s) (hσ1 : 1000 * σ ≤ 1)
    (hlog : ∀ u : unitary (Matrix n n ℂ),
      ‖(u : Matrix n n ℂ) - 1‖ < r →
        localLog ℂ (Matrix n n ℂ) u =
          I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (hexp : ∀ a ∈ Metric.ball (1 : Matrix n n ℂ) s,
      exp (localLog ℂ (Matrix n n ℂ) a) = a)
    (H : selfAdjoint (Matrix n n ℂ)) (hH : ‖H‖ ≤ σ)
    (hHlog : localLog ℂ (Matrix n n ℂ)
      (selfAdjoint.expUnitary H : Matrix n n ℂ) =
        I • (H : Matrix n n ℂ))
    (g a : Matrix.specialUnitaryGroup n ℂ)
    (hg : Matrix.specialUnitaryGroup.toUnitary g = selfAdjoint.expUnitary H)
    (ha : Matrix.specialUnitaryGroup.toUnitary a =
      selfAdjoint.expUnitary ((8 / 9 : ℝ) • H))
    (hg1 : Matrix.specialUnitaryGroup.toUnitary g ≠ 1)
    (ha1 : Matrix.specialUnitaryGroup.toUnitary a ≠ 1) :
    let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
    ∃ (U₀ W U : LevelField (Fin 2) n 3 3 1)
      (v : (Fin 2 → ZMod (3 * 3)) → Matrix.specialUnitaryGroup n ℂ)
      (Y : FineField (Fin 2) (Matrix n n ℂ) 3 3 1),
      let B' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        unitary (Matrix n n ℂ) :=
          toUnitaryLevelField (L := 3) (N := 3) (m := 1) U₀
      let W' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        unitary (Matrix n n ℂ) :=
          toUnitaryLevelField (L := 3) (N := 3) (m := 1) W
      let U' := toUnitaryLevelField (L := 3) (N := 3) (m := 1) U
      (∃ p : LatticePlaquette (Fin 2 → ZMod (3 * 3)) (Fin 2),
        plaquetteHolonomy (Pi.single · 1) U₀ p ≠ 1 ∧
          plaquetteHolonomy (Pi.single · 1) W p ≠ 1) ∧
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' 0 0 ≠ 1 ∧
      W' = twistField B' Y ∧
      U' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        W' ∧
      (∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
        levelGaugeN (Matrix n n ℂ) 3 3 1
          (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' i z = 1) ∧
      ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
        (towerNewCoord (L := 3) (N := 3) (K := 1) contourFamily B' i Y b.1 :
          Matrix n n ℂ) =
        correctedDatum (L := 3) (N := 3) (K := 1) contourFamily B' Ω
          (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary
            (LargeField.mixedData (L := 3) (N := 3) (K := 1) Ω U j c)) i b := by
  dsimp only
  let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
  let B : LevelField (Fin 2) n 3 3 1 := fun l ↦ if l = ⟨0, 0⟩ then g else 1
  let u : (Fin 2 → ZMod (3 * 3)) → Matrix.specialUnitaryGroup n ℂ :=
    fun x ↦ if x = torusBlockCenter 3 3 0 then g else 1
  let W : LevelField (Fin 2) n 3 3 1 :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u B
  let B' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
      unitary (Matrix n n ℂ) := toUnitaryLevelField (L := 3) (N := 3) (m := 1) B
  let W' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
      unitary (Matrix n n ℂ) := toUnitaryLevelField (L := 3) (N := 3) (m := 1) W
  let g' := Matrix.specialUnitaryGroup.toUnitary g
  have hu : Matrix.specialUnitaryGroup.toUnitary ∘ u =
      Pi.mulSingle (torusBlockCenter 3 3 0) g' := by
    funext x
    dsimp only [u, Function.comp_apply, g']
    rw [Pi.mulSingle_apply]
    split_ifs <;> rfl
  have hW : W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Pi.mulSingle (torusBlockCenter 3 3 0) g') B' := by
    funext l
    have he (x : Fin 2 → ZMod (3 * 3)) : Matrix.specialUnitaryGroup.toUnitary (u x) =
        (Pi.mulSingle (torusBlockCenter 3 3 0) g' : _ → unitary (Matrix n n ℂ)) x :=
      congrFun hu x
    dsimp only [W', B', W, toUnitaryLevelField, gaugeTransform]
    erw [map_mul, map_mul, map_inv, he, he]
    rfl
  let az : (Fin 2 → ZMod 3) → Matrix.specialUnitaryGroup n ℂ :=
    fun z ↦ if z = 0 then a else 1
  have haz (z : Fin 2 → ZMod 3) : Matrix.specialUnitaryGroup.toUnitary (az z) =
      towerNewNormalizer (L := 3) (N := 3) (K := 1)
        contourFamily B' W' 0 z := by
    have he := towerNewNormalizer_gaugeTransform_mulSingle H hHlog B' z
    have hw : W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)) B' := by
      simpa only [g', hg] using hW
    have hm : Matrix.specialUnitaryGroup.toUnitary (az z) =
        selfAdjoint.expUnitary (if z = 0 then (8 / 9 : ℝ) • H else 0) := by
      dsimp only [az]
      split_ifs <;> simp only [ha, map_one, selfAdjoint.expUnitary_zero]
    have ht := congrArg (fun V : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        unitary (Matrix n n ℂ) ↦
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' V 0 z) hw
    exact hm.trans (he.symm.trans ht.symm)
  let v : (Fin 2 → ZMod (towerSize 3 3 1)) → Matrix.specialUnitaryGroup n ℂ :=
    fun x ↦ (az (towerIndex 3 3 1 0 x))⁻¹
  let v' := Matrix.specialUnitaryGroup.toUnitary ∘ v
  let U : LevelField (Fin 2) n 3 3 1 :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W
  have hU : toUnitaryLevelField (L := 3) (N := 3) (m := 1) U =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v' W' := by
    funext l
    dsimp only [U, v', W', toUnitaryLevelField, gaugeTransform, Function.comp_apply]
    erw [map_mul, map_mul, map_inv]
    rfl
  let χ (x : Fin 2 → ZMod (3 * 3)) : ℤ := if x = torusBlockCenter 3 3 0 then 1 else 0
  let Y : FineField (Fin 2) (Matrix n n ℂ) 3 3 1 := fun l ↦
    (χ l.site - χ (l.target (Pi.single · 1))) • H
  have htwist : W' = twistField B' Y := by
    apply hW.trans
    exact pointGauge_gaugeTransform_eq_twistField H g' hg B' (fun l ↦ by
      dsimp only [B', B, toUnitaryLevelField]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (map_one _))
  have hΩ : IsDomainSequence 3 3 1 1 12 Ω := {
    antitone := fun _ _ ↦ subset_rfl
    cubes := fun _ _ _ y _ _ ↦ Finset.mem_univ y
    separated := fun _ _ x hx ↦ absurd (Finset.mem_univ x) hx }
  have hsites : ∀ x : Fin 2 → ZMod (3 * 3), x ∉ levelSites 3 3 1 Ω 1 := by
    intro x hx
    obtain ⟨y, hy, _⟩ := Finset.mem_image.1 hx
    obtain ⟨_, hl⟩ := Finset.mem_filter.1 hy
    have he : Multiscale.layer 1 Ω y = 1 := Nat.findGreatest_eq (Finset.mem_univ _)
    omega
  have hfinest (i : Fin 2) (hi : (i : ℕ) = 1)
      (b : ↥(retainedBonds 3 3 1 Ω i)) : False := by
    have hb := b.2
    simp only [Ω, retainedBonds_univ, hi, one_ne_zero, ↓reduceIte,
      Finset.notMem_empty] at hb
  have hNC : ∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
      levelGaugeN (Matrix n n ℂ) 3 3 1 v' i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' i z = 1 := by
    intro i hi z hz
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · erw [levelGaugeN_eq (L := 3) (N := 3) (K := 1) _ (by omega)]
      change Matrix.specialUnitaryGroup.toUnitary
        ((az (towerIndex 3 3 1 0 (levelEmbedN 3 3 1 0 z)))⁻¹) * _ = 1
      erw [towerIndex_levelEmbedN (by omega), map_inv, haz, inv_mul_cancel]
    · obtain rfl : i = 1 := by omega
      exact (hsites z hz).elim
  have hgsmall : ‖(g' : Matrix n n ℂ) - 1‖ ≤ σ := by
    erw [show g' = selfAdjoint.expUnitary H from hg]
    exact (Unitary.norm_expUnitary_sub_one_le H).trans hH
  have hnew (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)) :
      ‖((towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily B' W' i b.1 *
          (levelFieldN (Matrix n n ℂ) 3 3 1 B' i b.1)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < min r s := by
    have hi0 : (i : ℕ) = 0 := by
      have hb := b.2
      by_contra hn
      simp only [Ω, retainedBonds_univ, hn, ↓reduceIte, Finset.notMem_empty] at hb
    obtain rfl : i = 0 := Fin.ext hi0
    exact (norm_towerNewAverage_gaugeTransform_mulSingle_mul_inv_sub_one_le hσ.le H hH hHlog g'
      hg B' W' hW b.1).trans_lt
      (by apply lt_min <;> linarith [hσr, hσs])
  have hbase (y : Fin 2 → ZMod (3 * 3)) (μ : Fin 2) (t : _)
      (ht : t ∈ loopIndex (ι := Fin 2) 3) :
      ‖((pathHolonomy (Pi.single · 1) B' y (blockLoopWord 3 μ t.2.1 t.2.2) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 1 := by
    apply norm_blockLoop_lt_one_of_norm_sub_one_le hσ.le hσ1 B' _ y μ t ht
    intro l
    change ‖(Matrix.specialUnitaryGroup.toUnitary
      (if l = ⟨0, 0⟩ then g else 1) : Matrix n n ℂ) - 1‖ ≤ σ
    by_cases hl : l = ⟨0, 0⟩
    · erw [ite_eq_left hl]
      exact hgsmall
    · erw [ite_eq_right hl, map_one, OneMemClass.coe_one, sub_self, norm_zero]
      exact hσ.le
  refine ⟨B, W, U, v, Y, ?_, ?_, htwist, hU, hNC, ?_⟩
  · have hgS : g ≠ 1 := fun h ↦ hg1 (by erw [h, map_one])
    have hp : plaquetteHolonomy (Pi.single · 1) B ⟨0, 0, 1, by decide⟩ = g :=
      plaquetteHolonomy_origin_single g
    have hu0 : u (0 : Fin 2 → ZMod (3 * 3)) = 1 := by
      have he : (0 : Fin 2 → ZMod (3 * 3)) ≠ torusBlockCenter 3 3 0 := by decide
      simp only [u, he, ↓reduceIte]
    have hpW : plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, by decide⟩ = g := by
      have he := plaquetteHolonomy_gaugeTransform (Pi.single · 1) u B
        (⟨0, 0, 1, by decide⟩ : LatticePlaquette (Fin 2 → ZMod (3 * 3)) (Fin 2))
      apply he.trans
      erw [hu0, one_mul, inv_one, mul_one]
      exact hp
    exact ⟨⟨0, 0, 1, by decide⟩, fun h ↦ hgS (hp.symm.trans h),
      fun h ↦ hgS (hpW.symm.trans h)⟩
  · erw [← haz]
    change Matrix.specialUnitaryGroup.toUnitary (az (0 : Fin 2 → ZMod 3)) ≠ 1
    dsimp only [az]
    rw [ite_eq_left rfl]
    exact ha1
  · exact mixed_pointGauge_correctedCoord hcard hlog hexp B' W' g' v' U Y
      hW hU htwist Ω hΩ hsites hfinest hNC hnew hbase

/-- Exercises: (i), (iii) both mixed-data bridges at a nonflat special unitary pair with a
nonidentity normalizer. The `hrel`, `hnew` and `hdata` branches are regime-dependent:
the parameter is chosen below their common positive radii. -/
theorem LargeField.exists_nonflat_nontrivialNormalizer_mixed_coordinate_fibre :
    let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
    ∃ (U₀ W U : LevelField (Fin 2) (Fin 2) 3 3 1)
      (v : (Fin 2 → ZMod (3 * 3)) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 3 3 1),
      let B' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
          toUnitaryLevelField (L := 3) (N := 3) (m := 1) U₀
      let W' : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
          toUnitaryLevelField (L := 3) (N := 3) (m := 1) W
      let U' := toUnitaryLevelField (L := 3) (N := 3) (m := 1) U
      (∃ p : LatticePlaquette (Fin 2 → ZMod (3 * 3)) (Fin 2),
        plaquetteHolonomy (Pi.single · 1) U₀ p ≠ 1 ∧
          plaquetteHolonomy (Pi.single · 1) W p ≠ 1) ∧
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' 0 0 ≠ 1 ∧
      W' = twistField B' Y ∧
      U' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        W' ∧
      (∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
        levelGaugeN (Matrix (Fin 2) (Fin 2) ℂ) 3 3 1
          (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
        towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily B' W' i z = 1) ∧
      ∀ (i : Fin 2) (b : ↥(retainedBonds 3 3 1 Ω i)),
        (towerNewCoord (L := 3) (N := 3) (K := 1) contourFamily B' i Y b.1 :
          Matrix (Fin 2) (Fin 2) ℂ) =
        correctedDatum (L := 3) (N := 3) (K := 1) contourFamily B' Ω
          (fun j c ↦ Matrix.specialUnitaryGroup.toUnitary
            (LargeField.mixedData (L := 3) (N := 3) (K := 1) Ω U j c)) i b := by
  dsimp only
  let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
  obtain ⟨r, hr, _, hlog⟩ := exists_ball_localLog_unitary (Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨s, hs, hexp⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.2
  obtain ⟨δ, hδ, hlexp⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.1
  obtain ⟨T, htrT, hT, φ, _, hφ⟩ :=
    Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one (by decide :
      (0 : Fin 2) ≠ 1)
  let σ : ℝ := min (min r s) (min δ 1) / 1000
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσr : 1000 * σ ≤ r := by
    dsimp only [σ]
    linarith [(min_le_left (min r s) (min δ 1)).trans (min_le_left r s)]
  have hσs : 1000 * σ ≤ s := by
    dsimp only [σ]
    linarith [(min_le_left (min r s) (min δ 1)).trans (min_le_right r s)]
  have hσδ : 1000 * σ ≤ δ := by
    dsimp only [σ]
    linarith [(min_le_right (min r s) (min δ 1)).trans (min_le_left δ 1)]
  have hσ1 : 1000 * σ ≤ 1 := by
    dsimp only [σ]
    linarith [(min_le_right (min r s) (min δ 1)).trans (min_le_right δ 1)]
  let H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := σ • T
  have hH : ‖H‖ ≤ σ := by
    dsimp only [H]
    erw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    nlinarith [hT]
  have htr : (H : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp only [H, selfAdjoint.val_smul, Matrix.trace_smul, htrT, smul_zero]
  let g := Matrix.specialUnitaryGroup.expTracelessPart H
  have hg : Matrix.specialUnitaryGroup.toUnitary g = selfAdjoint.expUnitary H :=
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero htr
  have hg1 : Matrix.specialUnitaryGroup.toUnitary g ≠ 1 := by
    intro he
    have hp := hφ σ
    change φ ((selfAdjoint.expUnitary H : Matrix (Fin 2) (Fin 2) ℂ) - 1) = _ at hp
    erw [← hg, he, OneMemClass.coe_one, sub_self, map_zero] at hp
    exact (Real.sin_pos_of_pos_of_lt_pi hσ (by nlinarith [Real.pi_gt_three])).ne' hp.symm
  let a := Matrix.specialUnitaryGroup.expTracelessPart ((8 / 9 : ℝ) • H)
  have hatr : (((8 / 9 : ℝ) • H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp only [selfAdjoint.val_smul, Matrix.trace_smul, htr, smul_zero]
  have ha : Matrix.specialUnitaryGroup.toUnitary a =
      selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) :=
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero hatr
  have ha1 : Matrix.specialUnitaryGroup.toUnitary a ≠ 1 := by
    intro he
    have hp := hφ ((8 / 9 : ℝ) * σ)
    erw [← smul_smul] at hp
    change φ ((selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) : Matrix (Fin 2) (Fin 2) ℂ) - 1) = _
      at hp
    erw [← ha, he, OneMemClass.coe_one, sub_self, map_zero] at hp
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_gt_three])).ne' hp.symm
  have hHlog : localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (selfAdjoint.expUnitary H : Matrix (Fin 2) (Fin 2) ℂ) =
        I • (H : Matrix (Fin 2) (Fin 2) ℂ) := by
    erw [selfAdjoint.expUnitary_coe]
    apply hlexp
    erw [mem_ball_zero_iff, norm_smul, norm_I, one_mul]
    change ‖H‖ < δ
    linarith
  exact mixed_coordinate_fibre_of_small_generator (by decide : Fintype.card (Fin 2) = 2)
    hσ hσr hσs hσ1 hlog hexp H hH hHlog g a hg ha hg1 ha1

end LatticeGauge

/-- info:
'LatticeGauge.exists_nonflat_nontrivialNormalizer_group_fibre' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_nonflat_nontrivialNormalizer_group_fibre

/-- info:
'LatticeGauge.LargeField.exists_nonflat_nontrivialNormalizer_mixed_coordinate_fibre' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_nonflat_nontrivialNormalizer_mixed_coordinate_fibre

/-- info:
'LatticeGauge.stepNewGauge_gaugeTransform_mulSingle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewGauge_gaugeTransform_mulSingle

/-- info:
'LatticeGauge.towerNewNormalizer_gaugeTransform_mulSingle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewNormalizer_gaugeTransform_mulSingle

/-- info:
'LatticeGauge.norm_towerNewAverage_gaugeTransform_mul_inv_sub_one_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_towerNewAverage_gaugeTransform_mul_inv_sub_one_le

/-- info:
'LatticeGauge.norm_towerNewAverage_gaugeTransform_mulSingle_mul_inv_sub_one_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_towerNewAverage_gaugeTransform_mulSingle_mul_inv_sub_one_le
