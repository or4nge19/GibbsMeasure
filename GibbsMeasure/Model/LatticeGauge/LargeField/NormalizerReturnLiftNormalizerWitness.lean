/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLift
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormalizerWitness
public import GibbsMeasure.Model.LatticeGauge.SingleLink

/-!
# A curved special unitary return with a nonidentity normalizer

The background and the gauge each have one exceptional value, the same element of `SU(2)`.
The gauge acts at a block centre. Eight of the nine offsets contribute its logarithm, so
the return condition at the retained origin forces the lift to move.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- Joint witness of `exists_specialUnitary_normalizerReturnGauge_of_close` on the full
depth-one tower. Both closeness estimates hold with twice the generator bound. The exterior
condition is vacuous here. The cancellation at the origin is nontrivial. -/
theorem exists_curved_ne_one_specialUnitary_normalizerReturnGauge_of_close :
    let Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 3 3 1)) := fun _ ↦ Finset.univ
    ∃ H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      let g := Matrix.specialUnitaryGroup.expTracelessPart H
      let U₀ : LevelField (Fin 2) (Fin 2) 3 3 1 := Pi.mulSingle ⟨0, 0⟩ g
      let u : (Fin 2 → ZMod (3 * 3)) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        Pi.mulSingle (torusBlockCenter 3 3 0) g
      let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀
      let V₀ := toUnitaryLevelField (L := 3) (N := 3) (m := 1) U₀
      let V := toUnitaryLevelField (L := 3) (N := 3) (m := 1) W
      (H : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, by decide⟩ ≠ 1 ∧ W ≠ U₀ ∧
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ V 0 0 =
        selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) ∧
      towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ V 0 0 ≠ 1 ∧
      ∃ v : (Fin 2 → ZMod (towerSize 3 3 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        v ≠ 1 ∧ (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
          normalizerReturnGauge (L := 3) (N := 3) (K := 1) contourFamily V₀ Ω V ∧
        (∀ i ≤ 1, ∀ z ∈ levelSites 3 3 1 Ω i,
          levelGaugeN (Matrix (Fin 2) (Fin 2) ℂ) 3 3 1
            (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
            towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ V i z = 1) ∧
        (∀ x ∉ Ω 0, v x = 1) ∧
        ∀ R : Set (Fin 2 → ZMod (towerSize 3 3 1)),
          domainWilsonAction R
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) =
            domainWilsonAction R W := by
  intro Ω
  obtain ⟨r, hr, _, hlog⟩ := exists_ball_localLog_unitary (Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨δ, hδ, hlexp⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix (Fin 2) (Fin 2) ℂ)).2.2.2.1
  obtain ⟨T, htrT, hT, φ, _, hφ⟩ :=
    Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one (by decide : (0 : Fin 2) ≠ 1)
  let σ : ℝ := min r (min δ 1) / 1000
  have hσ : 0 < σ := by unfold σ; positivity
  have hsmall : 1000 * σ ≤ min r (min δ 1) := by unfold σ; linarith
  rw [le_min_iff, le_min_iff] at hsmall
  obtain ⟨hσr, hσδ, hσ₁⟩ := hsmall
  have hne (t : ℝ) (ht : 0 < t) (ht' : t ≤ σ) : selfAdjoint.expUnitary (t • T) ≠ 1 := by
    intro he
    have hp := hφ t
    rw [he, OneMemClass.coe_one, sub_self, map_zero] at hp
    exact (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])).ne' hp.symm
  let H := σ • T
  have hH : ‖H‖ ≤ σ := by
    unfold H
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    exact mul_le_of_le_one_right hσ.le hT
  have htr : (H : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp only [H, selfAdjoint.val_smul, Matrix.trace_smul, htrT, smul_zero]
  have hHlog : localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (selfAdjoint.expUnitary H : Matrix (Fin 2) (Fin 2) ℂ) =
        I • (H : Matrix (Fin 2) (Fin 2) ℂ) := by
    erw [selfAdjoint.expUnitary_coe]
    apply hlexp
    erw [mem_ball_zero_iff, norm_smul, norm_I, one_mul]
    change ‖H‖ < δ
    linarith
  refine ⟨H, ?_⟩
  intro g U₀ u W V₀ V
  have hg : Matrix.specialUnitaryGroup.toUnitary g = selfAdjoint.expUnitary H :=
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero htr
  let q : (Fin 2 → ZMod (3 * 3)) → unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    Pi.mulSingle (torusBlockCenter 3 3 0) (selfAdjoint.expUnitary H)
  have hu : Matrix.specialUnitaryGroup.toUnitary ∘ u = q := by
    funext x
    simp only [Function.comp_apply, u, q, Pi.mulSingle_apply]
    split_ifs
    · exact hg
    · exact map_one _
  have hV : V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) q V₀ :=
    (toUnitaryLevelField_gaugeTransform (L := 3) (N := 3) (j := 1) u U₀).trans
      (congrArg (fun w ↦ gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) w V₀) hu)
  have hn : towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ V 0 0 =
      selfAdjoint.expUnitary ((8 / 9 : ℝ) • H) := by
    erw [hV, towerNewNormalizer_gaugeTransform_mulSingle H hHlog V₀ 0, ite_eq_left rfl]
  have hn' : towerNewNormalizer (L := 3) (N := 3) (K := 1) contourFamily V₀ V 0 0 ≠ 1 := by
    rw [hn, show H = σ • T from rfl, smul_smul]
    exact hne _ (by positivity) (by linarith)
  refine ⟨htr, ?_, ?_, hn, hn', ?_⟩
  · have hp : plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, by decide⟩ = g :=
      plaquetteHolonomy_mulSingle_base (X := Fin 2 → ZMod (towerSize 3 3 1)) (Pi.single · 1)
        Fin.zero_lt_one (by decide) 0 g
    intro he
    exact hne σ hσ le_rfl (hg.symm.trans (by rw [hp.symm.trans he, map_one]))
  · intro he
    have hv : V = V₀ := congrArg (toUnitaryLevelField (L := 3) (N := 3) (m := 1)) he
    exact hn' (by rw [hv, towerNewNormalizer_self]; rfl)
  -- At depth one both estimates compare the fine links themselves.
  have hq (x : Fin 2 → ZMod (3 * 3)) : ‖(q x : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ σ := by
    unfold q
    rw [Pi.mulSingle_apply]
    split_ifs
    · exact (Unitary.norm_expUnitary_sub_one_le H).trans hH
    · simpa only [OneMemClass.coe_one, sub_self, norm_zero] using hσ.le
  have hclose (l : LatticeLink (Fin 2 → ZMod (towerSize 3 3 1)) (Fin 2)) :
      ‖((towerNewAverage (L := 3) (N := 3) (K := 1) contourFamily V₀ V 1 l :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
        levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 3 3 1 V₀ 1 l‖ ≤ 2 * σ := by
    erw [towerNewAverage_of_le _ _ _ le_rfl, levelFieldN_self, levelFieldN_self,
      hV, gaugeTransform_apply, two_mul]
    exact (CStarRing.norm_coe_unitary_mul_mul_inv_sub_le _ _ _).trans
      (add_le_add (hq _) (hq _))
  have hbase (l : LatticeLink (Fin 2 → ZMod (towerSize 3 3 1)) (Fin 2)) :
      ‖(V₀ l : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ σ := by
    simp only [V₀, toUnitaryLevelField, U₀, Pi.mulSingle_apply, apply_ite, hg, map_one]
    split_ifs
    · exact (Unitary.norm_expUnitary_sub_one_le H).trans hH
    · simpa only [OneMemClass.coe_one, sub_self, norm_zero] using hσ.le
  have hΩ : IsDomainSequence 3 3 1 1 12 Ω := isDomainSequence_univ 1 1 12
  have hε : 0 ≤ 2 * σ := by positivity
  obtain ⟨v, hv, hcancel, hext, hact⟩ :=
    exists_specialUnitary_normalizerReturnGauge_of_close (L := 3) (N := 3) (K := 1)
      contourFamily isContourChoice_contourFamily U₀ W rfl rfl Ω hΩ hlog hε hε
      (by apply lt_min <;> norm_num <;> linarith)
      (by
        intro _ _ j _ hj c _ _
        obtain rfl : j = 0 := by omega
        refine ⟨fun l _ ↦ hclose l, fun t ht ↦ ?_⟩
        erw [levelFieldN_self]
        have hlen : (blockLoopWord 3 c.dir t.2.1 t.2.2).length ≤ 18 := by
          simpa using length_blockLoopWord_le_of_mem ht c.dir
        have hp := norm_pathHolonomy_sub_one_le (U := V₀) (e := (Pi.single · 1))
          (x := torusBlockCenter 3 (towerSize 3 3 0) c.site)
          (w := blockLoopWord 3 c.dir t.2.1 t.2.2) (η := σ) (fun l _ ↦ hbase l)
        have hb := hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen :
          ((blockLoopWord 3 c.dir t.2.1 t.2.2).length : ℝ) ≤ 18) hσ.le)
        norm_num
        linarith only [hb, hσ₁])
      (by
        intro _ _ j _ hj _ _ l _ _
        obtain rfl : j = 0 := by omega
        exact hclose l)
  refine ⟨v, ?_, hv, hcancel, hext, hact⟩
  have hz : 0 ∈ levelSites 3 3 1 Ω 0 := by
    refine Finset.mem_image.2 ⟨levelEmbedN 3 3 1 0 0, Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩, towerIndex_levelEmbedN (by decide : 0 ≤ 1) _⟩
    exact Nat.findGreatest_eq (Finset.mem_univ _)
  intro he
  have hc := hcancel 0 (by decide) 0 hz
  erw [he, levelGaugeN_eq _ (by decide : 0 ≤ 1), Function.comp_apply, Pi.one_apply,
    map_one, one_mul] at hc
  exact hn' hc

/-- info:
'LatticeGauge.LargeField.exists_curved_ne_one_specialUnitary_normalizerReturnGauge_of_close'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_curved_ne_one_specialUnitary_normalizerReturnGauge_of_close

end LatticeGauge.LargeField
