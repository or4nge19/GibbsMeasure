/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInteractionConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFlowMass

/-!
# The tuned interaction at a constant photon field

The first estimate of Step 9 of Theorem 5.16 (QED3_supplement.tex l.4596–4600),
at the produced activity and mass of `chamberTunedFlowPair`. The controlled-pair
supplier gives the terminal mass zero and the norm bound, and the flow scales
supply every geometric premise of `TerminalInteractionConstant`.

The supplier's frame remains explicit: eventually in the cube exponent, one charge
ceiling for each `p₀`, the flow scale hypotheses, its charge-sum condition and `p₀ ≥ 1`.
This is the interaction estimate on that trajectory; it is not Theorem 5.16 (b).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- The actual tuned stop interaction obeys Step 9's weighted norm estimate, at every
constant field and character, in the controlled-pair supplier's frame. Neither terminal
mass zero nor an activity, domain, field-row or polymer-count bound is a premise. -/
theorem exists_chargeCeiling_weightedCoeffNorm_chamberTunedFlowPair_stop_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ) (e : ℕ → ℝ),
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      e (stopLevel L m r T K vK) ≤ ē →
      let P := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r
      ∀ j, j + 1 = stopLevel L m r T K vK →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      weightedCoeffNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (fun _ ↦ C₀⁻¹ * e (j + 1) ^ (-1 / 4 + ε))
        (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m)
            (L * chamberFlowSide L m T K (j + 1)) x.1)
          (e (j + 1)) α αχ
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 P.1 (j + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (extendFamily _
            (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 P.1 (j + 1)).2.1.1)
          (chamberPhotonField L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) rfl
            (fun l ↦ f l.dir)) 0) ≤
        4 * e (j + 1) ^ (1 / 4 - 6 * ε) *
          (count₀ * (L * chamberFlowSide L m T K (j + 1) : ℕ) ^ 3) := by
  obtain ⟨C₀, hC₀, M₀, Hnorm⟩ :=
    exists_weightedCoeffNorm_chamberStepInteraction_dirConst_le hρ hα0 hα1
  have hL13 : 13 ≤ L := le_trans (by norm_num)
    (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL : 1 < L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  refine ⟨C₀, hC₀, fun κd hκ1 hκ2 ε hε hεbar hα ↦ ?_⟩
  have hp := (tendsto_pow_atTop_atTop_of_one_lt hLr).eventually
    (eventually_ge_atTop (max (5 : ℝ) M₀))
  filter_upwards
    [exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1 L hLo hα0 hα1 bE
      hbE hLfl κd hκ1 hκ2 ε hε hεbar hα, hp] with m Hm hMp
  intro p0
  obtain ⟨ē, hē, H⟩ := Hm p0
  refine ⟨min ē 1, lt_min hē one_pos, ?_⟩
  intro r T K vK mbar c e he hsum hvK hr hscale h31 hT hK hc hp0 hmbar hstop
  have hctrl := H r T K vK mbar c e he hsum hvK hr hscale h31 hT hK hc hp0 hmbar
    (hstop.trans (min_le_left _ _))
  subst he
  let e : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
  dsimp only at hctrl ⊢
  obtain ⟨hP, -, -, hmzero, -, -, Hb, -⟩ := hctrl
  rw [hP]
  dsimp only [Prod.fst]
  intro j hj f αχ
  have hdata := chamberFlowSide_data_of_stopDepth_lt hL13 hLo (by linarith : 0 < vK)
    hscale h31 hT hK
  have hjK : j + 1 ≤ K := hj.le.trans hdata.2.1
  have hside : 13 ≤ chamberFlowSide L m T K (j + 1) := (hdata.2.2.2 _ hj.le).2
  have hM5 : (5 : ℝ) ≤ (L : ℝ) ^ m := (le_max_left _ _).trans hMp
  have hM₀ : M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact (le_max_right _ _).trans hMp
  have hM4 : 4 < L ^ m := by exact_mod_cast (by linarith : (4 : ℝ) < (L : ℝ) ^ m)
  have hμ : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by linarith) _) (depthMass_pos hL hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 := by
    have Hμ := mul_le_mul_of_nonneg_left (depthMass_le_one_div_pow_of_le hL hmbar hjK)
      (pow_pos (by linarith : (0 : ℝ) < L) (j + 1)).le
    rw [Nat.cast_pow, mul_one_div_cancel (pow_ne_zero _ (by linarith : (L : ℝ) ≠ 0))] at Hμ
    exact Hμ
  have hepos : 0 < e (j + 1) := Real.exp_pos _
  have he1 : e (j + 1) ≤ 1 := by rw [hj]; exact hstop.trans (min_le_right _ _)
  have hκ0 : 0 ≤ decay₀ := by unfold decay₀; positivity
  have hκ : decay₀ ≤ κd := by linarith
  have hMpos : 0 < L ^ m := pow_pos (NeZero.pos L) m
  have h4K : 4 ≤ L * chamberFlowSide L m T K (j + 1) :=
    (by omega : 4 ≤ chamberFlowSide L m T K (j + 1)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos L))
  have hN3 : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := by
    calc 3 * L ^ m + 1 ≤ 4 * L ^ m := by omega
      _ ≤ (L * chamberFlowSide L m T K (j + 1)) * L ^ m :=
        Nat.mul_le_mul_right _ h4K
      _ = _ := by ring
  have h13 := thirteen_mul_le_of_mul_eq (by omega : 1 ≤ L) hside
    (mul_assoc L (L ^ m) (chamberFlowSide L m T K (j + 1)))
  have hweights := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hn := Hnorm L hLo hL (j + 1)
    (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m)
    (L * chamberFlowSide L m T K (j + 1)) (by omega) (by ring) hLo.pow hM4 hN3 h13 hM₀
    _ (e (j + 1)) ε κd hμ.le hμ1 hepos he1 hε.le hκ
    (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
      (tunedFlowMass (stopLevel L m r T K vK) L (fun i ↦ e i ^ (3 / 4 - 8 * ε))
        (fun i ↦ e i ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) 0) (j + 1)).2 f αχ
  have hz : (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
      (tunedFlowMass (stopLevel L m r T K vK) L (fun i ↦ e i ^ (3 / 4 - 8 * ε))
        (fun i ↦ e i ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) 0) (j + 1)).1 = 0 := by
    rw [hj]
    exact hmzero
  have hbound := (Hb (j + 1) hj.le).2.2.1
  erw [hz, Complex.ofReal_zero]
  simpa only [Nat.cast_pow] using
    hn.trans (mul_le_mul_of_nonneg_right hbound (by unfold count₀; positivity))

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberTunedFlowPair_stop_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberTunedFlowPair_stop_le
