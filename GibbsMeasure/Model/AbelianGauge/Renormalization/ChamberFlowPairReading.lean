/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityActivityBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNativeConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStop

/-!
# The reading of Proposition 6.3 (b) along the pair trajectory

QED3_supplement.tex 4c4750b, Proposition 6.3 (b) (l.4938–4949), proof Steps 1–3 (l.4966–5040),
at the flows of the carrier: at every level `1 ≤ k ≤ k_*` whose window holds below `k`, the
tower reading `𝗓_k` at the normalised constant mode of the spinor `u = (1, 0, 0, 0)` satisfies
`Re 𝗓_k = d_k(μ_k) + Z_k(μ_k) (m_k - ξ)` with `|ξ| ≤ δ^♭_k = 4 K_pol M⁻³ e_k^{3/4-6ε}`. This file
owns:

* `AbelianGauge.exists_abs_le_re_eq_of_norm_sub_le`: a complex number within `Z δ` of the real
  number `d + Z m` (`Z > 0`) has real part `d + Z (m - ξ)` with `|ξ| ≤ δ`;
* `AbelianGauge.exists_chargeCeiling_re_towerReading_pi_eq_of_window`: the reading (b), the
  print's Steps 1–3 composed: the native identity (`TowerDensityNativeConstant`), the exact split
  and Step 3 (`ChamberInputDensityActivityBound`), the activity bound of the trajectory
  (`exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`, Proposition 16.2 of
  QEDConstruction) at the masses truncated after level `k - 1`.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 and its proof, Steps 1–3 (l.4927–5040).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell ChamberDirac Matrix

/-- **The real part of a number close to `d + Z m`**: for `Z > 0`, a complex `R` with
`|R - (d + Z m)| ≤ Z δ` (`d, Z, m, δ` real) has `Re R = d + Z (m - ξ)` for a real `ξ` with
`|ξ| ≤ δ` (the print's `𝗓_k = d_k + Z_k (m_k - κ_k)` read in its real part). -/
theorem exists_abs_le_re_eq_of_norm_sub_le {R : ℂ} {d Z m δ : ℝ} (hZ : 0 < Z)
    (h : ‖R - ((d : ℂ) + (Z : ℂ) * (m : ℂ))‖ ≤ Z * δ) :
    ∃ ξ : ℝ, |ξ| ≤ δ ∧ R.re = d + Z * (m - ξ) := by
  refine ⟨(d + Z * m - R.re) / Z, ?_, ?_⟩
  · have hre : |d + Z * m - R.re| ≤ ‖R - ((d : ℂ) + (Z : ℂ) * (m : ℂ))‖ := by
      calc |d + Z * m - R.re| = |(R - ((d : ℂ) + (Z : ℂ) * (m : ℂ))).re| := by
            rw [← abs_neg]
            congr 1
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_im, mul_zero, sub_zero]
            ring
        _ ≤ ‖R - ((d : ℂ) + (Z : ℂ) * (m : ℂ))‖ := Complex.abs_re_le_norm _
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    linarith
  · rw [mul_sub, mul_div_cancel₀ _ hZ.ne']
    ring

/-- WEAKER than the print, said first: an existential threshold on the cube exponent `m` and an
existential charge ceiling, the identity read in its real part, at one bare mass `m̄` (the
independence of `m̄` is `towerReading_depthMass_eq_of_mem_class`); the range `0 < ρ < 1` is the
print's (QED3_supplement.tex 4c4750b l.73, QED3.tex 31a47c5 l.10244).
**Proposition 6.3 (b), the reading, along the pair trajectory** (QED3_supplement.tex 4c4750b
l.4938–4949; proof Steps 1–3, l.4966–5040), at every level `k = t + 1 ≤ k_*` with the window
`|m_j| ≤ w_j` asked for `j < k` only (the print's hypothesis, l.4939): in the frame of
`exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window` (every rate of the window,
`0 < ε ≤ 1/200` with `1 - ε < α`, eventually in the cube exponent `m`, a charge ceiling at the
stop), for the flow of `(m̄; m_in)` the real part of the tower reading `𝗓_k` at the normalised
constant mode of `u = (1, 0, 0, 0)`, at the reference mass `μ̂_K = depthMass m̄ K`, vacuum `0` and
added mass `m_in`, is `d_k(μ_k) + Z_k(μ_k) (m_k - ξ)` with `μ_k = L^k μ̂_K`,
`d_k = b_k μ_k / (b_k + μ_k)`, `Z_k = b_k² / (b_k + μ_k)²` and
`|ξ| ≤ 4 K_pol M⁻³ e_k^{2ε} e_k^{3/4-8ε} = δ^♭_k`, `M = L^m`. -/
theorem exists_chargeCeiling_re_towerReading_pi_eq_of_window {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ t, t + 1 ≤ stopLevel L m r T K vK → ∀ mIn : ℝ, (∀ i < t + 1,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∃ ξ : ℝ, |ξ| ≤ 4 * count₀ * (((L : ℝ) ^ m) ^ 3)⁻¹ *
          Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (2 * ε) *
            Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (3 / 4 - 8 * ε) ∧
        (towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K)
          ((0 : ℝ) : ℂ) mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
          (towerCurlScale L (Fin 3) (t + 1) • fun _ ↦ Real.pi /
            (Real.exp (-depthLogCharge L vK (K - (t + 1))) *
              (L * (L ^ m * chamberFlowSide L m T K (t + 1)) : ℕ)))
          (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
            towerConstantMode (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
              (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1))).re =
          blockPenaltyCoeff L (t + 1) * ((L : ℝ) ^ (t + 1) * depthMass L mbar K) /
              (blockPenaltyCoeff L (t + 1) + (L : ℝ) ^ (t + 1) * depthMass L mbar K) +
            blockPenaltyCoeff L (t + 1) ^ 2 /
                (blockPenaltyCoeff L (t + 1) + (L : ℝ) ^ (t + 1) * depthMass L mbar K) ^ 2 *
              ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 - ξ) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hκ0 : 0 ≤ decay₀ := by
    unfold decay₀
    positivity
  have hκ : decay₀ ≤ κd := by linarith
  filter_upwards
    [exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1.le L hL hL8 hL2400 hα0
      hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HN HB
  obtain ⟨ē₁, hē₁, HN⟩ := HN
  obtain ⟨ē₂, hē₂, HB⟩ := HB p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop t
    ht mIn hμ ↦ ?_⟩
  have H := HN r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_left _ _)) t
    ht mIn 0 hμ (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl)
  dsimp only at H
  obtain ⟨hA, -, hR⟩ := H
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (t + 1))) := Real.exp_pos _
  have hμ' : ∀ i < stopLevel L m r T K vK,
      |(fun n ↦ if n < t + 1 then
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1 else 0) i| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i _ ↦ by
    dsimp only
    split_ifs with hi
    · exact hμ i hi
    · rw [abs_zero]
      exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hB := HB r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_right _ _)) _
    hμ' (t + 1) ht
  have hcongr := chamberFlowPairActivity_congr ρ L m T K vK ε α κd bE mbar p0
    (μ := fun n ↦ if n < t + 1 then
      (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1 else 0)
    (μ' := fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) (t + 1)
    (fun i hi ↦ ite_eq_left hi)
  rw [hcongr] at hB
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε t
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he
    (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
      (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) (t + 1))
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd t _).symm.trans_le (hB.1.trans hB.2.1))
  have hE : activityNorm (fun g : ActivityLeg (L ^ (t + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (t + 1)))) (L ^ (t + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (-1 / 4 : ℝ))
          (Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
      (size (L * chamberFlowSide L m T K (t + 1)))
      (connectionDomain (ι := Fin 3) (L ^ (t + 1))
        (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε 1)
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε 2)
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε 3)
        (Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (-1 + 2 * ε))
        (Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (-1 + 3 * ε)))
      (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
        (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
          (t + 1)).1.1) ≤
      ENNReal.ofReal (4 * Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (1 / 4 - 6 * ε)) := by
    rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  have hζ := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain L (t + 1)
    (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ m) he
    (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε)) hA
  have hside : 1 ≤ chamberFlowSide L m T K (t + 1) := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hsc : 2 * (L ^ (t + 1) * L ^ m) <
      L ^ (t + 1) * (L * (L ^ m * chamberFlowSide L m T K (t + 1))) := by
    have hab : 0 < L ^ (t + 1) * L ^ m := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    have hLs : 3 ≤ L * chamberFlowSide L m T K (t + 1) :=
      le_trans (by norm_num) (Nat.mul_le_mul hL13 hside)
    calc 2 * (L ^ (t + 1) * L ^ m) < 3 * (L ^ (t + 1) * L ^ m) := by omega
      _ ≤ (L * chamberFlowSide L m T K (t + 1)) * (L ^ (t + 1) * L ^ m) :=
          Nat.mul_le_mul_right _ hLs
      _ = L ^ (t + 1) * (L * (L ^ m * chamberFlowSide L m T K (t + 1))) := by ring
  have hu₀ : ∑ σ, ‖(Pi.single (Sum.inl 0) (1 : ℂ) : Fin 2 ⊕ Fin 2 → ℂ) σ‖ ^ 2 = 1 := by
    rw [Fintype.sum_eq_single (Sum.inl 0) fun σ hσ ↦ by
      rw [Pi.single_eq_of_ne hσ, norm_zero]
      norm_num]
    rw [Pi.single_eq_same, norm_one, one_pow]
  have hdm : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hC := norm_quadraticReading_chamberInputDensity_pi_sub_le_activityNorm L hρ.le hL1
    (k := t + 1) (by omega) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ m)
    (L * chamberFlowSide L m T K (t + 1)) (by ring) rfl (L ^ (t + 1) * L ^ m) hsc
    (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1) he α
    (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn 0 (t + 1) : ℂ)
    ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
    (fun _ _ ↦ 0)
    (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
      (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) (t + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
    hκ (by positivity) (Real.rpow_pos_of_pos he _).le hE hζ hdm (Pi.single (Sum.inl 0) 1) hu₀
  have hΨ : (((L * (L ^ m * chamberFlowSide L m T K (t + 1)) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) •
        towerConstantMode (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi)
          (Pi.single (Sum.inl 0) (1 : ℂ) : Fin 2 ⊕ Fin 2 → ℂ)) =
      (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
        towerConstantMode (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi)
          (Pi.single (Sum.inl 0) (1 : ℂ) : Fin 2 ⊕ Fin 2 → ℂ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [hΨ, hR] at hC
  have hb : 0 < blockPenaltyCoeff (L : ℝ) (t + 1) :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r))
      (sub_le_blockPenaltyCoeff hL1r (by omega : 1 ≤ t + 1))
  have hμk : 0 < (L : ℝ) ^ (t + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by linarith) _) hdm
  have hZ : 0 < (blockPenaltyCoeff L (t + 1) /
      ((L : ℝ) ^ (t + 1) * depthMass L mbar K + blockPenaltyCoeff L (t + 1))) ^ 2 :=
    pow_pos (div_pos hb (by linarith)) 2
  have hexp : Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (1 / 2 : ℝ) *
      Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (1 / 4 - 6 * ε) =
        Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (2 * ε) *
          Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (3 / 4 - 8 * ε) := by
    rw [← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have hδeq : (blockPenaltyCoeff L (t + 1) /
      ((L : ℝ) ^ (t + 1) * depthMass L mbar K + blockPenaltyCoeff L (t + 1))) ^ 2 *
      (Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (1 / 2 : ℝ) *
        (4 * Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (1 / 4 - 6 * ε)) * count₀ *
          (((L ^ m : ℕ) : ℝ) ^ 3)⁻¹) =
      (blockPenaltyCoeff L (t + 1) /
        ((L : ℝ) ^ (t + 1) * depthMass L mbar K + blockPenaltyCoeff L (t + 1))) ^ 2 *
      (4 * count₀ * (((L : ℝ) ^ m) ^ 3)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (2 * ε) *
          Real.exp (-depthLogCharge L vK (K - (t + 1))) ^ (3 / 4 - 8 * ε)) := by
    rw [Nat.cast_pow]
    linear_combination (4 * (blockPenaltyCoeff L (t + 1) /
      ((L : ℝ) ^ (t + 1) * depthMass L mbar K + blockPenaltyCoeff L (t + 1))) ^ 2 * count₀ *
        (((L : ℝ) ^ m) ^ 3)⁻¹) * hexp
  rw [hδeq] at hC
  obtain ⟨ξ, hξ, hre⟩ := exists_abs_le_re_eq_of_norm_sub_le hZ hC
  refine ⟨ξ, hξ, hre.trans ?_⟩
  rw [inv_add_inv hb.ne' hμk.ne', inv_div, div_pow, add_comm ((L : ℝ) ^ (t + 1) * _)]

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_abs_le_re_eq_of_norm_sub_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_abs_le_re_eq_of_norm_sub_le

/-- info:
'AbelianGauge.exists_chargeCeiling_re_towerReading_pi_eq_of_window' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_re_towerReading_pi_eq_of_window
