/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReadingError
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedInteractionConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNativeConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerReadingCoercive

/-!
# The upper bound of the tuned initial mass on the native trajectory

Steps 7–10 of Theorem 5.16 (b) of QED3_supplement.tex l.4577–4623, in the carrier's
controlled-flow frame. The interaction estimate, calibration, reading identity and
coercivity are composed at the same tuning. There is no upper-reading premise.
The fresh charge ceiling is chosen after the fixed size exponent `r`.

This file does not identify that ceiling with the fixed source construction's ceiling,
and does not yet state the physical `chamberTunedPair` bound at every cutoff.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- Scaling the fine reference mass to a level gives the mass at the remaining depth. -/
theorem pow_mul_depthMass_eq {L K k : ℕ} (hL : 0 < L) (hk : k ≤ K) (mbar : ℝ) :
    (L : ℝ) ^ k * depthMass L mbar K = depthMass L mbar (K - k) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold depthMass
  calc (L : ℝ) ^ k * (mbar * (L : ℝ) ^ (Int.log L mbar⁻¹ - K))
      = mbar * ((L : ℝ) ^ (Int.log L mbar⁻¹ - K) * (L : ℝ) ^ (k : ℤ)) := by
          rw [zpow_natCast]
          ring
    _ = mbar * (L : ℝ) ^ (Int.log L mbar⁻¹ - (K - k : ℕ)) := by
      rw [← zpow_add₀ hL0]
      congr 2
      omega

/-- The source's `10⁻⁴` upper rate for the actual tuned initial mass, in the controlled
supplier's frame. The upper reading, terminal inequalities, norm and preceding mass
windows are discharged. The basis index retains the native density supplier's `Type`.
The fixed source ceiling and the all-cutoff physical statement are not asserted here. -/
theorem exists_chargeCeiling_chamberTunedFlowPair_fst_le_terminalRate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hLo : Odd L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, 1 ≤ p0 → ∀ r : ℕ, 2 ≤ r →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ) (e : ℕ → ℝ),
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (61 * (sizeConst * count₀) + 2) * e (stopLevel L m r T K vK) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 0 < mbar → e (stopLevel L m r T K vK) ≤ ē →
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 ≤
        1 / 10 ^ 4 * e (stopLevel L m r T K vK) ^ (3 / 4 - 10 * ε) * depthMass L mbar K := by
  classical
  obtain ⟨C₀, hC₀, HN⟩ :=
    exists_chargeCeiling_weightedCoeffNorm_chamberTunedFlowPair_stop_le hρ hρ1.le L hLo hα0 hα1
      bE hbE hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num)
    (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL : 1 < L := by omega
  intro κd hκ1 hκ2 ε hε hεbar hα p0 hp0 r hr
  filter_upwards [HN κd hκ1 hκ2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hLo hα0 hα1
      bE hbE hLfl κd hκ1 hκ2 ε hε hεbar hα,
    exists_chargeCeiling_flowPairNative_pi_eq_towerDensity hρ hρ1 L hLo hα0 hα1 bE hbE hLfl
      κd hκ1 hκ2 ε hε hεbar hα p0] with m HNm HCm HDm
  obtain ⟨ēN, hēN, HN⟩ := HNm p0
  obtain ⟨ēC, hēC, HC⟩ := HCm p0
  obtain ⟨ēD, hēD, HD⟩ := HDm
  obtain ⟨ēS, hēS, HS⟩ := exists_chargeCeiling_terminalReadingCalibration_stop L m r hL hε
    (zero_le_one.trans hC₀)
  refine ⟨min (min ēN (min ēC (min ēD ēS))) 1,
    lt_min (lt_min hēN (lt_min hēC (lt_min hēD hēS))) one_pos, ?_⟩
  intro T K vK mbar e he hsum hvK hscale h31 hT hK hmbar hstop
  have hstop1 := hstop.trans (min_le_right _ _)
  have hstopAll := hstop.trans (min_le_left _ _)
  have hstopN := hstopAll.trans (min_le_left _ _)
  have hstopC := hstopAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hstopD := hstopAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hstopS := hstopAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have CC := HC r T K vK mbar (61 * (sizeConst * count₀)) e he hsum hvK hr hscale h31 hT hK
    le_rfl hp0 hmbar hstopC
  dsimp only at CC
  obtain ⟨hP, -, -, -, -, -, Hb, -⟩ := CC
  let P := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r
  have hPf := congrArg Prod.fst hP
  dsimp only [Prod.fst] at hPf
  have hwindow : ∀ i < stopLevel L m r T K vK,
      |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 P.1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
    intro i hi
    change |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 i).1| ≤ _
    rw [hPf]
    have H := (Hb i hi.le).1
    calc _ ≤ 1 / 8 * e i ^ (3 / 4 - 8 * ε) := H
      _ ≤ e i ^ (3 / 4 - 8 * ε) := by
        have hp : 0 ≤ e i ^ (3 / 4 - 8 * ε) := by rw [he]; positivity
        linarith only [hp]
      _ = _ := by rw [he]
  have hstopEq := stopLevel_eq hL (by linarith : 0 < vK) hscale hT hK
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stopLevel L m r T K vK ≠ 0)
  have ht' : t + 1 = stopLevel L m r T K vK := ht.symm
  have htK : t + 1 ≤ K := by omega
  let N := L * (L ^ m * chamberFlowSide L m T K (t + 1))
  let u : Fin 2 ⊕ Fin 2 → ℂ := Pi.single (Sum.inl 0) 1
  have hu : ∑ σ, ‖u σ‖ ^ 2 = 1 := by
    simp [u, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]
  have DD := HD r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (by simpa [he] using hstopD)
    P.1 P.2 hwindow (fun _ _ _ ↦ 0) (by simp) t ht'
  dsimp only at DD
  obtain ⟨-, -, hRead⟩ := DD
  have NI := HN r T K vK mbar (61 * (sizeConst * count₀)) e he hsum hvK hr hscale h31 hT hK
    le_rfl hp0 hmbar hstopN t ht' (fun _ ↦ Real.pi / (e (t + 1) * N))
    (fun _ ↦ Real.pi / e (t + 1))
  subst he
  let e : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
  let μ := depthMass L mbar K
  have hq : 0 < e (t + 1) := Real.exp_pos _
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hμ : 0 < μ := depthMass_pos hL hmbar K
  have ERR := norm_quadraticReading_chamberInputDensity_pi_sub_le_terminalError L hρ.le hL
    (by omega : 1 ≤ t + 1) N (L ^ m) (L * chamberFlowSide L m T K (t + 1)) (by dsimp [N]; ring)
    rfl (L ^ (t + 1) * L ^ m)
    (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
    hq hC α ε (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 P.1 P.2 (t + 1) : ℂ)
    ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 P.1 (t + 1)).1 : ℂ)
    (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (fun _ _ ↦ 0)
    (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
      (fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 P.1 i).1) (t + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) hμ u hu
    (by simpa only [chamberFlowPairActivity_chamberFlowPairProduced] using NI)
  have hNcast : (N : ℝ) = (L : ℝ) *
      ((L : ℝ) ^ m * (chamberFlowSide L m T K (t + 1) : ℝ)) := by simp [N]
  have READ := hRead u
  rw [← hNcast] at READ
  erw [READ] at ERR
  let s := stopDepth L m r T vK
  have hs : K - (t + 1) = s := by dsimp [s]; omega
  have hμs : (L : ℝ) ^ (t + 1) * μ = depthMass L mbar s := by
    simpa only [μ, hs] using pow_mul_depthMass_eq (NeZero.pos L) htK mbar
  have hside := (unitSide_eq_chamberFlowSide hL13 hLo (by linarith : 0 < vK) hscale h31 hT
    (by omega : stopDepth L m r T vK ≤ K - (t + 1))).1
  have hNs : (N : ℝ) = (L : ℝ) ^ (T + s) := by
    have H : N = L ^ (T + s) := by dsimp [N]; rw [hs] at hside; nlinarith only [hside]
    exact_mod_cast H
  have heS : e (t + 1) = Real.exp (-depthLogCharge L vK s) := by dsimp [e]; rw [hs]
  have CAL := HS T vK mbar (by linarith) hscale hT hmbar
    (by rw [← heS]; simpa only [← ht'] using hstopS) (t + 1) (by omega)
  dsimp only at CAL
  let d := ((blockPenaltyCoeff (L : ℝ) (t + 1))⁻¹ + ((L : ℝ) ^ (t + 1) * μ)⁻¹)⁻¹
  let δ := 4 * C₀ ^ 2 * count₀ * ((L ^ m : ℕ) : ℝ)⁻¹ ^ 3 * e (t + 1) ^ (3 / 4 - 8 * ε)
  let x := e (t + 1) ^ (3 / 4 - 10 * ε)
  have hcal : (N : ℝ) ^ 3 * δ ≤ 1 / 10 ^ 5 * x * d := by
    dsimp only [δ, x, d]
    rw [Nat.cast_pow, hNs, hμs, heS]
    exact CAL
  have hδ : 0 ≤ δ := by dsimp [δ]; unfold count₀; positivity
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast NeZero.pos N)
  have hδbound : δ ≤ 1 / 10 ^ 5 * x * d :=
    (le_mul_of_one_le_left hδ hN3).trans hcal
  have hx : 0 ≤ x := (Real.rpow_pos_of_pos hq _).le
  have hx1 : x ≤ 1 := Real.rpow_le_one hq.le
    (by rw [ht']; exact hstop1) (by linarith)
  have hμ1 : (L : ℝ) ^ (t + 1) * μ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left (depthMass_le_one_div_pow_of_le hL hmbar htK)
      (pow_pos (by exact_mod_cast NeZero.pos L : (0 : ℝ) < L) (t + 1)).le
    simpa only [Nat.cast_pow, one_div, mul_inv_cancel₀
      (pow_ne_zero (t + 1) (by exact_mod_cast (NeZero.ne L) : (L : ℝ) ≠ 0))] using H
  have HUP : 0 < μ + P.1 →
      (towerReading L bE ρ (e 0) (fun _ ↦ Real.pi / e 0) μ (P.2 : ℂ) P.1 t N
        (fun i : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (i : ℕ))) ^ p0)
        (towerCurlScale L (Fin 3) (t + 1) • (fun _ ↦ Real.pi / (e (t + 1) * N)))
        ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)).re ≤
        d * (1 + 1 / 10 ^ 5 * x) := by
    intro _
    have H := Complex.re_le_norm
      ((towerReading L bE ρ (e 0) (fun _ ↦ Real.pi / e 0) μ (P.2 : ℂ) P.1 t N
        (fun i : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (i : ℕ))) ^ p0)
        (towerCurlScale L (Fin 3) (t + 1) • (fun _ ↦ Real.pi / (e (t + 1) * N)))
        ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)) - (d : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at H
    change ‖(towerReading L bE ρ (e 0) (fun _ ↦ Real.pi / e 0) μ (P.2 : ℂ) P.1 t N
        (fun i : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (i : ℕ))) ^ p0)
        (towerCurlScale L (Fin 3) (t + 1) • (fun _ ↦ Real.pi / (e (t + 1) * N)))
        ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)) - (d : ℂ)‖ ≤ δ at ERR
    nlinarith only [H, ERR, hδbound]
  have HM := le_mul_mul_of_re_towerReading_le L bE ρ (e 0) (fun _ ↦ Real.pi / e 0) μ
    (P.2 : ℂ) P.1 hL hρ.le hμ t N
    (fun i ↦ Real.rpow_pos_of_pos
      (lt_of_lt_of_le (by linarith : 0 < vK) (le_depthLogCharge hL.le _)) p0)
    _ _ (sum_norm_sq_rpow_smul_towerConstantMode N (fun _ ↦ Real.pi) u hu) hμ1 hx hx1
    (by positivity : 0 ≤ 1 / 10 ^ 5 * x) le_rfl HUP
  simpa only [ht', x, μ, P] using HM

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.pow_mul_depthMass_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pow_mul_depthMass_eq

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTunedFlowPair_fst_le_terminalRate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberTunedFlowPair_fst_le_terminalRate
