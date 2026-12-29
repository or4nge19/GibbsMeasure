/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairJunctionWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairJunctionTop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairProjectedWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryReading

/-!
# The estimate (J) at the native pair: the junctions with two top tori, and every junction

QED3_supplement.tex 4c4750b, Proposition 6.3 (d) (l.4957–4964; proof Step 7, l.5114–5127) at
the native pair `chamberTunedPair`, at the constants of the common pair theorem
(`ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`). The top torus `R` of the class
`I_{L^i}` is the top torus of the class `I_{L^{i+1}}` (`r_K = L r_{K+1}`, `Jr = 1`) or its
reference torus (`r_K = r_{K+1}`, `Jr = L`), l.5115–5119. This file owns:

* `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_reference`: (J) at the junctions
  with `Jr = L`, with NO premise on the flows. The flow of `(m_b; φ_N(m_b))` on `R` under the
  scheme of `L^{i+1}` is the flow at the projected photon family `chamberFlowProjectedFamily`
  (l.4941–4944): its windows `w_k/8` are
  `eventually_exists_chargeCeiling_abs_chamberFlowPairProducedOf_projected_tunedFlowPair_le`
  (l.5121), its reading is `exists_chargeCeiling_re_towerReading_pi_eq_of_window_projected`, and
  the two schemes name the same stop, charges, sides and reading number
  (`StoppingScaleNextClass`). NO slope one is used for that flow: the estimate is
  `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerWindow`.
* `eventually_exists_chargeCeiling_chamberTunedPair_junction`: (J) at every junction, the
  premise `hjunction` of `eventually_exists_chamberTunedPair_half_le_of_anchor_junction` at
  those constants, with `N_J = 3`; the two cases are `depthSizeExp_zero_eq_or_eq_succ_sub_half_log`.

The torus `R`'s own flow under the letters of `L^{i+1}` is named nowhere. NARROWER THAN THE
PRINT: the constants above, where the control of the tuned pair on the reference torus is
proved. Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 l.4927–4965, proof Steps 5 and 7 l.5075–5096,
  l.5114–5127.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- NO PREMISE ON THE FLOWS. HYPOTHESIS, said first: `i_0(v) = i_0(v')` for
`v = -log(e L^{i/2})`, `v' = -log(e L^{(i+1)/2})`, that is `r_K = r_{K+1}`: the top torus of
the class `I_{L^i}` is the reference torus of the class `I_{L^{i+1}}` (`Jr = L`; the other
case of `depthSizeExp_zero_eq_or_eq_succ_sub_half_log` is `Jr = 1`). CONSTANTS: `ε = 1/200`,
`α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`, those of
`eventually_exists_chargeCeiling_abs_chamberFlowPairProducedOf_projected_tunedFlowPair_le`.
WEAKER than the print in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink` (an existential threshold on the
block exponent `n`, an existential ceiling on `e L^{(i+1)/2}`, the step maps truncated, the
extractions real parts); `N + i ≥ 3` stands for `N ≥ N_min`.

**(J) at the junctions with two top tori** (QED3_supplement.tex 4c4750b, Proposition 6.3 (d),
l.4957–4964; proof Step 7, l.5114–5127, in the case `R < R_top(e; Lh)`): for `x ∈ I_{L^i}` with
`x - m_b ≤ (w_⋆/a_⋆)/2`, `m_b = L^{-(i+1)}`, `φ(x) - φ(m_b) ≥ -(w_⋆/a_⋆)/6`. Proof:
`eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerWindow` at the masses of the
flow at `chamberFlowProjectedFamily` on the side `T_r`, `T_r + 1 = n + i_0`, from the tuned mass
of `m_b`, in the letters `(T_r, N + i + 1, v - (log L)/2)`: its windows `w_k/8` and its reading
are the two theorems named in the module docstring, and the letters of the two classes name the
same stop, charges and sides (`stopLevel_sub_half_log`, `depthLogCharge_sub_half_log_succ_sub`,
`chamberFlowSide_succ_cutoff`), hence the same reading number (`towerReading_eq_of_add_eq`,
`towerReading_pi_congr`). -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_junction_of_reference
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ N i : ℕ,
      e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → 3 ≤ N + i →
      depthSizeExp L 2 (-Real.log (e * Real.sqrt ((L : ℝ) ^ i))) 0 =
        depthSizeExp L 2 (-Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1)))) 0 →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L n 2 (n + depthSizeExp L 2 v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          bE x ((9 : ℕ) : ℝ) N e).1
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤
          es ^ (3 / 4 - 8 * orderedEpsilon) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * orderedEpsilon) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹ := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hp0 : (1 : ℝ) ≤ ((9 : ℕ) : ℝ) := by norm_num
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1n : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL0 : (0 : ℝ) < L := by linarith
  have hpow : ∀ j : ℕ, (0 : ℝ) < (L : ℝ) ^ j := fun j ↦ pow_pos hL0 j
  have hc0 : (0 : ℝ) ≤ 61 * (sizeConst * count₀) := by linarith [one_le_sizeConst_mul_count₀]
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerWindow hρ hρ1
      L hL hLfl hα0 hα1 bE hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα
      ((9 : ℕ) : ℝ) hp0 2 le_rfl,
    eventually_exists_chargeCeiling_abs_chamberFlowPairProducedOf_projected_tunedFlowPair_le hρ
      hρ1 L hL hLfl bE hbE,
    exists_chargeCeiling_re_towerReading_pi_eq_of_window_projected hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ),
    eventually_ge_atTop 1] with n HJ HW HD hn1
  obtain ⟨ē₁, hē₁, HJ⟩ := HJ
  obtain ⟨ē₂, hē₂, HW⟩ := HW
  obtain ⟨ē₃, hē₃, HD⟩ := HD
  obtain ⟨ē₄, hē₄, hsc⟩ :=
    exists_chargeCeiling_scaleSmallness_of_three_le hL1n hε0 (r := 2) le_rfl hc0 hē₃
  refine ⟨min (min ē₁ ē₂) ē₄, lt_min (lt_min hē₁ hē₂) hē₄, fun e he N i hei h3 hJr ↦ ?_⟩
  have hc1 := hei.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 := hei.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc4 := hei.trans (min_le_right _ _)
  have hmono : e * Real.sqrt ((L : ℝ) ^ i) ≤ e * Real.sqrt ((L : ℝ) ^ (i + 1)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hL1.le (Nat.le_succ i))) he.le
  have H' := HJ e he N i (hmono.trans hc1) h3
  dsimp only at H' ⊢
  obtain ⟨vc, hvc⟩ : ∃ vc : ℝ, vc = -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) := ⟨_, rfl⟩
  rw [← hvc] at H' hJr ⊢
  rw [neg_log_mul_sqrt_pow_succ (NeZero.pos L) he i, ← hvc] at hJr
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℕ, Tr + 1 = n + depthSizeExp L 2 vc 0 :=
    ⟨n + depthSizeExp L 2 vc 0 - 1, by omega⟩
  have hTrb : Tr + 1 = n + depthSizeExp L 2 (vc - Real.log L / 2) 0 := by
    rw [← hJr]
    exact hTr
  rw [← hTr] at H' ⊢
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = (chamberTunedPair ρ L n 2 orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) bE ((L : ℝ) ^ (i + 1))⁻¹ ((9 : ℕ) : ℝ) N e).1 := ⟨_, rfl⟩
  rw [← hm₀] at H' ⊢
  intro x hx1 hx2 hxs
  -- the junction point in its own class
  have hmb0 : (0 : ℝ) < ((L : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (hpow _)
  have hmb1 : ((L : ℝ) ^ (i + 1 + 1))⁻¹ < ((L : ℝ) ^ (i + 1))⁻¹ := by
    rw [inv_lt_inv₀ (hpow _) (hpow _)]
    exact pow_lt_pow_right₀ hL1 (Nat.lt_succ_self _)
  have hmble : ((L : ℝ) ^ (i + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le)
  have hclsb : (Int.log L (((L : ℝ) ^ (i + 1))⁻¹)⁻¹).toNat = i + 1 :=
    toNat_intLog_inv_eq_of_mem_class hL1n hmb1 le_rfl
  have hsqb : e * √(L ^ (Int.log L (((L : ℝ) ^ (i + 1))⁻¹)⁻¹).toNat : ℕ) =
      e * Real.sqrt ((L : ℝ) ^ (i + 1)) := by
    rw [hclsb, Nat.cast_pow]
  have hvb : vc - Real.log L / 2 = -Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1))) := by
    rw [neg_log_mul_sqrt_pow_succ (NeZero.pos L) he i, ← hvc]
  have hN3b : 3 ≤ N + (Int.log L (((L : ℝ) ^ (i + 1))⁻¹)⁻¹).toNat := by
    rw [hclsb]
    omega
  -- the frames of the two schemes
  have hsqc : e * √((L ^ i : ℕ) : ℝ) ≤ ē₄ := by
    rw [Nat.cast_pow]
    exact hmono.trans hc4
  have hsqb' : e * √((L ^ (i + 1) : ℕ) : ℝ) ≤ ē₄ := by
    rw [Nat.cast_pow]
    exact hc4
  obtain ⟨-, hvc15, hscc, -, hTic, hsdc, -⟩ := hsc n i N e he hsqc h3 vc (Tr + 1) (N + i)
    (fun j ↦ Real.exp (-depthLogCharge L vc (N + i - j))) (by rw [hvc, Nat.cast_pow])
    (Or.inl hTr) rfl rfl
  obtain ⟨-, hvb15, hscb, h31b, hTib, hsdb, hstopb⟩ := hsc n (i + 1) N e he hsqb'
    (by omega) (vc - Real.log L / 2) Tr (N + i + 1)
    (fun j ↦ Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - j)))
    (by rw [hvb, Nat.cast_pow]) (Or.inr hTrb) (by omega) rfl
  have hvc0 : (0 : ℝ) < vc := by linarith
  have hvb1 : (1 : ℝ) ≤ vc - Real.log L / 2 := by linarith
  have hE2 : stopLevel L n 2 Tr (N + i + 1) (vc - Real.log L / 2) =
      stopLevel L n 2 (Tr + 1) (N + i) vc := stopLevel_sub_half_log hL1n hvc0 hscc hTic hsdc
  have hteq := (stopLevel_eq hL1n hvc0 hscc hTic hsdc).1
  have htK : stopLevel L n 2 (Tr + 1) (N + i) vc ≤ N + i := by omega
  have hE1 : ∀ j, j ≤ N + i → depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - j) =
      depthLogCharge L vc (N + i - j) := fun j hj ↦ depthLogCharge_sub_half_log_succ_sub L vc hj
  have hNN : (L : ℝ) ^ N * ((L : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ (hpow N).ne'
  -- the tuned mass of the lower class is the tuned mass of its top flow
  have hpair : chamberTunedPair ρ L n 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE
      ((L : ℝ) ^ (i + 1))⁻¹ ((9 : ℕ) : ℝ) N e =
      chamberTunedFlowPair L n (Tr + 1) (N + i + 1) (vc - Real.log L / 2) orderedEpsilon
        (399 / 400) (7 * decay₀ + 7) ρ bE ((L : ℝ) ^ (i + 1))⁻¹ ((9 : ℕ) : ℝ) 2 := by
    have hK' : N + (i + 1) = N + i + 1 := (Nat.add_assoc N i 1).symm
    unfold chamberTunedPair
    rw [ite_eq_left hN3b, hsqb, ← hvb, ← hTrb, hclsb, hK']
  have hm₀' : m₀ = (chamberTunedFlowPair L n (Tr + 1) (N + i + 1) (vc - Real.log L / 2)
      orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE ((L : ℝ) ^ (i + 1))⁻¹
      ((9 : ℕ) : ℝ) 2).1 := by
    rw [hm₀, hpair]
  -- the flow of the lower class on the torus, at the projected photon family
  have HWb := HW ((L : ℝ) ^ (i + 1))⁻¹ hmb0 hmble e he (hsqb.le.trans hc2)
    (vc - Real.log L / 2) Tr (by rw [hsqb, hvb]) hTrb N (N + i + 1)
    (by rw [hclsb]; omega) (by omega)
  obtain ⟨ub, hub⟩ : ∃ ub : ℕ → ℝ, ∀ k, ub k =
      (chamberFlowPairProducedOf ρ L n Tr (N + i + 1) (vc - Real.log L / 2) orderedEpsilon
        (399 / 400) (7 * decay₀ + 7) ((L : ℝ) ^ (i + 1))⁻¹ ((9 : ℕ) : ℝ)
        (chamberFlowProjectedFamily L hL n Tr (N + i + 1) bE) m₀ k).1 :=
    ⟨fun k ↦ (chamberFlowPairProducedOf ρ L n Tr (N + i + 1) (vc - Real.log L / 2) orderedEpsilon
      (399 / 400) (7 * decay₀ + 7) ((L : ℝ) ^ (i + 1))⁻¹ ((9 : ℕ) : ℝ)
      (chamberFlowProjectedFamily L hL n Tr (N + i + 1) bE) m₀ k).1, fun _ ↦ rfl⟩
  refine H' ub ?_ ?_ ?_ x hx1 hx2 hxs
  · rw [hub]
    change m₀ = _
    linear_combination (-m₀) * hNN
  · intro k hk1 hkt hwin
    have hkK : k ≤ N + i := hkt.trans htK
    obtain ⟨ξ, hξ, hre⟩ := HD 2 Tr (N + i + 1) (vc - Real.log L / 2) ((L : ℝ) ^ (i + 1))⁻¹ hvb1
      le_rfl hscb h31b hTib hsdb hmb0 hstopb (k - 1) (by rw [hE2]; omega) m₀ (fun j hj ↦ by
        rw [hE1 j (by omega), ← hub]
        exact hwin j (by omega))
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk, hE1 k hkK] at hξ
    refine ⟨ξ, hξ, ?_⟩
    have hdm : depthMass L ((L : ℝ) ^ (i + 1))⁻¹ (N + i + 1) =
        ((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ N)⁻¹ := by
      have h := depthMass_eq_bareMass L hmb0 hmble N
      rw [hclsb] at h
      rw [show N + i + 1 = N + (i + 1) by omega, h, zpow_neg, zpow_natCast]
    have hB := towerReading_pi_congr L bE ρ
      (q := Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1)))
      (q' := Real.exp (-depthLogCharge L vc (N + i)))
      (by rw [depthLogCharge_sub_half_log_succ]) ((L : ℝ) ^ N)⁻¹ ((0 : ℝ) : ℂ)
      ((((L : ℝ) ^ (i + 1))⁻¹ + (L : ℝ) ^ N * m₀ - 1) * ((L : ℝ) ^ N)⁻¹) (k - 1) n
      (S := chamberFlowSide L n Tr (N + i + 1) (k - 1 + 1))
      (S' := chamberFlowSide L n (Tr + 1) (N + i) (k - 1 + 1))
      (chamberFlowSide_succ_cutoff L n Tr (by omega))
      (qb := fun j : Fin (k - 1 + 1) ↦
        depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - (k - 1 - (j : ℕ))) ^ ((9 : ℕ) : ℝ))
      (qb' := fun j : Fin (k - 1 + 1) ↦
        depthLogCharge L vc (N + i - (k - 1 - (j : ℕ))) ^ ((9 : ℕ) : ℝ))
      (funext fun j ↦ by rw [hE1 _ (by omega)])
      (ek := Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - (k - 1 + 1))))
      (ek' := Real.exp (-depthLogCharge L vc (N + i - (k - 1 + 1))))
      (by rw [hE1 _ (by omega)])
    refine (congrArg Complex.re ((towerReading_eq_of_add_eq L bE ρ _ _ _ _ _ hρ.le
      (depthMass_pos hL1n hmb0 _) (inv_pos.2 (hpow N))
      (by rw [hdm]; linear_combination (-m₀) * hNN) ((0 : ℝ) : ℂ)
      _ _ _ _ _).trans hB)).symm.trans (hre.trans ?_)
    rw [hk, hub, ite_eq_right (by omega : ¬k = 0), hdm,
      show (L : ℝ) ^ k * (((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ N)⁻¹) =
        ((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹) by ring]
  · intro k hk
    have h8 := HWb k (by rw [hE2]; exact hk)
    rw [← hm₀', hE1 k (hk.trans htK)] at h8
    rw [hub]
    linarith

/-- NO PREMISE: this is the premise `hjunction` of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction` (QED3_supplement.tex 4c4750b,
Proposition 6.3 (d), l.4957–4964), a theorem at the constants of the common pair theorem.
CONSTANTS, said first: `ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`; the
threshold is `N_J(e, i) = 3`, which gives `N + i ≥ 3` (the print: `N ≥ N_min`). WEAKER than the
print in the frame of `eventually_exists_chargeCeiling_chamberTunedPair_massLink` (an existential
threshold on the block exponent `n`, an existential ceiling on `e L^{(i+1)/2}`, the step maps
truncated, the extractions real parts). NARROWER THAN THE PRINT: those constants.

**(J) at the native pair** (QED3_supplement.tex 4c4750b, Proposition 6.3 (d), l.4957–4964;
proof Step 7, l.5114–5127): at every junction `m_b = L^{-(i+1)}` of the classes `I_{L^{i+1}}`
and `I_{L^i}` below the ceiling, for `x ∈ I_{L^i}` with `x - m_b ≤ (w_⋆/a_⋆)/2`,
`φ(x) - φ(m_b) ≥ -(w_⋆/a_⋆)/6`, with `w_⋆/a_⋆ = e_⋆^{3/4-8ε} L^{s_⋆}/L^i`. Proof: `r_K` is
`r_{K+1}` or `L r_{K+1}` (`depthSizeExp_zero_eq_or_eq_succ_sub_half_log`, l.5116–5118); the
second case is `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_top`, the first
`eventually_exists_chargeCeiling_chamberTunedPair_junction_of_reference`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_junction
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∃ (ē : ℝ) (NJ : ℝ → ℕ → ℕ), 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ N : ℕ, NJ e i ≤ N →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L m 2 (m + depthSizeExp L 2 v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          bE x ((9 : ℕ) : ℝ) N e).1
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤
          es ^ (3 / 4 - 8 * orderedEpsilon) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * orderedEpsilon) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹ := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hp0 : (1 : ℝ) ≤ ((9 : ℕ) : ℝ) := by norm_num
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1n : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1n hε0 (r := 2)
    le_rfl (c := 0) le_rfl (ē₀ := 1) one_pos
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_junction_of_top hρ hρ1 L hL
      hLfl hα0 hα1 bE hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ)
      hp0,
    eventually_exists_chargeCeiling_chamberTunedPair_junction_of_reference hρ hρ1 L hL hLfl bE
      hbE] with m HT HR
  obtain ⟨ē₁, hē₁, HT⟩ := HT
  obtain ⟨ē₂, hē₂, HR⟩ := HR
  refine ⟨min (min ē₁ ē₂) ēs, fun _ _ ↦ 3, lt_min (lt_min hē₁ hē₂) hēs,
    fun e he i hei N hN ↦ ?_⟩
  have h3 : 3 ≤ N + i := le_trans hN (Nat.le_add_right N i)
  have hc1 := hei.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 := hei.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcs : e * √((L ^ (i + 1) : ℕ) : ℝ) ≤ ēs := by
    rw [Nat.cast_pow]
    exact hei.trans (min_le_right _ _)
  obtain ⟨-, hvb15, hscb, -, -, -, -⟩ := hsc m (i + 1) N e he hcs (by omega)
    (-Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1)))) (m + depthSizeExp L 2
      (-Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1)))) 0) (N + (i + 1))
    (fun j ↦ Real.exp (-depthLogCharge L (-Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1))))
      (N + (i + 1) - j))) (by rw [Nat.cast_pow]) (Or.inl rfl) rfl rfl
  have hvb : -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) - Real.log L / 2 =
      -Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1))) :=
    (neg_log_mul_sqrt_pow_succ (NeZero.pos L) he i).symm
  rw [← hvb] at hvb15 hscb
  rcases depthSizeExp_zero_eq_or_eq_succ_sub_half_log (r := 2) hL1n (by linarith) hscb with h | h
  · exact HR e he N i hc2 h3 (by rw [← hvb]; exact h)
  · exact HT e he N i hc1 h3 (by rw [← hvb]; exact h)

end AbelianGauge
