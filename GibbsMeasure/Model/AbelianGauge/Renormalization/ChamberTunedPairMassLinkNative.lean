/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairMassLink
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairBareMass

/-!
# The estimate (M) at the native pair, its reading premise discharged

QED3_supplement.tex 4c4750b, Proposition 6.3 (c) (l.4950–4956) at the native pair
`chamberTunedPair`, with the reading of Proposition 6.3 (b) (l.4938–4949) proved along the pair
trajectory (`ChamberFlowPairReading`) in place of the premise `hread` of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading`. This file owns:

* `AbelianGauge.towerReading_depthMass_eq_of_mem_class`: on the interval `I_{L^i}` the tower
  reading at the reference mass `μ̂ = depthMass x (N + i) = x L^{-N}` and the added mass
  `(τ - x) L^{-N}` is the reading at `L^{-N}` and `(τ - 1) L^{-N}`: it depends on `x` only through
  the bare mass `τ` (l.4940–4946, "one and the same number for every `m`");
* `AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink`: (M) at the native
  pair on every interval below a ceiling, with no reading premise.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, l.4927–4956, proof Steps 1–6 (l.4966–5112).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The reading does not depend on the mass inside its interval** (QED3_supplement.tex 4c4750b
l.4940–4946: `𝗓_k` "depends on `(e, N, R, k, t)` alone and not on `m`"; Step 1, l.4983): for
`L > 1`, `ρ ≥ 0`, `x` in the interval `I_{L^i} = (L^{-(i+1)}, L^{-i}]` and every bare mass `τ`, the
tower reading at the reference mass `depthMass x (N + i)` and the added mass `(τ - x) L^{-N}` (the
data of the flow of `(x; τ)`) is the reading at the reference mass `L^{-N}` and the added mass
`(τ - 1) L^{-N}`, at every charge, character, vacuum energies, depth, radii, terminal field and
vector. Proof: `depthMass x (N + i) = x L^{-N}` (`depthMass_eq_bareMass`,
`toNat_intLog_inv_eq_of_mem_class`), so both lattice masses are `τ L^{-N}`
(`towerReading_eq_of_add_eq`). -/
theorem towerReading_depthMass_eq_of_mem_class (L : ℕ) [NeZero L] (hL : 1 < L)
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {N i : ℕ} {x : ℝ}
    (h1 : ((L : ℝ) ^ (i + 1))⁻¹ < x) (h2 : x ≤ ((L : ℝ) ^ i)⁻¹) (τ : ℝ) (εv εv' : ℂ)
    (j N' : ℕ) [NeZero N'] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → ℂ) :
    towerReading L bE ρ q αχ (depthMass L x (N + i)) εv ((τ - x) * ((L : ℝ) ^ N)⁻¹) j N' qb A v =
      towerReading L bE ρ q αχ ((L : ℝ) ^ N)⁻¹ εv' ((τ - 1) * ((L : ℝ) ^ N)⁻¹) j N' qb A v := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hx0 : 0 < x := lt_trans (inv_pos.2 (pow_pos hL0 _)) h1
  have hx1 : x ≤ 1 := h2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le))
  have hdm : depthMass L x (N + i) = x * ((L : ℝ) ^ N)⁻¹ := by
    have h := depthMass_eq_bareMass L hx0 hx1 N
    rw [toNat_intLog_inv_eq_of_mem_class hL h1 h2] at h
    rw [h, zpow_neg, zpow_natCast]
  exact towerReading_eq_of_add_eq L bE ρ q αχ _ εv _ hρ (depthMass_pos hL hx0 _)
    (inv_pos.2 (pow_pos hL0 N)) (by rw [hdm]; ring) εv' j N' qb A v

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_slope_one` (an
existential threshold on the block exponent `n`, an existential ceiling `ē`, the step maps
truncated, the extractions real parts); the range `0 < ρ < 1` is the print's (QED3_supplement.tex
4c4750b l.73, QED3.tex 31a47c5 l.10244). **(M) at the native pair** (QED3_supplement.tex 4c4750b,
Proposition 6.3 (c), l.4950–4956; proof Steps 1–6, l.4966–5112), with the reading of
Proposition 6.3 (b) proved, no premise. Statement: for every charge `e > 0`, cutoff `N` and interval
`I_{L^i} = (L^{-(i+1)}, L^{-i}]` with `e L^{i/2} ≤ ē`, at `v = -log(e L^{i/2})`, `T = n + i_0`, the
stop depth `s_⋆`, `e_⋆ = exp(-v̂_{s_⋆})` and `φ(x) = x + L^N m_{0,N}(e; x)`: for `m' < m''` in
`I_{L^i}`, `|φ(m'') - φ(m') - (m'' - m')| ≤ e_⋆^ε ((m'' - m') + e_⋆^{3/4-8ε} L^{s_⋆}/L^i)`. Proof:
`eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading` with its premise
discharged by `exists_chargeCeiling_re_towerReading_pi_eq_of_window` at `t = k - 1`, the flow
scales of `exists_chargeCeiling_scaleSmallness_of_three_le`, `b_k = blockPenaltyCoeff L k`
(`b_⋆ ≥ 1 - L⁻¹ ≥ 1/2`, `sub_le_blockPenaltyCoeff`) and `𝗓_k(τ)` the reading at the reference
mass `L^{-N}` and added mass `(τ - 1) L^{-N}` (`towerReading_depthMass_eq_of_mem_class`). -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_massLink
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp0 : 1 ≤ p0) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ N i : ℕ,
      e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L n r (n + depthSizeExp L r v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦ x + (L : ℝ) ^ N * (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1
      ∀ m' m'', ((L : ℝ) ^ (i + 1))⁻¹ < m' → m' < m'' → m'' ≤ ((L : ℝ) ^ i)⁻¹ →
        |φ m'' - φ m' - (m'' - m')| ≤
          es ^ ε * ((m'' - m') + es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i) := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL13 : (13 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL0 : (0 : ℝ) < L := by linarith
  have hc0 : (0 : ℝ) ≤ 61 * (sizeConst * count₀) := by linarith [one_le_sizeConst_mul_count₀]
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading hρ hρ1.le L
    hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr,
    exists_chargeCeiling_re_towerReading_pi_eq_of_window hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1
      hκd2 ε hε hε1 hεα p0] with n HM HD
  obtain ⟨ē₁, hē₁, HM⟩ := HM
  obtain ⟨ē₂, hē₂, HD⟩ := HD
  obtain ⟨ē₃, hē₃, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1n hε hr hc0 hē₂
  refine ⟨min ē₁ ē₃, lt_min hē₁ hē₃, fun e he N i hei ↦ ?_⟩
  have HM' := HM e he N i (hei.trans (min_le_left _ _))
  dsimp only at HM' ⊢
  set v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) with hv
  set T : ℕ := n + depthSizeExp L r v 0 with hT
  refine HM' (fun h3 ↦ ?_)
  have hsqi : e * √((L ^ i : ℕ) : ℝ) ≤ ē₃ := by
    rw [Nat.cast_pow]
    exact hei.trans (min_le_right _ _)
  obtain ⟨-, hvK15, hscale, h31, hTi, hsd, hstop⟩ := hsc n i N e he hsqi h3 v T (N + i)
    (fun j ↦ Real.exp (-depthLogCharge L v (N + i - j))) (by rw [hv, Nat.cast_pow])
    (Or.inl hT) rfl rfl
  have hv1 : 1 ≤ v := by linarith
  have ht1 : 1 ≤ stopLevel L n r T (N + i) v :=
    (stopLevel_eq hL1n (by linarith) hscale hTi hsd).2
  have hbk : ∀ k, 1 ≤ k → 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := fun k hk ↦
    sub_le_blockPenaltyCoeff hL1 hk
  have hLinv : (L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  refine ⟨fun k ↦ if k = 0 then 1 else blockPenaltyCoeff (L : ℝ) k,
    fun τ k ↦ (towerReading L bE ρ (Real.exp (-depthLogCharge L v (N + i)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L v (N + i))) ((L : ℝ) ^ N)⁻¹ ((0 : ℝ) : ℂ)
      ((τ - 1) * ((L : ℝ) ^ N)⁻¹) (k - 1) (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
      (fun j : Fin (k - 1 + 1) ↦ depthLogCharge L v (N + i - (k - 1 - (j : ℕ))) ^ p0)
      (towerCurlScale L (Fin 3) (k - 1 + 1) • fun _ ↦ Real.pi /
        (Real.exp (-depthLogCharge L v (N + i - (k - 1 + 1))) *
          (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)) : ℕ)))
      (((L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
        towerConstantMode (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
          (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1))).re, ?_, ?_, ?_⟩
  · intro k _
    dsimp only
    split_ifs with hk0
    · exact one_pos
    · linarith [hbk k (Nat.one_le_iff_ne_zero.2 hk0)]
  · dsimp only
    rw [ite_eq_right (by omega)]
    linarith [hbk _ ht1]
  · intro x h1 h2 τ k hk1 hkt hwin
    have hL0' : (0 : ℝ) < ((L : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (pow_pos hL0 _)
    have hx0 : 0 < x := lt_trans hL0' h1
    obtain ⟨ξ, hξ, hre⟩ := HD r T (N + i) v x hv1 hr hscale h31 hTi hsd hx0 hstop (k - 1)
      (by omega) ((τ - x) * ((L : ℝ) ^ N)⁻¹) (fun j hj ↦ hwin j (by omega))
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk] at hξ
    refine ⟨ξ, hξ, ?_⟩
    have hdm : depthMass L x (N + i) = x * ((L : ℝ) ^ N)⁻¹ := by
      have hx1 : x ≤ 1 := h2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le))
      have h := depthMass_eq_bareMass L hx0 hx1 N
      rw [toNat_intLog_inv_eq_of_mem_class hL1n h1 h2] at h
      rw [h, zpow_neg, zpow_natCast]
    refine (congrArg Complex.re (towerReading_depthMass_eq_of_mem_class L hL1n bE hρ.le _ _ h1 h2
      τ _ _ _ _ _ _ _)).symm.trans (hre.trans ?_)
    rw [hk]
    dsimp only
    rw [ite_eq_right (by omega : ¬k = 0), hdm,
      show (L : ℝ) ^ k * (x * ((L : ℝ) ^ N)⁻¹) = x * ((L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹) by ring]

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerReading_depthMass_eq_of_mem_class' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_depthMass_eq_of_mem_class

/-- info:
'AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink
