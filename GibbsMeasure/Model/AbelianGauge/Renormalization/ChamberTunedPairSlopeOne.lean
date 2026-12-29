/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowSlopeOne
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairControlled

/-!
# Slope one at the tuned initial mass of the named pair

QED3_supplement.tex 4c4750b, Proposition 6.3 (a) (l.4931–4937) at the tuned pair of
Theorem 16.3 of the construction (proof of Proposition 6.3, Step 5, l.5079: "the flow of
`(m₂; t₂)` satisfies `|m_k| ≤ w_k/8` and `m_{k_⋆} = 0`"), in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`:

* `AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_slope_one`: at the initial mass
  `m_{0,N}(e)` of the named pair `chamberTunedPair`, the produced masses lie in the windows
  `|m_j| ≤ w_j/8` up to the stop and vanish at the stop (clauses (0), (3), (5) of the controlled
  statement), so the window premises of
  `exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate`,
  `exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate` and
  `exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate` hold there; the one-connection
  flow from `m_{0,N}(e)` is the produced flow up to the stop; and slope one holds between the flow
  from any initial mass in the windows and the tuned flow.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 (a) l.4931–4937, proof Steps 4–5 l.5045–5095.
* QED3.tex 31a47c5: `P_N(e)` l.13738–13747, thm:rgfl-terminal-zero-pair l.13647–13667,
  prop:rgfl-scales l.13403–13431.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled` (an existential threshold on the
block exponent `n` and an existential ceiling `ē`, the step maps the carrier's truncated ones,
the extractions real parts); the windows of the other flow are asked below the stop.

**Slope one at the tuned initial mass** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a),
l.4931–4937, at the tuned flow of Step 5, l.5079): for `N + log_L h ≥ 3` and `e √h ≤ e₁ ≤ ē`, on
the top torus (`v_K = -log(e √h)`, `T = n + i_0`, `K = N + log_L h`), with `m₀ = m_{0,N}(e)` the
first entry of `chamberTunedPair`: `k_* + s_* = K` and `k_* ≥ 1`; the produced masses from `m₀`
satisfy `|m_j| ≤ w_j/8` for `j ≤ k_*` (`w_j = e_j^{3/4-8ε}`) and `m_{k_*} = 0`; the
forward trajectory of the one-connection maps `chamberFlowStep` from `m₀` has the produced masses
up to the stop, so it lies in the windows `w_j/8` too; and for every initial mass `a` whose
produced masses satisfy `|m_i| ≤ w_i` below the stop, at every level `k ≤ k_*`,
`m_k(a) - m_k(m₀) = L^k (a - m₀)(1 + θ)` with `|θ| ≤ e_k^ε/15`. Proof: clauses (0), (3) and (5)
of `eventually_exists_chargeCeiling_chamberTunedPair_controlled`, the scale data of
`exists_chargeCeiling_scaleSmallness_of_three_le` below the ceilings of
`exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate` and
`exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate`, and `stopLevel_eq`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_slope_one
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (hp0 : 1 ≤ p0) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e₁ : ℝ, 0 < e₁ → e₁ ≤ ē → e₁ ≤ 1 / 3 →
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
      ∀ (N : ℕ) (e : ℝ), 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (T K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = n + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      (stopLevel L n r T K vK + stopDepth L n r T vK = K ∧ 1 ≤ stopLevel L n r T K vK) ∧
      (∀ j ≤ stopLevel L n r T K vK,
        |(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0
          (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1| ≤
          1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) ∧
      (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0
          (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 (stopLevel L n r T K vK)).1 = 0 ∧
      (∀ j ≤ stopLevel L n r T K vK,
        (forwardTrajectory (L : ℝ) (chamberFlowMass L n T K vK ε α κd)
          (chamberFlowStep ρ L n T K vK ε α κd bE mbar p0)
          (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1 =
        (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0
          (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1) ∧
      (∀ j ≤ stopLevel L n r T K vK,
        |(forwardTrajectory (L : ℝ) (chamberFlowMass L n T K vK ε α κd)
          (chamberFlowStep ρ L n T K vK ε α κd bE mbar p0)
          (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 j).1| ≤
          1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) ∧
      ∀ a : ℝ, (∀ i < stopLevel L n r T K vK,
        |(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 a i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ k ≤ stopLevel L n r T K vK, ∃ θ,
        (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 a k).1 -
          (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0
            (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 k).1 =
          (L : ℝ) ^ k * (a - (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1) * (1 + θ) ∧
        |θ| ≤ Real.exp (-depthLogCharge L vK (K - k)) ^ ε / 15 := by
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hc0 : (0 : ℝ) ≤ 61 * (sizeConst * count₀) := by linarith [one_le_sizeConst_mul_count₀]
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_controlled hρ hρ1 L hL hLfl hα0
      hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr,
    exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate hρ hρ1 L hL hα0 hα1 bE hbE hLfl
      κd hκd1 hκd2 ε hε hε1 hεα,
    exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate hρ hρ1 L hL hα0 hα1
      bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα] with n hctl hsl hfw
  obtain ⟨ē₀, hē₀, hctl⟩ := hctl
  obtain ⟨ē₁, hē₁, hsl⟩ := hsl p0
  obtain ⟨ē₂, hē₂, hfw⟩ := hfw p0
  obtain ⟨ē, hē, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε hr hc0
    (lt_min hē₁ hē₂)
  refine ⟨min ē₀ ē, lt_min hē₀ hē, fun e₁ he₁ hle h13 mbar hmbar hmb1 N e he hceil hK vK T K hvK
    hT hKN ↦ ?_⟩
  obtain ⟨hcharge, hvK15, hscale, h31, hTi, hsd, hstop⟩ := hsc n (Int.log L mbar⁻¹).toNat N e he
    (hceil.trans (hle.trans (min_le_right _ _))) hK vK T K
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inl hT) hKN rfl
  obtain ⟨h0, -, -, h3, -, -, h6, -, -⟩ := hctl e₁ he₁ (hle.trans (min_le_left _ _)) h13 mbar
    hmbar hmb1 N e he hceil hK vK T K (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK hT hKN
    rfl
  generalize hm : (chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1 = m0
  have hm' := (congrArg Prod.fst h0).symm.trans hm
  have hwin8 : ∀ j ≤ stopLevel L n r T K vK,
      |(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 m0 j).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) := by
    rw [← hm']
    exact fun j hj ↦ (h6 j hj).1
  have hzero : (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 m0
      (stopLevel L n r T K vK)).1 = 0 := by
    rw [← hm']
    exact h3
  have hwin : ∀ i < stopLevel L n r T K vK,
      |(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 m0 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i hi ↦ by
    have h1 := hwin8 i hi.le
    have h2 := Real.rpow_nonneg (Real.exp_pos (-depthLogCharge L vK (K - i))).le (3 / 4 - 8 * ε)
    linarith
  have hvK1 : 1 ≤ vK := by linarith
  have hsK := stopLevel_eq hL1 (by linarith) hscale hTi hsd
  have hid := hfw r T K vK mbar hvK1 hr hscale h31 hTi hsd hmbar (hstop.trans (min_le_right _ _))
    m0 hwin
  have hsK1 := hsK.1
  refine ⟨⟨by omega, hsK.2⟩, hwin8, hzero, hid, fun j hj ↦ by rw [hid j hj]; exact hwin8 j hj,
    fun a ha k hk ↦ ?_⟩
  exact hsl r T K vK mbar (61 * (sizeConst * count₀)) hvK1 hr hscale h31 hTi hsd hmbar
    (hstop.trans (min_le_left _ _)) le_rfl hcharge a m0 ha hwin k hk

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_slope_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_slope_one
