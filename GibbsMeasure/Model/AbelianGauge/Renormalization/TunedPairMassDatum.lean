/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlledDatum

/-!
# The frame of the mass bound of the tuned pair at a displayed datum

QED3.tex 31a47c5: the parameter choice (l.13358–13380) and `P_N(e)` (l.13738–13747) at displayed
values:

* `chamberTunedPair_mass_frame_at_datum`: every hypothesis of
  `exists_chargeCeiling_abs_chamberTunedPair_fst_le`, a cutoff above the threshold `K ≥ 3`, and
  every hypothesis of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` at the
  data with which that statement applies it (`T = n + i_0`, `K = N + log_L h`,
  `v_K = -log(e √h)`), together, for every block exponent `n` and every charge ceiling `ē > 0`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): l.13358–13380, thm:rgfl-terminal-zero-pair (l.13647–13667),
  thm:rgfl-common-pair (l.13749–13803).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- NOT shown, said first: a value of `|m_{0,N}(e)|` different from zero. The bound of
`exists_chargeCeiling_abs_chamberTunedPair_fst_le` holds for the zero mass too, so this datum
shows that its hypotheses and the frame of its proof hold together, not the content of the bound;
the right side `⅛ (e √(L^{-N}))^{3/4-8ε}` is shown positive. The choice of `v_K`, `r`, `m̄`, `N`
and `c` here is not the print's, and the block exponent `n` and the ceiling `ē` are arbitrary,
so the datum holds at the exponent threshold and the ceiling that statement chooses.

**WITNESS of the frame of the mass bound of the named pair** (QED3.tex 31a47c5 l.13765–13768 with
the parameter choice l.13358–13380). The non-arithmetic binders as in
`chamberFlowPairControlled_frame_at_datum` (the basis by choice, the order families inhabited);
`ρ = 1`, `L = 3^800`, `α = 399/400`, `κ = 7 κ_0 + 7`, `ε = 1/200`, `p₀ = 1`, `r = 2`,
`c = c_fl`, `m̄ = 1` (so `h = 1`), the cutoff `N = 3` (so `K = N + log_L h ≥ 3` and the pair is
the flow pair, not the assigned zero), and for every `n` and `ē > 0`:
`q = (1 - L^{-ε/2})/16/(c + 2)`, `w = min(ē, q^{200})`, `v_K = 31 L + 17 + |log w|`,
`e = exp(-v_K)`, `T = n + i_0`, `e_j = exp(-v̂_{K-j})`. Conjuncts: the hypotheses on the
parameters; `0 < e`, `e √h ≤ ē`, `K ≥ 3` and `-log(e √h) = v_K`; every hypothesis of the
controlled statement at `T`, `K`, `v_K`, `c`, with `e_{k_*} ≤ ē` and a level below the stop
(`k_* ≥ 1`); and the right side of the bound positive. -/
theorem chamberTunedPair_mass_frame_at_datum (n : ℕ) {ē : ℝ} (hē : 0 < ē) :
    let ρ : ℝ := 1
    let L : ℕ := 3 ^ 800
    let α : ℝ := 399 / 400
    let bE := Classical.choose (exists_isReflectionEigenbasis (ι := Fin 3) (L := L)
      (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))))
    let κ : ℝ := 7 * decay₀ + 7
    let ε : ℝ := 1 / 200
    let p0 : ℝ := 1
    let r : ℕ := 2
    let c : ℝ := 61 * (sizeConst * count₀)
    let q : ℝ := (1 - (L : ℝ) ^ (-ε / 2)) / 16 / (c + 2)
    let w : ℝ := min ē (q ^ 200)
    let vK : ℝ := 31 * L + 17 + |Real.log w|
    let e : ℝ := Real.exp (-vK)
    let mbar : ℝ := 1
    let N : ℕ := 3
    let H : ℕ := (Int.log L mbar⁻¹).toNat
    let T : ℕ := n + depthSizeExp L r vK 0
    let K : ℕ := N + H
    let ej : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
    ((0 < ρ ∧ ρ ≤ 1) ∧ (NeZero L ∧ Odd L) ∧ (0 ≤ α ∧ α < 1) ∧
      0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) ∧ IsReflectionEigenbasis bE ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      Nonempty (∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ∧
      Nonempty (∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))) ∧
      (7 * decay₀ + 7 ≤ κ ∧ κ ≤ L * (κ - 6 * decay₀ - 4) - 1) ∧
      (0 < ε ∧ ε ≤ 1 / 200 ∧ 1 - ε < α) ∧ 2 ≤ r ∧ 1 ≤ p0 ∧ 0 < mbar) ∧
    (0 < e ∧ e * √(L ^ H : ℕ) ≤ ē ∧ 3 ≤ K ∧ -Real.log (e * √(L ^ H : ℕ)) = vK) ∧
    (ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) ∧
      (c + 2) * ej (stopLevel L n r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 ∧
      15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧
      (31 * L + 16 : ℝ) < vK ^ r ∧ depthSizeIndex L n r T vK 0 ≤ 0 ∧
      stopDepth L n r T vK < K ∧ 61 * (sizeConst * count₀) ≤ c ∧
      ej (stopLevel L n r T K vK) ≤ ē ∧ 1 ≤ stopLevel L n r T K vK) ∧
    0 < 1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε) := by
  intro ρ L α bE κ ε p0 r c q w vK e mbar N H T K ej
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    chamberFlowPairControlled_frame_at_datum n hē
  have h800 : ∀ k, 3 ≤ k → 13 ≤ 3 ^ k := fun k hk ↦
    le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk)
  have hL13 : 13 ≤ L := h800 800 (by norm_num)
  have hLodd : Odd L := h2.2
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL13
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) hL13)
  have hεdef : ε = 1 / 200 := rfl
  have hε0 : 0 < ε := by rw [hεdef]; norm_num
  have hε' : ε = ((200 : ℕ) : ℝ)⁻¹ := by rw [hεdef]; norm_num
  have hc1 : 1 ≤ sizeConst * count₀ := one_le_sizeConst_mul_count₀
  have hc2 : 0 < c + 2 := by
    change (0 : ℝ) < 61 * (sizeConst * count₀) + 2
    linarith
  have hLε : (L : ℝ) ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL1) (by rw [hεdef]; norm_num)
  have hq : 0 < q := div_pos (div_pos (sub_pos.2 hLε) (by norm_num)) hc2
  have hw : 0 < w := lt_min hē (pow_pos hq 200)
  obtain ⟨h15, hsc, h31, hT0, -, -, -⟩ := flowScales_of_logChargeCeiling hL13 hLodd n hw
  have h15' : 15 ≤ vK := h15
  have hsc' : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L := hsc
  have h31' : (31 * L + 16 : ℝ) < vK ^ r := h31
  have hT' : depthSizeIndex L n r T vK 0 ≤ 0 := hT0
  have hvpos : 0 < vK := by linarith
  have hK3 : 3 ≤ K := Nat.le_add_right 3 H
  have hsd : stopDepth L n r T vK < K := stopDepth_lt_of_three_le hL1 hvpos hsc' (Or.inl rfl) hK3
  have hlev : 1 ≤ stopLevel L n r T K vK :=
    (chamberFlowSide_data_of_stopDepth_lt hL13 hLodd hvpos hsc' h31' hT' hsd).1
  have he : 0 < e := Real.exp_pos _
  have hH : H = 0 := by
    change (Int.log L (1 : ℝ)⁻¹).toNat = 0
    rw [inv_one, Int.log_one_right, Int.toNat_zero]
  have hsq : e * √(L ^ H : ℕ) = e := by
    rw [hH, pow_zero, Nat.cast_one, Real.sqrt_one, mul_one]
  have hvK : -Real.log (e * √(L ^ H : ℕ)) = vK := by
    rw [hsq]
    change -Real.log (Real.exp (-vK)) = vK
    rw [Real.log_exp, neg_neg]
  have hew : e ≤ w := by
    change Real.exp (-(31 * (L : ℝ) + 17 + |Real.log w|)) ≤ w
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hw)
    linarith [neg_abs_le (Real.log w)]
  have het : ej (stopLevel L n r T K vK) ≤ e := by
    change Real.exp (-depthLogCharge L vK (K - stopLevel L n r T K vK)) ≤ Real.exp (-vK)
    exact Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1.le _))
  have hxq : ej (stopLevel L n r T K vK) ^ ε ≤ q := by
    calc ej (stopLevel L n r T K vK) ^ ε ≤ (q ^ 200) ^ ε :=
          Real.rpow_le_rpow (Real.exp_pos _).le (het.trans (hew.trans (min_le_right _ _)))
            hε0.le
      _ = q := by rw [hε', Real.pow_rpow_inv_natCast hq.le (by norm_num)]
  have hcharge : (c + 2) * ej (stopLevel L n r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    (le_div_iff₀' hc2).1 hxq
  have hpos : 0 < 1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε) :=
    mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (mul_pos he (Real.sqrt_pos.2 (zpow_pos hLpos _))) _)
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, le_rfl, le_rfl, one_pos⟩,
    ⟨he, hsq.le.trans (hew.trans (min_le_left _ _)), hK3, hvK⟩,
    ⟨rfl, hcharge, h15', hsc', h31', hT', hsd, le_rfl,
      het.trans (hew.trans (min_le_left _ _)), hlev⟩, hpos⟩

end AbelianGauge
