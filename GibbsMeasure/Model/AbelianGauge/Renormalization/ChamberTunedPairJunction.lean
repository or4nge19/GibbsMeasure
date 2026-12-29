/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairMassLinkNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MassLinkJunction

/-!
# The estimate (J) at the native pair, a reduction on the flow of the lower class

QED3_supplement.tex 4c4750b, Proposition 6.3 (d) (l.4957–4964; proof Step 7, l.5114–5127, with
the argument of Step 5, l.5075–5096) at the native pair `chamberTunedPair`: at the junction
`m_b = L^{-(i+1)}` of the classes `I_{L^{i+1}}` and `I_{L^i}`, for `m_c ∈ I_{L^i}` with
`m_c - m_b ≤ w_⋆/(2 a_⋆)`, `φ_N(m_c) - φ_N(m_b) ≥ -w_⋆/(6 a_⋆)`. The flow of `(m_c; τ)` is the top
flow of the class `I_{L^i}` on its top torus `R`; the flow of `(m_b; τ)` on `R` under the scheme
of the class `I_{L^{i+1}}` enters as a family of real sequences `u_b(τ)`. This file owns:

* `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_readings`: (J) from the common
  reading of the two flows, slope one for `u_b` and the window of `u_b(φ_N(m_b))` at the stop;
* `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerFlow`: the same with the
  reading of the upper class proved, the common reading being the tower reading on `R`.

REDUCTIONS, not the source statement: the sequences `u_b(τ)` are binders. The instance owed is
the flow of `(m_b; τ)` of the scheme of `L^{i+1}` on `R`: its top flow when `R` is its top
torus, the flow at the projected photon family `chamberFlowProjectedFamily` when `R` is its
reference torus (QED3_supplement.tex 4c4750b l.4941–4944, l.5115–5121), and NOT the torus
`R`'s own flow under the letters of `L^{i+1}`, to which nothing ties `φ_N(m_b)`. Nothing here
is a claim about a mass gap.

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

/-- REDUCTION of QED3_supplement.tex 4c4750b Proposition 6.3 (d) to the reading of
Proposition 6.3 (b) for two flows and slope one of Proposition 6.3 (a) for the lower one, NOT the
source statement, said first. PREMISES, named first, for `N + i ≥ 3`: numbers `b_k > 0`
(`k ≤ k_⋆`) with `b_⋆ ≥ 1/2` and numbers `z_k(τ)`; the reading of the top flow of `(x; τ)` of the
class `I_{L^i}` (the premise of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading`); real sequences
`u_b(τ)` (the masses of the flow of `(m_b; τ)` on the same torus under the scheme of `L^{i+1}`,
`m_b = L^{-(i+1)}`) with `u_b(τ)_0 = (τ - m_b) a_0`; the SAME numbers `z_k(τ)` read `u_b`:
`z_k(τ) = d_k(m_b a_k) + Z_k(m_b a_k)(u_b(τ)_k - ξ)`, `|ξ| ≤ δ^♭_k`, whenever `|u_b(τ)_j| ≤ w_j`
for `j < k`; slope one at the stop against the flow from `φ(m_b)`,
`u_b(τ)_⋆ - u_b(φ(m_b))_⋆ = a_⋆ (τ - φ(m_b))(1 + θ)`, `|θ| ≤ e_⋆^ε/15`, whenever
`|u_b(τ)_j| ≤ w_j` for `j < k_⋆`; and `|u_b(φ(m_b))_⋆| ≤ w_⋆/8` (the tuned pair of `m_b` is
controlled on the torus, l.5121; not zero in general). WEAKER than the print in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_slope_one`, and `N + i ≥ 3` stands for
`N ≥ N_min`.

**(J) at the native pair** (QED3_supplement.tex 4c4750b, Proposition 6.3 (d), l.4957–4964;
proof Step 7, l.5122–5127): for `x ∈ I_{L^i}` with `x - m_b ≤ (w_⋆/a_⋆)/2`,
`φ(x) - φ(m_b) ≥ -(w_⋆/a_⋆)/6`, with `w_⋆/a_⋆ = e_⋆^{3/4-8ε} L^{s_⋆}/L^i`. Proof:
`neg_div_le_of_commonReading` at `m₁ = m_b`, `m₂ = x`, `u = u_b(φ(x))`, `v` the tuned flow of `x`
(`|v_k| ≤ w_k/8`, `v_⋆ = 0`, from
`eventually_exists_chargeCeiling_chamberTunedPair_slope_one`), `u' = u_b(φ(m_b))`; the numerics
are those of `eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_junction_of_readings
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
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ N i : ℕ,
      e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → 3 ≤ N + i →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let T : ℕ := n + depthSizeExp L r v 0
      let s : ℕ := stopDepth L n r T v
      let t : ℕ := stopLevel L n r T (N + i) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let w : ℕ → ℝ := fun k ↦ Real.exp (-depthLogCharge L v (N + i - k)) ^ (3 / 4 - 8 * ε)
      let a : ℕ → ℝ := fun k ↦ (L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹
      let δ : ℕ → ℝ := fun k ↦ 4 * count₀ * (((L : ℝ) ^ n) ^ 3)⁻¹ *
        Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε) * w k
      let u : ℝ → ℝ → ℕ → ℝ := fun x τ k ↦ (chamberFlowPairProduced ρ L n T (N + i) v ε α κd bE
        x p0 ((τ - x) * ((L : ℝ) ^ N)⁻¹) k).1
      let φ : ℝ → ℝ := fun x ↦ x + (L : ℝ) ^ N * (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1
      ∀ (b : ℕ → ℝ) (z : ℝ → ℕ → ℝ) (ub : ℝ → ℕ → ℝ), (∀ k ≤ t, 0 < b k) → 1 / 2 ≤ b t →
        (∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ → ∀ τ k, 1 ≤ k → k ≤ t →
          (∀ j < k, |u x τ j| ≤ w j) → ∃ ξ, |ξ| ≤ δ k ∧
            z τ k = b k * (x * a k) / (b k + x * a k) +
              b k ^ 2 / (b k + x * a k) ^ 2 * (u x τ k - ξ)) →
        (∀ τ, ub τ 0 = (τ - ((L : ℝ) ^ (i + 1))⁻¹) * a 0) →
        (∀ τ k, 1 ≤ k → k ≤ t → (∀ j < k, |ub τ j| ≤ w j) → ∃ ξ, |ξ| ≤ δ k ∧
          z τ k = b k * (((L : ℝ) ^ (i + 1))⁻¹ * a k) / (b k + ((L : ℝ) ^ (i + 1))⁻¹ * a k) +
            b k ^ 2 / (b k + ((L : ℝ) ^ (i + 1))⁻¹ * a k) ^ 2 * (ub τ k - ξ)) →
        (∀ τ, (∀ j < t, |ub τ j| ≤ w j) → ∃ θ, |θ| ≤ es ^ ε / 15 ∧
          ub τ t - ub (φ ((L : ℝ) ^ (i + 1))⁻¹) t =
            a t * (τ - φ ((L : ℝ) ^ (i + 1))⁻¹) * (1 + θ)) →
        |ub (φ ((L : ℝ) ^ (i + 1))⁻¹) t| ≤ w t / 8 →
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹ := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL0 : (0 : ℝ) < L := by linarith
  have hpow : ∀ j : ℕ, (0 : ℝ) < (L : ℝ) ^ j := fun j ↦ pow_pos hL0 j
  have hc0 : 0 < count₀ := by
    unfold count₀
    positivity
  obtain ⟨ēc, hēc, hcl⟩ := exists_chargeCeiling_massLink hε hε1
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_slope_one hρ hρ1 L hL hLfl hα0
    hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr] with n hn
  obtain ⟨ē₀, hē₀, H⟩ := hn
  refine ⟨min ē₀ ēc, lt_min hē₀ hēc, fun e he N i hei h3 ↦ ?_⟩
  intro v T s t es w a δ u φ b z ub hb hbt hz hb0 hbz hbs hbc x hx1 hx2 hxs
  have hq : 0 < e * Real.sqrt ((L : ℝ) ^ i) := mul_pos he (Real.sqrt_pos.2 (hpow i))
  obtain ⟨h13, hεq, hcq, hwq⟩ := hcl _ hq (hei.trans (min_le_right _ _))
  have hcls : ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
      (Int.log L x⁻¹).toNat = i ∧ 0 < x ∧ x ≤ 1 := fun x h1 h2 ↦
    ⟨toNat_intLog_inv_eq_of_mem_class hL1n h1 h2, lt_trans (inv_pos.2 (hpow _)) h1,
      h2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le))⟩
  have hsqx : ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
      e * √(L ^ (Int.log L x⁻¹).toNat : ℕ) = e * Real.sqrt ((L : ℝ) ^ i) := fun x h1 h2 ↦ by
    rw [(hcls x h1 h2).1, Nat.cast_pow]
  have HX := fun (x : ℝ) (h1 : ((L : ℝ) ^ (i + 1))⁻¹ < x) (h2 : x ≤ ((L : ℝ) ^ i)⁻¹) ↦
    H (e * Real.sqrt ((L : ℝ) ^ i)) hq (hei.trans (min_le_left _ _)) h13 x (hcls x h1 h2).2.1
      (hcls x h1 h2).2.2 N e he (hsqx x h1 h2).le (by rw [(hcls x h1 h2).1]; exact h3) v T
      (N + i) (by rw [hsqx x h1 h2]; try rfl) rfl (by rw [(hcls x h1 h2).1])
  have ht : stopLevel L n r T (N + i) v = t := rfl
  have hs : stopDepth L n r T v = s := rfl
  have hes : Real.exp (-depthLogCharge L v s) = es := rfl
  obtain ⟨⟨hts, ht1⟩, -⟩ := HX x hx1 hx2
  rw [ht, hs] at hts
  rw [ht] at ht1
  have hes0 : 0 < es := Real.exp_pos _
  have hesq : es ≤ e * Real.sqrt ((L : ℝ) ^ i) := by
    rw [← hes]
    calc Real.exp (-depthLogCharge L v s) ≤ Real.exp (-v) :=
          Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1n.le s))
      _ = e * Real.sqrt ((L : ℝ) ^ i) := by
          change Real.exp (-(-Real.log (e * Real.sqrt ((L : ℝ) ^ i)))) = _
          rw [neg_neg, Real.exp_log hq]
  have hes1 : es ≤ 1 := hesq.trans (h13.trans (by norm_num))
  have hesε : es ^ ε ≤ (e * Real.sqrt ((L : ℝ) ^ i)) ^ ε := Real.rpow_le_rpow hes0.le hesq hε.le
  have hE : ∀ k, k ≤ t → 0 < Real.exp (-depthLogCharge L v (N + i - k)) ∧
      Real.exp (-depthLogCharge L v (N + i - k)) ≤ es := fun k hk ↦ by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← hes]
    exact Real.exp_le_exp.2 (neg_le_neg (depthLogCharge_mono hL1n.le (by omega)))
  have hM3 : (((L : ℝ) ^ n) ^ 3)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hL1.le))
  have hwt : w t = es ^ (3 / 4 - 8 * ε) := by
    change Real.exp (-depthLogCharge L v (N + i - t)) ^ (3 / 4 - 8 * ε) =
      Real.exp (-depthLogCharge L v s) ^ (3 / 4 - 8 * ε)
    rw [show N + i - t = s by omega]
  have hw0 : 0 < w t := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have haw : ∀ k ≤ t, w t * a k ≤ a t * w k := fun k hk ↦ by
    have key := exp_neg_depthLogCharge_rpow_mul_pow_le (L := L) (vK := v) (p := 3 / 4 - 8 * ε)
      hL1n.le hk (by omega : t ≤ N + i) (by linarith)
    have hη : (0 : ℝ) ≤ ((L : ℝ) ^ N)⁻¹ := (inv_pos.2 (hpow N)).le
    calc w t * a k = Real.exp (-depthLogCharge L v (N + i - t)) ^ (3 / 4 - 8 * ε) *
          (L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹ := by
          change _ * ((L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹) = _
          ring
      _ ≤ (L : ℝ) ^ t * Real.exp (-depthLogCharge L v (N + i - k)) ^ (3 / 4 - 8 * ε) *
          ((L : ℝ) ^ N)⁻¹ := mul_le_mul_of_nonneg_right key hη
      _ = a t * w k := by
          change _ = (L : ℝ) ^ t * ((L : ℝ) ^ N)⁻¹ * _
          ring
  have hδ : ∀ k ≤ t, 2 * δ k ≤ w k / 8 := fun k hk ↦ by
    obtain ⟨hE0, hEes⟩ := hE k hk
    have hwk : 0 ≤ w k := Real.rpow_nonneg hE0.le _
    have hE2 : 0 ≤ Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε) :=
      Real.rpow_nonneg hE0.le _
    have h1 : Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε) ≤ es ^ ε :=
      (Real.rpow_le_rpow_of_exponent_ge hE0 (hEes.trans hes1) (by linarith)).trans
        (Real.rpow_le_rpow hE0.le hEes hε.le)
    have hX : (((L : ℝ) ^ n) ^ 3)⁻¹ *
        (count₀ * Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε)) ≤
          count₀ * (e * Real.sqrt ((L : ℝ) ^ i)) ^ ε :=
      (mul_le_of_le_one_left (mul_nonneg hc0.le hE2) hM3).trans
        (mul_le_mul_of_nonneg_left (h1.trans hesε) hc0.le)
    have hY := mul_nonneg hwk (show (0 : ℝ) ≤ 1 / 8 - 8 * ((((L : ℝ) ^ n) ^ 3)⁻¹ *
      (count₀ * Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε))) by linarith)
    change 2 * (4 * count₀ * (((L : ℝ) ^ n) ^ 3)⁻¹ *
      Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε) * w k) ≤ w k / 8
    linarith
  have hκ : es ^ ε ≤ 1 / 48 := hesε.trans hεq
  have hsplit : es ^ (3 / 4 - 8 * ε) = es ^ (3 / 4 - 9 * ε) * es ^ ε := by
    rw [← Real.rpow_add hes0]
    congr 1
    ring
  have hesε0 : 0 ≤ es ^ ε := Real.rpow_nonneg hes0.le ε
  have hw : w t ≤ es ^ ε / 512 := by
    have h9 : es ^ (3 / 4 - 9 * ε) ≤ 1 / 512 :=
      (Real.rpow_le_rpow hes0.le hesq (by linarith)).trans hwq
    rw [hwt, hsplit]
    have := mul_le_mul_of_nonneg_right h9 hesε0
    linarith
  have hδK : δ t ≤ es ^ ε * w t / 10000 := by
    have hEt : Real.exp (-depthLogCharge L v (N + i - t)) = es := by
      rw [← hes, show N + i - t = s by omega]
    change 4 * count₀ * (((L : ℝ) ^ n) ^ 3)⁻¹ *
      Real.exp (-depthLogCharge L v (N + i - t)) ^ (2 * ε) * w t ≤ es ^ ε * w t / 10000
    rw [hEt]
    have h2ε : es ^ (2 * ε) = es ^ ε * es ^ ε := by
      rw [← Real.rpow_add hes0]
      congr 1
      ring
    rw [h2ε]
    have hX : (((L : ℝ) ^ n) ^ 3)⁻¹ * (count₀ * es ^ ε) ≤
        count₀ * (e * Real.sqrt ((L : ℝ) ^ i)) ^ ε :=
      (mul_le_of_le_one_left (mul_nonneg hc0.le hesε0) hM3).trans
        (mul_le_mul_of_nonneg_left hesε hc0.le)
    have hY := mul_nonneg (mul_nonneg hesε0 hw0.le) (show (0 : ℝ) ≤ 1 / 10000 -
      4 * ((((L : ℝ) ^ n) ^ 3)⁻¹ * (count₀ * es ^ ε)) by linarith)
    linarith
  have hu0 : ∀ x τ, u x τ 0 = (τ - x) * a 0 := fun x τ ↦ by
    change (τ - x) * ((L : ℝ) ^ N)⁻¹ = (τ - x) * ((L : ℝ) ^ 0 * ((L : ℝ) ^ N)⁻¹)
    rw [pow_zero, one_mul]
  have hφx : ∀ x, (φ x - x) * ((L : ℝ) ^ N)⁻¹ =
      (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1 := fun x ↦ by
    change (x + (L : ℝ) ^ N * (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1 - x) *
      ((L : ℝ) ^ N)⁻¹ = _
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hpow N).ne', one_mul]
  have hux : ∀ x k, u x (φ x) k = (chamberFlowPairProduced ρ L n T (N + i) v ε α κd bE x p0
      (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1 k).1 := fun x k ↦ by
    change (chamberFlowPairProduced ρ L n T (N + i) v ε α κd bE x p0
      ((φ x - x) * ((L : ℝ) ^ N)⁻¹) k).1 = _
    rw [hφx x]
  have hxX := HX x hx1 hx2
  have htun8 : ∀ k ≤ t, |u x (φ x) k| ≤ w k / 8 := fun k hk ↦ by
    rw [hux x k]
    have h8 := hxX.2.1 k hk
    have hwk : w k = Real.exp (-depthLogCharge L v (N + i - k)) ^ (3 / 4 - 8 * ε) := rfl
    rw [hwk]
    linarith
  have htun0 : u x (φ x) t = 0 := by
    rw [hux x t]
    exact hxX.2.2.1
  have hpw : (L : ℝ) ^ t * (L : ℝ) ^ s = (L : ℝ) ^ N * (L : ℝ) ^ i := by
    rw [← pow_add, ← pow_add, hts]
  have hNN : (L : ℝ) ^ N * ((L : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ (hpow N).ne'
  have hwa : w t / a t = es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i := by
    rw [hwt]
    have hat : a t = (L : ℝ) ^ t * ((L : ℝ) ^ N)⁻¹ := rfl
    rw [hat, div_eq_div_iff (mul_pos (hpow t) (inv_pos.2 (hpow N))).ne' (hpow i).ne']
    calc es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ i =
          es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ i * ((L : ℝ) ^ N * ((L : ℝ) ^ N)⁻¹) := by
          rw [hNN, mul_one]
      _ = es ^ (3 / 4 - 8 * ε) * ((L : ℝ) ^ N * (L : ℝ) ^ i) * ((L : ℝ) ^ N)⁻¹ := by ring
      _ = es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s * ((L : ℝ) ^ t * ((L : ℝ) ^ N)⁻¹) := by
          rw [← hpw]
          ring
  have hmb0 : (0 : ℝ) ≤ ((L : ℝ) ^ (i + 1))⁻¹ := (inv_pos.2 (hpow _)).le
  have hsK : x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ w t / (2 * a t) := by
    have e : w t / (2 * a t) = w t / a t / 2 := by
      rw [div_div, mul_comm (a t) 2]
    rw [e, hwa]
    exact hxs
  have hw1 : w t ≤ 1 := by linarith
  have hu0' : ub (φ x) 0 = u x (φ x) 0 + (x - ((L : ℝ) ^ (i + 1))⁻¹) * a 0 := by
    rw [hb0, hu0]
    ring
  have hMain := neg_div_le_of_commonReading (K := t) (m₁ := ((L : ℝ) ^ (i + 1))⁻¹) (m₂ := x)
    (Δ := φ x - φ ((L : ℝ) ^ (i + 1))⁻¹) (κ := es ^ ε) (a := a) (b := b) (w := w) (δ := δ)
    (z := z (φ x)) (u := ub (φ x)) (v := u x (φ x)) (u' := ub (φ ((L : ℝ) ^ (i + 1))⁻¹))
    ht1 hmb0 hx1.le hsK (fun k _ ↦ mul_pos (hpow k) (inv_pos.2 (hpow N))) hb hbt haw hδ
    (fun k hk1 hkt hwin ↦ hbz (φ x) k hk1 hkt hwin)
    (fun k hk1 hkt hwin ↦ hz x hx1 hx2 (φ x) k hk1 hkt hwin)
    htun8 htun0 hu0' hw1 hκ hδK (fun hwin ↦ hbs (φ x) hwin) hbc
  rw [hwa] at hMain
  exact hMain

/-- REDUCTION of QED3_supplement.tex 4c4750b Proposition 6.3 (d) to the flow of the lower class
on the torus, NOT the source statement, said first. PREMISES, named first, for `N + i ≥ 3`: real
sequences `u_b(τ)`, the masses of the flow of `(m_b; τ)`, `m_b = L^{-(i+1)}`, on the top torus
`R` of the class `I_{L^i}` under the scheme of `L^{i+1}`, with `u_b(τ)_0 = (τ - m_b) a_0`; the
reading of Proposition 6.3 (b) for it at THE number `z_k(τ)` of the torus `R`, the real part of
the tower reading at the normalised constant mode at the reference mass `L^{-N}` and the added
mass `(τ - 1) L^{-N}` (l.4940–4946: one and the same number for the two schemes), with
`b_k = blockPenaltyCoeff L k` at the levels `k ≥ 1` (the value `1` written at `k = 0` is not
read); slope one at the stop against the flow from `φ(m_b)`; and `|u_b(φ(m_b))_⋆| ≤ w_⋆/8`
(l.5121). WEAKER than the print in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink`; `N + i ≥ 3` stands for
`N ≥ N_min`.

**(J) at the native pair, the reading of the upper class proved** (QED3_supplement.tex 4c4750b,
Proposition 6.3 (d), l.4957–4964; proof Step 7, l.5114–5127): for `x ∈ I_{L^i}` with
`x - m_b ≤ (w_⋆/a_⋆)/2`, `φ(x) - φ(m_b) ≥ -(w_⋆/a_⋆)/6`. Proof:
`eventually_exists_chargeCeiling_chamberTunedPair_junction_of_readings` with the reading of the
top flow of `(x; τ)` discharged as in
`eventually_exists_chargeCeiling_chamberTunedPair_massLink`
(`exists_chargeCeiling_re_towerReading_pi_eq_of_window`,
`towerReading_depthMass_eq_of_mem_class`). The instance owed is the flow of the scheme of
`L^{i+1}` on `R` (its top flow, or the flow at `chamberFlowProjectedFamily` on its reference
torus), not the torus's own flow under the letters of `L^{i+1}`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerFlow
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
      e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → 3 ≤ N + i →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let T : ℕ := n + depthSizeExp L r v 0
      let s : ℕ := stopDepth L n r T v
      let t : ℕ := stopLevel L n r T (N + i) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let w : ℕ → ℝ := fun k ↦ Real.exp (-depthLogCharge L v (N + i - k)) ^ (3 / 4 - 8 * ε)
      let a : ℕ → ℝ := fun k ↦ (L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹
      let δ : ℕ → ℝ := fun k ↦ 4 * count₀ * (((L : ℝ) ^ n) ^ 3)⁻¹ *
        Real.exp (-depthLogCharge L v (N + i - k)) ^ (2 * ε) * w k
      let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else blockPenaltyCoeff (L : ℝ) k
      let z : ℝ → ℕ → ℝ :=
        fun τ k ↦ (towerReading L bE ρ (Real.exp (-depthLogCharge L v (N + i)))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L v (N + i))) ((L : ℝ) ^ N)⁻¹ ((0 : ℝ) : ℂ)
          ((τ - 1) * ((L : ℝ) ^ N)⁻¹) (k - 1)
            (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
          (fun j : Fin (k - 1 + 1) ↦ depthLogCharge L v (N + i - (k - 1 - (j : ℕ))) ^ p0)
          (towerCurlScale L (Fin 3) (k - 1 + 1) • fun _ ↦ Real.pi /
            (Real.exp (-depthLogCharge L v (N + i - (k - 1 + 1))) *
              (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)) : ℕ)))
          (((L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
            towerConstantMode (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
              (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1))).re
      let φ : ℝ → ℝ := fun x ↦ x + (L : ℝ) ^ N * (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1
      ∀ ub : ℝ → ℕ → ℝ,
        (∀ τ, ub τ 0 = (τ - ((L : ℝ) ^ (i + 1))⁻¹) * a 0) →
        (∀ τ k, 1 ≤ k → k ≤ t → (∀ j < k, |ub τ j| ≤ w j) → ∃ ξ, |ξ| ≤ δ k ∧
          z τ k = b k * (((L : ℝ) ^ (i + 1))⁻¹ * a k) / (b k + ((L : ℝ) ^ (i + 1))⁻¹ * a k) +
            b k ^ 2 / (b k + ((L : ℝ) ^ (i + 1))⁻¹ * a k) ^ 2 * (ub τ k - ξ)) →
        (∀ τ, (∀ j < t, |ub τ j| ≤ w j) → ∃ θ, |θ| ≤ es ^ ε / 15 ∧
          ub τ t - ub (φ ((L : ℝ) ^ (i + 1))⁻¹) t =
            a t * (τ - φ ((L : ℝ) ^ (i + 1))⁻¹) * (1 + θ)) →
        |ub (φ ((L : ℝ) ^ (i + 1))⁻¹) t| ≤ w t / 8 →
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹ := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL13 : (13 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL0 : (0 : ℝ) < L := by linarith
  have hc0 : (0 : ℝ) ≤ 61 * (sizeConst * count₀) := by linarith [one_le_sizeConst_mul_count₀]
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_junction_of_readings hρ hρ1.le L
    hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr,
    exists_chargeCeiling_re_towerReading_pi_eq_of_window hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1
      hκd2 ε hε hε1 hεα p0] with n HM HD
  obtain ⟨ē₁, hē₁, HM⟩ := HM
  obtain ⟨ē₂, hē₂, HD⟩ := HD
  obtain ⟨ē₃, hē₃, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1n hε hr hc0 hē₂
  refine ⟨min ē₁ ē₃, lt_min hē₁ hē₃, fun e he N i hei h3 ↦ ?_⟩
  have HM' := HM e he N i (hei.trans (min_le_left _ _)) h3
  dsimp only at HM' ⊢
  set v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) with hv
  set T : ℕ := n + depthSizeExp L r v 0 with hT
  intro ub hb0 hbz hbs hbc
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
  refine HM' (fun k ↦ if k = 0 then 1 else blockPenaltyCoeff (L : ℝ) k)
    (fun τ k ↦ (towerReading L bE ρ (Real.exp (-depthLogCharge L v (N + i)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L v (N + i))) ((L : ℝ) ^ N)⁻¹ ((0 : ℝ) : ℂ)
      ((τ - 1) * ((L : ℝ) ^ N)⁻¹) (k - 1) (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
      (fun j : Fin (k - 1 + 1) ↦ depthLogCharge L v (N + i - (k - 1 - (j : ℕ))) ^ p0)
      (towerCurlScale L (Fin 3) (k - 1 + 1) • fun _ ↦ Real.pi /
        (Real.exp (-depthLogCharge L v (N + i - (k - 1 + 1))) *
          (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)) : ℕ)))
      (((L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
        towerConstantMode (L * (L ^ n * chamberFlowSide L n T (N + i) (k - 1 + 1)))
          (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1))).re) ub ?_ ?_ ?_ hb0 hbz hbs hbc
  · intro k _
    try dsimp only
    split_ifs with hk0
    · exact one_pos
    · linarith [hbk k (Nat.one_le_iff_ne_zero.2 hk0)]
  · try dsimp only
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
    try dsimp only
    rw [ite_eq_right (by omega : ¬k = 0), hdm,
      show (L : ℝ) ^ k * (x * ((L : ℝ) ^ N)⁻¹) = x * ((L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹) by ring]

end AbelianGauge
