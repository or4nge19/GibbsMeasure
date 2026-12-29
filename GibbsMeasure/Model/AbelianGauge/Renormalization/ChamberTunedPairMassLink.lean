/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairSlopeOne
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MassLink

/-!
# The estimate (M) at the native pair, a reduction on the reading

QED3_supplement.tex 4c4750b, Proposition 6.3 (c) (l.4950–4956; proof Steps 5–6, l.5075–5112) at
the native pair `chamberTunedPair`, with `φ_N(x) = x + L^N m_{0,N}(e; x)` (l.4815) and the flows
of `(x; τ)` on the top torus of the class `I_{L^i}` (l.4851–4852):

* `AbelianGauge.toNat_intLog_inv_eq_of_mem_class`: on `(L^{-(i+1)}, L^{-i}]` the number
  `⌊log_L x⁻¹⌋` is `i`, so the top-torus data do not depend on `x` there (l.4812–4818);
* `AbelianGauge.exists_chargeCeiling_massLink`: the numerical ceiling of Steps 5–6;
* `AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le`: `a_k/w_k` is nondecreasing (l.5089);
* `AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading`: (M) on
  every class below a ceiling, in the shape of the premise `hM` of
  `half_le_chamberTunedPair_of_classes`, a REDUCTION on the reading of Proposition 6.3 (b)
  (l.4938–4949) as its only premise.

## References

* QED3_supplement.tex 4c4750b: l.4812–4844, Proposition 6.3 l.4927–4965, proof Steps 3–6
  l.5022–5112.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The index of the interval `(L^{-(i+1)}, L^{-i}]`** (QED3_supplement.tex 4c4750b
l.4812–4814: `h(m) = L^{⌊log_L(1/m)⌋}` and `m ∈ I_{h(m)}`): for `L > 1` and
`L^{-(i+1)} < x ≤ L^{-i}`, `⌊log_L x⁻¹⌋ = i`. -/
theorem toNat_intLog_inv_eq_of_mem_class {L : ℕ} (hL : 1 < L) {i : ℕ} {x : ℝ}
    (h1 : ((L : ℝ) ^ (i + 1))⁻¹ < x) (h2 : x ≤ ((L : ℝ) ^ i)⁻¹) :
    (Int.log L x⁻¹).toNat = i := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  have hx : 0 < x := lt_trans (inv_pos.2 (pow_pos hL0 _)) h1
  have hup : (L : ℝ) ^ i ≤ x⁻¹ := (le_inv_comm₀ hx (pow_pos hL0 _)).1 h2
  have hlow : x⁻¹ < (L : ℝ) ^ (i + 1) := (inv_lt_comm₀ (pow_pos hL0 _) hx).1 h1
  have h3 : ((i : ℕ) : ℤ) ≤ Int.log L x⁻¹ :=
    (Int.zpow_le_iff_le_log hL (inv_pos.2 hx)).1 (by rw [zpow_natCast]; exact hup)
  have h4 : Int.log L x⁻¹ < ((i + 1 : ℕ) : ℤ) :=
    (Int.lt_zpow_iff_log_lt hL (inv_pos.2 hx)).1 (by rw [zpow_natCast]; exact hlow)
  omega

/-- **The numerical ceiling of Steps 5–6 of the proof of Proposition 6.3** (QED3_supplement.tex
4c4750b l.5099–5110: `e_⋆^ε ≤ 1/48`, `w_⋆ ≤ e_⋆^ε/512` from `e_⋆^{3/4-9ε} ≤ 1/512`, and
`δ^♭_⋆/w_⋆ ≤ 10^{-4} e_⋆^ε` from `4 K_pol e_⋆^ε ≤ 10^{-4}`): for `0 < ε ≤ 1/200` there is
`ē > 0` such that every `0 < q ≤ ē` has `q ≤ 1/3`, `q^ε ≤ 1/48`, `4·10⁴ K₀ q^ε ≤ 1` and
`q^{3/4-9ε} ≤ 1/512`. -/
theorem exists_chargeCeiling_massLink {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      q ≤ 1 / 3 ∧ q ^ ε ≤ 1 / 48 ∧ 40000 * count₀ * q ^ ε ≤ 1 ∧
        q ^ (3 / 4 - 9 * ε) ≤ 1 / 512 := by
  have hc0 : 0 < count₀ := by
    unfold count₀
    positivity
  have hc : 0 < 40000 * count₀ := by positivity
  have hp : 0 < 3 / 4 - 9 * ε := by linarith
  have key : ∀ {y p : ℝ}, 0 < y → 0 < p → ∀ q : ℝ, 0 < q → q ≤ y ^ p⁻¹ → q ^ p ≤ y :=
    fun hy hp q hq h ↦ (Real.rpow_le_rpow hq.le h hp.le).trans_eq (Real.rpow_inv_rpow hy.le hp.ne')
  refine ⟨min (min (1 / 3) ((1 / 48 : ℝ) ^ ε⁻¹)) (min ((1 / (40000 * count₀)) ^ ε⁻¹)
      ((1 / 512 : ℝ) ^ (3 / 4 - 9 * ε)⁻¹)), ?_, fun q hq h ↦ ?_⟩
  · exact lt_min (lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (lt_min (Real.rpow_pos_of_pos (one_div_pos.2 hc) _) (Real.rpow_pos_of_pos (by norm_num) _))
  · have h1 := h.trans (min_le_left _ _)
    have h2 := h.trans (min_le_right _ _)
    have h3 := key (one_div_pos.2 hc) hε q hq (h2.trans (min_le_left _ _))
    rw [le_div_iff₀ hc] at h3
    refine ⟨h1.trans (min_le_left _ _), key (by norm_num) hε q hq (h1.trans (min_le_right _ _)),
      by linarith, key (by norm_num) hp q hq (h2.trans (min_le_right _ _))⟩

/-- **`a_k/w_k` is nondecreasing** (QED3_supplement.tex 4c4750b l.5089, with `a_k = L^k η`,
`w_k = e_k^p` and `e_k = exp(-v̂_{K-k})`): for `1 ≤ L`, `k ≤ t ≤ K` and `p ≤ 2`,
`e_t^p L^k ≤ L^t e_k^p`. -/
theorem exp_neg_depthLogCharge_rpow_mul_pow_le {L : ℕ} (hL : 1 ≤ L) {vK p : ℝ} {K k t : ℕ}
    (hkt : k ≤ t) (htK : t ≤ K) (hp : p ≤ 2) :
    Real.exp (-depthLogCharge L vK (K - t)) ^ p * (L : ℝ) ^ k ≤
      (L : ℝ) ^ t * Real.exp (-depthLogCharge L vK (K - k)) ^ p := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hk : (k : ℝ) ≤ t := by exact_mod_cast hkt
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_log (pow_pos hL0 k),
    ← Real.exp_log (pow_pos hL0 t), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Real.log_pow, Real.log_pow]
  simp only [depthLogCharge]
  rw [Nat.cast_sub htK, Nat.cast_sub (hkt.trans htK)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hk) hl) (by linarith : (0 : ℝ) ≤ 1 - p / 2)]

/-- REDUCTION of QED3_supplement.tex 4c4750b Proposition 6.3 (c) to Proposition 6.3 (b), NOT the
source statement, said first. PREMISE, named first: the reading of Proposition 6.3 (b)
(l.4938–4949), in its real part and at the flows of the carrier: for `N + i ≥ 3` there are
numbers `b_k > 0` (`k ≤ k_⋆`) with `b_⋆ ≥ 1/2` and numbers `z_k(τ)` (one for every bare mass `τ`
and level, the same for every `x` of the interval) such that, whenever the produced masses
`u_j = m_j(τ; x)` of the flow of `(x; τ)` lie in the windows `w_j` for `j < k`,
`z_k(τ) = d_k(x a_k) + Z_k(x a_k)(u_k - ξ)` with `|ξ| ≤ δ^♭_k = 4 K₀ M^{-3} e_k^{2ε} w_k`. The
print's `b_k` is not named (any positive numbers with `b_⋆ ≥ 1/2` serve). WEAKER than the print
in the frame of `eventually_exists_chargeCeiling_chamberTunedPair_slope_one` (an existential
threshold on the block exponent `n` and an existential ceiling `ē`, the step maps truncated, the
extractions real parts).

**(M) at the native pair** (QED3_supplement.tex 4c4750b, Proposition 6.3 (c), l.4950–4956;
proof Steps 5–6, l.5075–5112): for every charge `e > 0`, cutoff `N` and interval
`I_{L^i} = (L^{-(i+1)}, L^{-i}]` with `e L^{i/2} ≤ ē`, at `v = -log(e L^{i/2})`, `T = n + i_0`, the
stop depth `s_⋆`, the stop level `k_⋆` of `K = N + i`, `e_⋆ = exp(-v̂_{s_⋆})` and
`φ(x) = x + L^N m_{0,N}(e; x)`: if the reading premise holds, then for `m' < m''` in `I_{L^i}`,
`|φ(m'') - φ(m') - (m'' - m')| ≤ e_⋆^ε ((m'' - m') + e_⋆^{3/4-8ε} L^{s_⋆}/L^i)`, the print's
`w_⋆/a_⋆` with `a_⋆ = L^{k_⋆-N}`. At `r = 2` this is the premise `hM` of
`half_le_chamberTunedPair_of_classes` on every interval below the ceiling. Proof: below
`N + i = 3` the pair is `(0, 0)` and `φ` is the identity on the interval; above, the abstract
estimate `abs_sub_sub_le_of_commonReading` at `u x τ k = m_k((τ - x) L^{-N}; x)`, with the tuned
flows (`|u_k| ≤ w_k/8`, `u_⋆ = 0`) and slope one at the tuned mass from
`eventually_exists_chargeCeiling_chamberTunedPair_slope_one`, `a_k/w_k` nondecreasing
(`exp_neg_depthLogCharge_rpow_mul_pow_le`) and the numerics of `exists_chargeCeiling_massLink`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading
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
      e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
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
      (3 ≤ N + i → ∃ (b : ℕ → ℝ) (z : ℝ → ℕ → ℝ), (∀ k ≤ t, 0 < b k) ∧ 1 / 2 ≤ b t ∧
        ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ → ∀ τ k, 1 ≤ k → k ≤ t →
          (∀ j < k, |u x τ j| ≤ w j) → ∃ ξ, |ξ| ≤ δ k ∧
            z τ k = b k * (x * a k) / (b k + x * a k) +
              b k ^ 2 / (b k + x * a k) ^ 2 * (u x τ k - ξ)) →
      ∀ m' m'', ((L : ℝ) ^ (i + 1))⁻¹ < m' → m' < m'' → m'' ≤ ((L : ℝ) ^ i)⁻¹ →
        |φ m'' - φ m' - (m'' - m')| ≤
          es ^ ε * ((m'' - m') + es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i) := by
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
  refine ⟨min ē₀ ēc, lt_min hē₀ hēc, fun e he N i hei ↦ ?_⟩
  intro v T s t es w a δ u φ hread m' m'' hm' hmm hm''
  have hq : 0 < e * Real.sqrt ((L : ℝ) ^ i) := mul_pos he (Real.sqrt_pos.2 (hpow i))
  obtain ⟨h13, hεq, hcq, hwq⟩ := hcl _ hq (hei.trans (min_le_right _ _))
  have hcls : ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
      (Int.log L x⁻¹).toNat = i ∧ 0 < x ∧ x ≤ 1 := fun x h1 h2 ↦
    ⟨toNat_intLog_inv_eq_of_mem_class hL1n h1 h2, lt_trans (inv_pos.2 (hpow _)) h1,
      h2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le))⟩
  have hRHS : 0 ≤ es ^ ε * ((m'' - m') + es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i) :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (add_nonneg (by linarith)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (hpow s).le) (hpow i).le))
  by_cases h3 : 3 ≤ N + i
  swap
  · have hid : ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ → φ x = x := by
      intro x h1 h2
      have h0 : chamberTunedPair ρ L n r ε α κd bE x p0 N e = (0, 0) :=
        chamberTunedPair_of_lt ρ L n r ε α κd bE x p0 N e (by rw [(hcls x h1 h2).1]; omega)
      change x + (L : ℝ) ^ N * (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1 = x
      rw [h0]
      simp
    rw [hid m'' (hm'.trans hmm) hm'', hid m' hm' (hmm.le.trans hm''), sub_self, abs_zero]
    exact hRHS
  obtain ⟨b, z, hb, hbt, hz⟩ := hread h3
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
  obtain ⟨⟨hts, ht1⟩, -⟩ := HX m' hm' (hmm.le.trans hm'')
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
  have hmc : ∀ x, m' ≤ x → x ≤ m'' → ((L : ℝ) ^ (i + 1))⁻¹ < x ∧ x ≤ ((L : ℝ) ^ i)⁻¹ :=
    fun x h1 h2 ↦ ⟨lt_of_lt_of_le hm' h1, h2.trans hm''⟩
  have htuned : ∀ x, m' ≤ x → x ≤ m'' →
      (∀ k ≤ t, |u x (φ x) k| ≤ w k / 8) ∧ u x (φ x) t = 0 := by
    intro x h1 h2
    have hx := HX x (hmc x h1 h2).1 (hmc x h1 h2).2
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hux x k]
      have h8 := hx.2.1 k hk
      have hwk : w k = Real.exp (-depthLogCharge L v (N + i - k)) ^ (3 / 4 - 8 * ε) := rfl
      rw [hwk]
      linarith
    · rw [hux x t]
      exact hx.2.2.1
  have hslope : ∀ x, m' ≤ x → x ≤ m'' → ∀ τ, (∀ j < t, |u x τ j| ≤ w j) →
      ∃ θ, |θ| ≤ es ^ ε / 15 ∧ u x τ t - u x (φ x) t = a t * (τ - φ x) * (1 + θ) := by
    intro x h1 h2 τ hτ
    have hx := HX x (hmc x h1 h2).1 (hmc x h1 h2).2
    obtain ⟨θ, hθ1, hθ2⟩ := hx.2.2.2.2.2 ((τ - x) * ((L : ℝ) ^ N)⁻¹) hτ t le_rfl
    refine ⟨θ, ?_, ?_⟩
    · have hEt : Real.exp (-depthLogCharge L v (N + i - stopLevel L n r T (N + i) v)) = es := by
        rw [ht, ← hes, show N + i - t = s by omega]
      rw [hEt] at hθ2
      exact hθ2
    · rw [hux x t]
      have hm0 := hφx x
      calc u x τ t - (chamberFlowPairProduced ρ L n T (N + i) v ε α κd bE x p0
            (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1 t).1 =
            (L : ℝ) ^ t * ((τ - x) * ((L : ℝ) ^ N)⁻¹ -
              (chamberTunedPair ρ L n r ε α κd bE x p0 N e).1) * (1 + θ) := hθ1
        _ = a t * (τ - φ x) * (1 + θ) := by
            rw [← hm0]
            change _ = (L : ℝ) ^ t * ((L : ℝ) ^ N)⁻¹ * (τ - φ x) * (1 + θ)
            ring
  have hm'0 : 0 ≤ m' := (lt_trans (inv_pos.2 (hpow _)) hm').le
  have hMain := abs_sub_sub_le_of_commonReading (φ := φ) (u := u) (z := z) (K := t)
    (m' := m') (m'' := m'') (κ := es ^ ε) (a := a) (b := b) (w := w) (δ := δ) ht1 hmm hm'0
    (fun k _ ↦ mul_pos (hpow k) (inv_pos.2 (hpow N))) hb hbt haw hδ hκ hw0 hw hδK hu0 htuned
    (fun x h1 h2 ↦ hz x (hmc x h1 h2).1 (hmc x h1 h2).2) hslope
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
  rw [hwa] at hMain
  exact hMain

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.toNat_intLog_inv_eq_of_mem_class' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.toNat_intLog_inv_eq_of_mem_class

/-- info: 'AbelianGauge.exists_chargeCeiling_massLink' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_massLink

/-- info: 'AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading
