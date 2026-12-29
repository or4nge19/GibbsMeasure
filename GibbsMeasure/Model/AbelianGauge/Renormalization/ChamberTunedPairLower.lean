/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairUpper
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainOfClasses

/-!
# The lower half of the tuned mass bounds for the native pair, from the chain of classes

QED3_supplement.tex, Theorem 6.1 (a) (l.4879–4883: `½ m̄η ≤ μ_N` for `e ≤ e₇`), proof Steps 1–4
(l.5380–5413), at the native pair `chamberTunedPair` with `φ_N(x) = x + L^N m_{0,N}(e; x)`
(l.4815) and the class constants of the print: the terminal charge `e_⋆ = e^{-v̂_{s_⋆}}` of the
stop depth `s_⋆` of the class `I_{L^i}` (`v_K = -log(e L^{i/2})`), and `w_⋆/a_⋆ =
e_⋆^{3/4-8ε} L^{s_⋆}/L^i` (`w_k = e_k^{3/4-8ε}`, l.8221; `a_⋆ = L^{k_⋆ - N} = L^{i - s_⋆}`).

* `AbelianGauge.half_le_chamberTunedPair_of_classes`: a REDUCTION of the lower half on the anchor
  of Proposition 6.2 (a), (M) of Proposition 6.3 (c) on every class and (J) of Proposition 6.3 (d)
  at every junction below the ceiling, all at the native pair. Step 3 of the print (the bounds
  `e_⋆ ≤ e h^{1/2}`, `e_⋆^ε ≤ 1/48`, `w_⋆/a_⋆ ≤ e_⋆^{3/4-9ε}/(8 L h)`) is proved here from
  the stop depth `s_⋆ ≤ 1` and a ceiling `ē ≤ e^{-4}` with `ē^ε ≤ 1/(8 L²)`.
* `AbelianGauge.exists_chargeCeiling_le_exp_neg_four_and_rpow_le`: such ceilings exist.
* `AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_classes`: the same in frame form,
  eventually in the block exponent, with one constant and one threshold for every `m̄` (the
  constant-free form of l.4886).

## References

* QED3_supplement.tex: l.4812–4844, Theorem 6.1 l.4871–4894, Proposition 6.2 l.4895–4925,
  Proposition 6.3 l.4927–4965, proof of Theorem 6.1 l.5379–5420, l.8221.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.Abelian Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The lower half of QCM1 Theorem 6.1 (a) at the native pair, a REDUCTION on Proposition 6.2
(a) and Proposition 6.3 (c), (d)** (QED3_supplement.tex l.4879–4883, proof l.5380–5413; NOT the
source statement). Fix `L ≥ 4`, the block exponent `m`, `0 < ε ≤ 1/200`, the construction
parameters, a cutoff `N`, a charge `e > 0` and a ceiling `0 < ē ≤ e^{-4}` with
`ē^ε ≤ 1/(8 L²)`. For the class `I_{L^i}` put `v_i = -log(e L^{i/2})`, `s_i` the stop depth at
`v_i`, `e_i = e^{-v̂_{s_i}}` and `φ(x) = x + L^N m_{0,N}(e; x)`. PREMISES, named first: the
anchor `φ(L^{-i}) ≥ -C_W e²` at the class `h_J = L^i` of the ceiling (Proposition 6.2 (a)); (M)
on every class with `e L^{i/2} ≤ ē`, with `κ = e_i^ε` and `w_⋆/a_⋆ = e_i^{3/4-8ε} L^{s_i}/L^i`
(Proposition 6.3 (c)); (J) at every junction `L^{-i-1}` with `e L^{(i+1)/2} ≤ ē` (Proposition
6.3 (d)). CONCLUSION: for `0 < m̄ ≤ 1` and `e ≤ (m̄/(4 C_♮))^{1/2}`, `C_♮ = C_W + 3 L ē⁻²`,
`½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)`. -/
theorem half_le_chamberTunedPair_of_classes {ρ : ℝ} (L : ℕ) [NeZero L] (hL : 4 ≤ L) (m : ℕ)
    {ε α κd p0 : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ē CW e : ℝ} (hē : 0 < ē) (hē4 : ē ≤ Real.exp (-4)) (hēε : ē ^ ε ≤ 1 / (8 * (L : ℝ) ^ 2))
    (hCW : 0 ≤ CW) (he : 0 < e) (N : ℕ) :
    let v : ℕ → ℝ := fun i ↦ -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
    let s : ℕ → ℕ := fun i ↦ stopDepth L m 2 (m + depthSizeExp L 2 (v i) 0) (v i)
    let es : ℕ → ℝ := fun i ↦ Real.exp (-depthLogCharge L (v i) (s i))
    let φ : ℝ → ℝ := fun x ↦ x + (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 ε α κd bE x p0 N e).1
    (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ē < e * Real.sqrt ((L : ℝ) ^ (i + 1)) →
      -(CW * e ^ 2) ≤ φ ((L : ℝ) ^ i)⁻¹) →
    (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ m' m'', ((L : ℝ) ^ (i + 1))⁻¹ < m' →
      m' < m'' → m'' ≤ ((L : ℝ) ^ i)⁻¹ → |φ m'' - φ m' - (m'' - m')| ≤
        es i ^ ε * ((m'' - m') + es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i)) →
    (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x →
      x ≤ ((L : ℝ) ^ i)⁻¹ →
      x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i / 2 →
      -(es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i / 6) ≤
        φ x - φ ((L : ℝ) ^ (i + 1))⁻¹) →
    ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → e ≤ Real.sqrt (mbar / (4 * (CW + 3 * L / ē ^ 2))) →
      mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
        mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 := by
  intro v s es φ hanchor hM hJ mbar hm hm1 he7
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have h8L : (0 : ℝ) < 8 * (L : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hL0 2)
  -- Step 3 of the print: the class constants
  have hcl : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
      0 < es i ∧ es i ≤ e * Real.sqrt ((L : ℝ) ^ i) ∧ es i ^ ε ≤ 1 / (8 * (L : ℝ) ^ 2) ∧
        s i ≤ 1 := by
    intro i hi
    have hq : 0 < e * Real.sqrt ((L : ℝ) ^ i) := mul_pos he (Real.sqrt_pos.2 (pow_pos hL0 i))
    have hv4 : 4 ≤ v i := by
      have h1 := Real.log_le_log hq (hi.trans hē4)
      rw [Real.log_exp] at h1
      change 4 ≤ -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      linarith
    have hs := stopDepth_top (L := L) (m := m) (r := 2) (by omega) (by linarith)
      (fun w hw ↦ scaleRatio_sq_lt hL1 (hv4.trans hw)) rfl
    have hd : v i ≤ depthLogCharge L (v i) (s i) := le_depthLogCharge (by omega) _
    have hE : es i ≤ e * Real.sqrt ((L : ℝ) ^ i) := by
      calc es i ≤ Real.exp (-v i) := Real.exp_le_exp.2 (neg_le_neg hd)
        _ = e * Real.sqrt ((L : ℝ) ^ i) := by
          change Real.exp (-(-Real.log (e * Real.sqrt ((L : ℝ) ^ i)))) = _
          rw [neg_neg, Real.exp_log hq]
    refine ⟨Real.exp_pos _, hE, ?_, ?_⟩
    · exact (Real.rpow_le_rpow (Real.exp_pos _).le (hE.trans hi) hε.le).trans hēε
    · rcases hs with h | h
      · exact h.le.trans (Nat.zero_le 1)
      · exact h.le
  have h48 : 1 / (8 * (L : ℝ) ^ 2) ≤ 1 / 48 := by
    rw [div_le_div_iff₀ h8L (by norm_num)]
    nlinarith
  have hchain := half_le_of_chainOfClasses_ceiling (φ := φ) (es := es)
    (ω := fun i ↦ es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i) hL hε (by linarith) he hē
    hm hm1 hCW
    (fun i hi ↦ ⟨(hcl i hi).1, (hcl i hi).2.1, (hcl i hi).2.2.1.trans h48⟩)
    (fun i hi ↦ by
      obtain ⟨hE0, -, hEε, hs1⟩ := hcl i hi
      have hLS : (L : ℝ) ^ s i ≤ L := (pow_le_pow_right₀ hL1.le hs1).trans_eq (pow_one _)
      have hA : 0 ≤ es i ^ (3 / 4 - 9 * ε) := Real.rpow_nonneg hE0.le _
      have hsplit : es i ^ (3 / 4 - 8 * ε) = es i ^ (3 / 4 - 9 * ε) * es i ^ ε := by
        rw [← Real.rpow_add hE0]
        congr 1
        ring
      have hB : es i ^ ε * (L : ℝ) ^ s i * (8 * L) ≤ 1 := by
        have h1 : es i ^ ε * (L : ℝ) ^ s i ≤ 1 / (8 * (L : ℝ) ^ 2) * L :=
          mul_le_mul hEε hLS (pow_nonneg hL0.le _) (by positivity)
        calc es i ^ ε * (L : ℝ) ^ s i * (8 * L) ≤ 1 / (8 * (L : ℝ) ^ 2) * L * (8 * L) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 := by
              rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_eq_one_iff_eq h8L.ne']
              ring
      change 0 < es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i ∧
        es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i ≤
          es i ^ (3 / 4 - 9 * ε) / (8 * (L : ℝ) ^ (i + 1))
      refine ⟨div_pos (mul_pos (Real.rpow_pos_of_pos hE0 _) (pow_pos hL0 _)) (pow_pos hL0 _), ?_⟩
      rw [hsplit, div_le_div_iff₀ (pow_pos hL0 _) (mul_pos (by norm_num) (pow_pos hL0 _)),
        pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hB (mul_nonneg hA (pow_pos hL0 i).le)])
    hM hJ hanchor he7
  have hLN : (0 : ℝ) < (L : ℝ) ^ N := pow_pos hL0 N
  have hη : (L : ℝ) ^ (-(N : ℤ)) = ((L : ℝ) ^ N)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hη]
  have key : mbar * ((L : ℝ) ^ N)⁻¹ / 2 ≤
      (mbar + (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1) *
        ((L : ℝ) ^ N)⁻¹ := by
    calc mbar * ((L : ℝ) ^ N)⁻¹ / 2 = mbar / 2 * ((L : ℝ) ^ N)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hchain (inv_pos.2 hLN).le
  rwa [add_mul, mul_comm ((L : ℝ) ^ N), mul_assoc, mul_inv_cancel₀ hLN.ne', mul_one] at key

/-- **The ceiling conditions of `half_le_chamberTunedPair_of_classes` are satisfiable** (witness
of its numerical hypotheses): for `L ≥ 1` and `ε > 0` there is `ē > 0` such that every charge
`0 < e ≤ ē` has `e ≤ e^{-4}` and `e^ε ≤ 1/(8 L²)`. -/
theorem exists_chargeCeiling_le_exp_neg_four_and_rpow_le {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      e ≤ Real.exp (-4) ∧ e ^ ε ≤ 1 / (8 * L ^ 2) := by
  have hc : 0 < 1 / (8 * L ^ 2) := one_div_pos.2 (mul_pos (by norm_num) (pow_pos (by linarith) 2))
  refine ⟨min (Real.exp (-4)) ((1 / (8 * L ^ 2)) ^ ε⁻¹),
    lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos hc _), fun e he hle ↦
      ⟨hle.trans (min_le_left _ _), ?_⟩⟩
  calc e ^ ε ≤ ((1 / (8 * L ^ 2)) ^ ε⁻¹) ^ ε :=
        Real.rpow_le_rpow he.le (hle.trans (min_le_right _ _)) hε.le
    _ = 1 / (8 * L ^ 2) := Real.rpow_inv_rpow hc.le hε.ne'

/-- **The lower half of QCM1 Theorem 6.1 (a) at the native pair in frame form, a REDUCTION on
Proposition 6.2 (a) and Proposition 6.3 (c), (d)** (QED3_supplement.tex l.4879–4886, proof
l.5380–5413; NOT the source statement). PREMISE, named first: eventually in the block exponent
`m`, a ceiling `0 < ē ≤ e^{-4}` with `ē^ε ≤ 1/(8 L²)`, a constant `C_W ≥ 0` and thresholds
`N₀(e)` such that for every charge `e > 0` and cutoff `N ≥ N₀(e)` the anchor, (M) and (J) of
`half_le_chamberTunedPair_of_classes` hold at the native pair. CONCLUSION, in the constant-free
form of l.4886: eventually in `m`, one `C > 0` and one `N₁(e)` for every `0 < m̄ ≤ 1` (here
`C = C_W + 3 L ē⁻²`, `N₁ = N₀`) with `½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)` for
`0 < e ≤ (m̄/(4C))^{1/2}` and `N ≥ N₁(e)`. -/
theorem eventually_exists_chamberTunedPair_half_le_of_classes {ρ : ℝ} (L : ℕ) [NeZero L]
    (hL : 4 ≤ L) {ε α κd p0 : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hclasses : ∀ᶠ m in atTop, ∃ (ē CW : ℝ) (N₀ : ℝ → ℕ), 0 < ē ∧ ē ≤ Real.exp (-4) ∧
      ē ^ ε ≤ 1 / (8 * (L : ℝ) ^ 2) ∧ 0 ≤ CW ∧ ∀ e : ℝ, 0 < e → ∀ N : ℕ, N₀ e ≤ N →
      let v : ℕ → ℝ := fun i ↦ -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ → ℕ := fun i ↦ stopDepth L m 2 (m + depthSizeExp L 2 (v i) 0) (v i)
      let es : ℕ → ℝ := fun i ↦ Real.exp (-depthLogCharge L (v i) (s i))
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 ε α κd bE x p0 N e).1
      (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ē < e * Real.sqrt ((L : ℝ) ^ (i + 1)) →
        -(CW * e ^ 2) ≤ φ ((L : ℝ) ^ i)⁻¹) ∧
      (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ m' m'', ((L : ℝ) ^ (i + 1))⁻¹ < m' →
        m' < m'' → m'' ≤ ((L : ℝ) ^ i)⁻¹ → |φ m'' - φ m' - (m'' - m')| ≤
          es i ^ ε * ((m'' - m') + es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i)) ∧
      (∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x →
        x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i / 2 →
        -(es i ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s i / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹)) :
    ∀ᶠ m in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
          mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  filter_upwards [hclasses] with m hm
  obtain ⟨ē, CW, N₀, hē, hē4, hēε, hCW, H⟩ := hm
  refine ⟨CW + 3 * L / ē ^ 2, N₀,
    add_pos_of_nonneg_of_pos hCW (div_pos (mul_pos (by norm_num) hL0) (pow_pos hē 2)),
    fun mbar hmb hmb1 e he he7 N hN ↦ ?_⟩
  obtain ⟨ha, hM, hJ⟩ := H e he N hN
  exact half_le_chamberTunedPair_of_classes L hL m hε hε' bE hē hē4 hēε hCW he N ha hM hJ mbar
    hmb hmb1 he7

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.half_le_chamberTunedPair_of_classes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.half_le_chamberTunedPair_of_classes

/-- info: 'AbelianGauge.exists_chargeCeiling_le_exp_neg_four_and_rpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_le_exp_neg_four_and_rpow_le

/-- info: 'AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_classes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_classes
