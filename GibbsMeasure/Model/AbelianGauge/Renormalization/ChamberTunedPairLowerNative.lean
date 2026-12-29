/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairLower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairMassLinkNative

/-!
# The lower half of the tuned mass bounds at the native pair, with (M) proved

QED3_supplement.tex 4c4750b, Theorem 6.1 (a) (l.4879–4886), proof Steps 1–4 (l.5379–5413), at the
native pair `chamberTunedPair`. The premise `hclasses` of
`eventually_exists_chamberTunedPair_half_le_of_classes` asks for the anchor of Proposition 6.2 (a),
(M) of Proposition 6.3 (c) and (J) of Proposition 6.3 (d) below one ceiling; its (M) part is proved
(`eventually_exists_chargeCeiling_chamberTunedPair_massLink`). This file owns:

* `AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_anchor_junction`: the lower half as
  a REDUCTION on two premises only, the anchor of Proposition 6.2 (a) (l.4911–4912) at the class
  tops `L^{-i}` and (J) of Proposition 6.3 (d) (l.4957–4964), each below its own ceiling and
  beyond its own thresholds `N_A(e, i)`, `N_J(e, i)`; the common ceiling is the least of the four
  ceilings and `N₁(e)` the largest threshold over the finitely many classes below it (l.5382).

## References

* QED3_supplement.tex 4c4750b: Theorem 6.1 l.4871–4894, Proposition 6.2 l.4895–4925,
  Proposition 6.3 l.4927–4965, proof of Theorem 6.1 l.5379–5420.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.Abelian Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink` (eventually in the block exponent `m`,
`r = 2`, the parameter hypotheses of the flow); `0 < ρ < 1` is the print's range
(QED3_supplement.tex 4c4750b l.73). **The lower half of QCM1 Theorem 6.1 (a) at the
native pair, a REDUCTION on Proposition 6.2 (a) and Proposition 6.3 (d) only**
(QED3_supplement.tex 4c4750b l.4879–4886, proof l.5379–5413; NOT the source statement): (M) of
Proposition 6.3 (c) is proved (`eventually_exists_chargeCeiling_chamberTunedPair_massLink`).
PREMISES, named first, each eventually in `m` and each weaker than its print: `hanchor`, the anchor
`φ_N(L^{-i}) ≥ -C_W e²` for `N ≥ N_A(e, i)` at every class top `L^{-i}` with `e L^{i/2} ≤ ē_A`
(Proposition 6.2 (a), l.4911–4912, states it at every `m ∈ (0, 1]` with `e h(m)^{1/2} ≤ e₁`);
`hjunction`, (J) at the junction `L^{-i-1}` for `N ≥ N_J(e, i)` whenever `e L^{(i+1)/2} ≤ ē_J`
(Proposition 6.3 (d), l.4957–4964, with `N ≥ N_min(R_top(e; h), e)`). CONCLUSION, the
constant-free form of l.4886: eventually in `m`, one `C > 0` and one `N₁(e)` for every
`0 < m̄ ≤ 1`, with `½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)` for `0 < e ≤ (m̄/(4C))^{1/2}` and
`N ≥ N₁(e)`. Proof: `eventually_exists_chamberTunedPair_half_le_of_classes` at the least of the
ceilings of (M), the anchor, (J) and `exists_chargeCeiling_le_exp_neg_four_and_rpow_le`, with
`N₁(e)` the largest of `N_A(e, i)`, `N_J(e, i)` over the classes `i < ⌈(ē/e)²⌉₊`, which contain
every class with `e L^{i/2} ≤ ē` (as `i < L^i ≤ (ē/e)²`; the finite set of l.5382). -/
theorem eventually_exists_chamberTunedPair_half_le_of_anchor_junction
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0)
    (hanchor : ∀ᶠ m in atTop, ∃ (ē CW : ℝ) (NA : ℝ → ℕ → ℕ), 0 < ē ∧ 0 ≤ CW ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, NA e i ≤ N →
        -(CW * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ +
          (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ p0 N e).1)
    (hjunction : ∀ᶠ m in atTop, ∃ (ē : ℝ) (NJ : ℝ → ℕ → ℕ), 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ N : ℕ, NJ e i ≤ N →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L m 2 (m + depthSizeExp L 2 v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 ε α κd bE x p0 N e).1
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹) :
    ∀ᶠ m in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
          mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL4 : 4 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1n.le
  -- the classes below a ceiling are finitely many (l.5382)
  have hcls : ∀ e c : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ c →
      i < ⌈(c / e) ^ 2⌉₊ := by
    intro e c he i hi
    have hs : Real.sqrt ((L : ℝ) ^ i) ≤ c / e := by
      rw [le_div_iff₀ he]
      exact (mul_comm _ _).trans_le hi
    have hp : (L : ℝ) ^ i ≤ (c / e) ^ 2 :=
      (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans hs)).1 hs
    have hi' : (i : ℝ) < (L : ℝ) ^ i := by exact_mod_cast Nat.lt_pow_self hL1n
    exact Nat.lt_ceil.2 (hi'.trans_le hp)
  have hmono : ∀ e : ℝ, 0 < e → ∀ i : ℕ,
      e * Real.sqrt ((L : ℝ) ^ i) ≤ e * Real.sqrt ((L : ℝ) ^ (i + 1)) := fun e he i ↦
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hL1 (Nat.le_succ i))) he.le
  refine eventually_exists_chamberTunedPair_half_le_of_classes L hL4 hε hε1 bE ?_
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_massLink hρ hρ1 L hL hLfl hα0
    hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 2 le_rfl, hanchor, hjunction] with m HM HA HJ
  obtain ⟨ē₁, hē₁, HM⟩ := HM
  obtain ⟨ē₂, CW, NA, hē₂, hCW, HA⟩ := HA
  obtain ⟨ē₃, NJ, hē₃, HJ⟩ := HJ
  obtain ⟨ē₄, hē₄, H4⟩ := exists_chargeCeiling_le_exp_neg_four_and_rpow_le hL1 hε
  obtain ⟨ē, hēd⟩ : ∃ ē : ℝ, ē = min (min ē₁ ē₂) (min ē₃ ē₄) := ⟨_, rfl⟩
  have hē : 0 < ē := by rw [hēd]; exact lt_min (lt_min hē₁ hē₂) (lt_min hē₃ hē₄)
  have h1 : ē ≤ ē₁ := by rw [hēd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ē ≤ ē₂ := by rw [hēd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ē ≤ ē₃ := by rw [hēd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ē ≤ ē₄ := by rw [hēd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hē4, hēε⟩ := H4 ē hē h4
  refine ⟨ē, CW, fun e ↦ (Finset.range ⌈(ē / e) ^ 2⌉₊).sup fun i ↦ max (NA e i) (NJ e i), hē,
    hē4, hēε, hCW, fun e he N hN ↦ ?_⟩
  have hNi : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → max (NA e i) (NJ e i) ≤ N :=
    fun i hi ↦ (Finset.le_sup (f := fun i ↦ max (NA e i) (NJ e i))
      (Finset.mem_range.2 (hcls e ē he i hi))).trans hN
  intro v s es φ
  exact ⟨fun i hi _ ↦ HA e he i (hi.trans h2) N ((le_max_left _ _).trans (hNi i hi)),
    fun i hi ↦ HM e he N i (hi.trans h1),
    fun i hi ↦ HJ e he i (hi.trans h3) N
      ((le_max_right _ _).trans (hNi i ((hmono e he i).trans hi)))⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_anchor_junction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_anchor_junction
