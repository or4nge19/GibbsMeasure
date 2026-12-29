/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants

/-!
# The mass of the tuned pair `P_N(e)`

QED3.tex 31a47c5 thm:rgfl-common-pair, eq:rgfl-bare-mass-bound (l.13765–13768) and its proof
(l.13800–13803): "For `N ≥ N_min(R_top, e)`, the top initial mass bound gives
eq:rgfl-bare-mass-bound; at lower cutoffs the assigned mass is zero."

* `exists_chargeCeiling_abs_chamberTunedPair_fst_le`: `|m_{0,N}(e)| ≤ ⅛ q^{3/4-8ε}`,
  `q = e L^{-N/2}`, for the named pair `chamberTunedPair` at every cutoff `N`, below a charge
  ceiling on `e √h` fixed before `m̄`, `N` and `e`, with no hypothesis on the flow;
* `exists_chargeCeiling_abs_chamberTunedPair_fst_lt`: `|m_{0,N}(e)| < 1/8` for
  `0 < e ≤ physicalChargeCeiling e₁ h`, the shape of the first clause of the tuned construction.

On the top side `T = m + i_0` the stop depth is `0` or `1`, so the threshold `K ≥ 3` gives
`s_* < K` (`stopDepth_lt_of_three_le`): no cutoff has `3 ≤ K ≤ s_*`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): the parameter choice and eq:rgfl-scale-smallness (l.13358–13380),
  thm:rgfl-terminal-zero-pair (l.13647–13667), `P_N(e)` (l.13738–13747),
  thm:rgfl-common-pair (l.13749–13803).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: the charge ceiling `ē` is existential. It is the ceiling
of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`, lowered to `1/3` and to the
scale conditions `v_K ≥ 15`, `v_K ≥ 31 L + 17`, `(1 + 3 log L/(2v))^r < L` for `v ≥ v_K` and
`(c_fl + 2) exp(-ε v_K) ≤ (1 - L^{-ε/2})/16` at `v_K = -log(e √h)`; it is not the print's
`ē₁ ≤ min(ē₀, 1/3)` of eq:rgfl-scale-smallness (l.13364–13372), which asks only `v ≥ 8` and
`v^r > 31 L + 16`. It depends on `L`, `α`, the basis, `κ`, `ε`, the block exponent `n`, `r` and
`p₀`, and is fixed before `m̄`, `N` and `e`. The block exponent is large (eventually in `n`). The
hypotheses on `L`, `α`, `κ`, `ε` are those of that statement, with the print's
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) at `c_fl = 61 c_X K_pol`. The pair is the carrier's
`chamberTunedPair` (the step maps `chamberFlowStep`, real extractions).

**eq:rgfl-bare-mass-bound for the named pair** (QED3.tex 31a47c5 l.13765–13768, proof
l.13800–13803): for `0 < ρ ≤ 1`, odd `L` with the print's parameter choice, every rate `κ` of the
window and `0 < ε ≤ 1/200` with `1 - ε < α`, for all large block exponents `n`, every `r ≥ 2`
and every `p₀ ≥ 1` there is a ceiling `0 < ē ≤ 1/3` such that for every `m̄ > 0`, every cutoff
`N` and every charge `e > 0` with `e √h ≤ ē` (`h = L^{⌊log_L m̄⁻¹⌋}`):
`|m_{0,N}(e)| ≤ ⅛ (e √(L^{-N}))^{3/4-8ε}`. Proof: `abs_chamberTunedPair_fst_le`, its level-zero
premise from the first conjunct and the `j = 0` mass bound of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` at the top side
`T = n + i_0`, `K = N + log_L h`, `v_K = -log(e √h)` and `c = c_fl`; the scale condition from
`exists_forall_ge_one_add_three_mul_log_div_pow_lt`, `e_{k_*} ≤ e √h` from `le_depthLogCharge`,
and `s_* < K` from `stopDepth_lt_of_three_le`. -/
theorem exists_chargeCeiling_abs_chamberTunedPair_fst_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κ : ℝ, 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ n in atTop, ∀ r : ℕ, 2 ≤ r → ∀ p0 : ℝ, 1 ≤ p0 →
      ∃ ē : ℝ, 0 < ē ∧ ē ≤ 1 / 3 ∧ ∀ mbar : ℝ, 0 < mbar → ∀ (N : ℕ) (e : ℝ), 0 < e →
        e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
        |(chamberTunedPair ρ L n r ε α κ bE mbar p0 N e).1| ≤
          1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε) := by
  intro κ hκ1 hκ2 ε hε hε1 hεα
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL1
  have hc1 : 1 ≤ sizeConst * count₀ := one_le_sizeConst_mul_count₀
  have hc2 : (0 : ℝ) < 61 * (sizeConst * count₀) + 2 := by linarith
  have hLε : (L : ℝ) ^ (-ε / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hLr (by linarith)
  obtain ⟨q, hq, hqc⟩ : ∃ q : ℝ, 0 < q ∧
      (61 * (sizeConst * count₀) + 2) * q = (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    ⟨(1 - (L : ℝ) ^ (-ε / 2)) / 16 / (61 * (sizeConst * count₀) + 2),
      div_pos (div_pos (sub_pos.2 hLε) (by norm_num)) hc2, mul_div_cancel₀ _ hc2.ne'⟩
  refine (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1 L hL hα0 hα1 bE
    hbE hLfl κ hκ1 hκ2 ε hε hε1 hεα).mono fun n hn r hr p0 hp0 ↦ ?_
  obtain ⟨ē, hē, hctl⟩ := hn p0
  obtain ⟨V, -, hV⟩ := exists_forall_ge_one_add_three_mul_log_div_pow_lt hL1 r
  obtain ⟨v₀, h15, h31, hVv, hqv⟩ : ∃ v₀ : ℝ, 15 ≤ v₀ ∧ 31 * L + 17 ≤ v₀ ∧ V ≤ v₀ ∧
      -Real.log q / ε ≤ v₀ :=
    ⟨max (max 15 (31 * L + 17)) (max V (-Real.log q / ε)), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨min (min ē (1 / 3)) (Real.exp (-v₀)), lt_min (lt_min hē (by norm_num)) (Real.exp_pos _),
    (min_le_left _ _).trans (min_le_right _ _), fun mbar hmbar N e he hceil ↦ ?_⟩
  refine abs_chamberTunedPair_fst_le ρ L n r ε α κ bE mbar p0 N he fun hK ↦ ?_
  have hx : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  generalize e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) = x at hx hceil ⊢
  generalize (Int.log L mbar⁻¹).toNat = H at hK ⊢
  have hxv : v₀ ≤ -Real.log x := by
    have := (Real.log_le_iff_le_exp hx).2 (hceil.trans (min_le_right _ _))
    linarith
  have hexp : Real.exp (-(-Real.log x)) = x := by rw [neg_neg, Real.exp_log hx]
  generalize -Real.log x = vK at hxv hexp ⊢
  have hvK : 15 ≤ vK := h15.trans hxv
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L :=
    fun v hv ↦ hV v (hVv.trans (hxv.trans hv))
  have h31' : (31 * L + 16 : ℝ) < vK ^ r :=
    lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hT : depthSizeIndex L n r (n + depthSizeExp L r vK 0) vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  have hsd : stopDepth L n r (n + depthSizeExp L r vK 0) vK < N + H :=
    stopDepth_lt_of_three_le hL1 (by linarith) hscale (Or.inl rfl) hK
  have het : Real.exp (-depthLogCharge L vK
      (N + H - stopLevel L n r (n + depthSizeExp L r vK 0) (N + H) vK)) ≤ x :=
    (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1.le _))).trans_eq hexp
  have hpow : Real.exp (-depthLogCharge L vK
      (N + H - stopLevel L n r (n + depthSizeExp L r vK 0) (N + H) vK)) ^ ε ≤ q := by
    refine (Real.rpow_le_rpow (Real.exp_pos _).le (het.trans (hceil.trans (min_le_right _ _)))
      hε.le).trans ?_
    rw [← Real.exp_mul, ← Real.exp_log hq]
    refine Real.exp_le_exp.2 ?_
    have := (div_le_iff₀ hε).1 hqv
    rw [neg_mul]
    linarith
  obtain ⟨hpair, -, -, -, -, -, hbd, -⟩ := hctl r (n + depthSizeExp L r vK 0) (N + H) vK mbar
    (61 * (sizeConst * count₀)) _ rfl
    ((mul_le_mul_of_nonneg_left hpow hc2.le).trans_eq hqc) hvK hr hscale h31' hT hsd le_rfl hp0
    hmbar (het.trans (hceil.trans ((min_le_left _ _).trans (min_le_left _ _))))
  rw [hpair]
  simpa only [chamberFlowPairProduced, Nat.sub_zero] using (hbd 0 (Nat.zero_le _)).1

/-- WEAKER than the print, said first: as `exists_chargeCeiling_abs_chamberTunedPair_fst_le`. The
ceiling `e₁` is that statement's existential ceiling, not the print's `ē₁` of
eq:rgfl-scale-smallness (l.13364–13372); both are at most `1/3`.

**The mass of the named pair is below `1/8` under the physical charge ceiling** (QED3.tex 31a47c5
eq:rgfl-bare-mass-bound l.13765–13768; "`q ≤ e ≤ ē₁ ≤ 1/3` makes the positive power in that bound
less than one", l.13802–13803), in the shape of the first clause of the tuned construction: for
all large block exponents `n`, every `r ≥ 2` and every `p₀ ≥ 1` there is a ceiling
`0 < e₁ ≤ 1/3`, fixed before `m̄`, such that for every `m̄ > 0`, every cutoff `N` and every charge
`0 < e ≤ e_G = physicalChargeCeiling e₁ h` (`h = L^{⌊log_L m̄⁻¹⌋}`): `|m_{0,N}(e)| < 1/8`. Proof:
`e ≤ e_G` gives `e √h ≤ e₁` (`physicalChargeCeiling_spec`), so
`q = e √(L^{-N}) ≤ e ≤ e √h ≤ 1/3 < 1`, and `3/4 - 8ε > 0`. -/
theorem exists_chargeCeiling_abs_chamberTunedPair_fst_lt
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κ : ℝ, 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ n in atTop, ∀ r : ℕ, 2 ≤ r → ∀ p0 : ℝ, 1 ≤ p0 →
      ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 / 3 ∧ ∀ mbar : ℝ, 0 < mbar → ∀ (N : ℕ) (e : ℝ), 0 < e →
        e ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) →
        |(chamberTunedPair ρ L n r ε α κ bE mbar p0 N e).1| < 1 / 8 := by
  intro κ hκ1 hκ2 ε hε hε1 hεα
  refine (exists_chargeCeiling_abs_chamberTunedPair_fst_le hρ hρ1 L hL hα0 hα1 bE hbE hLfl κ hκ1
    hκ2 ε hε hε1 hεα).mono fun n hn r hr p0 hp0 ↦ ?_
  obtain ⟨e₁, he₁, he₁3, H⟩ := hn r hr p0 hp0
  refine ⟨e₁, he₁, he₁3, fun mbar hmbar N e he heG ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hh : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ hL1
  have hsp := (physicalChargeCeiling_spec hh heG).1
  have hs1 : 1 ≤ √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.one_le_sqrt.2 hh
  have hsN : √((L : ℝ) ^ (-(N : ℤ))) ≤ 1 :=
    Real.sqrt_le_one.2 (zpow_le_one_of_nonpos₀ hL1 (by omega))
  have hq0 : 0 < e * √((L : ℝ) ^ (-(N : ℤ))) :=
    mul_pos he (Real.sqrt_pos.2 (zpow_pos (by positivity) _))
  have hq1 : e * √((L : ℝ) ^ (-(N : ℤ))) < 1 := by
    have h1 : e * √((L : ℝ) ^ (-(N : ℤ))) ≤ e := mul_le_of_le_one_right he.le hsN
    have h2 : e ≤ e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
      le_mul_of_one_le_right he.le hs1
    linarith
  have hlt := Real.rpow_lt_one hq0.le hq1 (by linarith : (0 : ℝ) < 3 / 4 - 8 * ε)
  have hb := H mbar hmbar N e he hsp
  linarith

end AbelianGauge
