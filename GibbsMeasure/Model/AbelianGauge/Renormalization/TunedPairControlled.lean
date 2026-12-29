/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairMass

/-!
# The tuned pair `P_N(e)` is the initial pair of the controlled trajectory

QED3.tex 31a47c5 `P_N(e)` (l.13738–13747): "For `N ≥ N_min(R_top, e)` define `P_N(e)` … to be
the pair constructed in the proof of thm:rgfl-terminal-zero-pair on the prescribed side
`R_top(e)` … For lower cutoffs set `m_{0,N}(e) = 0`", with thm:rgfl-terminal-zero-pair
(l.13647–13667) and "controlled" (l.13547–13550). The statements on `P_N(e)` share one frame:
the parameters `ρ`, `L`, `α`, the block basis, the order families, the decay rate `κ_d`, `ε`,
`p₀` and `r` under closed conditions; eventually in the block exponent `n`, a charge ceiling
`ē > 0`; then every ceiling `0 < e₁ ≤ ē` with `e₁ ≤ 1/3` and every bare mass `0 < m̄ ≤ 1`.

* `exists_chargeCeiling_scaleSmallness_of_three_le`: below a charge ceiling, eq:rgfl-scale-smallness
  at `v_K = -log(e √h)`, the stop `s_* < K` and `e_{k_*} ≤ ē₀`, on the top torus `T = n + i_0`
  and on the reference torus `T + 1 = n + i_0`, for `N + log_L h ≥ 3`;
* `eventually_exists_chargeCeiling_chamberTunedPair_controlled`: for `N + log_L h ≥ 3` and
  `e √h ≤ e₁`, the named pair `chamberTunedPair` is the initial pair `(m_0, ε^v_0)` of the
  produced trajectory on the top torus, with clauses (0)–(6) and (7)(i) of
  `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` at the top-torus data;
* `eventually_exists_chargeCeiling_chamberTunedPair_eq_zero_of_lt`: for `N + log_L h < 3` the
  named pair is `(0, 0)`, the mass the print assigns there;
* `eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le`: eq:rgfl-bare-mass-bound for
  `P_N(e)` at every ceiling `e₁ ≤ ē` and every cutoff;
* `eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_lt`: `|m_{0,N}(e)| < 1/8` for
  `0 < e ≤ physicalChargeCeiling e₁ h`.

Clauses (7)(ii) and (7)(iii) of the controlled statement (the produced activities as members of
the next level space) are not restated in this file.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): the parameter choice and eq:rgfl-scale-smallness (l.13358–13380),
  prop:rgfl-scales and `N_min` (l.13403–13405), the trajectory (l.13520–13550),
  thm:rgfl-terminal-zero-pair (l.13647–13667), `P_N(e)` (l.13738–13747),
  thm:rgfl-common-pair and eq:rgfl-bare-mass-bound (l.13749–13803).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **eq:rgfl-scale-smallness and the stop below a charge ceiling, on the top and the reference
torus** (QED3.tex 31a47c5 l.13358–13380 and prop:rgfl-scales l.13403–13405): for `L > 1`,
`ε > 0`, `r ≥ 2`, `c ≥ 0` and every ceiling `ē₀ > 0` there is a ceiling `ē > 0` such that for
every block exponent `n`, every `H`, every cutoff `N` with `N + H ≥ 3` and every charge `e > 0`
with `e √(L^H) ≤ ē`, at `v_K = -log(e √(L^H))`, a side exponent `T` with `T = n + i_0` (the top
torus) or `T + 1 = n + i_0` (the reference torus), `K = N + H` and `e_j = exp(-v̂_{K-j})`:
`(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16`, `v_K ≥ 15`, `(1 + 3 log L/(2v))^r < L` for `v ≥ v_K`,
`v_K^r > 31 L + 16`, the depth-zero index is `≤ 0`, `s_* < K` and `e_{k_*} ≤ ē₀`. The ceiling is
`min(ē₀, exp(-v₀))`, `v₀` the largest of `15`, `31 L + 17`, the threshold of the scale condition
(`exists_forall_ge_one_add_three_mul_log_div_pow_lt`) and `-log q/ε` with
`(c + 2) q = (1 - L^{-ε/2})/16`; `s_* < K` is `stopDepth_lt_of_three_le`. -/
theorem exists_chargeCeiling_scaleSmallness_of_three_le {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc : 0 ≤ c) {ē₀ : ℝ} (hē₀ : 0 < ē₀) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (n H N : ℕ) (e : ℝ), 0 < e → e * √(L ^ H : ℕ) ≤ ē → 3 ≤ N + H →
      ∀ (vK : ℝ) (T K : ℕ) (ej : ℕ → ℝ), vK = -Real.log (e * √(L ^ H : ℕ)) →
      (T = n + depthSizeExp L r vK 0 ∨ T + 1 = n + depthSizeExp L r vK 0) → K = N + H →
      ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (c + 2) * ej (stopLevel L n r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 ∧ 15 ≤ vK ∧
        (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧ (31 * L + 16 : ℝ) < vK ^ r ∧
        depthSizeIndex L n r T vK 0 ≤ 0 ∧ stopDepth L n r T vK < K ∧
        ej (stopLevel L n r T K vK) ≤ ē₀ := by
  have hc2 : 0 < c + 2 := by linarith
  have hLε : (L : ℝ) ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL) (by linarith)
  obtain ⟨q, hq, hqc⟩ : ∃ q : ℝ, 0 < q ∧ (c + 2) * q = (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    ⟨(1 - (L : ℝ) ^ (-ε / 2)) / 16 / (c + 2),
      div_pos (div_pos (sub_pos.2 hLε) (by norm_num)) hc2, mul_div_cancel₀ _ hc2.ne'⟩
  obtain ⟨V, -, hV⟩ := exists_forall_ge_one_add_three_mul_log_div_pow_lt hL r
  obtain ⟨v₀, h15, h31, hVv, hqv⟩ : ∃ v₀ : ℝ, 15 ≤ v₀ ∧ 31 * L + 17 ≤ v₀ ∧ V ≤ v₀ ∧
      -Real.log q / ε ≤ v₀ :=
    ⟨max (max 15 (31 * L + 17)) (max V (-Real.log q / ε)), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨min ē₀ (Real.exp (-v₀)), lt_min hē₀ (Real.exp_pos _),
    fun n H N e he hceil hK vK T K ej hvK hT hKN hej ↦ ?_⟩
  have hx : 0 < e * √(L ^ H : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (by omega) _)))
  have hexp : Real.exp (-vK) = e * √(L ^ H : ℕ) := by
    rw [hvK, neg_neg, Real.exp_log hx]
  have hxv : v₀ ≤ vK := by
    have := (Real.log_le_iff_le_exp hx).2 (hceil.trans (min_le_right _ _))
    rw [hvK]
    linarith
  have hvK15 : 15 ≤ vK := h15.trans hxv
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L :=
    fun v hv ↦ hV v (hVv.trans (hxv.trans hv))
  have h31' : (31 * L + 16 : ℝ) < vK ^ r :=
    lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hTi : depthSizeIndex L n r T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    rcases hT with hT | hT <;> omega
  have hsd : stopDepth L n r T vK < K :=
    stopDepth_lt_of_three_le hL (by linarith) hscale hT (by rw [hKN]; exact hK)
  have het' : Real.exp (-depthLogCharge L vK (K - stopLevel L n r T K vK)) ≤
      e * √(L ^ H : ℕ) :=
    (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL.le _))).trans_eq hexp
  have het : ej (stopLevel L n r T K vK) ≤ e * √(L ^ H : ℕ) := by
    rw [hej]
    exact het'
  have hej0 : 0 < ej (stopLevel L n r T K vK) := by
    rw [hej]
    exact Real.exp_pos _
  have hpow : ej (stopLevel L n r T K vK) ^ ε ≤ q := by
    refine (Real.rpow_le_rpow hej0.le (het.trans (hceil.trans (min_le_right _ _)))
      hε.le).trans ?_
    rw [← Real.exp_mul, ← Real.exp_log hq]
    refine Real.exp_le_exp.2 ?_
    have := (div_le_iff₀ hε).1 hqv
    rw [neg_mul]
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left hpow hc2.le).trans_eq hqc, hvK15, hscale, h31', hTi, hsd,
    het.trans (hceil.trans (min_le_left _ _))⟩

open Classical in
/-- WEAKER than the print, said first: the threshold on the block exponent `n` and the ceiling
`ē` are existential: those of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`,
the ceiling lowered so that `v_K = -log(e √h)` satisfies `v_K ≥ 15`, `v_K ≥ 31 L + 17`,
`(1 + 3 log L/(2v))^r < L` for `v ≥ v_K` and `(c_fl + 2) exp(-ε v_K) ≤ (1 - L^{-ε/2})/16`. The
print's ceiling is `ē₁ ≤ min(ē₀, 1/3)` with eq:rgfl-scale-smallness (l.13362–13372: `v ≥ 8`,
`v^r > 31 L + 16`); `ē₀` is not a carrier object, so the two ceilings are not identified. The
ceiling depends on `L`, `α`, the basis, `κ_d`, `ε`, `n`, `p₀` and `r`, and is fixed before `e₁`,
`m̄`, `N` and `e`. As in that statement, the step maps are the carrier's truncated ones and the
extractions are real parts. READINGS: `ρ = 1` is allowed, `p₀` is real, the basis has any index
type.

**`P_N(e)` is the initial pair of the controlled tuned trajectory on the top torus** (QED3.tex
31a47c5 l.13738–13747 with thm:rgfl-terminal-zero-pair l.13647–13667 and "controlled"
l.13547–13550): for `0 < ρ ≤ 1`, odd `L` with `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377), `0 ≤ α < 1`, a
reflection eigenbasis, `κ_d` in the window, `0 < ε ≤ 1/200` with `1 - ε < α`, `p₀ ≥ 1` and `r ≥ 2`:
eventually in `n` there is `ē > 0` such that for every `0 < e₁ ≤ ē` with `e₁ ≤ 1/3`, every
`0 < m̄ ≤ 1`, every cutoff `N` with `N + log_L h ≥ 3` (`N ≥ N_min`, l.13405) and every charge
`e > 0` with `e √h ≤ e₁` (`h = L^{⌊log_L m̄⁻¹⌋}`), at the top-torus data `v_K = -log(e √h)`,
`T = n + i_0`, `K = N + log_L h`, `e_j = exp(-v̂_{K-j})` and `c = c_fl`:
clauses (0)–(6) and (7)(i) of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`,
clause (0) read as `P_N(e) = (m_0, ε^v_0)`. So the produced pairs and vacua from `P_N(e)` are the
tuned ones up to the stop, `m_{k_*} = 0` and `ε^v_{k_*} = 0`, eq:rgfl-tuned-bounds and
eq:rgfl-backward-vacuum hold at the produced data, and every level below the stop is in the unit
ball with non-degenerate level data. Clauses (7)(ii) and (7)(iii) (the produced activities as
members of the next level space) are not restated here. Proof: that statement at those data, its
hypotheses by `exists_chargeCeiling_scaleSmallness_of_three_le`, and `chamberTunedPair` unfolded
at `K ≥ 3`. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_controlled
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
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (T K : ℕ) (ej : ℕ → ℝ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = n + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
    let t := stopLevel L n r T K vK
    let mj := tunedFlowMass t L (fun j ↦ ej j ^ (3 / 4 - 8 * ε)) (fun j ↦ ej j ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L n T K vK ε α κd) (chamberFlowStep ρ L n T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L (fun j ↦ ej j ^ (3 / 4 - 8 * ε))
      (fun j ↦ ej j ^ (1 / 4 - 7 * ε)) (chamberFlowMass L n T K vK ε α κd)
      (chamberFlowStep ρ L n T K vK ε α κd bE mbar p0)
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L n T K vK ε α κd i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ n * chamberFlowSide L n T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    let μ := fun i ↦ (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 (mj 0) i).1
    chamberTunedPair ρ L n r ε α κd bE mbar p0 N e = (mj 0, v 0) ∧
      (∀ j ≤ t, chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 (mj 0) j =
        (mj j, chamberFlowPairActivity ρ L n T K vK ε α κd bE mbar p0 mj j)) ∧
      (∀ j ≤ t, chamberFlowPairVacuum ρ L n T K vK ε α κd bE mbar p0 (mj 0) (v 0) j = v j) ∧
      μ t = 0 ∧ chamberFlowPairVacuum ρ L n T K vK ε α κd bE mbar p0 (mj 0) (v 0) t = 0 ∧
      (∀ j, j + 1 ≤ t → (Ej (j + 1)).1.1 = restrictZeroFamily _ _
        (chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 (mj 0) (j + 1)).2.1.1) ∧
      (∀ j ≤ t, |μ j| ≤ 1 / 8 * ej j ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ ‖(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 (mj 0) j).2‖ ∧
        ‖(chamberFlowPairProduced ρ L n T K vK ε α κd bE mbar p0 (mj 0) j).2‖ ≤
          4 * ej j ^ (1 / 4 - 6 * ε) ∧
        |chamberFlowPairVacuum ρ L n T K vK ε α κd bE mbar p0 (mj 0) (v 0) j| ≤
          5 * (61 * (sizeConst * count₀)) * ej j ^ (1 / 4 - 6 * ε)) ∧
      (∀ j ≤ t, chamberFlowPairVacuum ρ L n T K vK ε α κd bE mbar p0 (mj 0) (v 0) j =
        -∑ i ∈ Finset.Ico j t, (((L : ℝ) ^ 3)⁻¹) ^ (i - j) *
          (chamberFlowVacuum L n T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ n * chamberFlowSide L n T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      (∀ i < stopLevel L n r T K vK,
        ‖chamberFlowPairActivity ρ L n T K vK ε α κd bE mbar p0 μ i‖ ≤
            Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) ∧
          1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧ n + 2 ≤ T + (K - (i + 1))) := by
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  refine (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1 L hL hα0 hα1 bE
    hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα).mono fun n hn ↦ ?_
  obtain ⟨ē₀, hē₀, hctl⟩ := hn p0
  obtain ⟨ē, hē, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε hr
    (by linarith [one_le_sizeConst_mul_count₀] : (0 : ℝ) ≤ 61 * (sizeConst * count₀)) hē₀
  refine ⟨ē, hē, fun e₁ _ he₁ _ mbar hmbar _ N e he hceil hK ↦ ?_⟩
  intro vK T K ej hvK hT hKN hej
  obtain ⟨hcharge, hvK15, hscale, h31, hTi, hsd, hstop⟩ := hsc n (Int.log L mbar⁻¹).toNat N e he
    (hceil.trans he₁) hK vK T K ej hvK (Or.inl hT) hKN hej
  have hpair : chamberTunedPair ρ L n r ε α κd bE mbar p0 N e =
      chamberTunedFlowPair L n T K vK ε α κd ρ bE mbar p0 r := by
    rw [hT, hKN, hvK]
    unfold chamberTunedPair
    split_ifs
    rfl
  intro t mj Ej v μ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := hctl r T K vK mbar
    (61 * (sizeConst * count₀)) ej hej hcharge hvK15 hr hscale h31 hTi hsd le_rfl hp0 hmbar hstop
  exact ⟨hpair.trans h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Below the threshold the named pair is `(0, 0)`, in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`** (QED3.tex 31a47c5 l.13747: "For
lower cutoffs set `m_{0,N}(e) = 0`"; `N_min = max{0, 3 - log_L h}`, l.13405): with the same
parameters, eventually in `n` there is `ē > 0` such that for every `0 < e₁ ≤ ē` with
`e₁ ≤ 1/3`, every `0 < m̄ ≤ 1`, every cutoff `N` with `N + log_L h < 3` and every charge `e > 0`
with `e √h ≤ e₁`: `P_N(e) = (0, 0)` (the vacuum `0` is the recorded choice). With that statement
it covers every cutoff. The identity itself is `chamberTunedPair_of_lt`; the threshold and the
ceiling are those of the identification, whose hypotheses serve only to carry them. -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_eq_zero_of_lt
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
      N + (Int.log L mbar⁻¹).toNat < 3 →
      chamberTunedPair ρ L n r ε α κd bE mbar p0 N e = (0, 0) := by
  refine (eventually_exists_chargeCeiling_chamberTunedPair_controlled hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr).mono fun n hn ↦ ?_
  obtain ⟨ē, hē, -⟩ := hn
  exact ⟨ē, hē, fun _ _ _ _ mbar _ _ N e _ _ hN ↦
    chamberTunedPair_of_lt ρ L n r ε α κd bE mbar p0 N e hN⟩

/-- WEAKER than the print, said first: the threshold on the block exponent `n` and the ceiling
`ē` are existential (those of `exists_chargeCeiling_abs_chamberTunedPair_fst_le`), not the print's
`ē₁ ≤ min(ē₀, 1/3)` of eq:rgfl-scale-smallness (l.13362–13372).

**eq:rgfl-bare-mass-bound for `P_N(e)`, in the frame** (QED3.tex 31a47c5 l.13765–13768, proof
l.13800–13803): with the parameters of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`, eventually in `n` there is `ē > 0`
such that for every `0 < e₁ ≤ ē` with `e₁ ≤ 1/3`, every `0 < m̄ ≤ 1`, every cutoff `N` and every
charge `e > 0` with `e √h ≤ e₁`: `|m_{0,N}(e)| ≤ ⅛ (e √(L^{-N}))^{3/4-8ε}`. One ceiling serves
every smaller one (the statement is antitone in `e₁`). Proof:
`exists_chargeCeiling_abs_chamberTunedPair_fst_le` at `r` and `p₀`, and `e √h ≤ e₁ ≤ ē`. -/
theorem eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le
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
      |(chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1| ≤
        1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε) := by
  refine (exists_chargeCeiling_abs_chamberTunedPair_fst_le hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd
    hκd1 hκd2 ε hε hε1 hεα).mono fun n hn ↦ ?_
  obtain ⟨ē, hē, -, H⟩ := hn r hr p0 hp0
  exact ⟨ē, hē, fun e₁ _ he₁ _ mbar hmbar _ N e he hceil ↦
    H mbar hmbar N e he (hceil.trans he₁)⟩

/-- WEAKER than the print, said first: as
`eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le` (existential threshold and ceiling).

**The mass of `P_N(e)` is below `1/8` under the physical charge ceiling, in the frame** (QED3.tex
31a47c5 eq:rgfl-bare-mass-bound l.13765–13768; "`q ≤ e ≤ ē₁ ≤ 1/3` makes the positive power in
that bound less than one", l.13802–13803), the shape of the first clause of the tuned
construction: with the same parameters, eventually in `n` there is `ē > 0` such that for every
`0 < e₁ ≤ ē` with `e₁ ≤ 1/3`, every `0 < m̄ ≤ 1`, every cutoff `N` and every charge
`0 < e ≤ physicalChargeCeiling e₁ h`: `|m_{0,N}(e)| < 1/8`. Proof: `e √h ≤ e₁`
(`physicalChargeCeiling_spec`), the bound above, and `q = e √(L^{-N}) ≤ e √h ≤ e₁ ≤ 1/3 < 1`. -/
theorem eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_lt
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
      ∀ (N : ℕ) (e : ℝ), 0 < e →
      e ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) →
      |(chamberTunedPair ρ L n r ε α κd bE mbar p0 N e).1| < 1 / 8 := by
  refine (eventually_exists_chargeCeiling_abs_chamberTunedPair_fst_le hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 r hr).mono fun n hn ↦ ?_
  obtain ⟨ē, hē, H⟩ := hn
  refine ⟨ē, hē, fun e₁ he₁ he₁ē he₁3 mbar hmbar hmbar1 N e he heG ↦ ?_⟩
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
  have hb := H e₁ he₁ he₁ē he₁3 mbar hmbar hmbar1 N e he hsp
  linarith

end AbelianGauge
