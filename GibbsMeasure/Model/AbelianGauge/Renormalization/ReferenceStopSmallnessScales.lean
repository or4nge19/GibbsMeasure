/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallness

/-!
# The smallness conditions of the response at the reference stop

QED3.tex 31a47c5 prop:interacting-positive-threshold (l.19458–19470), proof l.19476–19527: "For
`N ≥ N_ref(e)` the stop level is `K-1` or `K-2` by eq:rgfl-reference-stop. In particular its
scales are independent of `N` and satisfy" eq:interacting-threshold-scales (l.19481–19495). This
file discharges the three facts of the stop that `exists_chargeCeiling_stopSmallness_reference`
takes as hypotheses - the mass `μ_* > L⁻³`, the mesh `a_* ∈ {h/L, h/L²}` and `r_* ≥ v_*` - at
the stop of the reference torus `R^* = R_top/L` (eq:rgfl-reference-stop l.13484–13491), from
the stop scales of the flow (`stopLevel_scales_of_three_le`), with the ceiling on the charge `e`.

* `exists_chargeCeiling_stopSmallness_referenceStop`: the four conditions at the reference stop.
* `exists_referenceStopDatum`: below every ceiling there are a charge and a reference side.
* `exists_chargeCeiling_stopSmallness_referenceStop_witness`: the hypotheses together at a
  displayed datum.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13383–13386, l.13403–13431, l.13484–13491,
  l.19458–19527.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: a statement at the data level, on the reference torus
`R^* = R_top/L` only; four response conditions only (those of
`exists_chargeCeiling_stopSmallness_reference`); `ε ≤ 1/4`; `C_d`, the count constant `c₀`,
`C_β`, `D_β ≥ 0` and `h > 0` are binders fixed before the ceiling (the print's
`h = L^{⌊log_L m̄⁻¹⌋}` enters only as `h`), and the mesh equation `η L^K = h` of
eq:rgfl-physical-scales (l.13338–13342) is a hypothesis on `η`.
**The smallness conditions of the response at the reference stop, below one charge ceiling**
(QED3.tex 31a47c5 prop:interacting-positive-threshold l.19458–19470, proof l.19476–19527, with
eq:rgfl-reference-stop l.13484–13491 and eq:interacting-threshold-scales l.19481–19495): for
`L > 1`, `0 < ε ≤ 1/4`, the constants, `h > 0`, every block exponent `m` (`M = L^m`), every
`r ≥ 1` and every `p₀ ≥ 2`, there is ONE ceiling `e₀ > 0` such that for every charge
`0 < e ≤ e₀`, with `v_K = -log(e√h)`, every reference side `T + 1 = m + i_0`, every cutoff level
`K ≥ 3`, every `m̄ > 0` and every mesh `η` with `η L^K = h`, at the stop
`k_* = stopLevel L m r T K v_K`: `k_* ∈ {K-1, K-2}`; the mesh `a_* = η L^{k_*}` is `h/L` or
`h/L²`; the charge `e_* = e^{-v_*}`, `v_* = v̂_{K-k_*}`, is `e √a_*` and at most `1`; and the four
conditions of `exists_chargeCeiling_stopSmallness_reference` hold at `v = v_*`, the mass
`μ_m = L^{k_*} μ̂_K`, the mesh `a = a_*` and the separation `r_* = ℓ_*/M = L K'_{k_*}`, with
`M = L^m`. BINDER ORDER: the constants, `m`, `r`, `p₀`; `e₀`; `e`; `v_K`; `T`, `K`; `m̄`, `η`. The
ceiling is chosen before the charge, the side, the cutoff, `m̄` and `η`. Proof: below the ceiling
`v_K ≥ 31 L + 17` and the scale condition holds at every `v ≥ v_K`
(`exists_forall_ge_one_add_three_mul_log_div_pow_lt`); one application of
`stopLevel_scales_of_three_le` gives the mass window `μ_* > L⁻³` and `M v_*^r ≤ ℓ_*`, hence
`r_* ≥ v_*^r ≥ v_*`; `stopDepth_reference` gives `s_* = K - k_* ∈ {1, 2}`, hence
`a_* = h L^{-s_*}`; `e^{-v_*} √L^{s_*} = e^{-v_K}` (`exp_neg_depthLogCharge_mul_sqrt_pow`) gives
`e_* = e √a_*`. -/
theorem exists_chargeCeiling_stopSmallness_referenceStop {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (𝒮 Cd c₀ Cβ Dβ : ℝ) (hCd : 0 ≤ Cd) (hc₀ : 0 ≤ c₀)
    (hDβ : 0 ≤ Dβ) {h : ℝ} (hh : 0 < h) (m : ℕ) {r p₀ : ℕ} (hr : 1 ≤ r) (hp₀ : 2 ≤ p₀) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K → ∀ mbar η : ℝ, 0 < mbar →
      η * ((L ^ K : ℕ) : ℝ) = h →
      (stopLevel L m r T K vK = K - 1 ∨ stopLevel L m r T K vK = K - 2) ∧
      (η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ) = h / L ∨
        η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ) = h / L ^ 2) ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) =
        e * √(η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ)) ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ 1 ∧
      2592 * Cd * c₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
            8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) *
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (4 * ε) +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * c₀ *
          (Dβ / (η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K (stopLevel L m r T K vK) : ℕ) : ℝ)) +
        16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / ((L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K)) *
          (1328 * 𝒮 ^ 2) *
          (Dβ / (η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (2 * ε) ≤ 1 / 4 ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / ((L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K)) *
          (1328 * 𝒮 ^ 2) *
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (2 * ε) ≤ 1 / 2 ∧
      48 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (2 * ε) ≤
        (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ∧
      (28 : ℝ) ≤ p₀ * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ (p₀ - 1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_stopSmallness_reference hL hε hε4 𝒮 Cd c₀ Cβ Dβ h
    ((L ^ m : ℕ) : ℝ) hCd hc₀ hDβ hh (Nat.cast_nonneg _) hp₀
  obtain ⟨V, -, hV⟩ := exists_forall_ge_one_add_three_mul_log_div_pow_lt hL r
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  refine ⟨min ē (Real.exp (-max V (31 * L + 17))) / √h,
    div_pos (lt_min hē (Real.exp_pos _)) hsh, ?_⟩
  intro e he he₀ vK hvK T K hT hK mbar η hm hη
  have heh : 0 < e * √h := mul_pos he hsh
  have hexp : Real.exp (-vK) = e * √h := by rw [hvK, neg_neg, Real.exp_log heh]
  have hle : e * √h ≤ min ē (Real.exp (-max V (31 * L + 17))) := (le_div_iff₀ hsh).1 he₀
  have hW : max V (31 * L + 17) ≤ vK := by
    have h1 := Real.exp_le_exp.1 (hexp.le.trans (hle.trans (min_le_right _ _)))
    linarith
  have hvK31 : (31 * L + 17 : ℝ) ≤ vK := (le_max_right _ _).trans hW
  have hvK1 : 1 ≤ vK := by linarith
  have hvK0 : 0 < vK := by linarith
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L :=
    fun v hv ↦ hV v ((le_max_left _ _).trans (hW.trans hv))
  have h31 : (31 * L + 16 : ℝ) < vK ^ r :=
    (show (31 * L + 16 : ℝ) < vK by linarith).trans_le (le_self_pow₀ hvK1 (by omega))
  obtain ⟨h0, hs, -, A, hμ, -⟩ :=
    stopLevel_scales_of_three_le hL hvK1 hscale h31 (Or.inr hT) hK hm
  have hk := (stopLevel_eq hL hvK0 hscale h0 hs).1
  have hs12 := (stopDepth_reference hL hvK0 hscale hT).1
  set k := stopLevel L m r T K vK
  set s := stopDepth L m r T vK
  have hKks : K = k + s := by omega
  have hKk : K - k = s := by omega
  have hmesh : η * ((L ^ k : ℕ) : ℝ) = h / (L : ℝ) ^ s := by
    rw [eq_div_iff (pow_pos hL0 s).ne', ← hη, hKks]
    push_cast
    ring
  have ha : η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2 := by
    rw [hmesh]
    rcases hs12 with h1 | h1
    · left
      rw [h1, pow_one]
    · right
      rw [h1]
  have hcharge : Real.exp (-depthLogCharge L vK (K - k)) = e * √(η * ((L ^ k : ℕ) : ℝ)) := by
    have h1 := exp_neg_depthLogCharge_mul_sqrt_pow (vK := vK) (zero_lt_one.trans hL) s
    have hq : 0 < √(L : ℝ) ^ s := pow_pos (Real.sqrt_pos.2 hL0) s
    have hsq : √((L : ℝ) ^ s) = √(L : ℝ) ^ s :=
      (Real.sqrt_eq_iff_eq_sq (pow_nonneg hL0.le s) hq.le).2
        (by rw [← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hL0.le])
    rw [hKk, hmesh, Real.sqrt_div' h (pow_nonneg hL0.le s), hsq, ← mul_div_assoc,
      eq_div_iff hq.ne', h1, hexp]
  have hvs : vK ≤ depthLogCharge L vK (K - k) := le_depthLogCharge hL.le _
  have hv : Real.exp (-depthLogCharge L vK (K - k)) ≤ ē :=
    (Real.exp_le_exp.2 (neg_le_neg hvs)).trans (hexp.le.trans (hle.trans (min_le_left _ _)))
  have hsep : depthLogCharge L vK (K - k) ≤ ((L * chamberFlowSide L m T K k : ℕ) : ℝ) := by
    have h4 := A.2.2.2.1
    have hcast : ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) =
        (L : ℝ) ^ m * ((L * chamberFlowSide L m T K k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at h4
    exact (le_self_pow₀ (hvK1.trans hvs) (by omega)).trans
      (le_of_mul_le_mul_left h4 (pow_pos hL0 m))
  refine ⟨?_, ha, hcharge, ?_, H _ hv _ hμ _ ha _ hsep⟩
  · rcases hs12 with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact (Real.exp_le_exp.2 (by linarith)).trans_eq Real.exp_zero

/-- **A reference side below every charge ceiling** (QED3.tex 31a47c5 eq:rgfl-reference-sides
l.13383–13386, `R^* = h L^{T^*(e)}` with `T^*(e) = log_L(M r_K) - 1`): for `L > 1`, `h > 0`,
every `m`, every `r ≥ 1` and every ceiling `e₀ > 0` there are a charge `0 < e ≤ e₀` and a side
`T` with `T + 1 = m + i_0` at `v_K = -log(e√h)` (here `i_0 ≥ 1` since `v_K ≥ 2`). -/
theorem exists_referenceStopDatum {L : ℕ} (hL : 1 < L) {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ}
    (hr : 1 ≤ r) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ, T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 := by
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min e₀ (Real.exp (-2) / √h) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact lt_min he₀ (div_pos (Real.exp_pos _) hsh)
  have hv : 2 ≤ -Real.log (e * √h) := by
    have h1 : e * √h ≤ Real.exp (-2) := by
      rw [← le_div_iff₀ hsh, he]
      exact min_le_right _ _
    have h2 := Real.log_le_log (mul_pos he0 hsh) h1
    rw [Real.log_exp] at h2
    linarith
  have hi : 0 < depthSizeExp L r (-Real.log (e * √h)) 0 := by
    unfold depthSizeExp
    rw [depthLogCharge_zero]
    refine Nat.clog_pos hL (Nat.lt_ceil.2 ?_)
    have h2 : (2 : ℝ) ≤ (-Real.log (e * √h)) ^ r :=
      hv.trans (le_self_pow₀ (by linarith) (by omega))
    push_cast
    linarith
  refine ⟨e, he0, by rw [he]; exact min_le_left _ _,
    m + depthSizeExp L r (-Real.log (e * √h)) 0 - 1, by omega⟩

/-- **Witness of `exists_chargeCeiling_stopSmallness_referenceStop` at a displayed datum**
(QED3.tex 31a47c5 l.19476–19495): for every admissible choice of the constants, below the ceiling
`e₀` of the statement there are a charge `e` and a reference side `T`
(`exists_referenceStopDatum`) such that with `K = 3`, `m̄ = 1` and `η = h/L³` all hypotheses of
the statement hold together; at that datum the stop level is `2` or `1`, the mesh at the stop is
`h/L` or `h/L²`, and the complex mass condition `48 e_*^{2ε} ≤ μ_*` holds. SAID FIRST, what it
does not show: any value of the constants of the frame; the other three conditions are not
displayed at the datum. -/
theorem exists_chargeCeiling_stopSmallness_referenceStop_witness {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (𝒮 Cd c₀ Cβ Dβ : ℝ) (hCd : 0 ≤ Cd) (hc₀ : 0 ≤ c₀)
    (hDβ : 0 ≤ Dβ) {h : ℝ} (hh : 0 < h) (m : ℕ) {r p₀ : ℕ} (hr : 1 ≤ r) (hp₀ : 2 ≤ p₀) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ,
      T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 ∧
      h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h ∧
      (stopLevel L m r T 3 (-Real.log (e * √h)) = 3 - 1 ∨
        stopLevel L m r T 3 (-Real.log (e * √h)) = 3 - 2) ∧
      (h / (L : ℝ) ^ 3 * ((L ^ stopLevel L m r T 3 (-Real.log (e * √h)) : ℕ) : ℝ) = h / L ∨
        h / (L : ℝ) ^ 3 * ((L ^ stopLevel L m r T 3 (-Real.log (e * √h)) : ℕ) : ℝ) =
          h / L ^ 2) ∧
      48 * Real.exp (-depthLogCharge L (-Real.log (e * √h))
          (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (2 * ε) ≤
        (L : ℝ) ^ stopLevel L m r T 3 (-Real.log (e * √h)) * depthMass L 1 3 := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL hε hε4 𝒮 Cd c₀ Cβ
    Dβ hCd hc₀ hDβ hh m hr hp₀
  obtain ⟨e, he, hle, T, hT⟩ := exists_referenceStopDatum hL hh m hr he₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hη : h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h := by
    rw [Nat.cast_pow]
    exact div_mul_cancel₀ h (pow_ne_zero 3 hL0.ne')
  obtain ⟨hk, ha, -, -, -, -, hmass, -⟩ :=
    H e he hle _ rfl T 3 hT le_rfl 1 (h / (L : ℝ) ^ 3) one_pos hη
  exact ⟨e₀, he₀, e, he, hle, T, hT, hη, hk, ha, hmass⟩

end AbelianGauge
