/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels

/-!
# The stopping scales of two consecutive classes on one torus

QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 7 (l.5114–5120): the top torus
`R = R_top(e; h)` of the class `I_h` "belongs to the tori of the scheme of `Lh`, while the numbers
`N_min(R, e)`, `k_*(R) = k_⋆`, `ℓ_k` and `e_k` do not depend on `h`", and `R ≤ R_top(e; Lh)`
because `r_K ≤ L r_{K+1}`. In the letters of the carrier, the scheme of the class `h = L^i` on
the side `h L^{T+1}` is `(T + 1, K, v_K)` with `K = N + i` and `v_K = -log(e L^{i/2})`; the scheme
of the class `Lh` on the SAME torus `(Lh) L^T` is `(T, K + 1, v_K - (log L)/2)`. This file owns
the identities between the depth quantities of the two schemes:

* `depthLogCharge_sub_half_log_succ`, `depthSizeExp_sub_half_log_succ`,
  `depthSizeIndex_sub_half_log_succ`: the logarithmic charge, the rounded exponent and the size
  index of the class `Lh` at depth `s + 1` are those of the class `h` at depth `s`
  (`e_k`, `r_k` do not depend on `h`);
* `stopDepth_sub_half_log`, `stopLevel_sub_half_log`: the stopping depth of the class `Lh` on
  the torus is one more, and its stopping level is the same (`k_*(R)` does not depend on `h`);
* `chamberFlowSide_succ_cutoff`: the block sides of the levels are the same (`ℓ_k` does not
  depend on `h`);
* `depthSizeExp_zero_eq_or_eq_succ_sub_half_log`, `top_or_reference_sub_half_log`:
  `r_K ∈ {r_{K+1}, L r_{K+1}}`, so the top torus of the class `h` is the top torus or the
  reference torus `R_top/L` of the class `Lh` (the print's `Jr ∈ {1, L}`);
* `neg_log_mul_sqrt_pow_succ`: `-log(e L^{(i+1)/2}) = -log(e L^{i/2}) - (log L)/2`.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: l.4811–4821 (the classes and the top sides), Proposition 6.3 (d)
  l.4957–4964, proof Step 7 l.5114–5127.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The logarithmic charge of the next class** (QED3_supplement.tex 4c4750b l.5119: `e_k` does
not depend on `h`): with `v_K - (log L)/2` in the place of `v_K` (the class `Lh` in the place of
`h`), the logarithmic charge at depth `s + 1` is the logarithmic charge at depth `s`. -/
theorem depthLogCharge_sub_half_log_succ (L : ℕ) (vK : ℝ) (s : ℕ) :
    depthLogCharge L (vK - Real.log L / 2) (s + 1) = depthLogCharge L vK s := by
  simp only [depthLogCharge]
  push_cast
  ring

/-- The logarithmic charge of the next class at the level `j ≤ K` of the cutoff level `K + 1` is
that of the class at the level `j` of the cutoff level `K`. -/
theorem depthLogCharge_sub_half_log_succ_sub (L : ℕ) (vK : ℝ) {K j : ℕ} (hj : j ≤ K) :
    depthLogCharge L (vK - Real.log L / 2) (K + 1 - j) = depthLogCharge L vK (K - j) := by
  rw [show K + 1 - j = K - j + 1 by omega, depthLogCharge_sub_half_log_succ]

/-- **The rounded exponent of the next class** (`r_k` does not depend on `h`): `i_{s+1}` at
`v_K - (log L)/2` is `i_s` at `v_K`. -/
theorem depthSizeExp_sub_half_log_succ (L r : ℕ) (vK : ℝ) (s : ℕ) :
    depthSizeExp L r (vK - Real.log L / 2) (s + 1) = depthSizeExp L r vK s := by
  unfold depthSizeExp
  rw [depthLogCharge_sub_half_log_succ]

/-- **The size index of the next class on the same torus**: the index of the scheme
`(T, v_K - (log L)/2)` at depth `s + 1` is the index of the scheme `(T + 1, v_K)` at depth `s`
(the torus `(Lh) L^T = h L^{T+1}`, the unit side `L^{T+s+1}`). -/
theorem depthSizeIndex_sub_half_log_succ (L m r T : ℕ) (vK : ℝ) (s : ℕ) :
    depthSizeIndex L m r T (vK - Real.log L / 2) (s + 1) = depthSizeIndex L m r (T + 1) vK s := by
  unfold depthSizeIndex
  rw [depthSizeExp_sub_half_log_succ, show T + (s + 1) = T + 1 + s by omega]

/-- **The stopping depth of the next class on the same torus** (QED3_supplement.tex 4c4750b
l.5119): under the scale condition at `v_K` and `𝔫_0 ≤ 0` for the scheme `(T + 1, v_K)`, the
stopping depth of the scheme `(T, v_K - (log L)/2)` is one more than that of `(T + 1, v_K)`.
Proof: the zeros of the first index are `0` (possibly) and the successors of the zeros of the
second (`depthSizeIndex_sub_half_log_succ`); the second has a greatest zero (`stopDepth_spec`). -/
theorem stopDepth_sub_half_log {L m r T : ℕ} {vK : ℝ} (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r (T + 1) vK 0 ≤ 0) :
    stopDepth L m r T (vK - Real.log L / 2) = stopDepth L m r (T + 1) vK + 1 := by
  obtain ⟨hg, -, -⟩ := stopDepth_spec (m := m) (T := T + 1) hL hvK hscale hT
  have h0 : depthSizeIndex L m r (T + 1) vK (stopDepth L m r (T + 1) vK) = 0 := hg.1
  have hG : IsGreatest {s | depthSizeIndex L m r T (vK - Real.log L / 2) s = 0}
      (stopDepth L m r (T + 1) vK + 1) := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · exact (depthSizeIndex_sub_half_log_succ L m r T vK (stopDepth L m r (T + 1) vK)).trans h0
    · have hs' : depthSizeIndex L m r T (vK - Real.log L / 2) s = 0 := hs
      rcases s with _ | s
      · exact Nat.zero_le _
      · rw [depthSizeIndex_sub_half_log_succ] at hs'
        exact Nat.succ_le_succ
          (hg.2 (show s ∈ {s | depthSizeIndex L m r (T + 1) vK s = 0} from hs'))
  exact hG.csSup_eq

/-- **The stopping level does not depend on the class** (QED3_supplement.tex 4c4750b l.5119:
`k_*(R) = k_⋆` does not depend on `h`): under the scale condition at `v_K`, `𝔫_0 ≤ 0` and
`s_* < K` for the scheme `(T + 1, K, v_K)`, the stopping level of the scheme
`(T, K + 1, v_K - (log L)/2)` on the same torus is the stopping level of `(T + 1, K, v_K)`. -/
theorem stopLevel_sub_half_log {L m r T : ℕ} {vK : ℝ} (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r (T + 1) vK 0 ≤ 0) {K : ℕ}
    (hK : stopDepth L m r (T + 1) vK < K) :
    stopLevel L m r T (K + 1) (vK - Real.log L / 2) = stopLevel L m r (T + 1) K vK := by
  obtain ⟨hg, -, -⟩ := stopDepth_spec (m := m) (T := T + 1) hL hvK hscale hT
  have h0 : depthSizeIndex L m r (T + 1) vK (stopDepth L m r (T + 1) vK) = 0 := hg.1
  rw [(stopLevel_eq hL hvK hscale hT hK).1]
  have hmem : K - stopDepth L m r (T + 1) vK ∈
      {j | j ≤ K + 1 ∧ depthSizeIndex L m r T (vK - Real.log L / 2) (K + 1 - j) = 0} := by
    refine ⟨by omega, ?_⟩
    rw [show K + 1 - (K - stopDepth L m r (T + 1) vK) = stopDepth L m r (T + 1) vK + 1 by omega,
      depthSizeIndex_sub_half_log_succ]
    exact h0
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro j ⟨hjK, hj⟩
  rcases Nat.eq_zero_or_pos (K + 1 - j) with hz | hpos
  · omega
  · obtain ⟨s, hs⟩ : ∃ s, K + 1 - j = s + 1 := ⟨K + 1 - j - 1, by omega⟩
    rw [hs, depthSizeIndex_sub_half_log_succ] at hj
    have hle : s ≤ stopDepth L m r (T + 1) vK :=
      hg.2 (show s ∈ {s | depthSizeIndex L m r (T + 1) vK s = 0} from hj)
    omega

/-- **The block sides do not depend on the class** (QED3_supplement.tex 4c4750b l.5119: `ℓ_k`
does not depend on `h`): at every level `j ≤ K`, the block side of the scheme `(T, K + 1)` is
that of the scheme `(T + 1, K)`. -/
theorem chamberFlowSide_succ_cutoff (L m T : ℕ) {K j : ℕ} (hj : j ≤ K) :
    chamberFlowSide L m T (K + 1) j = chamberFlowSide L m (T + 1) K j := by
  unfold chamberFlowSide
  rw [show T + (K + 1 - j) - m - 1 = T + 1 + (K - j) - m - 1 by omega]

/-- **`r_K ∈ {r_{K+1}, L r_{K+1}}`** (QED3_supplement.tex 4c4750b l.5116–5117: "`v_K^r < L
v_{K+1}^r ≤ L r_{K+1}` … hence `r_K ≤ L r_{K+1}`"): under the scale condition at
`v_K - (log L)/2 > 0`, the rounded exponent `i_0` at `v_K` is that at `v_K - (log L)/2` or one
more. Proof: `i_0(v_K) = i_1(v_K - (log L)/2)` (`depthSizeExp_sub_half_log_succ`), monotonicity
(`depthSizeExp_mono`) and `i_3 ≤ i_0 + 1` (`depthSizeExp_add_three_le`). -/
theorem depthSizeExp_zero_eq_or_eq_succ_sub_half_log {L r : ℕ} {vK : ℝ} (hL : 1 < L)
    (hvK : 0 < vK - Real.log L / 2)
    (hscale : ∀ v ≥ vK - Real.log L / 2, (1 + 3 * Real.log L / (2 * v)) ^ r < L) :
    depthSizeExp L r vK 0 = depthSizeExp L r (vK - Real.log L / 2) 0 ∨
      depthSizeExp L r vK 0 = depthSizeExp L r (vK - Real.log L / 2) 0 + 1 := by
  have h1 : depthSizeExp L r (vK - Real.log L / 2) 1 = depthSizeExp L r vK 0 :=
    depthSizeExp_sub_half_log_succ L r vK 0
  have hmono := depthSizeExp_mono (r := r) (vK := vK - Real.log L / 2) hL hvK.le
  have h01 := hmono (Nat.zero_le 1)
  have h13 := hmono (show 1 ≤ 3 by omega)
  have h3 : depthSizeExp L r (vK - Real.log L / 2) 3 ≤
      depthSizeExp L r (vK - Real.log L / 2) 0 + 1 := depthSizeExp_add_three_le hL hvK hscale 0
  omega

/-- **The top torus of a class is the top or the reference torus of the next class**
(QED3_supplement.tex 4c4750b l.5115–5119: `R = R_top(e; h) ≤ R_top(e; Lh)`, "`R` belongs to the
tori of the scheme of `Lh`"; the quotient `Jr = R_top(e; Lh)/R` is `1` or `L`): if `T + 1` is
the top side of the scheme at `v_K` (`T + 1 = m + i_0(v_K)`), then in the scheme at
`v_K - (log L)/2` the side `T` is the top side (`Jr = 1`) or the reference side (`Jr = L`). -/
theorem top_or_reference_sub_half_log {L m r T : ℕ} {vK : ℝ} (hL : 1 < L)
    (hvK : 0 < vK - Real.log L / 2)
    (hscale : ∀ v ≥ vK - Real.log L / 2, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : T + 1 = m + depthSizeExp L r vK 0) :
    T = m + depthSizeExp L r (vK - Real.log L / 2) 0 ∨
      T + 1 = m + depthSizeExp L r (vK - Real.log L / 2) 0 := by
  rcases depthSizeExp_zero_eq_or_eq_succ_sub_half_log (r := r) hL hvK hscale with h | h <;> omega

/-- **The logarithmic charge of the next class at the top level** (QED3_supplement.tex 4c4750b
l.4816: `r_K` is formed with `e h^{1/2}`): for `L > 0` and `e > 0`,
`-log(e L^{(i+1)/2}) = -log(e L^{i/2}) - (log L)/2`. -/
theorem neg_log_mul_sqrt_pow_succ {L : ℕ} (hL : 0 < L) {e : ℝ} (he : 0 < e) (i : ℕ) :
    -Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1))) =
      -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) - Real.log L / 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < Real.sqrt ((L : ℝ) ^ i) := Real.sqrt_pos.2 (pow_pos hL0 i)
  rw [pow_succ, Real.sqrt_mul (pow_pos hL0 i).le, ← mul_assoc,
    Real.log_mul (mul_pos he hs).ne' (Real.sqrt_pos.2 hL0).ne', Real.log_sqrt hL0.le]
  ring

end AbelianGauge
