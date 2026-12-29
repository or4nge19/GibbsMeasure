/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale

/-!
# The scale ranges of the tuned flow

QED3.tex 31a47c5, `prop:rgfl-scales` (l.13403–13431, proof l.13433–13476) in the depth form of
`StoppingScale`: at depth `s = K - j` below the top level the unit side is `ℓ_j = L^{T+s}`
(`R = h L^T`, `a_j = h L^{-s}`), the cube side `M = L^m`, the rounded power `r_j = L^{i_s}`
(`i_s = depthSizeExp L r vK s`), the logarithmic charge `v_j = v̂_s = depthLogCharge L vK s` with
`v_K = -log(e √h)`, the charge `e_j = exp(-v̂_s)` and the mass `μ_j = μ̂_s = depthMass L m̄ s`. The
levels `j ≤ k_*` are the depths `s ≥ s_* = stopDepth L m r T vK`.

* `two_le_depthSizeExp`, `lt_pow_depthSizeExp`: `r_j ≥ L²` and `r_j > 31L + 16` from
  `v_K^r > 31L + 16` (eq:rgfl-scale-smallness l.13368; the proof's "`r_* ≥ v_*^r > 31L+16 > L`
  implies `r_* ≥ L²`", l.13472);
* `depthSizeIndex_nonneg_of_stopDepth_le`, `one_le_depthSizeIndex_of_stopDepth_lt`: `𝔫_j ≥ 0` for
  `j ≤ k_*` and `𝔫_j ≥ 1` for `j < k_*` (l.13467–13468);
* `unitSide_eq_of_stopDepth_le`: `ℓ_j ∈ Cl`, i.e. `ℓ_j = L M K'` with `K' = L^{T+s-m-1}` odd and
  at least `13` (l.13398–13399, l.13473–13474);
* `depthMass_antitone`, `depthMass_succ_mul`, `depthMass_le_inv_of_one_le`: `μ_j ≤ μ_*`,
  `μ_j = μ_{j+1}/L` and `μ_j ≤ 1/L` below the stop;
* `exp_neg_depthLogCharge_mul_sqrt_pow`, `exp_neg_depthLogCharge_succ_mul_sqrt`,
  `exp_neg_depthLogCharge_sq_mul_pow`: `e_j = e_K L^{-s/2}`, `e_{j+1} = √L e_j` and
  `e_j² ℓ_j = e² R` (eq:rgfl-physical-scales l.13338–13341, eq:rgfl-terminal-scales l.13427);
* `sq_depthLogCharge_le_unitSide`: the volume condition `ℓ_j ≥ M v_j²` of the step
  (l.11203–11205, l.8439–8442) from `ℓ_j ≥ M r_j`, `r ≥ 2` and `v_j ≥ 1`;
* `stopDepth_top_le_reference`, `stopLevel_reference_le_top`: `k_*(R^*) ≤ k_*(R_top)`
  (l.13430), and `stopDepth_lt_of_three_le`: the threshold `K ≥ 3` (`N ≥ N_min`, l.13456–13462)
  gives `s_* < K` on both sides;
* `scaleRanges_of_stopDepth_le` (eq:rgfl-scale-ranges, l.13410–13418) and
  `scaleRanges_of_stopDepth_lt` (the sentence "For `j < k_*(R)` …", l.13419–13422): the bundled
  ranges; with `stopSide_eq`, `stopSide_bounds`, `inv_depthMass_lt` (eq:rgfl-terminal-scales) and
  `stopLevel_eq` (`1 ≤ k_* ≤ K`) this is `prop:rgfl-scales` in depth form;
* `scaleCondition_witness`: the hypotheses at `L = 13`, `r = 2`, `v_K = 21`.

The arithmetic is the print's; no step estimate is used (route note A5).
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

variable {L m r T : ℕ} {vK : ℝ}

/-! ### The rounded powers -/

/-- **`r_j ≥ L²`** (QED3.tex 31a47c5 l.13472, "`r_* ≥ v_*^r > 31L+16 > L` implies `r_* ≥ L²`"): when
`v_K^r > 31L + 16` (eq:rgfl-scale-smallness l.13368), every rounded power has exponent `≥ 2`. -/
theorem two_le_depthSizeExp (hL : 1 < L) (hvK : 0 ≤ vK) (h31 : (31 * L + 16 : ℝ) < vK ^ r)
    (s : ℕ) : 2 ≤ depthSizeExp L r vK s := by
  by_contra h
  have h1 : depthSizeExp L r vK s ≤ 1 := by omega
  rw [depthSizeExp_le_iff hL, pow_one] at h1
  have h2 : vK ^ r ≤ depthLogCharge L vK s ^ r :=
    pow_le_pow_left₀ hvK (le_depthLogCharge hL.le s) r
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  linarith

/-- **`r_j > 31L + 16`** (eq:rgfl-scale-ranges l.13413): `r_j ≥ v_j^r ≥ v_K^r > 31L + 16`. -/
theorem lt_pow_depthSizeExp (hL : 1 < L) (hvK : 0 ≤ vK) (h31 : (31 * L + 16 : ℝ) < vK ^ r)
    (s : ℕ) : (31 * L + 16 : ℝ) < (L : ℝ) ^ depthSizeExp L r vK s :=
  h31.trans_le ((pow_le_pow_left₀ hvK (le_depthLogCharge hL.le s) r).trans
    (pow_le_pow_depthSizeExp hL s))

/-- **`v_j² ≤ r_j`** for `r ≥ 2` and `v_K ≥ 1`: `v_j² ≤ v_j^r ≤ r_j`. -/
theorem sq_depthLogCharge_le_pow_depthSizeExp (hL : 1 < L) (hvK : 1 ≤ vK) (hr : 2 ≤ r)
    (s : ℕ) : depthLogCharge L vK s ^ 2 ≤ (L : ℝ) ^ depthSizeExp L r vK s :=
  (pow_le_pow_right₀ (hvK.trans (le_depthLogCharge hL.le s)) hr).trans
    (pow_le_pow_depthSizeExp hL s)

/-! ### The size index below and above the stop -/

/-- **`𝔫_j ≥ 0` for `j ≤ k_*`** (QED3.tex 31a47c5 l.13467): the size index is monotone and
vanishes at the stopping depth. -/
theorem depthSizeIndex_nonneg_of_stopDepth_le (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ} (hs : stopDepth L m r T vK ≤ s) :
    0 ≤ depthSizeIndex L m r T vK s := by
  have h0 := (stopDepth_spec hL hvK hscale hT).1.1
  have hmono := depthSizeIndex_mono (m := m) (T := T) hL hvK hscale hs
  simp only [Set.mem_ofPred_eq] at h0
  rw [h0] at hmono
  exact hmono

/-- **`𝔫_j ≥ 1` for `j < k_*`** (QED3.tex 31a47c5 l.13468, "before the stop `𝔫_j ≥ 1`"). -/
theorem one_le_depthSizeIndex_of_stopDepth_lt (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ} (hs : stopDepth L m r T vK < s) :
    1 ≤ depthSizeIndex L m r T vK s :=
  (stopDepth_spec hL hvK hscale hT).2.2 s hs

/-- **`ℓ_j ≥ M r_j` for `j ≤ k_*`** (eq:rgfl-scale-ranges l.13413): `L^m L^{i_s} ≤ L^{T+s}`. -/
theorem pow_mul_pow_depthSizeExp_le (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ} (hs : stopDepth L m r T vK ≤ s) :
    L ^ m * L ^ depthSizeExp L r vK s ≤ L ^ (T + s) := by
  have hn := depthSizeIndex_nonneg_of_stopDepth_le hL hvK hscale hT hs
  simp only [depthSizeIndex] at hn
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **`ℓ_j ≥ L M r_j` for `j < k_*`** (QED3.tex 31a47c5 l.13419). -/
theorem mul_pow_mul_pow_depthSizeExp_le (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ} (hs : stopDepth L m r T vK < s) :
    L * L ^ m * L ^ depthSizeExp L r vK s ≤ L ^ (T + s) := by
  have hn := one_le_depthSizeIndex_of_stopDepth_lt hL hvK hscale hT hs
  simp only [depthSizeIndex] at hn
  rw [← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **`ℓ_j ∈ Cl` for `j ≤ k_*`** (QED3.tex 31a47c5 l.13398–13399, l.13473–13474: "`ℓ_j/(LM) =
r_j L^{𝔫_j - 1}` is a positive power of the odd integer `L`, at least `L ≥ 13`"): for odd
`L ≥ 13` and `v_K^r > 31L + 16`, `ℓ_j = L^{T+s} = L · L^m · K'` with `K' = L^{T+s-m-1}` odd,
`K' ≥ 13` and exponent at least one. -/
theorem unitSide_eq_of_stopDepth_le (hL : 13 ≤ L) (hLo : Odd L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ}
    (hs : stopDepth L m r T vK ≤ s) :
    L ^ (T + s) = L * L ^ m * L ^ (T + s - m - 1) ∧ Odd (L ^ (T + s - m - 1)) ∧
      13 ≤ L ^ (T + s - m - 1) ∧ 1 ≤ T + s - m - 1 := by
  have hL1 : 1 < L := by omega
  have h2 := two_le_depthSizeExp (r := r) hL1 hvK.le h31 s
  have hn := depthSizeIndex_nonneg_of_stopDepth_le hL1 hvK hscale hT hs
  simp only [depthSizeIndex] at hn
  have hexp : m + 1 + (T + s - m - 1) = T + s := by omega
  refine ⟨?_, hLo.pow, le_trans hL (le_self_pow (by omega) (by omega)), by omega⟩
  rw [← pow_succ', ← pow_add, hexp]

/-- **The volume condition of the step** (`ℓ ≥ M v_j²`, QED3.tex 31a47c5 l.11203–11205,
l.8439–8442; the frozen typing's `log q² ≤ L K'`, `ℓ = L M K'`): for `j ≤ k_*`, `r ≥ 2`, `v_K ≥ 1`,
`v_j² ≤ L · L^{T+s-m-1}`. -/
theorem sq_depthLogCharge_le_unitSide (hL : 13 ≤ L) (hvK : 1 ≤ vK) (hr : 2 ≤ r)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ}
    (hs : stopDepth L m r T vK ≤ s) :
    depthLogCharge L vK s ^ 2 ≤ (L : ℝ) * (L : ℝ) ^ (T + s - m - 1) := by
  have hL1 : 1 < L := by omega
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hn := depthSizeIndex_nonneg_of_stopDepth_le hL1 hvK0 hscale hT hs
  have h2 := two_le_depthSizeExp (r := r) hL1 hvK0.le h31 s
  simp only [depthSizeIndex] at hn
  have hle : depthSizeExp L r vK s ≤ T + s - m - 1 + 1 := by omega
  refine (sq_depthLogCharge_le_pow_depthSizeExp hL1 hvK hr s).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by exact_mod_cast hL1.le) hle

/-! ### The running mass and the running charge -/

/-- **`μ_j ≤ μ_*`** for `j ≤ k_*`: the running mass `μ̂_s = m̄ h L^{-s}` is antitone in the
depth. -/
theorem depthMass_antitone (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) :
    Antitone (depthMass L mbar) := fun s t hst ↦ by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  unfold depthMass
  refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hL1 ?_) hm.le
  have : (s : ℤ) ≤ t := by exact_mod_cast hst
  omega

/-- **`μ_{j+1} = L μ_j`** (eq:rgfl-physical-scales l.13341, `μ_j = m̄ a_j`): one depth down
divides the running mass by `L`. -/
theorem depthMass_succ_mul (hL : 0 < L) (mbar : ℝ) (s : ℕ) :
    depthMass L mbar (s + 1) * L = depthMass L mbar s := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold depthMass
  rw [mul_assoc, ← zpow_add_one₀ hL0]
  congr 2
  push_cast
  ring

/-- **`μ_j ≤ 1/L` below the stop** (QED3.tex 31a47c5 l.13422): `μ̂_s ≤ L^{-s} ≤ L⁻¹` for
`s ≥ 1`. -/
theorem depthMass_le_inv_of_one_le (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) {s : ℕ}
    (hs : 1 ≤ s) : depthMass L mbar s ≤ (L : ℝ)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  exact (depthMass_bounds hL hm s).2.trans
    (pow_le_of_le_one (inv_nonneg.2 hL0.le) hinv (by omega))

/-- **`e_j = e_K L^{-s/2}`** (eq:rgfl-physical-scales l.13340, `e_j = e √a_j`, `a_j = h L^{-s}`):
`exp(-v̂_s) √L^s = exp(-v_K)`. -/
theorem exp_neg_depthLogCharge_mul_sqrt_pow (hL : 0 < L) (s : ℕ) :
    Real.exp (-depthLogCharge L vK s) * Real.sqrt L ^ s = Real.exp (-vK) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : Real.sqrt L ^ s = Real.exp (s / 2 * Real.log L) := by
    rw [← Real.exp_log (pow_pos (Real.sqrt_pos.2 hL') s), Real.log_pow, Real.log_sqrt hL'.le]
    congr 1
    ring
  rw [hs, ← Real.exp_add, depthLogCharge]
  congr 1
  ring

/-- **`e_{j+1} = √L e_j`** (QED3.tex 31a47c5 l.13421): one depth up multiplies the charge by
`√L`. -/
theorem exp_neg_depthLogCharge_succ_mul_sqrt (hL : 0 < L) (s : ℕ) :
    Real.exp (-depthLogCharge L vK (s + 1)) * Real.sqrt L =
      Real.exp (-depthLogCharge L vK s) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.exp_log (Real.sqrt_pos.2 hL'), Real.log_sqrt hL'.le, ← Real.exp_add]
  simp only [depthLogCharge]
  congr 1
  push_cast
  ring

/-- **`e_j² ℓ_j = e² R`** (eq:rgfl-terminal-scales l.13427 at every depth; `e_j² = e² a_j`,
`ℓ_j a_j = R`): `exp(-v̂_s)² L^{T+s} = exp(-v_K)² L^T`, with `exp(-v_K) = e √h` and `R = h L^T`. -/
theorem exp_neg_depthLogCharge_sq_mul_pow (hL : 0 < L) (T s : ℕ) :
    Real.exp (-depthLogCharge L vK s) ^ 2 * (L : ℝ) ^ (T + s) =
      Real.exp (-vK) ^ 2 * (L : ℝ) ^ T := by
  have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hsq : Real.sqrt L ^ s * Real.sqrt L ^ s = (L : ℝ) ^ s := by
    rw [← mul_pow, Real.mul_self_sqrt hL']
  rw [← exp_neg_depthLogCharge_mul_sqrt_pow (vK := vK) hL s, pow_add (L : ℝ) T s, ← hsq]
  ring

/-- **The charges are monotone** (`0 < e_j ≤ e_*` for `j ≤ k_*`, eq:rgfl-scale-ranges l.13415):
`exp(-v̂_t) ≤ exp(-v̂_s)` for `s ≤ t`. -/
theorem exp_neg_depthLogCharge_le (hL : 1 ≤ L) {s t : ℕ} (hst : s ≤ t) :
    Real.exp (-depthLogCharge L vK t) ≤ Real.exp (-depthLogCharge L vK s) :=
  Real.exp_le_exp.2 (neg_le_neg (depthLogCharge_mono hL hst))

/-! ### The two stops and the threshold -/

/-- **The stop on the reference side is not above the top stop in depth order**
(`k_*(R^*) ≤ k_*(R_top)`, QED3.tex 31a47c5 l.13430): `s_*(R_top) ≤ s_*(R^*)` for the top side
`T = m + i_0` and the reference side `T' + 1 = m + i_0`. -/
theorem stopDepth_top_le_reference (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) {T T' : ℕ}
    (hT : T = m + depthSizeExp L r vK 0) (hT' : T' + 1 = m + depthSizeExp L r vK 0) :
    stopDepth L m r T vK ≤ stopDepth L m r T' vK := by
  rcases stopDepth_top hL hvK hscale hT with h | h <;>
    rcases (stopDepth_reference hL hvK hscale hT').1 with h' | h' <;> omega

/-- **The threshold** (QED3.tex 31a47c5 l.13456–13462: "Our threshold makes `K ≥ 3`"): on the top
and on the reference side `s_* ≤ 2`, so `K ≥ 3` gives `s_* < K`. -/
theorem stopDepth_lt_of_three_le (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : T = m + depthSizeExp L r vK 0 ∨ T + 1 = m + depthSizeExp L r vK 0) {K : ℕ}
    (hK : 3 ≤ K) : stopDepth L m r T vK < K := by
  rcases hT with hT | hT
  · rcases stopDepth_top hL hvK hscale hT with h | h <;> omega
  · rcases (stopDepth_reference hL hvK hscale hT).1 with h | h <;> omega

/-- **`k_*(R^*) ≤ k_*(R_top)`** (QED3.tex 31a47c5 l.13430) at the levels, for `K ≥ 3`. -/
theorem stopLevel_reference_le_top (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) {T T' K : ℕ}
    (hT : T = m + depthSizeExp L r vK 0) (hT' : T' + 1 = m + depthSizeExp L r vK 0)
    (hK : 3 ≤ K) : stopLevel L m r T' K vK ≤ stopLevel L m r T K vK := by
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have h0' : depthSizeIndex L m r T' vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  rw [(stopLevel_eq hL hvK hscale h0 (stopDepth_lt_of_three_le hL hvK hscale (Or.inl hT) hK)).1,
    (stopLevel_eq hL hvK hscale h0' (stopDepth_lt_of_three_le hL hvK hscale (Or.inr hT') hK)).1]
  have := stopDepth_top_le_reference hL hvK hscale hT hT'
  omega

/-! ### The bundled ranges -/

/-- **eq:rgfl-scale-ranges** (QED3.tex 31a47c5 l.13410–13418) in depth form, for every level
`j ≤ k_*` (depth `s ≥ s_*`): `ℓ_j ∈ Cl` (`ℓ_j = L M K'`, `K'` odd and `≥ 13`), `ℓ_j ≥ M r_j`,
`r_j ≥ r_* > 31L + 16`, `v_j ≥ v_* ≥ v_K`, `0 < e_j ≤ e_* ≤ e_K ≤ ē₁` and
`0 < μ_j ≤ μ_* ≤ m̄ h ≤ 1` (`m̄ h = μ̂_0`), under the scale condition and `v_K^r > 31L + 16` of
eq:rgfl-scale-smallness (l.13364–13372), odd `L ≥ 13` (l.13358) and `e √h = exp(-v_K) ≤ ē₁`
(l.13379–13380), on a side `R ≤ R_top` (`𝔫_0 ≤ 0`). -/
theorem scaleRanges_of_stopDepth_le (hL : 13 ≤ L) (hLo : Odd L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {e₁ mbar : ℝ}
    (he₁ : Real.exp (-vK) ≤ e₁) (hm : 0 < mbar) {s : ℕ} (hs : stopDepth L m r T vK ≤ s) :
    (L ^ (T + s) = L * L ^ m * L ^ (T + s - m - 1) ∧ Odd (L ^ (T + s - m - 1)) ∧
      13 ≤ L ^ (T + s - m - 1)) ∧
    L ^ m * L ^ depthSizeExp L r vK s ≤ L ^ (T + s) ∧
    (depthSizeExp L r vK (stopDepth L m r T vK) ≤ depthSizeExp L r vK s ∧
      (31 * L + 16 : ℝ) < (L : ℝ) ^ depthSizeExp L r vK (stopDepth L m r T vK)) ∧
    (depthLogCharge L vK (stopDepth L m r T vK) ≤ depthLogCharge L vK s ∧
      vK ≤ depthLogCharge L vK (stopDepth L m r T vK)) ∧
    (0 < Real.exp (-depthLogCharge L vK s) ∧
      Real.exp (-depthLogCharge L vK s) ≤
        Real.exp (-depthLogCharge L vK (stopDepth L m r T vK)) ∧
      Real.exp (-depthLogCharge L vK (stopDepth L m r T vK)) ≤ Real.exp (-vK) ∧
      Real.exp (-vK) ≤ e₁) ∧
    (0 < depthMass L mbar s ∧ depthMass L mbar s ≤ depthMass L mbar (stopDepth L m r T vK) ∧
      depthMass L mbar (stopDepth L m r T vK) ≤ depthMass L mbar 0 ∧
      depthMass L mbar 0 ≤ 1) := by
  have hL1 : 1 < L := by omega
  obtain ⟨h1, h2, h3, -⟩ := unitSide_eq_of_stopDepth_le hL hLo hvK hscale h31 hT hs
  refine ⟨⟨h1, h2, h3⟩, pow_mul_pow_depthSizeExp_le hL1 hvK hscale hT hs,
    ⟨depthSizeExp_mono hL1 hvK.le hs, lt_pow_depthSizeExp hL1 hvK.le h31 _⟩,
    ⟨depthLogCharge_mono hL1.le hs, le_depthLogCharge hL1.le _⟩,
    ⟨Real.exp_pos _, exp_neg_depthLogCharge_le hL1.le hs, ?_, he₁⟩,
    ⟨depthMass_pos hL1 hm s, depthMass_antitone hL1 hm hs,
      depthMass_antitone hL1 hm (Nat.zero_le _), depthMass_le_one hL1 hm 0⟩⟩
  exact (exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le _)).trans_eq
    (by rw [depthLogCharge_zero])

/-- **Below the stop** (QED3.tex 31a47c5 l.13419–13422: "For `j < k_*(R)` one has
`ℓ_j ≥ LMr_j`, `ℓ_{j+1} = ℓ_j/L ∈ Cl`, `e_{j+1} = √L e_j ≤ ē₀` and `0 < μ_j = μ_{j+1}/L ≤ 1/L`")
in depth form: level `j` at depth `s + 1 > s_*`, level `j + 1` at depth `s`; with `ē₁ ≤ ē₀`
(l.13362). -/
theorem scaleRanges_of_stopDepth_lt (hL : 13 ≤ L) (hLo : Odd L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    {e₀ e₁ mbar : ℝ} (he₁ : Real.exp (-vK) ≤ e₁) (he₀₁ : e₁ ≤ e₀) (hm : 0 < mbar) {s : ℕ}
    (hs : stopDepth L m r T vK < s + 1) :
    L * L ^ m * L ^ depthSizeExp L r vK (s + 1) ≤ L ^ (T + (s + 1)) ∧
    (L ^ (T + (s + 1)) = L * L ^ (T + s) ∧ L ^ (T + s) = L * L ^ m * L ^ (T + s - m - 1) ∧
      Odd (L ^ (T + s - m - 1)) ∧ 13 ≤ L ^ (T + s - m - 1)) ∧
    (Real.exp (-depthLogCharge L vK s) =
        Real.sqrt L * Real.exp (-depthLogCharge L vK (s + 1)) ∧
      Real.exp (-depthLogCharge L vK s) ≤ e₀) ∧
    (0 < depthMass L mbar (s + 1) ∧ depthMass L mbar (s + 1) = depthMass L mbar s / L ∧
      depthMass L mbar (s + 1) ≤ (L : ℝ)⁻¹) := by
  have hL1 : 1 < L := by omega
  have hL0 : 0 < L := by omega
  have hs' : stopDepth L m r T vK ≤ s := by omega
  obtain ⟨h1, h2, h3, -⟩ := unitSide_eq_of_stopDepth_le hL hLo hvK hscale h31 hT hs'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
  refine ⟨mul_pow_mul_pow_depthSizeExp_le hL1 hvK hscale hT hs,
    ⟨by rw [← add_assoc, pow_succ'], h1, h2, h3⟩, ⟨?_, ?_⟩,
    ⟨depthMass_pos hL1 hm _, eq_div_of_mul_eq hLr (depthMass_succ_mul hL0 mbar s),
      depthMass_le_inv_of_one_le hL1 hm (by omega)⟩⟩
  · rw [← exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) hL0 s, mul_comm]
  · exact (((exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le s)).trans_eq
      (by rw [depthLogCharge_zero])).trans he₁).trans he₀₁

/-! ### Witnesses -/

/-- **The scale hypotheses are satisfiable** (witness of `hscale` and `h31`): at `L = 13`,
`r = 2`, `v_K = 21`, `(1 + 3 log 13/(2v))² < 13` for `v ≥ 21` (`log 13 ≤ 12`) and
`31 · 13 + 16 = 419 < 441 = 21²`. -/
theorem scaleCondition_witness :
    (∀ v ≥ (21 : ℝ), (1 + 3 * Real.log ((13 : ℕ) : ℝ) / (2 * v)) ^ 2 < ((13 : ℕ) : ℝ)) ∧
      (31 * ((13 : ℕ) : ℝ) + 16) < (21 : ℝ) ^ 2 := by
  have h13 : ((13 : ℕ) : ℝ) = 13 := by norm_num
  rw [h13]
  refine ⟨fun v hv ↦ ?_, by norm_num⟩
  have hlog : Real.log 13 ≤ 12 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num)
  have hv0 : 0 < v := by linarith
  have hx : 3 * Real.log 13 / (2 * v) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hx0 : 0 ≤ 3 * Real.log 13 / (2 * v) := by positivity
  nlinarith [mul_le_mul hx hx hx0 zero_le_one]

/-- **The bundled ranges at a concrete instance** (witness of every hypothesis of
`scaleRanges_of_stopDepth_le`): `L = 13`, `M = 13²`, `r = 2`, `v_K = 21`, the top side
`T = m + i_0`, `ē₁ = e^{-21}`, `m̄ = 1`, at the stopping depth: the terminal unit side is
`13 · 13² · K'` with `K' ≥ 13`. -/
theorem scaleRanges_witness :
    13 ≤ 13 ^ (2 + depthSizeExp 13 2 21 0 +
      stopDepth 13 2 2 (2 + depthSizeExp 13 2 21 0) 21 - 2 - 1) :=
  (scaleRanges_of_stopDepth_le (L := 13) (m := 2) (r := 2) (T := 2 + depthSizeExp 13 2 21 0)
    (vK := 21) le_rfl ⟨6, by norm_num⟩ (by norm_num) scaleCondition_witness.1
    scaleCondition_witness.2 (by simp only [depthSizeIndex]; omega) (e₁ := Real.exp (-21))
    le_rfl one_pos le_rfl).1.2.2

end AbelianGauge
