/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopComplementConditions

/-!
# The tree conditions at the reference stop

QED3.tex 31a47c5 prop:interacting-differentiated-norms (l.18519–18549) asks the tree smallness
conditions eq:interacting-tree-smallness (l.18521–18527), `5 h_L h_G ≤ e_*^{-1/4+ε}`,
`(4 + M³/2) e_*^ε ≤ 1` and `α_G r̄ ≤ 1/2` with `r̄ = 4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}`,
and the separation `d_sep ≥ 6M + 8` (l.18528–18529); its proof uses `w_*^E ≤ 1/8` for
`w_*^E = e_*^{1/4-7ε}` (l.18481–18486, l.18692–18694). In prop:interacting-positive-threshold
(l.19513–19520) the local tree smallness conditions "follow from exponential decay with positive
rates" and "for `r̄`, use `1/4 - 7ε > 2ε`"; the separation follows from `r_* ≥ v_*^{r_loc}`
(eq:interacting-threshold-scales l.19485–19495) and the placement estimate
`d_sep ≥ M r_*/(8L) - 1` (l.19024–19026). This file states these conditions at the data level and
at the reference stop, below one ceiling on the charge, with the constants `h_L`, `h_G`, `C_K`,
`α_G`, `K_pol` fixed before the ceiling (the print fixes them from `L`, `M` and the chamber data,
l.17438–17442, l.17782–17791).

* `exists_halfLine_treeSmallness`: the three tree smallness conditions and `w_*^E ≤ 1/8` on a
  half-line of `v = -log e_*`.
* `exists_halfLine_treeSeparation`: `6M + 8 ≤ M r_*/(8L) - 1` and `3M ≤ M r_*/(8L) - 1` for every
  `r_* ≥ v^r` on a half-line.
* `exists_chargeCeiling_treeConditions_referenceStop`: the six conditions at the reference stop,
  below one charge ceiling.
* `exists_chargeCeiling_treeConditions_referenceStop_witness`: its hypotheses together at a
  displayed datum.

## References

* QED3.tex 31a47c5: l.17438–17442, l.17782–17791, l.18481–18486, l.18519–18529, l.18692–18694,
  l.19024–19026, l.19485–19495, l.19513–19520.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The tree smallness conditions on a half-line** (QED3.tex 31a47c5
eq:interacting-tree-smallness l.18521–18527 and `w_*^E ≤ 1/8`, l.18692–18694, with their proof in
prop:interacting-positive-threshold l.19513–19520, at the data level): for `0 < ε < 1/28` and
every `h_L`, `h_G`, `C_K`, `α_G`, `K_pol`, `M` there is `V ≥ 1` such that for every `v ≥ V`,
with `e_* = e^{-v}`: `5 h_L h_G ≤ e_*^{-1/4+ε}`, `(4 + M³/2) e_*^ε ≤ 1`,
`α_G (4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}) ≤ 1/2` and `e_*^{1/4-7ε} ≤ 1/8` (rates
`1/4 - ε`, `ε`, `2ε`, `1/4 - 7ε`). -/
theorem exists_halfLine_treeSmallness {ε : ℝ} (hε0 : 0 < ε) (hε28 : ε < 1 / 28)
    (hLc hG CK αG Kpol M : ℝ) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v →
      5 * hLc * hG ≤ Real.exp (-v) ^ (-1 / 4 + ε) ∧
      (4 + M ^ 3 / 2) * Real.exp (-v) ^ ε ≤ 1 ∧
      αG * (4 * hG ^ 2 * CK * Real.exp (-v) ^ (2 * ε) +
        650 * Kpol * Real.exp (-v) ^ (1 / 4 - 7 * ε)) ≤ 1 / 2 ∧
      Real.exp (-v) ^ (1 / 4 - 7 * ε) ≤ 1 / 8 := by
  have hr1 : 0 < 1 / 4 - ε := by linarith
  have hr2 : 0 < 2 * ε := by linarith
  have hr4 : 0 < 1 / 4 - 7 * ε := by linarith
  obtain ⟨V₁, -, H₁⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ 5 * hLc * hG) (fun _ ↦ 0) (fun _ ↦ 1 / 4 - ε) (fun _ ↦ 1)
    (fun _ ↦ hr1) (fun _ ↦ one_pos)
  obtain ⟨V₂, -, H₂⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ 4 + M ^ 3 / 2) (fun _ ↦ 0) (fun _ ↦ ε) (fun _ ↦ 1)
    (fun _ ↦ hε0) (fun _ ↦ one_pos)
  obtain ⟨V₃, -, H₃⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ αG * (4 * hG ^ 2 * CK)) (fun _ ↦ 0) (fun _ ↦ 2 * ε) (fun _ ↦ 1 / 4)
    (fun _ ↦ hr2) (fun _ ↦ by norm_num)
  obtain ⟨V₄, -, H₄⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ αG * (650 * Kpol)) (fun _ ↦ 0) (fun _ ↦ 1 / 4 - 7 * ε) (fun _ ↦ 1 / 4)
    (fun _ ↦ hr4) (fun _ ↦ by norm_num)
  obtain ⟨V₅, -, H₅⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1 / 4 - 7 * ε) (fun _ ↦ 1 / 8)
    (fun _ ↦ hr4) (fun _ ↦ by norm_num)
  refine ⟨max 1 (max V₁ (max V₂ (max V₃ (max V₄ V₅)))), le_max_left _ _, fun v hv ↦ ?_⟩
  obtain ⟨-, hv⟩ := max_le_iff.1 hv
  obtain ⟨hv1, hv⟩ := max_le_iff.1 hv
  obtain ⟨hv2, hv⟩ := max_le_iff.1 hv
  obtain ⟨hv3, hv⟩ := max_le_iff.1 hv
  obtain ⟨hv4, hv5⟩ := max_le_iff.1 hv
  have hpow : ∀ a : ℝ, Real.exp (-v) ^ a = Real.exp (-a * v) := fun a ↦ by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h1 : 5 * hLc * hG * v ^ (0 : ℝ) * Real.exp (-(1 / 4 - ε) * v) ≤ 1 := H₁ v hv1 ()
  have h2 : (4 + M ^ 3 / 2) * v ^ (0 : ℝ) * Real.exp (-ε * v) ≤ 1 := H₂ v hv2 ()
  have h3 : αG * (4 * hG ^ 2 * CK) * v ^ (0 : ℝ) * Real.exp (-(2 * ε) * v) ≤ 1 / 4 :=
    H₃ v hv3 ()
  have h4 : αG * (650 * Kpol) * v ^ (0 : ℝ) * Real.exp (-(1 / 4 - 7 * ε) * v) ≤ 1 / 4 :=
    H₄ v hv4 ()
  have h5 : (1 : ℝ) * v ^ (0 : ℝ) * Real.exp (-(1 / 4 - 7 * ε) * v) ≤ 1 / 8 := H₅ v hv5 ()
  rw [Real.rpow_zero, mul_one] at h1
  rw [Real.rpow_zero, mul_one] at h2
  rw [Real.rpow_zero, mul_one] at h3
  rw [Real.rpow_zero, mul_one] at h4
  rw [Real.rpow_zero, mul_one, one_mul] at h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsplit : 5 * hLc * hG = 5 * hLc * hG * Real.exp (-(1 / 4 - ε) * v) *
        Real.exp ((1 / 4 - ε) * v) := by
      rw [mul_assoc (5 * hLc * hG), ← Real.exp_add]
      rw [show -(1 / 4 - ε) * v + (1 / 4 - ε) * v = 0 by ring, Real.exp_zero, mul_one]
    calc 5 * hLc * hG = 5 * hLc * hG * Real.exp (-(1 / 4 - ε) * v) *
          Real.exp ((1 / 4 - ε) * v) := hsplit
      _ ≤ 1 * Real.exp ((1 / 4 - ε) * v) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-v) ^ (-1 / 4 + ε) := by
          rw [one_mul, hpow]
          congr 1
          ring
  · rw [hpow]
    exact h2
  · rw [hpow, hpow]
    calc αG * (4 * hG ^ 2 * CK * Real.exp (-(2 * ε) * v) +
          650 * Kpol * Real.exp (-(1 / 4 - 7 * ε) * v)) =
          αG * (4 * hG ^ 2 * CK) * Real.exp (-(2 * ε) * v) +
            αG * (650 * Kpol) * Real.exp (-(1 / 4 - 7 * ε) * v) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add h3 h4
      _ = 1 / 2 := by norm_num
  · rw [hpow]
    exact h5

/-- **The tree separation on a half-line** (QED3.tex 31a47c5 `d_sep ≥ 6M + 8`, l.18528–18529,
from the placement estimate `d_sep ≥ M r_*/(8L) - 1`, l.19024–19026, and `r_* ≥ v_*^{r_loc}`,
eq:interacting-threshold-scales l.19485–19495, at the data level): for `L > 1`, every `m`
(`M = L^m`) and `r ≥ 1` there is `V ≥ 1` such that for every `v ≥ V` and every `r_* ≥ v^r`:
`6M + 8 ≤ M r_*/(8L) - 1` and `3M ≤ M r_*/(8L) - 1`. Proof: `V = 120 L`, so `r_* ≥ 120 L` and
`M r_*/(8L) ≥ 15 M`. -/
theorem exists_halfLine_treeSeparation {L : ℕ} (hL : 1 < L) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → ∀ rs : ℝ, v ^ r ≤ rs →
      6 * ((L ^ m : ℕ) : ℝ) + 8 ≤ ((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 1 ∧
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 1 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega)))
  refine ⟨120 * L, by linarith, fun v hv rs hrs ↦ ?_⟩
  have hv1 : 1 ≤ v := by linarith
  have hvr : v ≤ v ^ r := le_self_pow₀ hv1 (by omega)
  have hrs' : 120 * (L : ℝ) ≤ rs := hv.trans (hvr.trans hrs)
  have h15 : 15 * ((L ^ m : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) * rs / (8 * L) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 8 * L)]
    nlinarith [mul_le_mul_of_nonneg_left hrs' (zero_le_one.trans hM1)]
  constructor <;> linarith

/-- WEAKER THAN THE PRINT, said first: a statement at the data level, on the reference torus
`R^* = R_top/L` only; `h > 0` is a binder fixed before the ceiling; `0 < ε < 1/28` in place of the
print's `ε ≤ 1/200`; the constants `h_L`, `h_G`, `C_K`, `α_G`, `K_pol` are any reals fixed before
the ceiling (the print's values are fixed from `L`, `M` and the chamber data, l.17438–17442,
l.17782–17791); `r ≥ 1` in place of `r_loc ≥ 2`.
**The tree conditions at the reference stop, below one charge ceiling** (QED3.tex 31a47c5
prop:interacting-positive-threshold l.19458–19469, proof l.19481–19495 and l.19513–19520, with
eq:interacting-tree-smallness l.18521–18527, `d_sep ≥ 6M + 8` l.18528–18529, `w_*^E ≤ 1/8`
l.18692–18694 and `d_sep ≥ M r_*/(8L) - 1` l.19024–19026): for `L > 1`, `0 < ε < 1/28`, `h > 0`,
`m`, `r ≥ 1` and the constants, there is ONE ceiling `e₀ > 0` such that for every charge
`0 < e ≤ e₀`, with `v_K = -log(e√h)`, every reference side `T + 1 = m + i_0` and every cutoff level
`K ≥ 3`, at the stop `k_* = stopLevel L m r T K v_K` (`e_* = e^{-v̂_{K-k_*}}`, `M = L^m`,
`r_* = L K'_{k_*}`, `ℓ_* = L (L^m K'_{k_*})`): `5 h_L h_G ≤ e_*^{-1/4+ε}`,
`(4 + M³/2) e_*^ε ≤ 1`, `α_G (4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}) ≤ 1/2`,
`e_*^{1/4-7ε} ≤ 1/8`, `6M + 8 ≤ M r_*/(8L) - 1` and `3M ≤ ℓ_*/(8L) - 1`. These are the premises
`_hsmall₁`, `_hsmall₂`, `_hsmall₃`, `hwE`, `hsep` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` and the premise `3 M ≤ ℓ_*/(8L) - 1`
of the reference-root frame, at `e_S = e_*`. BINDER ORDER: the constants; `e₀`; `e`; `v_K`;
`T`, `K`. Proof: the two half-lines, then `exists_chargeCeiling_referenceStop_scales` on their
maximum (`v_* ≥ V`, `r_* ≥ v_*^r`) at the mesh `h/L^K`. -/
theorem exists_chargeCeiling_treeConditions_referenceStop {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε0 : 0 < ε) (hε28 : ε < 1 / 28) {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hLc hG CK αG Kpol : ℝ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K →
      5 * hLc * hG ≤
        Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (-1 / 4 + ε) ∧
      (4 + ((L ^ m : ℕ) : ℝ) ^ 3 / 2) *
        Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤ 1 ∧
      αG * (4 * hG ^ 2 * CK *
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (2 * ε) +
        650 * Kpol *
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (1 / 4 - 7 * ε)) ≤
        1 / 2 ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (1 / 4 - 7 * ε) ≤ 1 / 8 ∧
      6 * ((L ^ m : ℕ) : ℝ) + 8 ≤
        ((L ^ m : ℕ) : ℝ) * ((L * chamberFlowSide L m T K (stopLevel L m r T K vK) : ℕ) : ℝ) /
          (8 * L) - 1 ∧
      3 * ((L ^ m : ℕ) : ℝ) ≤
        ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) / (8 * L) -
          1 := by
  obtain ⟨V₁, -, H₁⟩ := exists_halfLine_treeSmallness hε0 hε28 hLc hG CK αG Kpol
    ((L ^ m : ℕ) : ℝ)
  obtain ⟨V₂, -, H₂⟩ := exists_halfLine_treeSeparation hL m hr
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_referenceStop_scales hL hh m hr (max V₁ V₂)
  refine ⟨e₀, he₀, fun e he hle vK hvK T K hT hK ↦ ?_⟩
  have hLK : ((L ^ K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
  have hη : h / ((L ^ K : ℕ) : ℝ) * ((L ^ K : ℕ) : ℝ) = h := div_mul_cancel₀ h hLK
  obtain ⟨-, -, -, hV, -, -, hrs⟩ := H e he hle vK hvK T K hT hK _ hη
  obtain ⟨a1, a2, a3, a4⟩ := H₁ _ ((le_max_left _ _).trans hV)
  obtain ⟨b1, b2⟩ := H₂ _ ((le_max_right _ _).trans hV) _ hrs
  have hcast : ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) =
      ((L ^ m : ℕ) : ℝ) * ((L * chamberFlowSide L m T K (stopLevel L m r T K vK) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul]
    ring
  refine ⟨a1, a2, a3, a4, b1, ?_⟩
  rw [hcast]
  exact b2

/-- **Witness of `exists_chargeCeiling_treeConditions_referenceStop` at a displayed datum**
(QED3.tex 31a47c5 l.19481–19520): for every admissible choice of the constants, below the
ceiling `e₀` of the statement there are a charge `e` and a reference side `T`
(`exists_referenceStopDatum`) such that with `K = 3` all hypotheses of the statement hold
together, and the six conditions hold there. SAID FIRST, what it does not show: any value of the
constants `h_L`, `h_G`, `C_K`, `α_G`, `K_pol`. -/
theorem exists_chargeCeiling_treeConditions_referenceStop_witness {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε0 : 0 < ε) (hε28 : ε < 1 / 28) {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hLc hG CK αG Kpol : ℝ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ,
      T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 ∧
      5 * hLc * hG ≤ Real.exp (-depthLogCharge L (-Real.log (e * √h))
        (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (-1 / 4 + ε) ∧
      (4 + ((L ^ m : ℕ) : ℝ) ^ 3 / 2) * Real.exp (-depthLogCharge L (-Real.log (e * √h))
        (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ ε ≤ 1 ∧
      αG * (4 * hG ^ 2 * CK * Real.exp (-depthLogCharge L (-Real.log (e * √h))
          (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (2 * ε) +
        650 * Kpol * Real.exp (-depthLogCharge L (-Real.log (e * √h))
          (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (1 / 4 - 7 * ε)) ≤ 1 / 2 ∧
      Real.exp (-depthLogCharge L (-Real.log (e * √h))
        (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (1 / 4 - 7 * ε) ≤ 1 / 8 ∧
      6 * ((L ^ m : ℕ) : ℝ) + 8 ≤ ((L ^ m : ℕ) : ℝ) *
        ((L * chamberFlowSide L m T 3 (stopLevel L m r T 3 (-Real.log (e * √h))) : ℕ) : ℝ) /
          (8 * L) - 1 ∧
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T 3
        (stopLevel L m r T 3 (-Real.log (e * √h)))) : ℕ) : ℝ) / (8 * L) - 1 := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_treeConditions_referenceStop hL hε0 hε28 hh m hr
    hLc hG CK αG Kpol
  obtain ⟨e, he, hle, T, hT⟩ := exists_referenceStopDatum hL hh m hr he₀
  exact ⟨e₀, he₀, e, he, hle, T, hT, H e he hle _ rfl T 3 hT le_rfl⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_halfLine_treeSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_treeSmallness

/-- info:
'AbelianGauge.exists_halfLine_treeSeparation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_treeSeparation

/-- info:
'AbelianGauge.exists_chargeCeiling_treeConditions_referenceStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_treeConditions_referenceStop

/-- info:
'AbelianGauge.exists_chargeCeiling_treeConditions_referenceStop_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_treeConditions_referenceStop_witness
