/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallnessScales
public import GibbsMeasure.Mathlib.Analysis.Asymptotics.PolynomialExponential

/-!
# The complement conditions at the reference stop

QED3.tex 31a47c5 prop:interacting-positive-threshold (l.19458–19469), proof l.19481–19598: at the
stop of the reference torus `R^* = R_top/L` the scales satisfy eq:interacting-threshold-scales
(l.19485–19495), and the conditions on the complement of the small-field event
(eq:interacting-complement-constants l.19052–19062, the conditions `ϖ_0 ≤ 1/4` and
`8 N_* t_2 ≤ t_x` of eq:interacting-jet-conditions l.19073–19077, and `λ_L ≤ κ̄_1^s` of
thm:interacting-reference-error l.19335–19337) hold on a half-line of the stop log-charge
(l.19548–19587). This file states them at the data level and at the reference stop, below one
ceiling on the charge.

* `exists_chargeCeiling_referenceStop_scales`: the scales of the reference stop on a prescribed
  half-line, below one charge ceiling.
* `exists_halfLine_complementConditions`: the complement conditions on a half-line, at the data
  level.
* `exists_chargeCeiling_complementConditions_referenceStop`: the same at the reference stop,
  below one charge ceiling.
* `exists_chargeCeiling_complementConditions_referenceStop_witness`: its hypotheses together at
  a displayed datum.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13484–13491, l.19052–19077, l.19335–19337,
  l.19458–19598.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: a statement at the data level, on the reference torus
`R^* = R_top/L` only; `h > 0` is a binder fixed before the ceiling (the print's
`h = L^{⌊log_L m̄⁻¹⌋}` enters only as `h`), and the mesh equation `η L^K = h` of
eq:rgfl-physical-scales (l.13338–13342) is a hypothesis on `η`.
**The scales of the reference stop on a prescribed half-line, below one charge ceiling**
(QED3.tex 31a47c5 prop:interacting-positive-threshold, proof l.19481–19495 and l.19594–19598,
with eq:rgfl-reference-stop l.13484–13491 and eq:interacting-threshold-scales l.19485–19495):
for `L > 1`, `h > 0`, every block exponent `m` (`M = L^m`), every `r ≥ 1` and every `V`, there is
ONE ceiling `e₀ > 0` such that for every charge `0 < e ≤ e₀`, with `v_K = -log(e√h)`, every
reference side `T + 1 = m + i_0`, every cutoff level `K ≥ 3` and every mesh `η` with
`η L^K = h`, at the stop `k_* = stopLevel L m r T K v_K`: `k_* ∈ {K-1, K-2}`; the mesh
`a_* = η L^{k_*}` is `h/L` or `h/L²`; `e^{-v_*} = e √a_*` for `v_* = v̂_{K-k_*}`; `V ≤ v_*`;
`M v_*^r ≤ ℓ_* < L M v_*^r` for the unit side `ℓ_* = L (L^m K'_{k_*})`; and `v_*^r ≤ r_*` for
`r_* = L K'_{k_*}`. BINDER ORDER: `m`, `r`, `V`; `e₀`; `e`; `v_K`; `T`, `K`; `η`. Proof: below the
ceiling `v_K ≥ max V (31 L + 17)` and the scale condition holds on `[v_K, ∞)`
(`exists_forall_ge_one_add_three_mul_log_div_pow_lt`); one application of
`stopLevel_scales_of_three_le` (at the mass `m̄ = 1`, which no conclusion reads),
`stopDepth_reference` and `exp_neg_depthLogCharge_mul_sqrt_pow`. -/
theorem exists_chargeCeiling_referenceStop_scales {L : ℕ} (hL : 1 < L) {h : ℝ} (hh : 0 < h)
    (m : ℕ) {r : ℕ} (hr : 1 ≤ r) (V : ℝ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K → ∀ η : ℝ,
      η * ((L ^ K : ℕ) : ℝ) = h →
      (stopLevel L m r T K vK = K - 1 ∨ stopLevel L m r T K vK = K - 2) ∧
      (η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ) = h / L ∨
        η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ) = h / L ^ 2) ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) =
        e * √(η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ)) ∧
      V ≤ depthLogCharge L vK (K - stopLevel L m r T K vK) ∧
      (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ≤
        ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ∧
      ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) <
        L * (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ∧
      depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ≤
        ((L * chamberFlowSide L m T K (stopLevel L m r T K vK) : ℕ) : ℝ) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  obtain ⟨V₀, -, hV₀⟩ := exists_forall_ge_one_add_three_mul_log_div_pow_lt hL r
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  refine ⟨Real.exp (-max (max V₀ V) (31 * L + 17)) / √h, div_pos (Real.exp_pos _) hsh, ?_⟩
  intro e he he₀ vK hvK T K hT hK η hη
  have heh : 0 < e * √h := mul_pos he hsh
  have hexp : Real.exp (-vK) = e * √h := by rw [hvK, neg_neg, Real.exp_log heh]
  have hle : e * √h ≤ Real.exp (-max (max V₀ V) (31 * L + 17)) := (le_div_iff₀ hsh).1 he₀
  have hW : max (max V₀ V) (31 * L + 17) ≤ vK := by
    have h1 := Real.exp_le_exp.1 (hexp.le.trans hle)
    linarith
  have hvK31 : (31 * L + 17 : ℝ) ≤ vK := (le_max_right _ _).trans hW
  have hvK1 : 1 ≤ vK := by linarith
  have hvK0 : 0 < vK := by linarith
  have hVvK : max V₀ V ≤ vK := (le_max_left _ _).trans hW
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L :=
    fun v hv ↦ hV₀ v ((le_max_left V₀ V).trans (hVvK.trans hv))
  have h31 : (31 * L + 16 : ℝ) < vK ^ r :=
    (show (31 * L + 16 : ℝ) < vK by linarith).trans_le (le_self_pow₀ hvK1 (by omega))
  obtain ⟨h0, hs, -, A, -, -⟩ :=
    stopLevel_scales_of_three_le (mbar := 1) hL hvK1 hscale h31 (Or.inr hT) hK one_pos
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
  have hVv : V ≤ depthLogCharge L vK (K - k) :=
    ((le_max_right V₀ V).trans hVvK).trans hvs
  have hrs : depthLogCharge L vK (K - k) ^ r ≤ ((L * chamberFlowSide L m T K k : ℕ) : ℝ) := by
    have h4 := A.2.2.2.1
    have hcast : ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) =
        (L : ℝ) ^ m * ((L * chamberFlowSide L m T K k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at h4
    exact le_of_mul_le_mul_left h4 (pow_pos hL0 m)
  refine ⟨?_, ha, hcharge, hVv, A.2.2.2.1, A.2.2.2.2.1, hrs⟩
  rcases hs12 with h1 | h1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **`κ̄_1^s` dominates `e_*^{1/4}`** (QED3.tex 31a47c5 l.19540 and l.19584): for
`0 < e_* ≤ 1`, `ε ≥ 0` and `0 ≤ s ≤ 1`, with `κ̄_1 = 6 e_*^{1/4-9ε}`: `e_*^{1/4} ≤ κ̄_1^s`. -/
theorem rpow_quarter_le_six_mul_rpow_rpow {q ε s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hε : 0 ≤ ε) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    q ^ (1 / 4 : ℝ) ≤ (6 * q ^ (1 / 4 - 9 * ε)) ^ s := by
  have hx0 : 0 ≤ q ^ (1 / 4 - 9 * ε) := Real.rpow_nonneg hq0.le _
  have hκ0 : 0 < 6 * q ^ (1 / 4 - 9 * ε) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hq0 _)
  rcases le_or_gt 1 (6 * q ^ (1 / 4 - 9 * ε)) with h1 | h1
  · exact (Real.rpow_le_one hq0.le hq1 (by norm_num)).trans (Real.one_le_rpow h1 hs0)
  · calc q ^ (1 / 4 : ℝ) ≤ q ^ (1 / 4 - 9 * ε) :=
          Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
      _ ≤ 6 * q ^ (1 / 4 - 9 * ε) := by linarith
      _ = (6 * q ^ (1 / 4 - 9 * ε)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (6 * q ^ (1 / 4 - 9 * ε)) ^ s := Real.rpow_le_rpow_of_exponent_ge hκ0 h1.le hs1

/-- **The complement jet bound below `e^{-v/4}`** (QED3.tex 31a47c5
eq:interacting-complement-constants l.19057–19060 and eq:interacting-lambda-threshold with the
step after it, l.19562–19584, at the data level): for `N ≥ 1`, `C_Z > 0` and `0 ≤ Z ≤ C_Z e^v`,
if `ϖ ≤ exp(-((51N/2) v + 6N log(5 C_Z⁴) + 6 log(2 + e^{𝐃/2}) + 𝐃))`, then with
`ϖ_L = √ϖ e^{𝐃/2}` and `M_L = 2 + e^{𝐃/2}`: `(ϖ_L^{1/3} M_L^{2/3})^{1/N} 5 Z⁴ ≤ e^{-v/4}`. -/
theorem complementJetBound_le_exp_neg_div_four {N : ℕ} (hN : 1 ≤ N) {D CZ v ϖ Z : ℝ}
    (hCZ : 0 < CZ)
    (hϖ : ϖ ≤ Real.exp (-(51 * N / 2 * v +
      (6 * N * Real.log (5 * CZ ^ 4) + 6 * Real.log (2 + Real.exp (D / 2)) + D))))
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ CZ * Real.exp v) :
    ((√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
        (1 / N : ℝ) * 5 * Z ^ 4 ≤ Real.exp (-(v / 4)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  obtain ⟨γZ, hγZ⟩ : ∃ γZ : ℝ, γZ = Real.log (5 * CZ ^ 4) := ⟨_, rfl⟩
  obtain ⟨γM, hγM⟩ : ∃ γM : ℝ, γM = Real.log (2 + Real.exp (D / 2)) := ⟨_, rfl⟩
  rw [← hγZ, ← hγM] at hϖ
  have hML1 : (1 : ℝ) ≤ 2 + Real.exp (D / 2) := by linarith [Real.exp_pos (D / 2)]
  have hMLe : Real.exp γM = 2 + Real.exp (D / 2) := by
    rw [hγM]
    exact Real.exp_log (by linarith)
  have hγZe : Real.exp γZ = 5 * CZ ^ 4 := by
    rw [hγZ]
    exact Real.exp_log (by positivity)
  have hs : √ϖ ≤ Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM) + D / 2)) := by
    have h1 : ϖ ≤ Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM) + D / 2)) ^ 2 := by
      refine hϖ.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc √ϖ ≤ √(Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM) + D / 2)) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM) + D / 2)) :=
          Real.sqrt_sq (Real.exp_pos _).le
  have hx : √ϖ * Real.exp (D / 2) ≤ Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM))) := by
    calc √ϖ * Real.exp (D / 2) ≤
          Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM) + D / 2)) * Real.exp (D / 2) :=
          mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
      _ = Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hx3 : (√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) ≤
      Real.exp (-(N * (17 * v / 4 + γZ) + γM)) := by
    calc (√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) ≤
          Real.exp (-(3 * (N * (17 * v / 4 + γZ) + γM))) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hx
            (by norm_num)
      _ = Real.exp (-(N * (17 * v / 4 + γZ) + γM)) := by
          rw [← Real.exp_mul]
          congr 1
          ring
  have hM : (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ) ≤ 2 + Real.exp (D / 2) :=
    (Real.rpow_le_rpow_of_exponent_le hML1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hY : (√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ) ≤
      Real.exp (-(N * (17 * v / 4 + γZ))) := by
    calc (√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ) ≤
          Real.exp (-(N * (17 * v / 4 + γZ) + γM)) * (2 + Real.exp (D / 2)) :=
          mul_le_mul hx3 hM (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
      _ = Real.exp (-(N * (17 * v / 4 + γZ))) := by
          rw [← hMLe, ← Real.exp_add]
          congr 1
          ring
  have hY0 : 0 ≤ (√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ) :=
    by positivity
  have hYN : ((√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
      (1 / N : ℝ) ≤ Real.exp (-(17 * v / 4 + γZ)) := by
    calc ((√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
          (1 / N : ℝ) ≤ Real.exp (-(N * (17 * v / 4 + γZ))) ^ (1 / N : ℝ) :=
          Real.rpow_le_rpow hY0 hY (by positivity)
      _ = Real.exp (-(17 * v / 4 + γZ)) := by
          rw [← Real.exp_mul, mul_one_div, neg_div, mul_div_cancel_left₀ _ hNne]
  calc ((√ϖ * Real.exp (D / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^
        (1 / N : ℝ) * 5 * Z ^ 4 ≤ Real.exp (-(17 * v / 4 + γZ)) * 5 * (CZ * Real.exp v) ^ 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hYN (by norm_num)) (pow_le_pow_left₀ hZ0 hZ 4)
          (pow_nonneg hZ0 4) (by positivity)
    _ = Real.exp (-(17 * v / 4 + γZ)) * (5 * CZ ^ 4) * Real.exp v ^ 4 := by ring
    _ = Real.exp (-(v / 4)) := by
        rw [← hγZe, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring

/-- **The ratio `2 N r/t_2` against `e^{v_*}`** (QED3.tex 31a47c5 l.19565–19566, at the data
level, with `r = t_x/4` and `t_2 = c₂ e`): for `h > 0`, `C_β ≥ 0`, `ε ≥ 0`, `c₂ > 0`, `v ≥ 0`,
`a ≤ h` and a charge `e > 0` with `e^{-v} = e √a`, with `t_x = e^{-v}^{3ε}/(1 + √h C_β)`:
`2 N (t_x/4)/(e c₂) ≤ (N √h/(2 c₂)) e^v` (from `t_x ≤ 1` and `e ≥ e^{-v}/√h`). -/
theorem two_mul_div_tTwo_le_mul_exp (N : ℕ) {h Cβ ε c₂ a e v : ℝ} (hh : 0 < h) (hCβ : 0 ≤ Cβ)
    (hε : 0 ≤ ε) (hc₂ : 0 < c₂) (hah : a ≤ h) (he : 0 < e) (hv : 0 ≤ v)
    (hq : Real.exp (-v) = e * √a) :
    2 * N * (Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) / 4) / (e * c₂) ≤
      N * √h / (2 * c₂) * Real.exp v := by
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hq1 : Real.exp (-v) ≤ 1 :=
    (Real.exp_le_exp.2 (by linarith : -v ≤ 0)).trans_eq Real.exp_zero
  have htx : Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 := Real.rpow_le_one (Real.exp_pos (-v)).le hq1 (by positivity : (0 : ℝ) ≤ 3 * ε)
    have h2 : 0 ≤ √h * Cβ := mul_nonneg (Real.sqrt_nonneg h) hCβ
    linarith
  have he' : Real.exp (-v) / √h ≤ e := by
    rw [div_le_iff₀ hsh]
    exact hq.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le)
  have hev : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
  have hshne : √h ≠ 0 := hsh.ne'
  have hc₂ne : c₂ ≠ 0 := hc₂.ne'
  have hid : N * √h / (2 * c₂) * Real.exp v * (Real.exp (-v) / √h * c₂) = N / 2 := by
    rw [Real.exp_neg]
    field_simp
  rw [div_le_iff₀ (mul_pos he hc₂)]
  calc 2 * (N : ℝ) * (Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) / 4) ≤ 2 * N * (1 / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htx (by norm_num))
          (by positivity)
    _ = N * √h / (2 * c₂) * Real.exp v * (Real.exp (-v) / √h * c₂) := by
        rw [hid]
        ring
    _ ≤ N * √h / (2 * c₂) * Real.exp v * (e * c₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hc₂.le) (by positivity)

/-- **The `t_2` conditions on a half-line** (QED3.tex 31a47c5 eq:interacting-complement-constants
l.19055–19056, `8 N_* t_2 ≤ t_x` of eq:interacting-jet-conditions l.19076, and l.19555–19560, at
the data level): for `L > 1`, `ε ≤ 1/4`, `h > 0`, `N ≥ 1`, `C_β > 0` and `𝐃 > 0` there is
`V > 0` such that for every `v ≥ V`, every mesh `a ∈ {h/L, h/L²}` and every charge `e > 0` with
`e^{-v} = e √a`, the print's `t_2 = e min{N^{-1/2}, C_β⁻¹, (2√(N 𝐃))⁻¹}` has `0 < t_2`,
`8 N t_2 ≤ t_x = e^{-v}^{3ε}/(1 + √h C_β)`, `N t_2² ≤ e²` and `4 N 𝐃 t_2² ≤ e²`. Proof:
`e ≤ L e^{-v}/√h`, so `8 N t_2 (1 + √h C_β) ≤ C e^{-v/4} e^{-3v/4} ≤ e^{-3εv}` on a half-line. -/
theorem exists_halfLine_tTwo_conditions {L : ℕ} (hL : 1 < L) {ε : ℝ} (hε4 : ε ≤ 1 / 4) {h : ℝ}
    (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {Cβ D : ℝ} (hCβ : 0 < Cβ) (hD : 0 < D) :
    ∃ V : ℝ, 0 < V ∧ ∀ v : ℝ, V ≤ v → ∀ a : ℝ, (a = h / L ∨ a = h / L ^ 2) → ∀ e : ℝ, 0 < e →
      Real.exp (-v) = e * √a →
      0 < e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹) ∧
        8 * (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ≤
          Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) ∧
        (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2 ∧
        4 * (N : ℝ) * D * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hND : 0 < √(N * D) := Real.sqrt_pos.2 (mul_pos hN0 hD)
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min (inv_pos.2 hsN) (lt_min (inv_pos.2 hCβ) (inv_pos.2 (mul_pos two_pos hND)))
  have hc₂N : (N : ℝ) * c₂ ^ 2 ≤ 1 := by
    have h2 : c₂ ≤ (√(N : ℝ))⁻¹ := by
      rw [hc₂]
      exact min_le_left _ _
    have h1 : c₂ * √(N : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h2 hsN.le).trans_eq (inv_mul_cancel₀ hsN.ne')
    have h3 : (c₂ * √(N : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hc₂0.le hsN.le) h1
    rwa [mul_pow, Real.sq_sqrt hN0.le, mul_comm] at h3
  have hc₂D : 4 * (N : ℝ) * D * c₂ ^ 2 ≤ 1 := by
    have h2 : c₂ ≤ (2 * √(N * D))⁻¹ := by
      rw [hc₂]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h1 : c₂ * (2 * √(N * D)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h2 (mul_pos two_pos hND).le).trans_eq
        (inv_mul_cancel₀ (mul_pos two_pos hND).ne')
    have h3 : (c₂ * (2 * √(N * D))) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hc₂0.le (mul_pos two_pos hND).le) h1
    have h4 : (c₂ * (2 * √(N * D))) ^ 2 = 4 * (N : ℝ) * D * c₂ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hN0 hD).le]
      ring
    rwa [h4] at h3
  obtain ⟨C₈, hC₈⟩ : ∃ C₈ : ℝ, C₈ = 8 * N * c₂ * (1 + √h * Cβ) * (L / √h) := ⟨_, rfl⟩
  have hC₈0 : 0 ≤ C₈ := by
    rw [hC₈]
    positivity
  obtain ⟨V, hV0, hV⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le (fun _ : Unit ↦ C₈)
    (fun _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ one_pos)
  refine ⟨V, hV0, fun v hv a ha e he hq ↦ ?_⟩
  have hv0 : 0 ≤ v := hV0.le.trans hv
  have haL : h / (L : ℝ) ^ 2 ≤ a := by
    rcases ha with ha | ha
    · rw [ha]
      exact div_le_div_of_nonneg_left hh.le hL0 (le_self_pow₀ hL1.le two_ne_zero)
    · rw [ha]
  have hsa : √h / L ≤ √a := by
    have h1 := Real.sqrt_le_sqrt haL
    rwa [Real.sqrt_div' h (pow_nonneg hL0.le 2), Real.sqrt_sq hL0.le] at h1
  rw [← hc₂]
  refine ⟨mul_pos he hc₂0, ?_, ?_, ?_⟩
  · have hkey : e * (√h / L) ≤ Real.exp (-v) := by
      rw [hq]
      exact mul_le_mul_of_nonneg_left hsa he.le
    have h1 : C₈ * v ^ (0 : ℝ) * Real.exp (-(1 / 4) * v) ≤ 1 := hV v hv ()
    rw [Real.rpow_zero, mul_one] at h1
    have hLh : (L : ℝ) / √h * (√h / L) = 1 := by
      rw [div_mul_div_comm, mul_comm (L : ℝ) (√h), div_self (mul_ne_zero hsh.ne' hL0.ne')]
    have hC8e : C₈ * (e * (√h / L)) = 8 * (N : ℝ) * (e * c₂) * (1 + √h * Cβ) := by
      have h2 : C₈ * (e * (√h / L)) =
          8 * (N : ℝ) * c₂ * (1 + √h * Cβ) * e * ((L : ℝ) / √h * (√h / L)) := by
        rw [hC₈]
        ring
      rw [h2, hLh, mul_one]
      ring
    rw [le_div_iff₀ (by positivity)]
    calc 8 * (N : ℝ) * (e * c₂) * (1 + √h * Cβ) = C₈ * (e * (√h / L)) := hC8e.symm
      _ ≤ C₈ * Real.exp (-v) := mul_le_mul_of_nonneg_left hkey hC₈0
      _ = C₈ * Real.exp (-(1 / 4) * v) * Real.exp (-(3 / 4) * v) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ 1 * Real.exp (-(3 / 4) * v) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-v * (3 * ε)) := by
          rw [one_mul]
          exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hv0 (sub_nonneg.2 hε4)])
      _ = Real.exp (-v) ^ (3 * ε) := Real.exp_mul _ _
  · calc (N : ℝ) * (e * c₂) ^ 2 = e ^ 2 * (N * c₂ ^ 2) := by ring
      _ ≤ e ^ 2 * 1 := mul_le_mul_of_nonneg_left hc₂N (sq_nonneg e)
      _ = e ^ 2 := mul_one _
  · calc 4 * (N : ℝ) * D * (e * c₂) ^ 2 = e ^ 2 * (4 * N * D * c₂ ^ 2) := by ring
      _ ≤ e ^ 2 * 1 := mul_le_mul_of_nonneg_left hc₂D (sq_nonneg e)
      _ = e ^ 2 := mul_one _

/-- **`ϖ_0` on a half-line** (QED3.tex 31a47c5 eq:interacting-complement-constants l.19053–19054,
eq:interacting-complement-threshold l.19548–19554, at the data level): for `m`, `r`, `p₀ ≥ 2`,
`p ≥ p₀`, `C₀ ≥ 1` and every `B`, `C`, there is `V ≥ 3` such that for every `v ≥ V`, every
`0 ≤ ℓ < L M v^r` (`M = L^m`) and every `p_* ≥ v^p`, with
`ϖ_0 = 18 ℓ³ e^{-v^{p₀}/2} + 6 ℓ³ e^{-(p_*-1)²/(2C₀²)}`: `ϖ_0 ≤ 1/4` and
`ϖ_0 ≤ e^{-(B v + C)}`. Proof: `(p_* - 1)² ≥ C₀² v^{p₀}` once `v ≥ 2 + C₀²`, so
`ϖ_0 ≤ 24 (L M)³ v^{3r} e^{-v²/2}`, a polynomial times a quadratic decay
(`Real.exists_forall_ge_mul_rpow_mul_exp_neg_le`). -/
theorem exists_halfLine_varpiZero_le (L m r : ℕ) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) {ps : ℝ}
    (hps : (p₀ : ℝ) ≤ ps) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (B C : ℝ) :
    ∃ V : ℝ, 3 ≤ V ∧ ∀ v : ℝ, V ≤ v → ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < L * (L : ℝ) ^ m * v ^ r →
      ∀ pt : ℝ, v ^ ps ≤ pt →
      18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) + 6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤
          1 / 4 ∧
        18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) +
            6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ Real.exp (-(B * v + C)) := by
  have hC₀0 : 0 < C₀ := by linarith
  have hC₀2 : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 24 * ((L : ℝ) * (L : ℝ) ^ m) ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  obtain ⟨V₂, -, hV₂⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le (fun _ : Unit ↦ P)
    (fun _ ↦ ((r * 3 : ℕ) : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ one_pos)
    (fun _ ↦ by norm_num)
  obtain ⟨V₃, -, hV₃⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ P * Real.exp C) (fun _ ↦ ((r * 3 : ℕ) : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  refine ⟨max (max (2 + C₀ ^ 2) V₂) (max V₃ (2 * (B + 1))),
    le_max_of_le_left (le_max_of_le_left (by linarith)), ?_⟩
  intro v hv ℓ hℓ0 hℓ pt hpt
  obtain ⟨hvA, hvB⟩ := max_le_iff.1 hv
  obtain ⟨hvC, hv2⟩ := max_le_iff.1 hvA
  obtain ⟨hv3, hvb⟩ := max_le_iff.1 hvB
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hu1 : v ≤ v ^ p₀ := le_self_pow₀ hv1 (by omega)
  have hu2 : v ^ 2 ≤ v ^ p₀ := pow_le_pow_right₀ hv1 hp₀
  have hupt : v ^ p₀ ≤ pt := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hv1 hps
    rw [Real.rpow_natCast] at h1
    exact h1.trans hpt
  have hsq : C₀ ^ 2 * v ^ p₀ ≤ (pt - 1) ^ 2 := by
    have h1 : (v ^ p₀ - 1) ^ 2 ≤ (pt - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ v ^ p₀ by linarith)
      (show (0 : ℝ) ≤ v ^ p₀ - (2 + C₀ ^ 2) by linarith)]
  have hE2 : Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ Real.exp (-v ^ p₀ / 2) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have hϖ1 : 18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) +
      6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤
        24 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 6 * ℓ ^ 3)
    linarith
  have hℓ3 : ℓ ^ 3 ≤ ((L : ℝ) * (L : ℝ) ^ m * v ^ r) ^ 3 := pow_le_pow_left₀ hℓ0 hℓ.le 3
  have hexpu : Real.exp (-v ^ p₀ / 2) ≤ Real.exp (-v ^ 2 / 2) :=
    Real.exp_le_exp.2 (by linarith)
  have hW0 : 18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) +
      6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤
        P * v ^ (r * 3) * Real.exp (-v ^ 2 / 2) := by
    calc _ ≤ 24 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) := hϖ1
      _ ≤ 24 * ((L : ℝ) * (L : ℝ) ^ m * v ^ r) ^ 3 * Real.exp (-v ^ 2 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ3 (by norm_num)) hexpu (Real.exp_pos _).le
            (by positivity)
      _ = P * v ^ (r * 3) * Real.exp (-v ^ 2 / 2) := by
          rw [hP]
          ring
  have hPv : 0 ≤ P * v ^ (r * 3) := mul_nonneg hP0 (pow_nonneg hv0.le _)
  refine ⟨?_, ?_⟩
  · have h2 : P * v ^ ((r * 3 : ℕ) : ℝ) * Real.exp (-1 * v) ≤ 1 / 4 := hV₂ v hv2 ()
    rw [Real.rpow_natCast, neg_one_mul] at h2
    have hq2 : Real.exp (-v ^ 2 / 2) ≤ Real.exp (-v) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hv0.le (by linarith : (0 : ℝ) ≤ v - 2)])
    calc _ ≤ P * v ^ (r * 3) * Real.exp (-v ^ 2 / 2) := hW0
      _ ≤ P * v ^ (r * 3) * Real.exp (-v) := mul_le_mul_of_nonneg_left hq2 hPv
      _ ≤ 1 / 4 := h2
  · have h3 : P * Real.exp C * v ^ ((r * 3 : ℕ) : ℝ) * Real.exp (-1 * v) ≤ 1 := hV₃ v hv3 ()
    rw [Real.rpow_natCast, neg_one_mul] at h3
    have hq2 : Real.exp (-v ^ 2 / 2) ≤ Real.exp (-((B + 1) * v)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hv0.le (sub_nonneg.2 hvb)])
    have hsplit : Real.exp (-((B + 1) * v)) =
        Real.exp C * Real.exp (-v) * Real.exp (-(B * v + C)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc _ ≤ P * v ^ (r * 3) * Real.exp (-v ^ 2 / 2) := hW0
      _ ≤ P * v ^ (r * 3) * Real.exp (-((B + 1) * v)) := mul_le_mul_of_nonneg_left hq2 hPv
      _ = P * Real.exp C * v ^ (r * 3) * Real.exp (-v) * Real.exp (-(B * v + C)) := by
          rw [hsplit]
          ring
      _ ≤ 1 * Real.exp (-(B * v + C)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(B * v + C)) := one_mul _

/-- WEAKER THAN THE PRINT, said first: a statement at the data level, on a half-line of the stop
log-charge `v`; the stop facts it reads (`ℓ < L M v^r`, the mesh `a ∈ {h/L, h/L²}` and
`e^{-v} = e √a`) are hypotheses on the datum; `p₀ ≤ p` in place of the print's `p > 2 p₀`
(l.19548; it is all the proof uses); `ε ≤ 1/4`; `0 ≤ s ≤ 1` in place of `0 < s < 1`; every
`p_* ≥ v^p` in place of `p_* = v^p`.
**The complement conditions of the stop on a half-line** (QED3.tex 31a47c5
eq:interacting-complement-constants l.19052–19062, the conditions `ϖ_0 ≤ 1/4` and
`8 N_* t_2 ≤ t_x` of eq:interacting-jet-conditions l.19073–19077, the condition
`λ_L ≤ κ̄_1^s` of thm:interacting-reference-error l.19335–19337, and their proof in
prop:interacting-positive-threshold l.19548–19587): for `L > 1`, `0 < ε ≤ 1/4`, `h > 0`, `m`,
`r`, `p₀ ≥ 2`, `p ≥ p₀`, `C₀ ≥ 1`, `N ≥ 1`, `C_β > 0`, `𝐃 > 0` and `0 ≤ s ≤ 1` there is `V ≥ 1`
such that for every `v ≥ V`, every `0 ≤ ℓ < L M v^r` (`M = L^m`), every mesh `a ∈ {h/L, h/L²}`
and every charge `e > 0` with `e^{-v} = e √a`, with `e_* = e^{-v}`,
`t_x = e_*^{3ε}/(1 + √h C_β)` and the print's `t_2 = e min{N^{-1/2}, C_β⁻¹, (2√(N 𝐃))⁻¹}`:
`0 < t_2`, `8 N t_2 ≤ t_x`, `N t_2² ≤ e²` and `4 N 𝐃 t_2² ≤ e²`; and for every `p_* ≥ v^p`,
with `ϖ_0 = 18 ℓ³ e^{-v^{p₀}/2} + 6 ℓ³ e^{-(p_*-1)²/(2C₀²)}`: `ϖ_0 ≤ 1/4` and
`λ_L = ((√ϖ_0 e^{𝐃/2})^{1/3} (2 + e^{𝐃/2})^{2/3})^{1/N} 5 (2 N (t_x/4)/t_2)⁴ ≤ κ̄_1^s` with
`κ̄_1 = 6 e_*^{1/4-9ε}`. BINDER ORDER: the constants; `V`; `v`; `ℓ`; `a`; `e`; `p_*`. Proof:
`exists_halfLine_tTwo_conditions`; `exists_halfLine_varpiZero_le` at `B = 51N/2` and the
constant of `complementJetBound_le_exp_neg_div_four`, with `two_mul_div_tTwo_le_mul_exp`; then
`λ_L ≤ e^{-v/4} ≤ κ̄_1^s` (`rpow_quarter_le_six_mul_rpow_rpow`). -/
theorem exists_halfLine_complementConditions {L : ℕ} (hL : 1 < L) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (m r : ℕ) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) {ps : ℝ}
    (hps : (p₀ : ℝ) ≤ ps) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {N : ℕ} (hN : 1 ≤ N) {Cβ : ℝ}
    (hCβ : 0 < Cβ) {D : ℝ} (hD : 0 < D) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < L * (L : ℝ) ^ m * v ^ r →
      ∀ a : ℝ, (a = h / L ∨ a = h / L ^ 2) → ∀ e : ℝ, 0 < e → Real.exp (-v) = e * √a →
      (0 < e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹) ∧
        8 * (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ≤
          Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) ∧
        (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2 ∧
        4 * (N : ℝ) * D * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2) ∧
      ∀ pt : ℝ, v ^ ps ≤ pt →
        18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) +
            6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 ∧
        ((√(18 * ℓ ^ 3 * Real.exp (-v ^ p₀ / 2) +
            6 * ℓ ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2)) ^
              (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^ (1 / N : ℝ) * 5 *
          (2 * N * (Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) / 4) /
            (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹))) ^ 4 ≤
          (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hND : 0 < √(N * D) := Real.sqrt_pos.2 (mul_pos hN0 hD)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min (inv_pos.2 hsN) (lt_min (inv_pos.2 hCβ) (inv_pos.2 (mul_pos two_pos hND)))
  have hCZ : 0 < (N : ℝ) * √h / (2 * c₂) := by positivity
  obtain ⟨V₁, -, H₁⟩ := exists_halfLine_tTwo_conditions hL hε4 hh hN hCβ hD
  obtain ⟨V₂, hV₂, H₂⟩ := exists_halfLine_varpiZero_le L m r hp₀ hps hC₀ (51 * N / 2)
    (6 * N * Real.log (5 * ((N : ℝ) * √h / (2 * c₂)) ^ 4) +
      6 * Real.log (2 + Real.exp (D / 2)) + D)
  refine ⟨max V₁ V₂, le_max_of_le_right (by linarith), ?_⟩
  intro v hv ℓ hℓ0 hℓ a ha e he hq
  have hv1 : V₁ ≤ v := (le_max_left _ _).trans hv
  have hv2 : V₂ ≤ v := (le_max_right _ _).trans hv
  have hv0 : 0 ≤ v := by linarith
  have hq1 : Real.exp (-v) ≤ 1 :=
    (Real.exp_le_exp.2 (by linarith : -v ≤ 0)).trans_eq Real.exp_zero
  have hah : a ≤ h := by
    rcases ha with ha | ha
    · rw [ha]
      exact div_le_self (by linarith) hL1
    · rw [ha]
      exact div_le_self (by linarith) (one_le_pow₀ hL1)
  have h4 : Real.exp (-v) ^ (1 / 4 : ℝ) = Real.exp (-(v / 4)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  refine ⟨H₁ v hv1 a ha e he hq, fun pt hpt ↦ ⟨(H₂ v hv2 ℓ hℓ0 hℓ pt hpt).1, ?_⟩⟩
  rw [← hc₂]
  have hZ := two_mul_div_tTwo_le_mul_exp N hh hCβ.le hε.le hc₂0 hah he hv0 hq
  have hZ0 : 0 ≤ 2 * N * (Real.exp (-v) ^ (3 * ε) / (1 + √h * Cβ) / 4) / (e * c₂) := by
    positivity
  exact ((complementJetBound_le_exp_neg_div_four hN hCZ (H₂ v hv2 ℓ hℓ0 hℓ pt hpt).2 hZ0
    hZ).trans_eq h4.symm).trans
      (rpow_quarter_le_six_mul_rpow_rpow (Real.exp_pos _) hq1 hε.le hs0 hs1)

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_halfLine_complementConditions` and in `exists_chargeCeiling_referenceStop_scales`; the
stop facts are discharged, the closed conditions on the constants stay hypotheses.
**The complement conditions at the reference stop, below one charge ceiling** (QED3.tex 31a47c5
prop:interacting-positive-threshold l.19458–19469, proof l.19481–19598, with
eq:interacting-complement-constants l.19052–19062, eq:interacting-jet-conditions
l.19073–19077 and thm:interacting-reference-error l.19335–19337): for `L > 1`, `0 < ε ≤ 1/4`,
`h > 0`, `m`, `r ≥ 1`, `p₀ ≥ 2`, `p ≥ p₀`, `C₀ ≥ 1`, `N ≥ 1`, `C_β > 0`, `𝐃 > 0` and
`0 ≤ s ≤ 1`, there is ONE ceiling `e₀ > 0` such that for every charge `0 < e ≤ e₀`, with
`v_K = -log(e√h)`, every reference side `T + 1 = m + i_0`, every cutoff level `K ≥ 3` and every
mesh `η` with `η L^K = h`, at the stop `k_* = stopLevel L m r T K v_K` (`v_* = v̂_{K-k_*}`,
`e_* = e^{-v_*}`, `ℓ_* = L (L^m K'_{k_*})`): the print's `t_2` satisfies `0 < t_2`,
`8 N t_2 ≤ t_x`, `N t_2² ≤ e²` and `4 N 𝐃 t_2² ≤ e²`; and for every `p_* ≥ v_*^p`,
`ϖ_0 ≤ 1/4` and `λ_L ≤ κ̄_1^s`, in the token forms of `exists_halfLine_complementConditions`.
BINDER ORDER: the constants; `e₀`; `e`; `v_K`; `T`, `K`; `η`; `p_*`. The ceiling is chosen before
the charge, the side, the cutoff and the mesh. Proof: the half-line of
`exists_halfLine_complementConditions`, then `exists_chargeCeiling_referenceStop_scales` on it. -/
theorem exists_chargeCeiling_complementConditions_referenceStop {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (m : ℕ) {r p₀ : ℕ} (hr : 1 ≤ r)
    (hp₀ : 2 ≤ p₀) {ps : ℝ} (hps : (p₀ : ℝ) ≤ ps) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {N : ℕ}
    (hN : 1 ≤ N) {Cβ : ℝ} (hCβ : 0 < Cβ) {D : ℝ} (hD : 0 < D) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K → ∀ η : ℝ,
      η * ((L ^ K : ℕ) : ℝ) = h →
      (0 < e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹) ∧
        8 * (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ≤
          Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (3 * ε) /
            (1 + √h * Cβ) ∧
        (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2 ∧
        4 * (N : ℝ) * D * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ^ 2 ≤ e ^ 2) ∧
      ∀ pt : ℝ, depthLogCharge L vK (K - stopLevel L m r T K vK) ^ ps ≤ pt →
        18 * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK) ^ p₀ / 2) +
          6 * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 ∧
        ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK) ^ p₀ / 2) +
          6 * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2)) ^ (1 / 3 : ℝ) *
          (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^ (1 / N : ℝ) * 5 *
          (2 * N * (Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (3 * ε) /
            (1 + √h * Cβ) / 4) / (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹))) ^ 4 ≤
          (6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^
            (1 / 4 - 9 * ε)) ^ s := by
  obtain ⟨V, -, HV⟩ := exists_halfLine_complementConditions hL hε hε4 hh m r hp₀ hps hC₀ hN hCβ
    hD hs0 hs1
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_referenceStop_scales hL hh m hr V
  refine ⟨e₀, he₀, fun e he hle vK hvK T K hT hK η hη ↦ ?_⟩
  obtain ⟨-, ha, hq, hV, -, hℓ, -⟩ := H e he hle vK hvK T K hT hK η hη
  exact HV _ hV _ (Nat.cast_nonneg _) hℓ _ ha e he hq

/-- **Witness of `exists_chargeCeiling_complementConditions_referenceStop` at a displayed datum**
(QED3.tex 31a47c5 l.19481–19598): for every admissible choice of the constants, below the
ceiling `e₀` of the statement there are a charge `e` and a reference side `T`
(`exists_referenceStopDatum`) such that with `K = 3` and `η = h/L³` all hypotheses of the
statement hold together; at that datum `8 N t_2 ≤ t_x` and, at `p_* = v_*^p`, `ϖ_0 ≤ 1/4`.
SAID FIRST, what it does not show: any value of the constants; the other conclusions
(`0 < t_2`, `N t_2² ≤ e²`, `4 N 𝐃 t_2² ≤ e²`, `λ_L ≤ κ̄_1^s`) are not displayed at the datum,
although they hold there by the same application. -/
theorem exists_chargeCeiling_complementConditions_referenceStop_witness {L : ℕ} (hL : 1 < L)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (m : ℕ) {r p₀ : ℕ}
    (hr : 1 ≤ r) (hp₀ : 2 ≤ p₀) {ps : ℝ} (hps : (p₀ : ℝ) ≤ ps) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {N : ℕ} (hN : 1 ≤ N) {Cβ : ℝ} (hCβ : 0 < Cβ) {D : ℝ} (hD : 0 < D) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ,
      T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 ∧
      h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h ∧
      8 * (N : ℝ) * (e * min (√(N : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(N * D))⁻¹)) ≤
        Real.exp (-depthLogCharge L (-Real.log (e * √h))
          (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (3 * ε) / (1 + √h * Cβ) ∧
      18 * ((L * (L ^ m * chamberFlowSide L m T 3 (stopLevel L m r T 3 (-Real.log (e * √h)))) :
          ℕ) : ℝ) ^ 3 * Real.exp (-depthLogCharge L (-Real.log (e * √h))
            (3 - stopLevel L m r T 3 (-Real.log (e * √h))) ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T 3 (stopLevel L m r T 3 (-Real.log (e * √h)))) :
          ℕ) : ℝ) ^ 3 * Real.exp (-(depthLogCharge L (-Real.log (e * √h))
            (3 - stopLevel L m r T 3 (-Real.log (e * √h))) ^ ps - 1) ^ 2 / (2 * C₀ ^ 2)) ≤
          1 / 4 := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_complementConditions_referenceStop hL hε hε4 hh m
    hr hp₀ hps hC₀ hN hCβ hD hs0 hs1
  obtain ⟨e, he, hle, T, hT⟩ := exists_referenceStopDatum hL hh m hr he₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hη : h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h := by
    rw [Nat.cast_pow]
    exact div_mul_cancel₀ h (pow_ne_zero 3 hL0.ne')
  obtain ⟨⟨-, h8, -, -⟩, hpt⟩ := H e he hle _ rfl T 3 hT le_rfl (h / (L : ℝ) ^ 3) hη
  exact ⟨e₀, he₀, e, he, hle, T, hT, hη, h8, (hpt _ le_rfl).1⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_referenceStop_scales'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceStop_scales

/-- info:
'AbelianGauge.rpow_quarter_le_six_mul_rpow_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.rpow_quarter_le_six_mul_rpow_rpow

/-- info:
'AbelianGauge.complementJetBound_le_exp_neg_div_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.complementJetBound_le_exp_neg_div_four

/-- info:
'AbelianGauge.two_mul_div_tTwo_le_mul_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.two_mul_div_tTwo_le_mul_exp

/-- info:
'AbelianGauge.exists_halfLine_tTwo_conditions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_tTwo_conditions

/-- info:
'AbelianGauge.exists_halfLine_varpiZero_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_varpiZero_le

/-- info:
'AbelianGauge.exists_halfLine_complementConditions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_complementConditions

/-- info:
'AbelianGauge.exists_chargeCeiling_complementConditions_referenceStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_complementConditions_referenceStop

/-- info:
'AbelianGauge.exists_chargeCeiling_complementConditions_referenceStop_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_complementConditions_referenceStop_witness
