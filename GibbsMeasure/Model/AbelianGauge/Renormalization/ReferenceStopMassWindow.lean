/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopComplementConditions

/-!
# The mass window at the reference stop

QED3.tex 31a47c5 eq:rgfl-reference-stop (l.13484–13491): on the reference torus
`R^* = R_top/L` the stop has `k_*(R^*) ∈ {K-1, K-2}` and the mass window `L^{-3} < μ_* ≤ L^{-1}`
(l.13489), for the mass `μ_j = m̄ a_j` of eq:rgfl-physical-scales (l.13338–13342). The carrier's
`stopLevel_scales_of_three_le` gives `L^{-3} < μ_* ≤ 1` on both tori; this file gives the upper
bound `μ_* ≤ L^{-1}` of the reference torus beside it, with the lower bound, at the data level, at
the reference stop and below one ceiling on the charge.

* `inv_pow_three_lt_pow_mul_depthMass_and_le_inv`: the window one or two levels below the cutoff.
* `inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv`: the window at the reference stop.
* `exists_chargeCeiling_referenceStop_massWindow`: the same below one charge ceiling.
* `exists_chargeCeiling_referenceStop_massWindow_witness`: its hypotheses together at a
  displayed datum.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13403–13431, l.13456–13462, l.13484–13491.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The mass window one or two levels below the cutoff** (QED3.tex 31a47c5
eq:rgfl-physical-scales l.13338–13342, `μ_j = m̄ a_j`, and eq:rgfl-reference-stop l.13489): for
`L > 1`, `m̄ > 0` and levels `k`, `K` with `K = k + 1` or `K = k + 2`, the mass
`μ_k = L^k μ̂_K` satisfies `L^{-3} < μ_k ≤ L^{-1}`. Proof: `L^k μ̂_K = μ̂_{K-k}`, and
`L^{-(s+1)} < μ̂_s ≤ L^{-s}` (`depthMass_bounds`, from `m̄ h ∈ (L^{-1}, 1]`). -/
theorem inv_pow_three_lt_pow_mul_depthMass_and_le_inv {L : ℕ} (hL : 1 < L) {mbar : ℝ}
    (hm : 0 < mbar) {k K : ℕ} (hk : K = k + 1 ∨ K = k + 2) :
    (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ k * depthMass L mbar K ∧
      (L : ℝ) ^ k * depthMass L mbar K ≤ (L : ℝ)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hLi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  have hmass : ∀ s : ℕ, K = k + s → (L : ℝ) ^ k * depthMass L mbar K = depthMass L mbar s := by
    intro s hs
    simp only [depthMass]
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    omega
  have key : ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      (L : ℝ)⁻¹ ^ 3 < depthMass L mbar s ∧ depthMass L mbar s ≤ (L : ℝ)⁻¹ := by
    intro s hs1 hs2
    have hb := depthMass_bounds hL hm s
    exact ⟨(pow_le_pow_of_le_one hLi0 hLi1 (by omega : s + 1 ≤ 3)).trans_lt hb.1,
      hb.2.trans ((pow_le_pow_of_le_one hLi0 hLi1 hs1).trans_eq (pow_one _))⟩
  rcases hk with hk | hk
  · rw [hmass 1 hk]
    exact key 1 le_rfl (by norm_num)
  · rw [hmass 2 hk]
    exact key 2 (by norm_num) le_rfl

/-- **The mass window at the stop of the reference torus** (QED3.tex 31a47c5
eq:rgfl-reference-stop l.13484–13491, `L^{-3} < μ_* ≤ L^{-1}` on `R^*`): on the reference side
`T + 1 = m + i_0` (`R^* = R_top/L`), under the scale condition for `v ≥ v_K > 0`, at every cutoff
level `K ≥ 3` (l.13456–13462) and every `m̄ > 0`, the mass `μ_* = L^{k_*} μ̂_K` at the stop
`k_* = stopLevel L m r T K v_K` satisfies `L^{-3} < μ_* ≤ L^{-1}`. The lower bound is also in
`stopLevel_scales_of_three_le` (both tori); the upper bound `L^{-1}` is that of `R^*`, where the
stop depth is `1` or `2` (on `R_top` it may be `0`). Proof: `stopDepth_lt_of_three_le`,
`stopLevel_eq`, `stopDepth_reference`, `inv_pow_three_lt_pow_mul_depthMass_and_le_inv`. -/
theorem inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv {L m r T K : ℕ} {vK mbar : ℝ}
    (hL : 1 < L) (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : T + 1 = m + depthSizeExp L r vK 0) (hK : 3 ≤ K) (hm : 0 < mbar) :
    (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ∧
      (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ≤ (L : ℝ)⁻¹ := by
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have hs := stopDepth_lt_of_three_le hL hvK hscale (Or.inr hT) hK
  have hk := (stopLevel_eq hL hvK hscale h0 hs).1
  have hs12 := (stopDepth_reference hL hvK hscale hT).1
  refine inv_pow_three_lt_pow_mul_depthMass_and_le_inv hL hm ?_
  rcases hs12 with h1 | h1 <;> omega

/-- **The mass window at the reference stop, below one charge ceiling** (QED3.tex 31a47c5
eq:rgfl-reference-stop l.13484–13491 with prop:rgfl-scales l.13403–13431): for `L > 1`, `h > 0`,
every block exponent `m` and every `r ≥ 1` there is ONE ceiling `e₀ > 0` such that for every
charge `0 < e ≤ e₀`, with `v_K = -log(e√h)`, every reference side `T + 1 = m + i_0`, every cutoff
level `K ≥ 3` and every `m̄ > 0`, the mass `μ_* = L^{k_*} μ̂_K` at the stop
`k_* = stopLevel L m r T K v_K` satisfies `L^{-3} < μ_* ≤ L^{-1}`. BINDER ORDER: `m`, `r`; `e₀`;
`e`; `v_K`; `T`, `K`; `m̄`. Proof: `exists_chargeCeiling_referenceStop_scales`
(`k_* ∈ {K-1, K-2}`, read at the mesh `h/L^K`) and
`inv_pow_three_lt_pow_mul_depthMass_and_le_inv`. -/
theorem exists_chargeCeiling_referenceStop_massWindow {L : ℕ} (hL : 1 < L) {h : ℝ}
    (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K → ∀ mbar : ℝ, 0 < mbar →
      (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ∧
        (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ≤ (L : ℝ)⁻¹ := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_referenceStop_scales hL hh m hr 0
  refine ⟨e₀, he₀, fun e he hle vK hvK T K hT hK mbar hm ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hη : h / (L : ℝ) ^ K * ((L ^ K : ℕ) : ℝ) = h := by
    rw [Nat.cast_pow]
    exact div_mul_cancel₀ h (pow_ne_zero K hL0.ne')
  obtain ⟨hk, -⟩ := H e he hle vK hvK T K hT hK _ hη
  refine inv_pow_three_lt_pow_mul_depthMass_and_le_inv hL hm ?_
  rcases hk with hk | hk <;> omega

/-- **Witness of `exists_chargeCeiling_referenceStop_massWindow` at a displayed datum**
(QED3.tex 31a47c5 l.13484–13491): below the ceiling `e₀` of the statement there are a charge `e`
and a reference side `T` (`exists_referenceStopDatum`) such that with `K = 3` and `m̄ = 1` all
hypotheses of the statement hold together, and there `L^{-3} < μ_* ≤ L^{-1}`. -/
theorem exists_chargeCeiling_referenceStop_massWindow_witness {L : ℕ} (hL : 1 < L) {h : ℝ}
    (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ,
      T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 ∧
      (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ stopLevel L m r T 3 (-Real.log (e * √h)) * depthMass L 1 3 ∧
      (L : ℝ) ^ stopLevel L m r T 3 (-Real.log (e * √h)) * depthMass L 1 3 ≤ (L : ℝ)⁻¹ := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_referenceStop_massWindow hL hh m hr
  obtain ⟨e, he, hle, T, hT⟩ := exists_referenceStopDatum hL hh m hr he₀
  exact ⟨e₀, he₀, e, he, hle, T, hT, H e he hle _ rfl T 3 hT le_rfl 1 one_pos⟩

end AbelianGauge

/-- info:
'AbelianGauge.inv_pow_three_lt_pow_mul_depthMass_and_le_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_pow_three_lt_pow_mul_depthMass_and_le_inv

/-- info:
'AbelianGauge.inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv

/-- info:
'AbelianGauge.exists_chargeCeiling_referenceStop_massWindow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceStop_massWindow

/-- info:
'AbelianGauge.exists_chargeCeiling_referenceStop_massWindow_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceStop_massWindow_witness
