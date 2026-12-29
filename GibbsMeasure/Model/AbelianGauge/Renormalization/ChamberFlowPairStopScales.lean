/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges

/-!
# The stop scales of the flow at its stop level

QED3.tex 31a47c5 prop:rgfl-scales (l.13403–13431) at the stop, eq:rgfl-terminal-scales
(l.13424–13428): on a torus of side `R = h L^T ≤ R_top` and at every cutoff level `K > s_*`, the
stop `k_*` has `ℓ_* = M r_*`, `M v_*^r ≤ ℓ_* < L M v_*^r` and `μ_*⁻¹ < L ℓ_*`, and its physical
quantities do not depend on the cutoff (l.13407–13408). `StoppingScale` states the scales at the
stop depth `s_*`; this file states them at the stop level `k_* = stopLevel L m r T K v_K`, in the
objects of the stop statements: the unit side `L (L^m K'_{k_*})` (`chamberFlowSide`), the
log-charge `v̂_{K-k_*}` (`depthLogCharge`) and the mass `L^{k_*} μ̂_K` (`depthMass`).

* `stopLevel_scales`: the depth of the stop, the side and the mass at the stop are those of the
  depth `s_*` (none depends on `K`), and the two scale estimates;
* `stopLevel_scales_of_three_le`: the same on the two tori of the family (`R_top`, `T = m + i_0`,
  and `R^* = R_top/L`, `T + 1 = m + i_0`) at every cutoff with `K ≥ 3` (l.13456–13462), with
  their scale data (`𝔫_0 ≤ 0`, `s_* < K`, `k_* ≥ 1`) and the mass window `L^{-3} < μ_* ≤ 1`
  (eq:rgfl-reference-stop, l.13484–13491).

## References

* QED3.tex 31a47c5: l.13383–13386, l.13403–13431, l.13433–13476, l.13484–13491.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The stop scales at the stop level** (QED3.tex 31a47c5 eq:rgfl-terminal-scales
l.13424–13428, prop:rgfl-scales l.13403–13431): on a side `R = h L^T` with `𝔫_0 ≤ 0`, under the
scale condition, `v_K ≥ 1` and `v_K^r > 31 L + 16`, for every cutoff level `K > s_*` and every
`m̄ > 0`, at the stop `k_* = stopLevel L m r T K v_K`: the stop depth `K - k_*` is `s_*`, the unit
side `L (L^m K'_{k_*})` is `L^{T+s_*}` and the mass `L^{k_*} μ̂_K` is `μ̂_{s_*}`, so that none of
the three depends on `K`; and `M v_*^r ≤ ℓ_* < L M v_*^r`, `μ_*⁻¹ < L ℓ_*`, with `M = L^m`,
`v_* = v̂_{K-k_*}`, `ℓ_*` the unit side and `μ_*` the mass. -/
theorem stopLevel_scales {L m r T K : ℕ} {vK mbar : ℝ} (hL : 1 < L) (hvK : 1 ≤ vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) (hm : 0 < mbar) :
    K - stopLevel L m r T K vK = stopDepth L m r T vK ∧
      L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) =
        L ^ (T + stopDepth L m r T vK) ∧
      (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K =
        depthMass L mbar (stopDepth L m r T vK) ∧
      (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ≤
        ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ∧
      ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) <
        L * (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ∧
      ((L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K)⁻¹ <
        L * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) := by
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hk := (stopLevel_eq hL hvK0 hscale hT hK).1
  have hside := stopSide_eq hL hvK0 hscale hT
  have hi2 := two_le_depthSizeExp hL hvK0.le h31 (stopDepth L m r T vK)
  have hKs : K - stopLevel L m r T K vK = stopDepth L m r T vK := by omega
  have hN : L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) =
      L ^ (T + stopDepth L m r T vK) := by
    simp only [chamberFlowSide]
    rw [hKs, ← pow_add, ← pow_succ']
    congr 1
    omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hmass : (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K =
      depthMass L mbar (stopDepth L m r T vK) := by
    simp only [depthMass]
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    omega
  have hNc : ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) =
      (L : ℝ) ^ (T + stopDepth L m r T vK) := by
    rw [hN, Nat.cast_pow]
  have hb := stopSide_bounds hL hvK hscale hT
  refine ⟨hKs, hN, hmass, ?_, ?_, ?_⟩
  · rw [hKs, hNc]
    exact hb.1
  · rw [hKs, hNc]
    exact hb.2
  · rw [hmass, hNc]
    exact inv_depthMass_lt hL hm T _

/-- **The stop scales on the two tori of the family** (QED3.tex 31a47c5 eq:rgfl-reference-sides
l.13383–13386, prop:rgfl-scales l.13403–13431, eq:rgfl-reference-stop l.13484–13491): on the top
side (`T = m + i_0`, `R_top = h M r_K`) and on the reference side (`T + 1 = m + i_0`,
`R^* = R_top/L`), under the scale condition, `v_K ≥ 1` and `v_K^r > 31 L + 16`, at every cutoff
level `K ≥ 3` (l.13456–13462) and every `m̄ > 0`: the scale data `𝔫_0 ≤ 0`, `s_* < K` and
`k_* ≥ 1`, the conclusion of `stopLevel_scales`, and the mass window `L^{-3} < μ_* ≤ 1` for the
mass `μ_* = L^{k_*} μ̂_K` at the stop (the lower bound is the print's `μ_- = L^{-3}`,
l.21046–21052; the stop depth is at most `2` on both tori). -/
theorem stopLevel_scales_of_three_le {L m r T K : ℕ} {vK mbar : ℝ} (hL : 1 < L)
    (hvK : 1 ≤ vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r)
    (hT : T = m + depthSizeExp L r vK 0 ∨ T + 1 = m + depthSizeExp L r vK 0) (hK : 3 ≤ K)
    (hm : 0 < mbar) :
    depthSizeIndex L m r T vK 0 ≤ 0 ∧ stopDepth L m r T vK < K ∧ 1 ≤ stopLevel L m r T K vK ∧
      (K - stopLevel L m r T K vK = stopDepth L m r T vK ∧
        L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) =
          L ^ (T + stopDepth L m r T vK) ∧
        (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K =
          depthMass L mbar (stopDepth L m r T vK) ∧
        (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ≤
          ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) ∧
        ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ) <
          L * (L : ℝ) ^ m * depthLogCharge L vK (K - stopLevel L m r T K vK) ^ r ∧
        ((L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K)⁻¹ <
          L * ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m r T K vK)) : ℕ) : ℝ)) ∧
      (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ∧
      (L : ℝ) ^ stopLevel L m r T K vK * depthMass L mbar K ≤ 1 := by
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by
    rcases hT with hT | hT <;>
    · simp only [depthSizeIndex]
      push_cast
      omega
  have hs := stopDepth_lt_of_three_le hL hvK0 hscale hT hK
  have hs2 : stopDepth L m r T vK ≤ 2 := by
    rcases hT with hT | hT
    · rcases stopDepth_top hL hvK0 hscale hT with h | h <;> omega
    · rcases (stopDepth_reference hL hvK0 hscale hT).1 with h | h <;> omega
  have A := stopLevel_scales hL hvK hscale h31 h0 hs hm
  have hmb := depthMass_bounds hL hm (stopDepth L m r T vK)
  have hLi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg L)
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  refine ⟨h0, hs, (stopLevel_eq hL hvK0 hscale h0 hs).2, A, ?_, ?_⟩
  · rw [A.2.2.1]
    exact (pow_le_pow_of_le_one hLi0 hLi1 (by omega : stopDepth L m r T vK + 1 ≤ 3)).trans_lt
      hmb.1
  · rw [A.2.2.1]
    exact depthMass_le_one hL hm _

end AbelianGauge
