/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Suprema and infima commute with `ENNReal` powers

`(⨆ i, f i) ^ r = ⨆ i, f i ^ r` and `(⨅ i, f i) ^ r = ⨅ i, f i ^ r` for `r > 0`, and for `r ≥ 0`
over a nonempty index (both sides are `1` at `r = 0`).

## Provenance

Staged verbatim from Mathlib PR #44849 (Weiyi Wang, Apache 2.0; merged 2026-10-17, after the pin
`d13f23b7`), where these lemmas are added to `Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean`.
Delete this file at a pin that contains them.
-/

@[expose] public section

namespace ENNReal

lemma iSup_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : 0 < r) (f : ι → ℝ≥0∞) :
    (⨆ i, f i) ^ r = ⨆ i, f i ^ r :=
  (orderIsoRpow r hr).map_iSup f

lemma iSup_rpow_of_nonneg {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r) (f : ι → ℝ≥0∞) :
    (⨆ i, f i) ^ r = ⨆ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact iSup_rpow_of_pos hr f

lemma iInf_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : 0 < r) (f : ι → ℝ≥0∞) :
    (⨅ i, f i) ^ r = ⨅ i, f i ^ r :=
  (orderIsoRpow r hr).map_iInf f

lemma iInf_rpow_of_nonneg {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r) (f : ι → ℝ≥0∞) :
    (⨅ i, f i) ^ r = ⨅ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact iInf_rpow_of_pos hr f

end ENNReal
