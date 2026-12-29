/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels

/-!
# The sides of the flow on two tori

The block side of level `j` on the torus of side `R = h L^T` is
`chamberFlowSide L m T K j = L^{T+(K-j)-m-1}` (QED3.tex 31a47c5 l.13395–13399), a power of `L`
with a truncated exponent. The step comparison reads it on two tori, the top torus and the
reference torus `R_top/L` (l.13504). This file compares the sides on two tori `T₂ ≤ T₁`:

* `chamberFlowSide_dvd_chamberFlowSide`: the side on the smaller torus divides the side on the
  larger one at every level, with no hypothesis; so do the cube counts `L^m K'_j` and the block
  counts `L K'_j` (`mul_chamberFlowSide_dvd_mul_chamberFlowSide`);
* `chamberFlowSide_succ_eq_mul_iff`: for `1 < L` the side at `T + 1` is `L` times the side at `T`
  exactly when `m + 1 ≤ T + (K - j)`; at the other levels both sides are `1`
  (`chamberFlowSide_succ_eq_one_of_le`), and `chamberFlowSide_succ_ne_mul_witness` displays the
  failing case at `(L, m, T, K, j) = (3, 0, 0, 0, 0)`.

So a sequence of families indexed by the smaller torus's sides is typed from the larger torus's
sides by a divisibility at every level; an equation `K'_j(T + 1) = L K'_j(T)` holds only below a
level that depends on `T`.
-/

@[expose] public section

namespace AbelianGauge

/-- **The side on the smaller torus divides the side on the larger one** (QED3.tex 31a47c5
l.13395–13399, l.13504): for `T₂ ≤ T₁`, `K'_j(T₂) ∣ K'_j(T₁)` at every level `j`, the exponent
`T + (K - j) - m - 1` being monotone in `T`. -/
theorem chamberFlowSide_dvd_chamberFlowSide (L m K j : ℕ) {T₂ T₁ : ℕ} (hT : T₂ ≤ T₁) :
    chamberFlowSide L m T₂ K j ∣ chamberFlowSide L m T₁ K j := by
  unfold chamberFlowSide
  exact pow_dvd_pow L (by omega)

/-- **The cube and block counts on the smaller torus divide those on the larger one**:
`a K'_j(T₂) ∣ a K'_j(T₁)` for `T₂ ≤ T₁`, e.g. the `M`-cube count `a = L^m` and the block count
`a = L` with which the families of level `j` are typed. -/
theorem mul_chamberFlowSide_dvd_mul_chamberFlowSide (a L m K j : ℕ) {T₂ T₁ : ℕ}
    (hT : T₂ ≤ T₁) : a * chamberFlowSide L m T₂ K j ∣ a * chamberFlowSide L m T₁ K j :=
  mul_dvd_mul_left a (chamberFlowSide_dvd_chamberFlowSide L m K j hT)

/-- **The side at `T + 1` is `L` times the side at `T` exactly when `m + 1 ≤ T + (K - j)`**
(for `1 < L`): then the exponent grows by one; otherwise both exponents are truncated to `0`. -/
theorem chamberFlowSide_succ_eq_mul_iff {L : ℕ} (hL : 1 < L) (m T K j : ℕ) :
    chamberFlowSide L m (T + 1) K j = L * chamberFlowSide L m T K j ↔ m + 1 ≤ T + (K - j) := by
  unfold chamberFlowSide
  constructor
  · intro h
    by_contra hlt
    rw [show T + 1 + (K - j) - m - 1 = 0 by omega, show T + (K - j) - m - 1 = 0 by omega,
      pow_zero, mul_one] at h
    omega
  · intro h
    rw [← pow_succ']
    congr 1
    omega

/-- **At the levels with `T + (K - j) ≤ m` both sides are `1`.** -/
theorem chamberFlowSide_succ_eq_one_of_le {L m T K j : ℕ} (h : T + (K - j) ≤ m) :
    chamberFlowSide L m (T + 1) K j = 1 ∧ chamberFlowSide L m T K j = 1 := by
  unfold chamberFlowSide
  refine ⟨?_, ?_⟩
  · rw [show T + 1 + (K - j) - m - 1 = 0 by omega, pow_zero]
  · rw [show T + (K - j) - m - 1 = 0 by omega, pow_zero]

/-- **Witness: the equation fails** at `(L, m, T, K, j) = (3, 0, 0, 0, 0)`: the side at `T + 1`
is `1`, not `3` times the side at `T`. -/
theorem chamberFlowSide_succ_ne_mul_witness :
    chamberFlowSide 3 0 (0 + 1) 0 0 ≠ 3 * chamberFlowSide 3 0 0 0 0 := by
  decide

end AbelianGauge
