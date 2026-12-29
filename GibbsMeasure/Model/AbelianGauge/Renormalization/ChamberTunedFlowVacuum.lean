/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepScalars

/-!
# A nonzero output of the tuned flow: its vacuum trajectory

What this does NOT show: that an activity `Φ_j(m, E)`, the correction `E^*`, a tuned mass or the
tuned vacuum `ε_0^v` itself is nonzero; it shows that the vacuum trajectory of the tuned flow is
not the zero sequence.

The tuned vacuum of thm:rgfl-terminal-zero-pair (QED3.tex 31a47c5 eq:rgfl-backward-vacuum
l.13660–13666) solves `ε_{j+1}^v = L³ (ε_j^v + ε_v(E_j) + δε_j⁰)` (l.12722, l.12733), and at the
first level the incoming activity is zero (`E_0 = 0`, l.13671–13672), so the first source is the box
vacuum shift alone: `ε_1^v - L³ ε_0^v = L³ δε_0⁰`, with `δε_0⁰ > 0` (eq:rgcov-box-vacuum; the
print's `0 ≤ ε^{v,+} - L³ ε^v` of l.12740–12741, here strict).

* `tunedFlowVacuum_one_sub_mul_eq`: `ε_1^v - L³ ε_0^v = L³ s_0` for every source sequence;
* `chamberTunedFlowVacuum_one_sub_pos`: at the data of `chamberTunedFlowPair` with an odd
  `L ≥ 3`, a stop `t ≥ 1` and a positive charge index at the cutoff, the vacuum `ε_0^v` of the pair
  is the start of the vacuum trajectory, and `ε_1^v - L³ ε_0^v = L³ δε_0⁰ > 0`;
* `chamberTunedFlowVacuum_ne_zero`: hence `ε_0^v ≠ 0` or `ε_1^v ≠ 0`.

No window estimate and no level statement is used: the identity holds for the truncated step maps
`chamberFlowStep` as defined.

## References

* QED3.tex (31a47c5): §RGNL thm:rgnl-current-step; §RGFL thm:rgfl-terminal-zero-pair; §CV
  eq:rgcov-box-vacuum.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-- **The first vacuum increment of a terminal-zero vacuum trajectory** (QED3.tex 31a47c5
eq:rgfl-backward-vacuum l.13660–13666, with the scalar recursion `ε_{j+1}^v = L³(ε_j^v + s_j)`):
for a stop `t ≥ 1`, `ε_1^v - L³ ε_0^v = L³ s_0`. -/
theorem tunedFlowVacuum_one_sub_mul_eq {t : ℕ} (ht : 0 < t) {L : ℝ} (hL : L ≠ 0)
    (source : ℕ → ℝ) :
    tunedFlowVacuum t L source 1 - L ^ 3 * tunedFlowVacuum t L source 0 = L ^ 3 * source 0 := by
  have h := tunedFlowVacuum_succ hL source ht
  rw [zero_add] at h
  rw [h]
  ring

section Pair

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  (ρ : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
  (mbar p0 : ℝ) [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (r : ℕ)

/-- What this does NOT show: an activity, a mass or `ε_0^v` itself nonzero.

**The vacuum trajectory of the tuned flow moves at the first level** (QED3.tex 31a47c5
eq:rgfl-backward-vacuum l.13660–13666, the scalar recursion of thm:rgnl-current-step l.12722 and
its level-zero form l.12733, `E_0 = 0` l.13671–13672, the box vacuum shift eq:rgcov-box-vacuum):
at the data of `chamberTunedFlowPair` (top side `L^T`, cutoff level `K`, `v_K`, `ε`, `α`, `κ`, the
step data, `m̄`, `p₀`, `r`), with an odd `L ≥ 3`, a stop `t = k_* ≥ 1` and a positive charge index
`v̂_K > 0` at the cutoff (so the level-zero box radius `v̂_K^{p₀}` is positive), the vacuum of the
pair is `ε_0^v` of the trajectory `ε_j^v` (`tunedFlowVacuum` with the sources
`ε_v(E_j) + δε_j⁰` along the tuned activities), and
`ε_1^v - L³ ε_0^v = L³ δε_0⁰ > 0` with `δε_0⁰ = sliceBoxEnergy … v̂_K^{p₀}`. -/
theorem chamberTunedFlowVacuum_one_sub_pos (hL : Odd L) (hL3 : 3 ≤ L)
    (ht : 0 < stopLevel L m r T K vK) (hv : 0 < depthLogCharge L vK K) :
    let t := stopLevel L m r T K vK
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κ) (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0)
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L m T K vK ε α κ i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    (chamberTunedFlowPair L m T K vK ε α κ ρ bE mbar p0 r).2 = v 0 ∧
      v 1 - (L : ℝ) ^ 3 * v 0 = (L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb
        (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK K ^ p0) ∧
      0 < v 1 - (L : ℝ) ^ 3 * v 0 := by
  intro t Ej v
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs : chamberFlowVacuum L m T K vK ε α κ 0 (Ej 0) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK (K - 0) ^ p0) =
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0) := zero_add _
  have hpos := sliceBoxEnergy_pos hL hL3 bE (L ^ m * chamberFlowSide L m T K 0)
    (Real.rpow_pos_of_pos hv p0)
  have heq : v 1 - (L : ℝ) ^ 3 * v 0 = (L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb
      (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK K ^ p0) :=
    (tunedFlowVacuum_one_sub_mul_eq ht hL0 _).trans (congrArg _ hs)
  exact ⟨rfl, heq, heq ▸ mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3) hpos⟩

/-- What this does NOT show: which of the two is nonzero, or any activity or mass nonzero.

**The vacuum trajectory of the tuned flow is not the zero sequence** (corollary of
`chamberTunedFlowVacuum_one_sub_pos`, same data and hypotheses): the vacuum `ε_0^v` of the tuned
pair or the vacuum `ε_1^v` of the trajectory at level one is nonzero. -/
theorem chamberTunedFlowVacuum_ne_zero (hL : Odd L) (hL3 : 3 ≤ L)
    (ht : 0 < stopLevel L m r T K vK) (hv : 0 < depthLogCharge L vK K) :
    let t := stopLevel L m r T K vK
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κ) (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0)
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L m T K vK ε α κ i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    (chamberTunedFlowPair L m T K vK ε α κ ρ bE mbar p0 r).2 ≠ 0 ∨ v 1 ≠ 0 := by
  intro t Ej v
  obtain ⟨h0, -, hpos⟩ :=
    chamberTunedFlowVacuum_one_sub_pos L m T K vK ε α κ ρ bE mbar p0 r hL hL3 ht hv
  have hpos' : (0 : ℝ) < v 1 - (L : ℝ) ^ 3 * v 0 := hpos
  by_cases ha : (chamberTunedFlowPair L m T K vK ε α κ ρ bE mbar p0 r).2 = 0
  · refine Or.inr fun hb ↦ ?_
    have hv0 : v 0 = 0 := h0.symm.trans ha
    rw [hb, hv0, mul_zero, sub_zero] at hpos'
    exact lt_irrefl _ hpos'
  · exact Or.inl ha

end Pair

end AbelianGauge
