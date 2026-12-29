/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlledDatum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedFlowVacuum

/-!
# A positive term of the backward-vacuum clause at the datum of the controlled pair flow

At the datum of `chamberFlowPairControlled_frame_at_datum` (every hypothesis of the frame of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` shown, at every exponent `m` and
every ceiling `ē`), the summand `i = 0` of the right side of its backward-vacuum clause at `j = 0`
(QED3.tex 31a47c5 eq:rgfl-backward-vacuum l.13660–13666) is positive: it is the box normalisation
`δε_0^0` of the level-zero step (`E_0 = 0`, l.13671–13672), and `chamberTunedFlowVacuum_one_sub_pos`
gives `ε_1^v − L³ ε_0^v = L³ δε_0^0 > 0`.

* `chamberFlowPairControlled_backwardVacuumTerm_pos_at_datum` (in `AbelianGauge`).

## References

* QED3.tex 31a47c5: l.12722, l.12733, l.13374–13378, l.13403–13431, l.13646–13672.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- What this does NOT show, said first: no side of a clause of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` non-zero at the datum. The
initial mass, the activities `𝓔_j`, the vacuum `ε_0^v = −∑_{i<k_*} L^{−3i} (ε_v(𝓔_i) + δε_i^0)`
itself (the other summands are not controlled here) and the produced data are not shown non-zero;
the positive object is ONE summand of the right side of the backward-vacuum clause, `i = 0` at
`j = 0`. FORM: the datum statement of the frame (form (i): every hypothesis of the frame a
conjunct, at every `m` and every `ē`, so at the threshold and the ceiling that the composed
statement chooses), with the four order families as instance binders (the frame shows them
inhabited), and two new conjuncts: `0 ∈ [0, k_*)` and the positivity of that summand. The choice
of the data is not the print's (as in `chamberFlowPairControlled_frame_at_datum`). KERNEL TEST:
the summand is `L^{−3·0}(ε_v(𝓔_0) + δε_0^0) = δε_0^0` (`𝓔_0 = 0`), the box normalisation
`sliceBoxEnergy … v̂_K^{p₀}` of eq:rgcov-box-vacuum: a scalar of the data, not a field, so no pure
gauge reaches it; it is not an added constant to a difference: the clause reads the sum of the
sources itself, and this summand enters it with coefficient `1`.

**At the datum of the controlled pair flow, the first summand of the backward-vacuum formula is
positive** (QED3.tex 31a47c5 eq:rgfl-backward-vacuum l.13660–13666 at `j = 0`, the level-zero
vacuum source `δε_0^0` of l.12733 with `E_0 = 0`, l.13671–13672): at `ρ = 1`, `L = 3^800`,
`α = 399/400`, `κ_d = 7κ_0 + 7`, `ε = 1/200`, `p₀ = 1`, `r = 2`, `c = c_fl`, `m̄ = 1` and the scales
of `chamberFlowPairControlled_frame_at_datum`, for every exponent `m` and every ceiling `ē > 0`:
every conjunct of that statement, `0 ∈ [0, k_*)`, and
`0 < L^{−3(0−0)} (ε_v(𝓔_0) + sliceBoxEnergy (L^m K'_0) (v̂_K^{p₀}))` with `𝓔` the tuned
activities of the composed statement. Proof: `chamberTunedFlowVacuum_one_sub_pos` at the datum
(`L` odd, `3 ≤ L`, `k_* ≥ 1`, `v̂_K ≥ v_K ≥ 15 > 0`) gives `L³ δε_0^0 > 0`. -/
theorem chamberFlowPairControlled_backwardVacuumTerm_pos_at_datum
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (m : ℕ) {ē : ℝ} (hē : 0 < ē) :
    let ρ : ℝ := 1
    let L : ℕ := 3 ^ 800
    haveI : NeZero L := ⟨pow_ne_zero 800 (by norm_num)⟩
    let α : ℝ := 399 / 400
    let bE := Classical.choose (exists_isReflectionEigenbasis (ι := Fin 3) (L := L)
      (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))))
    let κd : ℝ := 7 * decay₀ + 7
    let ε : ℝ := 1 / 200
    let p0 : ℝ := 1
    let r : ℕ := 2
    let c : ℝ := 61 * (sizeConst * count₀)
    let q : ℝ := (1 - (L : ℝ) ^ (-ε / 2)) / 16 / (c + 2)
    let w : ℝ := min ē (q ^ 200)
    let vK : ℝ := 31 * L + 17 + |Real.log w|
    let T : ℕ := m + depthSizeExp L r vK 0
    let K : ℕ := stopDepth L m r T vK + 1
    let mbar : ℝ := 1
    let e : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
    let t := stopLevel L m r T K vK
    let Ej := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κd)
      (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    ((0 < ρ ∧ ρ ≤ 1) ∧ (NeZero L ∧ Odd L) ∧ (0 ≤ α ∧ α < 1) ∧
      0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) ∧ IsReflectionEigenbasis bE ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      Nonempty (∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ∧
      Nonempty (∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))) ∧
      (7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1) ∧
      (0 < ε ∧ ε ≤ 1 / 200 ∧ 1 - ε < α) ∧
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) ∧
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 ∧
      15 ≤ vK ∧ 2 ≤ r ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧
      (31 * L + 16 : ℝ) < vK ^ r ∧ depthSizeIndex L m r T vK 0 ≤ 0 ∧
      stopDepth L m r T vK < K ∧ 61 * (sizeConst * count₀) ≤ c ∧ 1 ≤ p0 ∧ 0 < mbar ∧
      e (stopLevel L m r T K vK) ≤ ē ∧ 1 ≤ stopLevel L m r T K vK) ∧
      0 ∈ Finset.Ico 0 t ∧
      0 < (((L : ℝ) ^ 3)⁻¹) ^ (0 - 0) *
        (chamberFlowVacuum L m T K vK ε α κd 0 (Ej 0) +
          sliceBoxEnergy (Fin 3) L (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L)))
            (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK (K - 0) ^ p0)) := by
  intro ρ L α bE κd ε p0 r c q w vK T K mbar e t Ej
  have : NeZero L := ⟨pow_ne_zero 800 (by norm_num)⟩
  have hD := chamberFlowPairControlled_frame_at_datum m hē
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -, -, -, -, -, -, -, -, -, hst⟩ := hD
  have h15' : (15 : ℝ) ≤ vK := h15
  have hst' : 1 ≤ stopLevel L m r T K vK := hst
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (pow_ne_zero 800 (by norm_num))
  have hv : 0 < depthLogCharge L vK K :=
    lt_of_lt_of_le (by linarith) (le_depthLogCharge (L := L) (vK := vK) hL1 K)
  have hL3 : 3 ≤ L := le_self_pow (by norm_num : 1 ≤ 3) (by norm_num : 800 ≠ 0)
  have ht : 0 < stopLevel L m r T K vK := Nat.lt_of_lt_of_le Nat.zero_lt_one hst'
  obtain ⟨-, heq, hpos⟩ := chamberTunedFlowVacuum_one_sub_pos L m T K vK ε α κd ρ bE mbar p0 r
    (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))) hL3 ht hv
  have h3 : 0 < (L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L
      (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L)))
      (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK K ^ p0) := heq ▸ hpos
  have hδ := pos_of_mul_pos_right h3 (pow_nonneg (Nat.cast_nonneg L) 3)
  refine ⟨chamberFlowPairControlled_frame_at_datum m hē, Finset.mem_Ico.2 ⟨le_rfl, ht⟩, ?_⟩
  simp only [Nat.sub_zero, pow_zero, one_mul]
  exact lt_of_lt_of_eq hδ (zero_add _).symm

end AbelianGauge
