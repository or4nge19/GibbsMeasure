/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepWindowEstimates
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels

/-!
# The window estimates of the printed step map at the levels of the tuned flow

The ONE statement of the window estimates at levels `k ≥ 1`
(`exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`) at the data of the levels of
the tuned flow (QED3.tex 31a47c5 l.13672–13673: cube side `M = L^m`, torus side
`K'_k = chamberFlowSide`, charge `e_k = exp(-v̂_{K-k})`, bare mass `depthMass`, character
`π / e_k`, box radius `v̂_{K-k}^{p₀}`), in the form of the premise `hprint` of lane QED-FLOW's
`norm_chamberFlowStepSucc_le_of_printed` (TunedPairPrinted, on the carrier after batch 396): with
the level spaces `chamberFlowSpace` and their norms.

* `chamberFlowSpace.norm_succ_eq`, `chamberFlowSpace.norm_sub_succ_eq`: the norm of a level
  `j + 1` is that of the real one-connection space `K_{j+1}` (definitional; stated once);
* `thirteen_mul_le_chamberFlowSide`, `exp_I_mul_ofReal_mul_ofReal_pi_div`: the torus side
  `K'_k ≥ 13 L` and the antiperiodic character `e^{i e_k π / e_k} = -1`;
* `exists_chargeCeiling_chamberFlowLevel_printed`: `hprint` at every level `k = j + 1` of the
  flow, at ONE decay rate, for every large `m` and every charge below one ceiling, with the
  volume condition, the fixed charge condition, the bare-mass bound and the box-radius bound of
  the level as hypotheses.

The size and Lipschitz lines of the truncated map `chamberFlowStepSucc` (`hΦ`, `hΦ'` of
`chamberTunedFlowPair_spec`) are then ONE application of `norm_chamberFlowStepSucc_le_of_printed`,
which is not at this head (owed to the batch merge).

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13573), the levels of the flow
  (l.13672–13673), thm:rgfl-terminal-zero-pair (l.13647–13667).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section Levels

/-- **The norm of a level of the flow is the norm of `K_{j+1}`** (definitional: the normed
space `chamberFlowSpace` at `j + 1` is the real one-connection space with its norm). -/
theorem chamberFlowSpace.norm_succ_eq (L m T K : ℕ) [NeZero L] (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (j : ℕ)
    [Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberFlowSpace L m T K vK ε α κ (j + 1)) :
    ‖E‖ = ‖(E : chamberRealSingleActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))‖ :=
  rfl

/-- **The distance in a level of the flow is the distance in `K_{j+1}`** (definitional). -/
theorem chamberFlowSpace.norm_sub_succ_eq (L m T K : ℕ) [NeZero L] (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (j : ℕ)
    [Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E E' : chamberFlowSpace L m T K vK ε α κ (j + 1)) :
    ‖E - E'‖ = ‖(E : chamberRealSingleActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ))) -
      (E' : chamberRealSingleActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))‖ :=
  rfl

/-- The size line is invariant under replacing the norm of the input by an equal number. -/
theorem le_sizeWindow_of_eq {x a b A B C : ℝ} (hab : a = b) (h : x ≤ A * (a / B / 16 + C)) :
    x ≤ A * (b / B / 16 + C) := by
  subst hab
  exact h

/-- The Lipschitz line is invariant under replacing the input distance by an equal number. -/
theorem le_lipschitzWindow_of_eq {x a b A B C D : ℝ} (hab : a = b)
    (h : x ≤ A * (a / B / 16 + C * (D + a / B))) : x ≤ A * (b / B / 16 + C * (D + b / B)) := by
  subst hab
  exact h

/-- **The torus side of a level is at least `13 L`** below the last level (QED3.tex 31a47c5
l.9479–9480, `ℓ ≥ 13 L² M`): for `L ≥ 13` and `m + 2 ≤ T + (K - (j + 2))`,
`13 L ≤ L² ≤ K'_{j+1} = L^{T + (K - (j+1)) - m - 1}`. -/
theorem thirteen_mul_le_chamberFlowSide {L m T K j : ℕ} (hL : 13 ≤ L) (hj : j + 1 + 1 ≤ K)
    (hm : m + 2 ≤ T + (K - (j + 1 + 1))) : 13 * L ≤ chamberFlowSide L m T K (j + 1) := by
  unfold chamberFlowSide
  calc 13 * L ≤ L * L := Nat.mul_le_mul_right _ hL
    _ = L ^ 2 := (sq L).symm
    _ ≤ L ^ (T + (K - (j + 1)) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **The antiperiodic character of the flow** (`α_χ = π / e`): `e^{i e (π / e)} = e^{iπ} = -1`
for `e ≠ 0`. -/
theorem exp_I_mul_ofReal_mul_ofReal_pi_div {q : ℝ} (hq : q ≠ 0) :
    Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have h : Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
    rw [Complex.ofReal_div]
    calc Complex.I * q * ((Real.pi : ℂ) / q) = Real.pi * Complex.I * (q / q) := by ring
      _ = Real.pi * Complex.I := by rw [div_self hq', mul_one]
  rw [h]
  exact Complex.exp_pi_mul_I

/-- WEAKER than the print: at ONE decay rate `κ_d` (that of
`exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`), not at every rate of
eq:rg-contraction-polymer-parameters; its size line uses lane C9-B's determinant theorem inside the
proof (no determinant premise), on the cornered convention; the parameter choice `c_fl L^{-3/8+6ε̄}
≤ 1/16` and, at each level, the fixed charge condition (l.12689–12691), the volume condition of the
determinant term,
the bare-mass bound `m̄_K ≤ L^{-k}` and the box-radius bound `v̂^{p₀} ≤ e_k^{-ε/4}` are hypotheses
(the latter three are lane QED-FLOW's level data). READING / OPEN for the contraction part: the
print does not write the contraction on the one-connection space `K_k` on which
eq:rgfl-window-estimates is stated (l.13552–13573); it cites the pair statement
prop:rg-activity-contraction (l.10013–10039, eq:rg-contraction-window l.10032–10036, cited at
l.13579–13581), whose proof (l.10041–10203) is on the pair spaces, and the restriction sentences
(l.8673–8678, l.10037–10038, l.13544–13546), which bound only restrictions of pair activities; the
contraction on `K_k` is that proof read at one connection.

**The window estimates at the levels of the tuned flow, in the form of `hprint`** (QED3.tex
31a47c5 eq:rgfl-window-estimates l.13552–13573 at the levels l.13672–13673): for one decay rate
`κ_d`, every `0 < ε ≤ 1/200` with `1 - ε < α`, one `C^F`, every large `m` (cube side `L^m`) and
one charge ceiling `ē > 0`, at every level `k = j + 1` with non-degenerate level data `h`
(`e_k = exp(-v̂_{K-k}) ≤ ē`), the printed output `chamberSingleStepActivity` at the data of the
level satisfies the premise of `norm_chamberFlowStepSucc_le_of_printed`: for real data in the
unit ball of `chamberFlowSpace (j + 1)` (a) its restriction to `R̃_{k+1}` is the family of a member
of `K_{k+1}`, (b) the size line and (c) the Lipschitz line hold for every such member, with the
output charge `L^{1/2} e_k`. Proof: the ONE statement at `M = L^m`, `K' = K'_k`, `q = e_k`,
`m₀ = depthMass`, `α_χ = π / e_k`, `p₀ = v̂_{K-k}^{p₀}` (`13 L ≤ K'_k`, odd `K'_k`, the
character), and the norms of the levels (`chamberFlowSpace.norm_succ_eq`). -/
theorem exists_chargeCeiling_chamberFlowLevel_printed {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L) (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α → ∃ CF : ℝ,
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ (T K : ℕ) (vK mbar p0 : ℝ) (j : ℕ)
        (h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
          m + 2 ≤ T + (K - (j + 1 + 1))),
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1))))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 (L ^ m : ℕ) *
          ((L ^ m : ℕ) : ℝ) ^ 3 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (2 * ε) ≤ 1 →
      0 ≤ depthMass L mbar K → depthMass L mbar K ≤ 1 / (L ^ (j + 1) : ℕ) →
      depthLogCharge L vK (K - (j + 1)) ^ p0 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 4) →
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he);
      ((∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1)) ∧
      (∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) →
          ‖F‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                2 * ((L : ℝ) ^ (1 / 2 : ℝ) *
                  Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          |μ'| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) →
          ∀ F' : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ' E'.1.1) →
          ‖F - F'‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ ε *
                  (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) +
                    ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^
                      (1 / 4 - 7 * ε)))) := by
  refine (exists_chargeCeiling_chamberSingleStepActivity_windowEstimates hρ hρ1 L hL hL8 hL2400
    hα0 hα1 hαh0 hαh1 bE hbE hLfl).elim fun κd hκ ↦ ⟨κd, hκ.1, hκ.2.1, fun ε hε hεbar hα ↦ ?_⟩
  refine (hκ.2.2 ε hε hεbar hα).elim fun CF hCF ↦ ⟨CF, ?_⟩
  refine (Filter.eventually_map.1 hCF).mono fun m hm ↦ ?_
  refine Exists.elim hm fun ē hē ↦ ⟨ē, hē.1, fun T K vK mbar p0 j h hqē hvol hfix hm0 hm1 hpb ↦
    ?_⟩
  have h13 : 13 * L ≤ chamberFlowSide L m T K (j + 1) :=
    thirteen_mul_le_chamberFlowSide (le_trans (by norm_num) hL8) h.2.2.1 h.2.2.2
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact one_pos
      · exact legWeight_pos hw hw₁ hw₂ b⟩
  let hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
      S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
    fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hONE := hē.2 (Real.exp (-depthLogCharge L vK (K - (j + 1)))) he hqē (k := j + 1)
    (K' := chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (depthLogCharge L vK (K - (j + 1)) ^ p0) (by omega) hL.pow h13 hvol hfix hm0 hm1 hpb
    (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne')
  refine ⟨fun μ E hμ hE ↦ hONE.1 μ E hμ
      ((chamberFlowSpace.norm_succ_eq L m T K vK ε α κd j E).symm.trans_le hE),
    fun μ E hμ hE F hF ↦ le_sizeWindow_of_eq
      (chamberFlowSpace.norm_succ_eq L m T K vK ε α κd j E).symm
      (hONE.2.1 μ E hμ ((chamberFlowSpace.norm_succ_eq L m T K vK ε α κd j E).symm.trans_le hE)
        F hF),
    fun μ μ' E E' hμ hμ' hE hE' F hF F' hF' ↦ le_lipschitzWindow_of_eq
      (chamberFlowSpace.norm_sub_succ_eq L m T K vK ε α κd j E E').symm
      (hONE.2.2 μ μ' E E' hμ hμ'
        ((chamberFlowSpace.norm_succ_eq L m T K vK ε α κd j E).symm.trans_le hE)
        ((chamberFlowSpace.norm_succ_eq L m T K vK ε α κd j E').symm.trans_le hE') F hF F' hF')⟩

end Levels

end AbelianGauge
