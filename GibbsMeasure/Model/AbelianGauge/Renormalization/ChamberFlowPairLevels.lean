/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowAccumulatedDeterminant

/-!
# The pair levels of the flow: the spaces `K_j^x` of prop:rgfl-continuation

prop:rgfl-continuation (QED3.tex 31a47c5 l.13602–13634) bounds the activities `𝓔_j` of the full
trajectory (eq:rgfl-slot-recursion, l.13536–13540), which depend on the external connection `𝒞`
and live in the pair spaces `K_j^x` (l.8665–8668), with `𝓔_0 = 0` (l.13524). The carrier's level
family `chamberFlowSpace` (FlowLevels) holds the one-connection activities `E_j ∈ K_j` of the fixed
point of thm:rgfl-terminal-zero-pair. This file gives the pair levels:

* `chamberRealActivitySpace.castSide` (definition, label RV130-d): the identification of the
  pair space `K_k^x` at equal torus data, an isometric `ℝ`-linear equivalence (the pair copy of
  `chamberRealSingleActivitySpace.castSide`); `castSide_rfl`, `norm_castSide`;
* `chamberFlowPairSpace` (definition, label RV130-e): level `0` is the zero space, level
  `j ≥ 1` is `K_j^x` (`chamberRealActivitySpace`) at the data of `chamberFlowSpace`; its norm and
  its completeness (no `NormedSpace ℝ` instance is declared: the real structure of `K_j^x` is that
  of the real submodule, through which `castSide` is `ℝ`-linear);
  `chamberFlowPairSpace.eq_zero_of_level_zero`;
* `exists_ne_zero_chamberFlowPairSpace`: a nonzero element of every level `j ≥ 1` (witness);
* `accumulatedDeterminant_flow_apply_zero`: the external scalar family `𝔓_j` of the trajectory
  (eq:rgnl-external-scalar-map, l.12659–12663) is the carrier's `Extraction.accumulatedDeterminant`
  at the level family of lane QED-RESP's
  `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`; it vanishes at the
  zero external connection, `𝔓_j(X, 0) = 0` (l.13612–13613, l.13629–13632), for every local
  determinant family.

## References

* QED3.tex (31a47c5): §RGFL prop:rgfl-continuation (l.13602–13634), the recursion
  (l.13520–13550); §RG the activity spaces (l.8542–8678); eq:rgnl-external-scalar-map
  (l.12659–12663).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-! ### The identification of equal tori, pair form -/

section Transport

variable {M : ℕ} [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  {ε α κ R₀ : ℝ}

/-- Label RV130-d. NO PRINTED OBJECT. The identity of K_k^x along equal torus data (n, N, K, e) =
(n′, N′, K′, e′) (subst; LinearIsometryEquiv.refl): the pair copy of
chamberRealSingleActivitySpace.castSide. The print identifies the output torus of a step with the
torus of the next level without a map (QED3.tex 31a47c5 l.13420–13421). It rescales nothing and
relabels nothing; the generator orders are one family for all leg types, so both sides carry the
same order.

**`K_k^x` at equal torus data** (no printed line: the
identification of equal tori, pair form): for `(n, N, K, e) = (n', N', K', e')` the two real pair
activity spaces are the same space; `castSide` is the identity transported along the equalities,
an isometric `ℝ`-linear equivalence. It moves the step's output torus
`(L·L^j, M K'_j, K'_j, L^{1/2} e_j)` to the level-`(j+1)` torus of `chamberFlowPairSpace`. It is
not a scaling and changes no family: it is `LinearIsometryEquiv.refl` after `subst`. -/
def chamberRealActivitySpace.castSide {n N K n' N' K' : ℕ} [NeZero n] [NeZero N] [NeZero K]
    [NeZero n'] [NeZero N'] [NeZero K'] {e e' : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e') :
    chamberRealActivitySpace n N M K e ε α κ R₀ ≃ₗᵢ[ℝ]
      chamberRealActivitySpace n' N' M K' e' ε α κ R₀ := by
  subst hn hN hK he
  exact LinearIsometryEquiv.refl ℝ _

/-- At equal data written identically, the pair `castSide` is the identity. -/
theorem chamberRealActivitySpace.castSide_rfl {n N K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    {e : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) :
    chamberRealActivitySpace.castSide (M := M) (ε := ε) (α := α) (κ := κ) (R₀ := R₀)
      rfl rfl rfl rfl E = E :=
  rfl

/-- **The pair `castSide` keeps the norm** (`‖castSide 𝓔‖_{K_{k'}^x} = ‖𝓔‖_{K_k^x}`). -/
theorem chamberRealActivitySpace.norm_castSide {n N K n' N' K' : ℕ} [NeZero n]
    [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K'] {e e' : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e')
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) :
    ‖chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN hK he E‖ = ‖E‖ :=
  LinearIsometryEquiv.norm_map _ E

end Transport

/-! ### The pair levels -/

section Levels

variable (L m T K : ℕ) [NeZero L] (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]

/-- Label RV130-e. READING at level 0, as label RV115-a. QED3.tex 31a47c5 l.13524 with l.8688–8690:
the activity coordinate of level 0 is the one-point space (𝓔_0 = 0; the level-zero ball is {(m,
0)}); it is not the print's K_0^x. Level j ≥ 1 is the real pair space K_j^x (l.8665–8668) at the
data of level j of chamberFlowSpace (mesh L^j, unit side L·M·K′_j, charge exp(−v̂_{K−j}), radius
L·M). For j > K, or where T + (K − j) < m + 1, the truncated subtractions give a space at data that
are no level of the print; no statement reads it. Instances: NormedAddCommGroup and CompleteSpace;
no NormedSpace ℝ.

**The pair activity space of level `j` of the flow**
(QED3.tex 31a47c5 eq:rgfl-slot-recursion l.13536–13540, `𝓔_0 = 0` l.13524; the pair spaces `K_j^x`
of l.8665–8668): at level `0` the zero space, at level `j ≥ 1` the real pair space `K_j^x`
(`chamberRealActivitySpace`: the members of `K_j^{x,ℂ}` on `R̃_j × 𝔛_j` fixed by the reality map)
at the data of level `j` of `chamberFlowSpace` on the side `R = h L^T`: mesh `L^j`, cube side
`M = L^m`, `L K'_j` cubes per side (`K'_j = chamberFlowSide`), charge `e_j = exp(-v̂_{K-j})`,
radius `L M`; one generator order for every leg type. It is the pair copy of `chamberFlowSpace`
(same data, `K_j^x` in place of `K_j`). -/
def chamberFlowPairSpace : ℕ → Type
  | 0 => Unit
  | j + 1 => chamberRealActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ))

instance chamberFlowPairSpace.instNormedAddCommGroup (j : ℕ) :
    NormedAddCommGroup (chamberFlowPairSpace L m T K vK ε α κ j) := by
  cases j with
  | zero => exact inferInstanceAs (NormedAddCommGroup Unit)
  | succ j =>
    have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    dsimp only [chamberFlowPairSpace]
    infer_instance

/-- **The pair levels are real Banach spaces**: the zero space, and `K_j^x` by
`instCompleteSpaceChamberRealActivitySpace`. -/
instance chamberFlowPairSpace.instCompleteSpace (j : ℕ) :
    CompleteSpace (chamberFlowPairSpace L m T K vK ε α κ j) := by
  cases j with
  | zero => exact FiniteDimensional.complete ℝ Unit
  | succ j =>
    have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    dsimp only [chamberFlowPairSpace]
    infer_instance

/-- **`𝓔_0 = 0`** (QED3.tex 31a47c5 l.13524): level zero has only the zero pair activity. -/
theorem chamberFlowPairSpace.eq_zero_of_level_zero
    (E : chamberFlowPairSpace L m T K vK ε α κ 0) : E = 0 :=
  Subsingleton.elim (α := Unit) E 0

/-- **The norm of a pair level is the norm of `K_{j+1}^x`** (definitional; stated once). -/
theorem chamberFlowPairSpace.norm_succ_eq (j : ℕ)
    [Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1)) :
    ‖E‖ = ‖(E : chamberRealActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))‖ :=
  rfl

/-- **A nonzero element of every pair level `K_j^x`, `j ≥ 1`** (witness of
`chamberFlowPairSpace`): for odd `L`, the vacuum family `𝓔(X; ζ) = 1`
(`one_mem_chamberRealActivitySpace`) moved to level `j + 1` (`castSide`). It is nonzero: the zero
pair `(0, 0)` lies in the connection domain (`zero_mem_connectionDomain`) and the family is `1`
there. It does not show that any activity of the flow is nonzero. -/
theorem exists_ne_zero_chamberFlowPairSpace (hL : Odd L) (j : ℕ) :
    ∃ E : chamberFlowPairSpace L m T K vK ε α κ (j + 1), E ≠ 0 := by
  have hf := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hf₀ : Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L ^ m * (L * chamberFlowSide L m T K (j + 1))))
      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (Real.exp_pos _)
  let E₀ : chamberRealActivitySpace (L ^ (j + 1))
      (L ^ m * (L * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) :=
    ⟨_, one_mem_chamberRealActivitySpace hL.pow hL.pow⟩
  have hne : (chamberRealActivitySpace.castSide rfl (by ring) rfl rfl E₀ :
      chamberRealActivitySpace (L ^ (j + 1)) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L ^ m) (L * chamberFlowSide L m T K (j + 1))
        (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
        ((L : ℝ) * ((L ^ m : ℕ) : ℝ))) ≠ 0 := by
    intro h0
    have h1 : E₀ = 0 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h0
    have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    have hz := zero_mem_connectionDomain (ι := Fin 3) (n := L ^ (j + 1))
      (N := L ^ m * (L * chamberFlowSide L m T K (j + 1))) (M := L ^ m)
      (R := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) (θ := α) (connectionThreshold_pos (ε := ε) he 1)
      (connectionThreshold_pos (ε := ε) he 2) (connectionThreshold_pos (ε := ε) he 3)
      (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε))
    have h2 := congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h1)) ∅) ⟨0, hz⟩
    have h3 : (1 : ExteriorAlgebra ℂ _) = 0 := h2
    simpa using congrArg ExteriorAlgebra.algebraMapInv h3
  exact ⟨_, hne⟩

end Levels

/-! ### The external scalar family of the trajectory -/

/-- **`𝔓_j(X, 0) = 0` along the levels of the flow** (QED3.tex 31a47c5 l.13612–13613 with the
proof l.13629–13632: "The finite external scalar recursion eq:rgnl-external-scalar-map is defined
on the rescaled external-connection domain and vanishes at zero since `E_i^det(X, 0) = 0`"): the
external scalar family of the trajectory is the carrier's `Extraction.accumulatedDeterminant`
(eq:interacting-P-recursion l.17957–17962, the iterate of eq:rgnl-external-scalar-map
l.12659–12663 from `𝔓_0 = 0`, l.13524) at the level family of the flow — the polymers
`connectedPolymers (L K'_j)`, the classes `X̄^L / L` read through `siteCast`, the scalings `C ↦ C_L`
— exactly as in `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`; for
EVERY local determinant family `E_j^d` (in the print `E_j^d = chamberDeterminantTerm`, which does
not depend on the running mass), `𝔓_j(X, 0) = 0` at every level. Above the stop (where
`K'_j ≠ L K'_{j+1}`) the classes are `∅` and the scalings `0`, as in that statement; the claim holds
there too. -/
theorem accumulatedDeterminant_flow_apply_zero (L m T K : ℕ) [NeZero L]
    (Ed : ∀ j, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j)) →
      (LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) → ℂ)
    (j : ℕ) (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j))) :
    accumulatedDeterminant
      (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
      (A := fun j ↦ LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
      (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
      (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
        (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
        else ∅)
      (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
        (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
              (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
      Ed j X 0 = 0 := by
  refine accumulatedDeterminant_apply_zero
    (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun i ↦ ?_) j X
  split_ifs
  · funext l
    simp [connectionScale]
  · rfl

end AbelianGauge
