/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalTelescope
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels

/-!
# The accumulated determinant activities along the levels of the flow

QED3.tex 31a47c5 eq:interacting-P-recursion (l.17957–17962), eq:interacting-determinant-telescope
and eq:interacting-P-telescope (l.17991–18027) at the level family of the flow: the sides
`K'_j = chamberFlowSide L m T K j` of lane QED-FLOW (`K'_j = L K'_{j+1}` below the stop,
`chamberFlowSide_eq_mul_succ`), the cube side `M = L^m`, one identification of equal sides per
level (`siteCast`).

* `map_siteCast_rfl`, `mem_connectedPolymers_map_siteCast`, `size_map_siteCast`: the polymer
  set and the linear size `d_M` do not see the identification of equal sides;
  `sum_exp_neg_mul_size_map_siteCast_le`: the reblocking estimate ([RN1, eq:polymer-reblock-sum])
  with the classes read through it.
* `Extraction.sum_accumulatedDeterminant_of_lt`, `Extraction.norm_accumulatedDeterminant_le_of_le`:
  eq:interacting-P-telescope and the reduction of eq:interacting-P-bound with every per-level
  hypothesis asked only below the level `k` (the r1 forms ask them at every level).
* `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero` (**REDUCTION** of
  eq:interacting-determinant-telescope at the level family **to the level-zero factor**): with the
  polymers `𝒫_j = connectedPolymers (L K'_j)`, the classes `X ↦ X̄^L/L = X.image torusCoarse`
  read on `(ℤ/L K'_{j+1})³` through `siteCast`, the scalings `C ↦ C_L` read through the
  identification of the step's output torus with the next level's torus, and
  `E_j^d = chamberDeterminantTerm`: `r₀ = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`,
  `𝔓_k` the accumulated family `Extraction.accumulatedDeterminant`. Where `K'_j ≠ L K'_{j+1}`
  (above the stop) the class map is `∅` and the scaling `0`; below the level `k` they are never
  used there.

* `norm_accumulatedDeterminant_flow_le` (**REDUCTION** of eq:interacting-P-bound at the level
  family to eq:interacting-determinant-input): `‖𝔓_j(X, C)‖ ≤ 2B e^{-κ d_M(X)}` at the levels
  `j ≤ k`, the reblocking hypotheses discharged on the flow sides.

WEAKER than the print exactly as `exists_chargeCeiling_levelRatio_eq_exp_sum_mul` (charge
ceiling, cube threshold; the levels `j ≥ 1` closed, the level-zero factor a premise); the bound
takes the determinant input as a premise (at the chamber term, real characters:
`exists_chargeCeiling_norm_chamberDeterminantTerm_le`).

## References

* QED3.tex 31a47c5: l.17945–18027; l.13395–13420 (the sides of the levels).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- **Reading a set of sites through `siteCast rfl` changes nothing.** -/
theorem map_siteCast_rfl {ι : Type*} {N : ℕ} (Y : Finset (ι → ZMod N)) :
    Y.map (siteCast (rfl : N = N)).toEmbedding = Y :=
  Finset.ext fun x ↦ by
    rw [Finset.mem_map_equiv, (Equiv.symm_apply_eq _).2 (siteCast_rfl x).symm]

/-- **The polymer set does not see the identification of equal sides** (no printed line): for
`N = N'`, a set of cubes of `(ℤ/N)³` read on `(ℤ/N')³` through `siteCast` is a polymer iff it
is one on `(ℤ/N)³`. -/
theorem mem_connectedPolymers_map_siteCast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (Y : Finset (Fin 3 → ZMod N)) :
    Y.map (siteCast h).toEmbedding ∈ connectedPolymers N' ↔ Y ∈ connectedPolymers N := by
  subst h
  rw [map_siteCast_rfl]

/-- **The linear size does not see the identification of equal sides** (no printed line):
`d_M` of a set of cubes read through `siteCast` is its `d_M`. -/
theorem size_map_siteCast {N N' : ℕ} (h : N = N') (Y : Finset (Fin 3 → ZMod N)) :
    Polymer.size N' (Y.map (siteCast h).toEmbedding) = Polymer.size N Y := by
  subst h
  rw [map_siteCast_rfl]

/-- **The reblocking estimate read through the identification of equal sides** ([RN1,
eq:polymer-reblock-sum], `Polymer.sum_exp_neg_mul_size_coarse_le`, with the classes
`X ↦ X̄^L/L` read on `(ℤ/N₁)³` for `N' = N₁`): for wall-connected polymers and `κ' ≥ κ₀`,
`∑_{X̄^L/L = Y} e^{-κ' d_M(X)} ≤ c_rb L³ e^{-L(κ' - κ₀ - 1) d_M(Y)}`. -/
theorem sum_exp_neg_mul_size_map_siteCast_le {L N' N₁ : ℕ} [NeZero L] [NeZero N'] [NeZero N₁]
    (h : N' = N₁) (Y : Finset (Fin 3 → ZMod N₁)) (𝒮 : Finset (Finset (Fin 3 → ZMod (L * N'))))
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    {κ' : ℝ} (hκ' : Polymer.decay₀ ≤ κ') :
    ∑ X ∈ 𝒮 with (X.image (torusCoarse L N')).map (siteCast h).toEmbedding = Y,
        Real.exp (-κ' * Polymer.size (L * N') X) ≤
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ' - Polymer.decay₀ - 1)) * Polymer.size N₁ Y) := by
  subst h
  simp only [map_siteCast_rfl]
  exact Polymer.sum_exp_neg_mul_size_coarse_le Y _
    (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒮 X (mem_filter.1 hX).1⟩) hκ'

namespace Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **eq:interacting-P-telescope with hypotheses below the level `k`** (QED3.tex 31a47c5
l.17998–18000, proof l.18021–18023): if below `k` the class of every polymer of level `j` is a
polymer of level `j + 1` and `a_j = (a_{j+1})_L`, then
`∑_{X ∈ 𝒳_k} 𝔓_k(X, a_k) = ∑_{j < k} ∑_{X ∈ 𝒳_j} E_j^det(X, a_j)`. -/
theorem sum_accumulatedDeterminant_of_lt (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (a : ∀ j, A j) (k : ℕ)
    (h𝒳 : ∀ j < k, ∀ X ∈ 𝒳 j, cls j X ∈ 𝒳 (j + 1))
    (ha : ∀ j < k, scale j (a (j + 1)) = a j) :
    ∑ X ∈ 𝒳 k, accumulatedDeterminant 𝒳 cls scale Ed k X (a k) =
      ∑ j ∈ range k, ∑ X ∈ 𝒳 j, externalDeterminant (Ed j) X (a j) := by
  induction k with
  | zero => simp only [accumulatedDeterminant_zero, sum_const_zero, range_zero, sum_empty]
  | succ k ih =>
    rw [accumulatedDeterminant_succ,
      sum_externalStep (𝒳 k) (cls k) (scale k) _ (Ed k) (h𝒳 k (Nat.lt_succ_self k))
        (a (k + 1)),
      ha k (Nat.lt_succ_self k), sum_add_distrib,
      ih (fun j hj ↦ h𝒳 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)),
      sum_range_succ]

/-- **Reduction of eq:interacting-P-bound to eq:interacting-determinant-input, below a level
`k`** (QED3.tex 31a47c5 l.17953–17985): `norm_accumulatedDeterminant_le` with every per-level
hypothesis asked only at the levels `j < k`; the bound `‖𝔓_j(X, C)‖ ≤ 2B e^{-κ d_j(X)}` then holds
at the levels `j ≤ k`. NOT the source statement (the input is a hypothesis). -/
theorem norm_accumulatedDeterminant_le_of_le (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (d : ∀ j, Finset (C j) → ℝ) (G 𝔛 : ∀ j, Set (A j))
    {κ Λ c B : ℝ} (hB : 0 ≤ B) (hκΛ : κ ≤ Λ) (hc : c * Real.exp (-(Λ - κ)) ≤ 1 / 2) (k : ℕ)
    (hG0 : ∀ j < k, (0 : A j) ∈ G j) (h𝔛G : ∀ j < k, 𝔛 j ⊆ G j)
    (hscale : ∀ j < k, ∀ a ∈ 𝔛 (j + 1), scale j a ∈ 𝔛 j)
    (hd : ∀ j < k, ∀ X ∈ 𝒳 j, 0 ≤ d j X)
    (hEd : ∀ j < k, ∀ X ∈ 𝒳 j, ∀ a ∈ G j, ‖Ed j X a‖ ≤ B * Real.exp (-((κ + 1) * d j X)))
    (hrb : ∀ j < k, ∀ Y : Finset (C (j + 1)), 1 ≤ d (j + 1) Y →
      ∑ X ∈ 𝒳 j with cls j X = Y, Real.exp (-(κ * d j X)) ≤
        c * Real.exp (-(Λ * d (j + 1) Y)))
    (hfib : ∀ j < k, ∀ Y : Finset (C (j + 1)), 1 ≤ d (j + 1) Y → ∀ X ∈ 𝒳 j, cls j X = Y →
      1 ≤ d j X) :
    ∀ j ≤ k, ∀ (X : Finset (C j)) (a : A j), a ∈ 𝔛 j → 1 ≤ d j X →
      ‖accumulatedDeterminant 𝒳 cls scale Ed j X a‖ ≤ 2 * B * Real.exp (-(κ * d j X)) := by
  intro j hj
  induction j with
  | zero =>
    intro X a _ _
    rw [accumulatedDeterminant_zero, norm_zero]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  | succ j ih =>
    intro X a ha hX
    have hjk : j < k := hj
    rw [accumulatedDeterminant_succ]
    exact norm_externalStep_le (𝒳 j) (cls j) (scale j) _ (Ed j) (d j) hB hκΛ hc hX (hG0 j hjk)
      (h𝔛G j hjk) (hd j hjk) (hEd j hjk) (hrb j hjk X hX) (hscale j hjk a ha)
      (fun X' hX' hX'Y ↦ ih hjk.le X' _ (hscale j hjk a ha) (hfib j hjk X hX X' hX' hX'Y))

end Extraction

/-- **Reduction of eq:interacting-determinant-telescope at the level family of the flow to the
level-zero factor** (QED3.tex 31a47c5 l.17991–18027 with eq:interacting-P-recursion
l.17957–17962). PREMISE (named first): the level-zero factor
`r₀ = exp (∑_{X ∈ 𝒫_0} E_0^det(X, a_0)) · det D_1(a_1)/det D_1(0)` (owed, lane C9-B).
At the printed data there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that on
the sides `K'_j = chamberFlowSide L m T K j` (`j + 1 ≤ K`, `m + 2 ≤ T + (K - (j+1))` below `k`, so
that `K'_j = L K'_{j+1}`), cube side `M = L^m ≥ M₀` (`L ∣ M`, `M/L` odd, `4 L < M`), with the
charges, characters, masses and connections of `exists_chargeCeiling_levelRatio_eq_exp_sum_mul`
and `a_0 = (a_1)_L`: `r₀ = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`, `𝔓_k` the
accumulated family at the polymers `connectedPolymers (L K'_j)`, the classes `X̄^L/L` read through
`siteCast`, the scalings `C_L` and `E_j^d = chamberDeterminantTerm`. NOT the source statement: the
level-zero factor is a premise. -/
theorem exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ),
        1 ≤ k → ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
        (∀ j, 1 ≤ j → j < k → 13 ≤ chamberFlowSide L m T K j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
            0)).1) →
        (∀ j, 1 ≤ j → j < k → IsLocallyGaugeBounded (L ^ j)
          (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j))) →
      ∀ r₀ : ℂ, r₀ = Complex.exp (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0),
          externalDeterminant
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K 0) 0 m₀ (q 0) (αχ 0))
            X
            (a 0)) *
        ((coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (L ^ m * chamberFlowSide L m T K 1))
            (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (a 1 +
              chamberSeamField (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (a 1 +
              chamberSeamField (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))) (αχ 1)))).det /
        (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ 1) (L * (L ^ m * chamberFlowSide L m T K 1))
            (siteCast rfl x))
          ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (chamberSeamField
              (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))) (αχ 1)))
          (chamberSitePhase L 1 (q 1)
            (chamberSeamField
              (L ^ 1 * (L * (L ^ m * chamberFlowSide L m T K 1))) (αχ 1)))).det) →
        r₀ = Complex.exp (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            (fun j ↦
              chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j m₀ (q j) (αχ j))
            k X (a k)) *
          ((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a k +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (a k +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))).det /
          (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))).det) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun m T K hLM hodd h4 hM₀ q m₀ αχ k a hk hlev h13 hq0 hq hα hχ hm₀ hm1
    ha hB r₀ h0 ↦ ?_⟩
  have hside : ∀ j, j < k → chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  rw [H (L ^ m) hLM hodd h4 hM₀ (chamberFlowSide L m T K) q m₀ αχ k a hk
    (fun j _ hj ↦ hside j hj) h13 hq0 hq hα hχ hm₀ hm1 (fun j _ hj ↦ ha j hj) hB r₀ h0]
  refine congrArg (fun s ↦ Complex.exp s * _) ?_
  refine (Extraction.sum_accumulatedDeterminant_of_lt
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
    (fun j ↦
      chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j m₀ (q j) (αχ j))
    a k ?h𝒳 ?ha).symm
  case h𝒳 =>
    intro j hj X hX
    simp only [dite_eq_left (hside j hj)]
    rw [mem_connectedPolymers_map_siteCast]
    exact image_connectedPolymers_subset L _ (Finset.mem_image_of_mem _ hX)
  case ha =>
    intro j hj
    simp only [dite_eq_left (hside j hj)]
    exact (ha j hj).symm

/-- **Reduction of eq:interacting-P-bound at the level family of the flow to
eq:interacting-determinant-input** (QED3.tex 31a47c5 l.17953–17985). PREMISE (named first): the
determinant input `‖E_j^d(X, A)‖ ≤ B e^{-(κ+1) d_M(X)}` on `G_j` for
`E_j^d = chamberDeterminantTerm` at the levels `j < k` (AUDIT-2 M3; at the chamber term, real
characters: `exists_chargeCeiling_norm_chamberDeterminantTerm_le`).
With the printed rate conditions `L(κ - κ₀ - 1) ≥ κ`, `c_rb L³ e^{-[L(κ-κ₀-1)-κ]} ≤ 1/2`, sets
`G_j ∋ 0`, `𝔛_j ⊆ G_j` with `C ∈ 𝔛_{j+1} ⇒ C_L ∈ 𝔛_j` below `k`, on the sides
`K'_j = chamberFlowSide L m T K j` below the stop: `‖𝔓_j(X, C)‖ ≤ 2B e^{-κ d_M(X)}` for `j ≤ k`,
`C ∈ 𝔛_j`, `d_M(X) ≥ 1`. The reblocking hypotheses are discharged through `siteCast`
(`sum_exp_neg_mul_size_map_siteCast_le`, `size_map_siteCast`, `Polymer.mul_size_coarse_le`).
NOT the source statement (the input is a premise). -/
theorem norm_accumulatedDeterminant_flow_le {ρ m₀ κ B : ℝ} (L m T K : ℕ) [NeZero L]
    (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
    (G 𝔛 : ∀ j, Set (LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ))
    (hEd : ∀ j < k, ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K j), ∀ a ∈ G j,
      ‖chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j m₀ (q j) (αχ j) X a‖ ≤
        B * Real.exp (-((κ + 1) * Polymer.size (L * chamberFlowSide L m T K j) X)))
    (hB : 0 ≤ B) (hκ : κ ≤ L * (κ - Polymer.decay₀ - 1))
    (hrate : Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
      Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2)
    (hlev : ∀ j < k, j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (hG0 : ∀ j < k, 0 ∈ G j) (h𝔛G : ∀ j < k, 𝔛 j ⊆ G j)
    (hscale : ∀ j (hj : j < k), ∀ a ∈ 𝔛 (j + 1),
      (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
        ((fun l : LatticeLink
            (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
          a (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
            (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
          0)).1 ∈ 𝔛 j) :
    ∀ j ≤ k, ∀ X a, a ∈ 𝔛 j → 1 ≤ Polymer.size (L * chamberFlowSide L m T K j) X →
      ‖accumulatedDeterminant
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
          (fun j ↦
            chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j m₀ (q j) (αχ j))
          j X a‖ ≤ 2 * B * Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K j) X)) := by
  have hκ₀ := Extraction.decay₀_le_of_le_mul hκ
  have hside : ∀ j < k, chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  refine Extraction.norm_accumulatedDeterminant_le_of_le _ _ _ _
    (fun j ↦ Polymer.size (L * chamberFlowSide L m T K j)) G 𝔛
    (Λ := L * (κ - Polymer.decay₀ - 1)) (c := Polymer.sizeConst * Polymer.count₀ * L ^ 3) hB hκ
    hrate k hG0 h𝔛G ?hscale (fun j _ X _ ↦ Polymer.size_nonneg X) hEd ?hrb ?hfib
  case hscale =>
    intro j hj a ha
    simp only [dite_eq_left (hside j hj)]
    exact hscale j hj a ha
  case hrb =>
    intro j hj Y _
    have h := sum_exp_neg_mul_size_map_siteCast_le (hside j hj) Y
      (connectedPolymers (L * chamberFlowSide L m T K j)) (fun X hX ↦ mem_connectedPolymers.1 hX)
      hκ₀
    simp only [neg_mul] at h
    simpa only [dite_eq_left (hside j hj)] using h
  case hfib =>
    intro j hj Y hY X hX hXY
    simp only [dite_eq_left (hside j hj)] at hXY
    have h := Polymer.mul_size_coarse_le (mem_connectedPolymers.1 hX)
    rw [← size_map_siteCast (hside j hj), hXY] at h
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sub_nonneg.2 hY)]

end AbelianGauge
