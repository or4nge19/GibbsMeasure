/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCoarseTranslate

/-!
# The one-cell free logarithm `ℓ₀` is the same at every even cell

QED3.tex 31a47c5 prop:interacting-one-cell l.18197–18201: `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`
"is independent of `c`" (and of the placement of the probe). Here the object `ℓ₀` of
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq` at the level `k + 1` of the flow, with the probe as a
parameter, as ONE statement: `ℓ₀` at the copy of the probe in an EVEN cell `2c` equals `ℓ₀` at the
copy in the first cell, for every complex `t`; and a witness that applies it at the two different
cells `0` and `2 e_0`.

* `oneCellFreeLog_succ_twoMulCell`: the statement, from its two halves
  `sum_accumulatedDeterminant_flow_succ_twoMulCell` and
  `tsum_trace_log_coarseOperatorC_chamber_twoMulCell`.
* `oneCellFreeLog_succ_twoMulCell_witness`: the statement applied at the datum of
  `exists_probeGain_stop_markedField_witness` with the antiperiodic coarse character.

Not here, said first: the cells with an odd index (the reflected copies are not block images,
`blockSymm_smul_zero_ne_of_dvd`) and the placements of the probe (a fine translation is no block
map); both go through `N₀ = e^{ℓ₀}` (l.18198), which is not stated here, nor are the analyticity
(l.18199), the bound `|ℓ₀| ≤ B₀` (l.18207) and `w_c` (l.18210–18216).
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section FreeLogCell

/-- **`ℓ₀` is the same at every EVEN cell** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18197–18201, "independent of `c`", for `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)` at the cells
`c ∈ 2ℕ³`; proof l.18350–18352), ONE statement at the object `ℓ₀` of
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq` (at the level `k + 1`), a THEOREM. Weaker than the
print, said first: the cells with an odd index (the reflected copies are not block images,
`blockSymm_smul_zero_ne_of_dvd`) and the placements of the probe are not covered (both go through
`N₀ = e^{ℓ₀}`, l.18198, not stated here); the frame of
`sum_accumulatedDeterminant_flow_succ_twoMulCell` for the determinant half (the window `L ∣ M`,
`M / L` odd, `4 L < M`, odd `L ≥ 5`, the level conditions below `k + 1`, `χ² = 1` at the levels
`j ≤ k`). Not stated, named: `N₀ = e^{ℓ₀}`, the analyticity (l.18199), `|ℓ₀| ≤ B₀` (l.18207),
`w_c` (l.18210–18216). Shown: on the torus `n = L p` of the level `k + 1`, for the probe data
`ĉ_c = e · (periodized source of â_c)` with every real factor `e`, every mass, charge and
character family of the levels below, every regulator `ρ`, coarse mass `μ`, coarse charge `q` and
real coarse character `α_c` (no condition on it), every even cell `2c` and every complex `t`:
`ℓ₀(ĉ_{2c})(t) = ℓ₀(ĉ_0)(t)`. Here `ℓ₀(ĉ')(t)` is the polymer sum of the accumulated determinant
activities at `t ĉ'` plus the trace-log series of eq:interacting-free-coarse-log (l.18169–18172)
at the seam `A_χ` of `α_c` and the field `t ĉ' + A_χ`. Route: the determinant half
`sum_accumulatedDeterminant_flow_succ_twoMulCell` (the factor `t e`) and the coarse half
`tsum_trace_log_coarseOperatorC_chamber_twoMulCell` (mesh `L^{-(k+1)}`, penalty `b_{k+1}`). -/
theorem oneCellFreeLog_succ_twoMulCell (ρ : ℝ) (L m T K : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L)) (h4 : 4 * L < L ^ m) (k : ℕ)
    (hlev : ∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ j < k + 1, ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) (μ q : ℝ)
    (αc : Set.powersetCard (Fin 3) 1 → ℝ) {p : ℕ}
    (hp : L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))) = L * p) (η : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (e : ℝ)
    (ĉ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e * periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (c : Fin 3 → ℕ) :
    let ℓ₀ : (LatticeLink
        (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) →
          ℝ) → ℂ → ℂ := fun ĉ' t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
            then (X.image (torusCoarse L (chamberFlowSide L m T K j))).map
              (siteCast h).toEmbedding else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
            then (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (mj j) (ej j) (αχ j))
          (k + 1) X (fun l ↦ t * (ĉ' l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1))
              (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
            (linkPhaseC q (chamberSeamField
              (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
              αc))
            (chamberSitePhase L (k + 1) q (chamberSeamField
              (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
              αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1))
                (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ' l : ℂ)) + chamberSeamField
                (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                αc))
              (chamberSitePhase L (k + 1) q ((fun l ↦ t * (ĉ' l : ℂ)) +
                chamberSeamField (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1))
                (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
              (linkPhaseC q (chamberSeamField
                (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                αc))
              (chamberSitePhase L (k + 1) q (chamberSeamField
                (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                αc))))) ^ i).trace / i
    ∀ t : ℂ, ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ 0) t := by
  intro ℓ₀ t
  have hη : ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have h1 := sum_accumulatedDeterminant_flow_succ_twoMulCell (ρ := ρ) L m T K hL hL5 hLM hoddM
    h4 k hlev mj ej αχ hχ hp η v β (t * e) (fun c' l ↦ t * (ĉ c' l : ℂ))
    (fun c' l ↦ by rw [hĉ, Complex.ofReal_mul]; ring) c
  have h2 := tsum_trace_log_coarseOperatorC_chamber_twoMulCell ρ hL (k + 1)
    (L ^ m * chamberFlowSide L m T K (k + 1)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L (k + 1)) μ q hη αc hp η v β e ĉ hĉ c t
  simp only [ℓ₀]
  rw [h1, h2]

/-- **`ℓ₀` at two DIFFERENT cells, APPLIED at the flow's frame** (witness of
`oneCellFreeLog_succ_twoMulCell`; QED3.tex 31a47c5 l.18197–18201). NOT shown, said first: a
reflected (odd) cell and a second placement of the probe; `N₀ = e^{ℓ₀}`; the analyticity; the
size of either side (`|ℓ₀| ≤ B₀`); `w_c`; that the datum's `η` is `L^{-K}` and that the coarse
charge is the print's `e_*`. Shown: for odd `L ≥ 5`, every level `k`, every regulator `ρ` and
every coarse mass `μ`, at the datum of `exists_probeGain_stop_markedField_witness` at the stop
level `k + 1` (`K = k + 2`, its window and level conditions, `n = L p`), the masses
`depthMass L 1 K`, the antiperiodic characters `α_χ = π / e_j` below, the antiperiodic coarse
character (`q = 1`, `α_c = π`) and the copies `ĉ_c = e⁻¹ L^{-(k+1)/2} â_c` of the placed probe:
the copies in the cells `0` and `2 e_0` are both NONZERO and `ℓ₀(ĉ_{2 e_0})(t) = ℓ₀(ĉ_0)(t)` for
every complex `t`. -/
theorem oneCellFreeLog_succ_twoMulCell_witness (ρ : ℝ) {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (k : ℕ) (μ : ℝ) :
    ∃ (m T K : ℕ) (ej : ℕ → ℝ)
      (ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) →
        ℝ),
      K = k + 2 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      (∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
        Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1) ∧
      (∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η e : ℝ) (p : ℕ) (v : ProbeSpace),
        L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))) = L * p ∧ ∀ c l,
        ĉ c l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource
            (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
            (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ∧
      ĉ 0 ≠ 0 ∧ ĉ (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i) ≠ 0 ∧
      let ℓ₀ : (LatticeLink
          (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) →
            ℝ) → ℂ → ℂ := fun ĉ' t ↦
        (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
              then (X.image (torusCoarse L (chamberFlowSide L m T K j))).map
                (siteCast h).toEmbedding else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
              then (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (depthMass L 1 K) (ej j) (fun _ ↦ Real.pi / ej j))
            (k + 1) X (fun l ↦ t * (ĉ' l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1))
                (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
              (linkPhaseC 1 (chamberSeamField
                (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                (fun _ ↦ Real.pi)))
              (chamberSitePhase L (k + 1) 1 (chamberSeamField
                (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                (fun _ ↦ Real.pi))))⁻¹ *
            ((coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ (k + 1))
                  (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
                ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
                (linkPhaseC 1 ((fun l ↦ t * (ĉ' l : ℂ)) + chamberSeamField
                  (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                  (fun _ ↦ Real.pi)))
                (chamberSitePhase L (k + 1) 1 ((fun l ↦ t * (ĉ' l : ℂ)) +
                  chamberSeamField (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                  (fun _ ↦ Real.pi)))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ (k + 1))
                  (L * (L ^ m * chamberFlowSide L m T K (k + 1))) (siteCast rfl x))
                ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) μ
                (linkPhaseC 1 (chamberSeamField
                  (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                  (fun _ ↦ Real.pi)))
                (chamberSitePhase L (k + 1) 1 (chamberSeamField
                  (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))
                  (fun _ ↦ Real.pi)))))) ^ i).trace / i
      ∀ t : ℂ, ℓ₀ (ĉ (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i)) t = ℓ₀ (ĉ 0) t := by
  obtain ⟨_, _, _, _, m, T, K, hK, hLM, hoddM, h4, _, _, _, hlev, _, β, _, η, _, _, _, _, _, _,
    _, _, _, _, _, p, v, hp, _, F, _, _, _, h0F, _, _, hcopy, _, _, _, _, _, _, e, _, _, _, _, he,
    _, _, _, _, _, _, _, _, _, ej, _, _, hdata, _, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 (k + 1) 0 0 1 1 one_pos
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) → ℝ,
      ∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource
          (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hLk : (0 : ℝ) < ((L ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (NeZero.pos L) (k + 1)
  have hne : ∀ c, (∃ l, periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) ≠ 0) → ĉ c ≠ 0 := by
    intro c ⟨l0, hl0⟩ h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have h0 := hcopy 0 h0F
  have h2 : ∃ l, periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i))
      (LatticeLink.equivCubicalCell l) ≠ 0 := by
    rw [referenceCellForm_two_mul_eq_translateForm]
    refine exists_periodizedSource_translateForm_ne_zero _ fun hz ↦ ?_
    obtain ⟨l0, hl0⟩ := h0
    rw [hz] at hl0
    exact hl0 Finsupp.zero_apply
  have hχ : ∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
      Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨hej, fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨m, T, K, ej, ĉ, by omega, hLM, hoddM, h4, hlev, hχ, ⟨β, η, e, p, v, hp, hĉ⟩,
    hne 0 h0, hne _ h2, ?_⟩
  exact oneCellFreeLog_succ_twoMulCell ρ L m T K hL hL5 hLM hoddM h4 k hlev
    (fun _ ↦ depthMass L 1 K) ej (fun j _ ↦ Real.pi / ej j) (fun j hj I ↦ (hχ j hj).2 I) μ 1
    (fun _ ↦ Real.pi) hp η v β (e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹) ĉ hĉ (Pi.single 0 1)

end FreeLogCell

end AbelianGauge
