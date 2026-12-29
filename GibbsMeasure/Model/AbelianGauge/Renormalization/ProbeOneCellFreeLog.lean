/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportNumber

/-!
# The one-cell free logarithm `ℓ₀` is even and real on the real axis

QED3.tex 31a47c5 prop:interacting-one-cell l.18197–18202: "`ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`,
`N₀(t) = e^{ℓ₀(t)}`, analytic on `|t| < t_x^+`. It is independent of `c` and of the admitted
placement, is even and real on the real axis". Here the object `ℓ₀` itself, ONE statement with the
sentences "even" and "real on the real axis" as conjuncts, and a witness that applies it.

* `oneCellFreeLog_neg_eq_and_conj_ofReal_eq`: `ℓ₀(-t) = ℓ₀(t)` for every complex `t` and
  `conj ℓ₀(t) = ℓ₀(t)` for every real `t`.
* `oneCellFreeLog_flowFrame_witness`: the statement applied at the datum of
  `exists_probeGain_flowFrame_witness` with the antiperiodic coarse character.

Not here: the analyticity on `|t| < t_x^+` (`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`, a
REDUCTION on the invertibility of the fine operator and the insertion bound on the disc);
`N₀ = e^{ℓ₀}`; the independence of the cell and of the placement (the determinant half under the
block symmetries with coordinate signs is
`sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm`); `|ℓ₀| ≤ B₀` (l.18207); `w_c`
(l.18210–18216).
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section OneCellFreeLog

/-- **`ℓ₀` is even and real on the real axis** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18197–18202: `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)` "is even and real on the real axis"), ONE
statement at the object `ℓ₀`, a THEOREM. Premises left, said first: the coarse character squares
to one (`χ² = 1`, the antiperiodic one of l.948–949), used for "even" only; no other. NOT a
conjunct, said first: "analytic on `|t| < t_x^+`" is
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` at the same object (`C₀ = A_χ`), a REDUCTION
on hF and hop on the disc (the invertibility of the fine block operator and the insertion bound
below one); `N₀ = e^{ℓ₀}` (the level-zero telescope); "independent of `c` and of the admitted
placement" (only the determinant half under block symmetries with coordinate signs is stated,
`sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm`); `|ℓ₀| ≤ B₀` (l.18207); `w_c`
(l.18210–18216). The object: at the level family of the flow (level `k`, sides
`chamberFlowSide L m T K j`, every mass, charge and character family of the levels below), a real
probe `ĉ`, the coarse operator at FBM1's chamber spin data with the standard weights, any regulator
`ρ`, mass `μ` and charge `q`, the seam `A_χ` of the coarse character `α_c`:
`ℓ₀(t) = ∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ) + g(t)`, `g` the trace-log series of
eq:interacting-free-coarse-log (l.18169–18172) at `C₀ = A_χ` (it is `g_D^0` where it converges,
on the disc where hop holds; elsewhere the `tsum` value). Then `ℓ₀(-t) = ℓ₀(t)` for every complex
`t` and `conj ℓ₀(t) = ℓ₀(t)` for every real `t`. Route: term by term (the symmetrized `E_j^d`, the
coarse charge conjugation and reality), not through `N₀` as l.18343–18349. -/
theorem oneCellFreeLog_neg_eq_and_conj_ofReal_eq (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ)
    (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (μ q : ℝ)
    (αc : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (Fin 3) → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * q * αc I) ^ 2 = 1) :
    let ℓ₀ : ℂ → ℂ := fun t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k q (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ t : ℂ, ℓ₀ (-t) = ℓ₀ t) ∧ ∀ t : ℝ, starRingEnd ℂ (ℓ₀ t) = ℓ₀ t := by
  intro ℓ₀
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [ℓ₀]
    rw [sum_accumulatedDeterminant_flow_neg_mul ρ L m T K k mj ej αχ ĉ t,
      tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_neg_mul ρ L k
        (T := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        (N' := L * (L ^ m * chamberFlowSide L m T K k)) rfl μ q αc ĉ hχ t]
  · simp only [ℓ₀]
    rw [map_add, conj_sum_accumulatedDeterminant_flow_ofReal_mul ρ L m T K k mj ej αχ ĉ t,
      conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_ofReal ρ L k
        (T := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        (N' := L * (L ^ m * chamberFlowSide L m T K k)) rfl μ q αc ĉ t]

/-- **`ℓ₀` even and real, APPLIED at the flow's frame** (witness of
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`; QED3.tex 31a47c5 l.18200–18202). NOT shown, said
first: the analyticity, `N₀ = e^{ℓ₀}`, the bound `|ℓ₀| ≤ B₀`, `w_c`, the independence of the cell
and of the placement; that the datum's `η` is `L^{-K}` and that the coarse charge is the print's
`e_*`. Shown: for odd `L ≥ 5`, every stop level `k` and every coarse mass `μ`, at the datum of
`exists_probeGain_flowFrame_witness` (`K = k + 1`, the masses `depthMass L 1 K` at every level,
the antiperiodic characters `α_χ = π/e_j` below `k`, the NONZERO copy `ĉ` of the cell `0` of the
placed probe) and the antiperiodic coarse character (`q = 1`, `α_c = π`, `e^{iπ} = -1`):
`ℓ₀(-t) = ℓ₀(t)` for every complex `t` and `ℓ₀(t)` real for real `t`. -/
theorem oneCellFreeLog_flowFrame_witness {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ} [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) (k : ℕ) (μ : ℝ) :
    ∃ (m T K : ℕ) (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
      (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) (q : ℝ) (αc : Set.powersetCard (Fin 3) 1 → ℝ),
      K = k + 1 ∧ (∀ j, mj j = depthMass L 1 K) ∧
      (∀ j < k, 0 < ej j ∧ ∀ I, αχ j I = Real.pi / ej j) ∧ ĉ ≠ 0 ∧
      (∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η e : ℝ) (p : ℕ) (v : ProbeSpace), ∀ l,
        ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) ∧
      q = 1 ∧ (∀ I, αc I = Real.pi) ∧
      (let ℓ₀ : ℂ → ℂ := fun t ↦
        (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
              (ej j) (αχ j))
            k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
            ((coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
                (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
                (chamberSitePhase L k q (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
      (∀ t : ℂ, ℓ₀ (-t) = ℓ₀ t) ∧ ∀ t : ℝ, starRingEnd ℂ (ℓ₀ t) = ℓ₀ t) := by
  obtain ⟨_CF, _CPph, _γw, m, T, K, mj, ej, αχ, hK, hmj, _hd, hej, β, _z, η, _r, _B, p, v, _h1,
    _h2, _h3, _h4, _h5, _h6, ĉ, _as, _es, _h, _Cβ, e, _t, hĉ0, _ht, hĉ, _h7, _h8, _h9, _h10,
    _h11⟩ := exists_probeGain_flowFrame_witness hρ hρ1 hL hL5 hε hε2 hαh0 hαh1 k
  have hπ : ∀ I : Set.powersetCard (Fin 3) 1,
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (((fun _ ↦ Real.pi) :
        Set.powersetCard (Fin 3) 1 → ℝ) I : ℂ)) ^ 2 = 1 := fun I ↦ by
    simp only [Complex.ofReal_one, mul_one]
    rw [mul_comm, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨m, T, K, mj, ej, αχ, ĉ, 1, fun _ ↦ Real.pi, hK, hmj, hej, hĉ0, ⟨β, η, e, p, v, hĉ⟩,
    rfl, fun _ ↦ rfl,
    oneCellFreeLog_neg_eq_and_conj_ofReal_eq ρ L m T K k mj ej αχ μ 1 (fun _ ↦ Real.pi) ĉ hπ⟩

end OneCellFreeLog

end AbelianGauge
