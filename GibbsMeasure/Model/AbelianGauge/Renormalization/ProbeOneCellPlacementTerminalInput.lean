/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogIndependence
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioTerminalInput

/-!
# The placement and the independence of the one-cell free logarithm at a given terminal constant

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18202) through the chain of the terminal input
at the seam, with the bound `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` (weight one, eq:interacting-terminal-input
l.17409–17413) as a PREMISE at a given `𝒮 ≥ 1`, in place of the existential constant: `ℓ₀` at two
probes whose fine ratios agree, `ℓ₀` under the lattice symmetries of the fine torus, `ℓ₀` at every
cell and lattice placement of the placed probe, and with `N₀ = e^{ℓ₀}` at every cell. The
constants that stay existential come from the level-family statements and do not depend on `𝒮`.

* `exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq_of_terminalInput`
* `exists_chargeCeiling_oneCellFreeLog_connectionAct_eq_of_terminalInput`
* `exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput`
* `exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement_of_terminalInput`

## References

* QED3.tex 31a47c5: l.948–949, l.17409–17413, l.17440, l.18186–18202, l.18236–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator NNReal

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **`ℓ₀` agrees at two probes whose fine ratios agree, at a given terminal constant: a
REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18200–18201, proof l.18236–18238). PREMISE, named
first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413) at the stop level, the mass `L^k m₀`, the charge `q_k` and the character `α_k`, for
a given `𝒮 ≥ 1`. WEAKER than the print, said
first: the hypotheses of `exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq` (real characters
with `χ² = 1`, the base the seam `A_χ`, the stop clause of each probe), with its ceiling `ē₀` and
its threshold `M₀` those of the level family and of the determinant part alone (chosen after
`(ρ, L, ε)`, independent of `𝒮`); l.18190 at the given `𝒮`, not at the calibrated `𝒮` of l.17440
unless the given one is it. The `let`s and the conclusion are that statement's. Proof: that
statement's, with the premise forms
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput`,
`norm_insertion_chamberProbe_le_of_mem_ball` and
`det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball` in place of the existential ones.
BINDER ORDER: that statement's without `∃ 𝒮`; `∀ 𝒮, 1 ≤ 𝒮` and the premise before l.18190. -/
theorem exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq_of_terminalInput {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ ĉ' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
        (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ' l| ≤ Cβ / e) →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let a : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun ĉ₀ t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ₀ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a ĉ₀ t 0 +
              chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ ĉ' t = N₀ ĉ t) →
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), ℓ₀ ĉ' t = ℓ₀ ĉ t := by
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput hρ hρ1 L
      hL hL5 hε hε2
  obtain ⟨a', -, ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂,
    max M₁ (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2),
    fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ
      hes1 hesh ĉ ĉ' hĉ hĉ' 𝒮 h𝒮 hS hcond ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀ hN
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hstep : ∀ j, j < k → q j ≤ q (j + 1) := fun j hj ↦ by
    rw [hq j hj]
    exact le_mul_of_one_le_left (hq0 j hj).1.le (Real.one_le_rpow hL1 (by norm_num))
  have hmono' : ∀ d j, j + d ≤ k → q j ≤ q (j + d) := by
    intro d
    induction d with
    | zero => intro j _; exact le_rfl
    | succ d ih => intro j hj; exact (ih j (by omega)).trans (hstep (j + d) (by omega))
  have hmono : ∀ j, j < k → q j ≤ q k := fun j hj ↦ by
    have h1 := hmono' (k - j) j (by omega)
    rwa [show j + (k - j) = k by omega] at h1
  have hq0' : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₁ := fun j hj ↦
    ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _)⟩
  have hexp : ∀ c : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * |c l| ≤ Cβ / e) →
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ c t = Complex.exp (ℓ₀ c t) :=
    fun c hc ↦
    H₁ m T K hLM hodd h4 ((le_max_left _ _).trans hM₀) q m₀ αχ k hk hlev hq0' hq hα hχ hm₀
      hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh c hc 𝒮 h𝒮 hS hcond
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := by
    by_contra hne
    have hne' : e ≤ 0 := not_lt.1 hne
    nlinarith
  have hρx : 0 < q k ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hsh hCβ)
  have hrad : q k ^ (3 * ε) / (√h * Cβ) * (Cβ / e) ≤ q k ^ (-1 + 3 * ε) := by
    have hA : 0 ≤ q k ^ (3 * ε) := Real.rpow_nonneg hes0.le _
    rw [show (-1 + 3 * ε) = 3 * ε - 1 by ring, Real.rpow_sub_one hes0.ne', div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (mul_pos hsh hCβ) he) hes0]
    nlinarith [mul_le_mul_of_nonneg_left hesh (mul_nonneg hA hCβ.le)]
  have hcont : ∀ c : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * |c l| ≤ Cβ / e) →
      ContinuousOn (ℓ₀ c) (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ))) := by
    intro c hc
    have hP := H₂ m T K k hLM hodd h4 ((le_max_right _ _).trans hM₀) hlev
      mj ej αχ
      (fun j hj ↦ ⟨hm₀.le, by
        change m₀ ≤ 1 / ((L ^ j : ℕ) : ℝ)
        rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j)]
        linarith [hm1 j hj.le], (hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _), hχ j hj⟩)
      (fun _ ↦ q k ^ (-1 + 3 * ε))
      (fun j hj ↦ ⟨(Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (hq0 j hj).1 (hmono j hj) (by linarith)), le_rfl⟩)
      (Real.rpow_pos_of_pos hes0 _) c (q k ^ (3 * ε) / (√h * Cβ))
      (fun l ↦ (mul_le_mul_of_nonneg_left (hc l) hρx.le).trans hrad)
    have hg := analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ L k (T := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
      (N' := L * (L ^ m * chamberFlowSide L m T K k)) rfl μ qc c
      (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)
      Metric.isOpen_ball
      (fun t ht ↦ det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball hρ.le hρ1 L hL
        (by omega) k hk (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm qc αc c hes0 hes1 hh
        hCβ hesh hε.le (abs_of_pos hes0).le hc h𝒮 hS hcond ht)
      (fun t ht ↦ (norm_insertion_chamberProbe_le_of_mem_ball hρ.le hρ1 L hL (by omega) k hk
        (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm qc αc c hes0 hes1 hh hCβ hesh hε.le
        (abs_of_pos hes0).le hc h𝒮 hS hcond ht).2.trans_lt (by norm_num))
    exact (hP.add hg).continuousOn
  refine Complex.eqOn_of_exp_comp_eqOn (convex_ball _ _).isPreconnected (hcont ĉ' hĉ')
    (hcont ĉ hĉ) (fun s hs ↦ ?_) (Metric.mem_ball_self hρx) ?_
  · change Complex.exp (ℓ₀ ĉ' s) = Complex.exp (ℓ₀ ĉ s)
    rw [← hexp ĉ' hĉ' s hs, ← hexp ĉ hĉ s hs]
    exact hN s hs
  · simp only [ℓ₀, zero_mul]

/-- **`ℓ₀` is invariant under the lattice symmetries of the fine torus, at a given terminal
constant: a REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18201, proof l.18237–18238). PREMISE, named
first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413) at the stop level, the mass `L^k m₀`, the charge `q_k` and the character `α_k`, for
a given `𝒮 ≥ 1`.
WEAKER than the print, said first: the hypotheses of
`exists_chargeCeiling_oneCellFreeLog_connectionAct_eq` (the antiperiodic character
`e^{i q_0 α_0{ν}} = -1` at the fine level, l.948–949, beside `χ² = 1`; any affine signed
permutation `g`), with the ceiling `ē₀` and the threshold `M₀` of
`exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq_of_terminalInput`, independent of `𝒮`;
l.18190 at the given `𝒮`, not at the calibrated `𝒮` of l.17440 unless the given one is it. The
`let`s and the conclusion are that statement's. BINDER ORDER: that statement's without `∃ 𝒮`;
`∀ 𝒮, 1 ≤ 𝒮` and the premise before l.18190. -/
theorem exists_chargeCeiling_oneCellFreeLog_connectionAct_eq_of_terminalInput {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      ∀ g : AffineSignedPerm (Fin 3),
      (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
    let a : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun ĉ₀ t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ₀ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a ĉ₀ t 0 +
              chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      N₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = N₀ ĉ t) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      ℓ₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = ℓ₀ ĉ t := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq_of_terminalInput hρ hρ1 L hL hL5
      hε hε2
  refine ⟨ē₀, hē₀, M₀, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1
    μm hμm0 hμm e h Cβ hh hCβ hes1 hesh ĉ hĉ 𝒮 h𝒮 hS hcond g hanti ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀
  have hreal : ∀ l, (((connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re : ℝ) : ℂ) =
      connectionAct g (fun l ↦ (ĉ l : ℂ)) l := fun l ↦
    Complex.ext (Complex.ofReal_re _) (by
      rw [Complex.ofReal_im, im_connectionAct_eq_zero g (fun l ↦ Complex.ofReal_im (ĉ l)) l])
  have hĉ' : ∀ l, ((L ^ k : ℕ) : ℝ) * |(connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re| ≤
      Cβ / e := by
    rintro ⟨y, ν⟩
    have hu : |(((g.right.left ν : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (g.right.left ν) with h1 | h1 <;> simp [h1]
    simp only [connectionAct_apply_mk, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    rw [hu, one_mul]
    exact hĉ _
  have hfam : ∀ t : ℂ, a (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t 0 =
      connectionAct g (a ĉ t 0) := by
    intro t
    by_cases hP : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
        L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))
    · simp only [a, dite_eq_left hP, hreal]
      exact (connectionAct_mul_comp_linkCongr hP g _ t (fun l ↦ (ĉ l : ℂ))).symm
    · simp only [a, dite_eq_right hP]
      exact (map_zero (connectionAct g)).symm
  have hNeq : ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      N₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = N₀ ĉ t := by
    intro t _
    have e1 := det_sum_bondDifferenceC_linkPhaseC_connectionAct_add_chamberSeamField
      (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ρ m₀ (q 0) hanti g (a ĉ t 0)
    rw [← hfam t] at e1
    exact congrArg (· / _) e1
  exact ⟨hNeq, H m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ
    hh hCβ hes1 hesh ĉ _ hĉ hĉ' 𝒮 h𝒮 hS hcond hNeq⟩

/-- **`ℓ₀` at the placed probe is independent of the cell and of the lattice placement, at a
given terminal constant: a REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18201, proof l.18237–18238). PREMISE, named
first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413) at the stop level, the mass `L^k μ̂_K`, the charge `q_k` and the character `α_k`, for
a given `𝒮 ≥ 1`.
WEAKER than the print, said first: the hypotheses of
`exists_chargeCeiling_oneCellFreeLog_cell_placement_eq` (the second placement `v + η w`,
`w ∈ ℤ³`, with only `v` under the cube condition and no `v ∈ ηℤ³`; the antiperiodic character at
the fine level, l.948–949, beside `χ² = 1`), with the ceiling `ē₀` and the threshold `M₀` of
`exists_chargeCeiling_oneCellFreeLog_connectionAct_eq_of_terminalInput`, independent of `𝒮`;
l.18190 at the given `𝒮`, not at the calibrated `𝒮` of l.17440 unless the given one is it. The
`let`s and the conclusion are that statement's. BINDER ORDER: that statement's without `∃ 𝒮`;
`∀ 𝒮, 1 ≤ 𝒮` and the premise before l.18190. -/
theorem exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_oneCellFreeLog_connectionAct_eq_of_terminalInput hρ hρ1 L hL hL5 hε
      hε2
  refine ⟨ē₀, hē₀, M₀, fun m T K k hLM hodd h4 hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ
    hanti β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    𝒮 h𝒮 hS hcond ↦ ?_⟩
  intro mj ej μ qc αc ℓ₀
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη hLk) hah
  have hesh : q k ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hm K
  have hm1 : ∀ j, j ≤ k → (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := by
    intro j hj
    have h1 := depthMass_le_one_div_pow_of_le hL1 hm (hj.trans hkK)
    rw [Nat.cast_pow] at h1
    calc (L : ℝ) ^ j * depthMass L mbar K ≤ (L : ℝ) ^ j * (1 / (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0.le j)
      _ = 1 := by field_simp
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hpl)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v 0 (ĉ 0) (hĉ 0)).2.2.2
  have HG : ∀ G : AffineSignedPerm (Fin 3),
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (fun l ↦ (connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) l).re) t = ℓ₀ (ĉ 0) t :=
    fun G ↦ (H m T K hLM hodd h4 hM₀ q (depthMass L mbar K) αχ k hk hlev hq0 hq hα hχ hm0 hm1
      μm hμm0 hμm e h (2 * √h * (1 + h + 3 * h ^ 2) * B) hh hCβ hes1 hesh (ĉ 0) hcl 𝒮 h𝒮
      hS hcond G hanti).2
  have hreal : ∀ (G : AffineSignedPerm (Fin 3)) (ĉ₁ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (fun l ↦ (ĉ₁ l : ℂ)) = connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) →
        ĉ₁ = fun l ↦ (connectionAct G (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
    intro G ĉ₁ hG
    funext l
    rw [← congrFun hG l, Complex.ofReal_re]
  have hcast : ∀ (v' : ProbeSpace) (ĉ₁ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ₁ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v' β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c, (fun l ↦ (ĉ₁ c l : ℂ)) = fun l ↦ ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v' β c) (LatticeLink.equivCubicalCell l) : ℂ) := by
    intro v' ĉ₁ hĉ₁ c
    funext l
    rw [hĉ₁ c l, Complex.ofReal_mul]
  have hcell : ∀ c, ĉ c = fun l ↦ (connectionAct (blockSymm 1 ⟨halfWallCoverSign c, 1⟩
      (fun μ ↦ if Even (c μ) then ((c μ / 2 * p : ℕ) : ℤ) else (((c μ / 2 + 1) * p : ℕ) : ℤ)))
        (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
    intro c
    refine hreal _ _ ?_
    rw [hcast v ĉ hĉ c, hcast v ĉ hĉ 0]
    exact cellProbe_eq_connectionAct_wallSymm p η v β c _
  refine ⟨fun c c' t ht ↦ ?_, fun w ĉ' hĉ' c c' t ht ↦ ?_⟩
  · rw [hcell c, hcell c']
    exact (HG _ t ht).trans (HG _ t ht).symm
  · have hĉw : ĉ' c' = fun l ↦ (connectionAct (blockSymm 1 ⟨halfWallCoverSign c', 1⟩
        (fun μ ↦ if Even (c' μ) then ((c' μ / 2 * p : ℕ) : ℤ)
          else (((c' μ / 2 + 1) * p : ℕ) : ℤ)) * blockSymm 1 1 w)
        (fun l ↦ (ĉ 0 l : ℂ)) l).re := by
      refine hreal _ _ ?_
      rw [hcast (v + latticePoint η w) ĉ' hĉ' c', hcast v ĉ hĉ 0]
      exact cellProbe_add_latticePoint_eq_connectionAct p η v w β c' _
    rw [hĉw, hcell c]
    exact (HG _ t ht).trans (HG _ t ht).symm

/-- **`N₀(t) = e^{ℓ₀(t)}` at every cell, with `ℓ₀` independent of the cell and of the lattice
placement, at a given terminal constant: a REDUCTION on the terminal input at the seam** (QED3.tex
31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200 and the
independence of `c` and of the placement l.18200–18202, at `θ = 0`). PREMISE, named
first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413) at the stop level, the mass `L^k μ̂_K`, the charge `q_k` and the character `α_k`, for
a given `𝒮 ≥ 1`.
WEAKER than the print, said first: the hypotheses of
`exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement` (the placement class
`v + η w`, `w ∈ ℤ³`, only `v` under the cube condition; the antiperiodic character beside
`χ² = 1`), with the exponent `a'`, the ceiling `ē₀` (the smaller of two) and the threshold `M₀`
(the larger of two) independent of `𝒮`; l.18190 at the given `𝒮`, the same `𝒮` in both
conjuncts, not at the calibrated `𝒮` of l.17440 unless the given one is it. The `let`s and the
conclusion are that statement's. Proof: the premise forms
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput` at
every cell and `exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput`. NOT
stated: the bounds l.18204–18208, `w_c`. BINDER ORDER: that statement's without `∃ 𝒮`;
`∀ 𝒮, 1 ≤ 𝒮` and the premise before l.18190. -/
theorem exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement_of_terminalInput
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ c : Fin 3 → ℕ,
      AnalyticOnNhd ℂ (ℓ₀ (ĉ c))
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ c t = Complex.exp (ℓ₀ (ĉ 0) t)) ∧
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t := by
  obtain ⟨a', ha', ē₁, hē₁, M₁, HP⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput hρ
      hρ1 L hL hL5 hε hε2 hαh0 hαh1
  obtain ⟨ē₂, hē₂, M₂, HI⟩ :=
    exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput hρ hρ1 L hL hL5 hε
      hε2
  refine ⟨a', ha', min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun m T K k hLM hodd h4 hthr hM₀ hk
    hlev mbar hm q αχ hq0 hq hα hχ hanti β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he
    hes1 hes hah ĉ hĉ μm hμm0 hμm 𝒮 h𝒮 hS hcond ↦ ?_⟩
  intro N₀ mj ej μ qc αc ℓ₀
  have HI' := HI m T K k hLM hodd h4 ((le_max_right _ _).trans hM₀) hk hlev mbar hm q αχ
    (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩) hq hα hχ hanti β z η r B
    hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm 𝒮 h𝒮 hS
    hcond
  have HP' := fun c : Fin 3 → ℕ ↦ HP m T K k hLM hodd h4 hthr ((le_max_left _ _).trans hM₀) hk
    hlev mbar hm q αχ (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _)⟩) hq hα hχ
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah (ĉ c) (hĉ c) μm hμm0
    hμm 𝒮 h𝒮 hS hcond
  refine ⟨fun c ↦ ⟨(HP' c).1, fun t ht ↦ ((HP' c).2 t ht).trans
    (congrArg Complex.exp (HI'.1 c 0 t ht))⟩, HI'.1, HI'.2⟩

end AbelianGauge
