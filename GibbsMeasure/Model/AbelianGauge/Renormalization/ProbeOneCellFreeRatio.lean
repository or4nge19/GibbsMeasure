/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFineRatio
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog

/-!
# `N₀ = e^{ℓ₀}` for the fine ratio at the level family of a real stop probe

QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log (l.18195–18198):
"The free ratio `N_0` has the logarithm `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`,
`N_0(t) = e^{ℓ_0(t)}`", with the proof l.18220–18238 ("Triangularizing the matrix identifies its
exponential with `det D_*(c_θ + t ĉ_c)/det D_*(c_θ)`. Combine this with
eq:interacting-determinant-telescope"), at `θ = 0`.

* `exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`: `N₀(t) = exp ℓ₀(t)` on the
  printed disc `|t| < t_x^+`, at the object `ℓ₀` of `oneCellFreeLog_neg_eq_and_conj_ofReal_eq`.

## References

* QED3.tex 31a47c5: l.15886–15890, l.17919–17941, l.17991–18027, l.18169–18172, l.18185–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- Label RV141-a. `N₀ = e^{ℓ₀}` FOR THE FINE RATIO AT THE LEVEL FAMILY OF A REAL STOP PROBE, AT θ =
0, IN AN EXISTENTIAL FRAME; A THEOREM (no premise is another statement's conclusion). QED3.tex
31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18198, proof
l.18220–18235. Said first. (1) THE FRAME: one charge ceiling ē₀, one constant 𝒮 ≥ 1 and one cube
threshold M₀ are bound after (ρ, L, ε), before the cube exponent m (M = L^m), the volume data (T,
K), the stop level k, the charges, masses, characters and the probe. The ceiling does not depend on
M: that is proved here, it implies the statement in the print's order (M before the charge ceilings,
l.20847–20849, l.21145–21149), and the statement claims no bound (the print's charge conditions that
contain M, l.11252–11262 and l.8438, serve bounds). That the print's ceilings and its 𝒮 =
C^F(24/γ^F)³ (l.17440) meet ē₀ and 𝒮 is not shown. (2) THE CONDITION l.18190 is taken in the print's
form 2 g₁ C_K' e_*^{2ε} ≤ 1/2, C_K' = 1328 𝒮², at the statement's own 𝒮 and at any lower mass μ₋ ≤
L^k m₀ (the print: μ₋ = L⁻³, l.17309): it is the print's hypothesis only if 𝒮 ≤ C^F(24/γ^F)³, which
is not shown; it holds at every stop charge with e_*^{2ε} ≤ (4 g₁ · 1328 𝒮²)⁻¹. (3) THE PROBE is any
real ĉ on the stop torus, and the hypotheses on (e, h, C_β) with the ball say together L^k |t| |ĉ|_∞
< e_*^{-1+3ε} (e_*|𝒞(t)|_∞ < e_*^{3ε}, l.17931); this set contains the printed disc |t| < t_x^+
(l.17923) when (e, h, C_β) are the print's and the stop clause l.17253–17254 holds; C_β = 0
(l.17926) is excluded. The statement is NOT instantiated at the placed probe: that its fine ratio is
the print's N_0 of eq:response-free-ratio (l.15886–15890, l.18003–18007) is
`ofReal_mul_levelFamily_zero_eq` with `linkPhaseC_levelFamily_zero_add_chamberSeamField`, not
composed here. (4) The base is the seam A_χ (the print's zero connection, Divergences
DEF-W111-CHAR); the characters satisfy χ² = 1 (the antiperiodic one is the instance). (5) Hypotheses
weaker than the print's, which the print's data satisfy: odd L ≥ 5, 0 < ε ≤ 1/2 (print ε < 1/3,
l.17941), e_* ≤ 1, e_* ≤ e√h (l.17933), L^k m₀ ≤ 1 (l.17309). (6) Of
eq:interacting-one-cell-conditions only the first clause is used; eq:interacting-factor-conditions,
eq:interacting-small-complex-mass and r_* > 31L+16 (l.18186–18188) are not used. NOT STATED: the
analyticity on |t| < t_x^+ (l.18200), the independence of c and of the placement, the bounds
l.18204–18208, w_c. No statement applies this theorem at a datum.
**`N₀(t) = e^{ℓ₀(t)}` on the printed disc** (QED3.tex 31a47c5 prop:interacting-one-cell,
eq:interacting-one-cell-free-log l.18195–18198, proof l.18220–18238, at `θ = 0`), a THEOREM, at the
object `ℓ₀` of `oneCellFreeLog_neg_eq_and_conj_ofReal_eq` with `(mj, ej, α_χ, μ, q, α_c)` given by
the `let`s `(m₀, q, α_χ, L^k m₀, q_k, α_k)`. HYPOTHESES BEYOND l.18186–18194, said first: one charge
ceiling `ē₀`, one constant `𝒮 ≥ 1` (the terminal input at the seam; the print calibrates
`𝒮 = C^F (24/γ^F)³`, l.17440) and one cube threshold `M₀` after `(ρ, L, ε)`; odd `L ≥ 5`,
`ε ≤ 1/2`, `L ∣ M`, `M/L` odd, `4L < M` (`M = L^m`); the level data (`j + 1 ≤ K`,
`m + 2 ≤ T + (K - (j+1))` below `k`, `k ≥ 1`); the charges `0 < q_j ≤ ē₀`, `q_{j+1} = L^{1/2} q_j`,
the stop charge `e_* := q_k` with `e_* ≤ 1` and `e_* ≤ e √h` (l.17933); real characters with
`χ² = 1` (the antiperiodic one is the instance) and `α_{j+1} = L^{-1/2} α_j` below `k`; masses
`L^j m₀ ≤ 1` for `j ≤ k` and a lower mass `0 < μ₋ ≤ L^k m₀` (the `g_1` of l.17784); the stop
clause `L^k |ĉ| ≤ C_β / e` on any real probe, with `0 < C_β` (the print's case `C_β = 0`,
l.17926, is excluded; l.17253–17254; at the placed probe
`stopClauses_mul_periodizedSource_referenceCellForm`); the base is the seam `A_χ` (`g_D^0`; the
print's zero connection is the seam). The first clause of eq:interacting-one-cell-conditions
(l.18190, `2 g_1 C_K' e_*^{2ε} ≤ 1/2`, `C_K' = 1328 𝒮²`) is a hypothesis at the statement's own
`𝒮`, as label RV141-a (2) says; its other three clauses and `r_* > 31L+16` are not used. The
memberships in `G̃_j` at every level that the telescope uses are PROVED
(`exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball`): no premise is another
statement's conclusion. NOT stated: the analyticity, the independence of `c` and of the placement,
the bounds l.18204–18208, `w_c`; that the fine argument `q_0 a(t)_0` is the print's `B_t`
(l.18002–18007) is `ofReal_mul_levelFamily_zero_eq`. STATEMENT: with the level family
`a(t)_j = L^{(k-j)/2} t ĉ` of `t ĉ` (read on the level-`j` torus),
`N₀(t) = det D_0(a(t)_0 + A_χ)/det D_0(A_χ)` (`D_0(B) = D_B + m₀`, the fine chamber operator at the
charge `q_0`) and `ℓ₀(t) = ∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ) + g(t)`, `g` the trace-log series of
eq:interacting-free-coarse-log (l.18169–18172) at the seam: `N₀(t) = exp ℓ₀(t)` for
`|t| < t_x^+ = e_*^{3ε}/(√h C_β)`. Proof: the telescope at the family, the insertion bound
`‖D_k(A_χ)⁻¹ (D_k(t ĉ + A_χ) - D_k(A_χ))‖ ≤ 1/2`
(`exists_norm_insertion_chamberProbe_le_of_mem_ball`) and the exponential of the trace-log series
(`Matrix.exp_tsum_trace_log_inv_mul`). BINDER ORDER:
`ρ, L, ε`; `∃ ē₀`, `∃ 𝒮`, `∃ M₀`; `m T K`; `q m₀ α_χ k` with their conditions; `μ₋`; `e h C_β`;
`ĉ`; l.18190; the `let`s; `t`. -/
theorem exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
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
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let a : ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : ℂ → ℂ := fun t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a t 0 +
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
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) +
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
    ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ t = Complex.exp (ℓ₀ t) := by
  obtain ⟨ē₀, hē₀, M₁, H₁⟩ :=
    exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball hρ hρ1 L hL hL5 hε hε2
  obtain ⟨𝒮, h𝒮, M₂, H₂⟩ :=
    exists_norm_insertion_chamberProbe_le_of_mem_ball hρ hρ1 L hL (by omega)
  refine ⟨ē₀, hē₀, 𝒮, h𝒮, max M₁ M₂, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ
    hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh ĉ hĉ hcond ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀ t ht
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hK2 : 2 ≤ chamberFlowSide L m T K k := by
    have h1 := hlev (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    unfold chamberFlowSide
    calc 2 ≤ L ^ 1 := by rw [pow_one]; omega
      _ ≤ L ^ (T + (K - k) - m - 1) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have h4a := (H₁ m T K hLM hodd h4 ((le_max_left _ _).trans hM₀) q m₀ αχ k hk hlev hq0 hq hα hχ
    hm₀ (fun j hj ↦ hm1 j hj.le) e h Cβ hh hCβ hes1 hesh ĉ hĉ t ht).2.2.2
  have hX := (H₂ k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4
    ((le_max_right _ _).trans hM₀) hK2 ((L : ℝ) ^ k * m₀) μm hμm0 hμm (hm1 k le_rfl) (q k) (αχ k)
    ĉ e (q k) h Cβ ε hes0 hes1 hh hCβ hesh hε.le (abs_of_pos hes0).le hĉ hcond t ht).2
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw0 : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦
    (standardWeights_pos i).le
  have hD := isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 sum_smul_bondDirection_standard
    hρ.le L (by omega) k hk
    (rfl : L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (mul_pos (pow_pos hL0 k) hm₀) (q k) (αχ k)
  have hexp := Matrix.exp_tsum_trace_log_inv_mul hD
    (spectralRadius_lt_one_of_norm_lt_one (hX.trans_lt (by norm_num)))
  rw [add_sub_cancel] at hexp
  refine h4a.trans ((congrArg (Complex.exp _ * ·) hexp.symm).trans ?_)
  exact (Complex.exp_add _ _).symm

end AbelianGauge
