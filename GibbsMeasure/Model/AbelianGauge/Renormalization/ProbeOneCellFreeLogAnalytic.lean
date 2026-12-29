/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogPlacement

/-!
# The one-cell free logarithm at a general real stop probe: analytic, and `N₀ = e^{ℓ₀}`

QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200, at any
real field `ĉ` on the stop torus with the stop clause (not only the placed probe).

* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_fineRatio_eq_exp`: `ℓ₀(ĉ)` is analytic
  on the printed disc and `N₀(ĉ) = e^{ℓ₀(ĉ)}` there; one statement.

## References

* QED3.tex 31a47c5: l.948–949, l.17253–17254, l.17919–17941, l.18185–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped Matrix.Norms.L2Operator Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- **`ℓ₀` at a general real stop probe is analytic on the printed disc, and `N₀ = e^{ℓ₀}` there**
(QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200: "The
free ratio `N_0` has the logarithm `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`, `N_0(t) = e^{ℓ_0(t)}`,
analytic on `|t| < t_x^+`"), ONE statement, a THEOREM, at ANY real stop probe `ĉ` (not only the
placed probe of eq:interacting-marked-connections). WEAKER than the print, said first: the frame of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball` (label RV141-a (1)–(5)): one
charge ceiling `ē₀`, one constant `𝒮 ≥ 1` and one cube threshold `M₀` after `(ρ, L, ε)`, odd
`L ≥ 5`, `ε ≤ 1/2`, the level data, real characters with `χ² = 1` below `k`, `e_* = q_k ≤ 1`,
`e_* ≤ e √h`, the masses `L^j m₀ ≤ 1`, the base the seam `A_χ`; the first clause of l.18190 at the
statement's `𝒮` (not the calibrated `𝒮` of l.17440); the probe any real field on the stop torus
with the stop clause `L^k |ĉ| ≤ C_β / e` (l.17253–17254). STATEMENT: with the `let`s of
`exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq` (the level family `a(ĉ)`, the fine ratio
`N₀(ĉ)` at `a(ĉ)(t)_0 + A_χ`, and `ℓ₀(ĉ)`), `ℓ₀(ĉ)` is analytic on
`|t| < t_x^+ = e_*^{3ε}/(√h C_β)` (l.17923) and `N₀(ĉ)(t) = e^{ℓ₀(ĉ)(t)}` there. Not stated:
evenness and reality on the real axis, the bounds l.18204–18208, `w_c`. Proof: the identity from
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`; the determinant part is
analytic by `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` (at the constant
radius `e_*^{-1+3ε}`) and the trace-log series by
`analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add` (with
`exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball` and
`exists_norm_insertion_chamberProbe_le_of_mem_ball`). BINDER ORDER: as
`exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq` with one probe and its stop clause. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_fineRatio_eq_exp {ρ : ℝ}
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
    AnalyticOnNhd ℂ (ℓ₀ ĉ) (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ ĉ t = Complex.exp (ℓ₀ ĉ t) := by
  obtain ⟨ē₁, hē₁, 𝒮₁, h𝒮₁, M₁, H₁⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball hρ hρ1 L hL hL5 hε hε2
  obtain ⟨a', -, ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨𝒮₃, h𝒮₃, M₃, H₃⟩ :=
    exists_norm_insertion_chamberProbe_le_of_mem_ball hρ hρ1 L hL (by omega)
  obtain ⟨𝒮₄, h𝒮₄, M₄, H₄⟩ :=
    exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball hρ hρ1 L hL (by omega)
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max 𝒮₁ (max 𝒮₃ 𝒮₄), le_max_of_le_left h𝒮₁,
    max M₁ (max (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2) (max M₃ M₄)),
    fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ
      hes1 hesh ĉ hĉ hcond ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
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
  have hg₁ : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1)))
      (div_nonneg (by norm_num) hμm0.le)
  have hS : ∀ 𝒮' : ℝ, 1 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ (max 𝒮₃ 𝒮₄) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro 𝒮' h1 h2
    refine le_trans ?_ hcond
    have hsq : 𝒮' ^ 2 ≤ (max 𝒮₁ (max 𝒮₃ 𝒮₄)) ^ 2 := by nlinarith
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hes0.le _)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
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
      hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh c hc (hS 𝒮₁ h𝒮₁ (le_max_left _ _))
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
  have hana : ∀ c : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * |c l| ≤ Cβ / e) →
      AnalyticOnNhd ℂ (ℓ₀ c) (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ))) := by
    intro c hc
    have hP := H₂ m T K k hLM hodd h4 ((le_max_of_le_right (le_max_left _ _)).trans hM₀) hlev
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
      (fun t ht ↦ H₄ k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4
        ((le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hM₀) hK2 μ μm
        hμm0 hμm (hm1 k le_rfl) qc αc c e (q k) h Cβ ε hes0 hes1 hh hCβ hesh hε.le
        (abs_of_pos hes0).le hc (hS 𝒮₄ h𝒮₄ (le_max_of_le_right (le_max_right _ _))) t ht)
      (fun t ht ↦ (H₃ k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4
        ((le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hM₀) hK2 μ μm
        hμm0 hμm (hm1 k le_rfl) qc αc c e (q k) h Cβ ε hes0 hes1 hh hCβ hesh hε.le
        (abs_of_pos hes0).le hc (hS 𝒮₃ h𝒮₃ (le_max_of_le_right (le_max_left _ _))) t
        ht).2.trans_lt (by norm_num))
    exact hP.add hg
  exact ⟨hana ĉ hĉ, hexp ĉ hĉ⟩

end AbelianGauge
