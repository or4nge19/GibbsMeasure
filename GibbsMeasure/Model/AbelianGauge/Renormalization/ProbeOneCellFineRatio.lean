/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroDeterminantFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks

/-!
# The fine ratio at the level family of a stop probe on the printed disc

QED3.tex 31a47c5 eq:interacting-determinant-telescope (l.17991–18000) at the rescaled connections
of a stop probe (eq:interacting-connection-rescaling l.17110), with the membership in `G̃_j` that
the telescope uses proved, not assumed (the sup ball, not the print's `𝔛_j` of l.17926–17941).

* `exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball`: the family
  `a(t)_j = L^{(k-j)/2} t ĉ` obeys `a_j = (a_{j+1})_L`, `a_k = t ĉ`, lies in `G̃_j` after the seam
  below `k`, and `det D_0(a_0 + A_χ)/det D_0(A_χ) =
  exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)) · det D_k(t ĉ + A_χ)/det D_k(A_χ)`.

## References

* QED3.tex 31a47c5: l.17110, l.17253–17254, l.17919–17941, l.17991–18027.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- Label RV141-b. eq:interacting-determinant-telescope (QED3.tex 31a47c5 l.17991–17997) AT THE
LEVEL FAMILY OF A REAL STOP PROBE, WITH THE DOMAIN THAT THE CARRIER'S TELESCOPE ASKS PROVED; A
THEOREM IN AN EXISTENTIAL FRAME. Said first: the third conjunct is membership of a(t)_j + A_χ in the
sup ball e_j^{-1+ε} of G̃_j (l.7215–7219), from the sup clause of the stop bound only; it is NOT the
print's sentence 'all the rescaled connections a(t)^{[j]} belong to 𝔛_j' (l.17929–17930): the
thresholds e_j^{-1+2ε} (sup) and e_j^{-1+3ε} (first differences) of l.17941–17943 are not stated,
and the first-difference part of |a(t)|_ext (l.17934–17936) is not a hypothesis. The frame: one
ceiling ē₀ and one cube threshold M₀ after (ρ, L, ε), before the cube exponent, the volume, the stop
level and the data (those of exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul;
uniform in M as a theorem, label RV141-a (1)). The family is the closed form L^{(k−j)/2} t ĉ in the
carrier's link normalisation (link value = η_j × the print's a^{[j]}); the first two conjuncts prove
that it is the descending family a_j = (a_{j+1})_L with top t ĉ. The probe, the set of marks, the
seam, the characters and the weaker hypotheses as in label RV141-a (3)–(5). Only
exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball applies it.
**eq:interacting-determinant-telescope at the level family of a stop probe on the printed
disc** (QED3.tex 31a47c5 l.17926–17941, l.17991–18027, eq:interacting-connection-rescaling
l.17110), a THEOREM: the membership in `G̃_j` that the telescope uses is proved, not assumed.
WEAKER THAN THE PRINT, said first: one charge ceiling `ē₀` and one cube threshold `M₀` after
`(ρ, L, ε)` (those of `exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul`); odd
`L ≥ 5`, `ε ≤ 1/2` (the print has `ε < 1/3`, l.17941), `L ∣ M`, `M/L` odd, `4L < M` (`M = L^m`),
the level data (`j + 1 ≤ K`, `m + 2 ≤ T + (K - (j+1))` below `k`, `k ≥ 1`); the charges
`0 < q_j ≤ ē₀` with `q_{j+1} = L^{1/2} q_j` (so `e_j = L^{-(k-j)/2} e_*`, l.17940, at the stop
charge `e_* := q_k`), `e_* ≤ 1`, `e_* ≤ e √h` (l.17933), `0 < C_β` (the print's case `C_β = 0`,
l.17926, is excluded), real characters with `χ² = 1` (the antiperiodic one is the instance) and
`α_{j+1} = L^{-1/2} α_j`, and masses `L^j m₀ ≤ 1` below `k`; the level domain is the sup ball
`e_j^{-1+ε}` of `G̃_j` (the thresholds of
`𝔛_j`, l.17941–17943, are not stated); the print's zero connection is the seam `A_χ`.
GENERALISATION: any real probe `ĉ` with the stop sup clause `L^k |ĉ| ≤ C_β / e` (l.17253–17254; at
the placed probe `stopClauses_mul_periodizedSource_referenceCellForm`). STATEMENT: for
`|t| < t_x^+ = e_*^{3ε}/(√h C_β)` (l.17923) the family `a_j(l) = L^{(k-j)/2} t ĉ(l)` (`l` read
through the identification of the level-`j` torus with the level-`k` torus, `0` off it) obeys
`a_j = (a_{j+1})_L` below `k` and `a_k = t ĉ`, lies in `G̃_j` after the seam at every `j < k`
(`norm_levelFamily_lt_rpow_of_norm_le` from the stop clause and the disc), and
`det D_0(a_0 + A_χ)/det D_0(A_χ) = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)) · det D_k(t ĉ + A_χ)/det D_k(A_χ)`
(`exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul`). BINDER ORDER: `ρ, L, ε`;
`∃ ē₀`, `∃ M₀`; `m T K` with the side data; `q m₀ α_χ k`, `k ≥ 1`, the level data, the charges, the
characters, the masses; `e h C_β`; `ĉ` and its stop clause; `t` in the disc. -/
theorem exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      let a : ∀ j, LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
        fun j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
            L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
          (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
            (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
          else 0
      (∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
            0)).1) ∧
        (a k = fun l ↦ t * (ĉ l : ℂ)) ∧
        (∀ j, j < k → IsLocallyGaugeBounded (L ^ j)
          (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j))) ∧
      (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0) (a 0 +
            chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (m₀ : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0)
            (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (m₀ : ℂ) • 1).det =
        Complex.exp (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            k X (fun l ↦ t * (ĉ l : ℂ))) *
          ((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k)
              ((fun l ↦ t * (ĉ l : ℂ)) +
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
    exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul hρ hρ1 L hL
      (by omega) hε
  refine ⟨ē₀, hē₀, M₀, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 e h Cβ hh
    hCβ hes1 hesh ĉ hĉ t ht ↦ ?_⟩
  intro a
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hs : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1 := by
    intro j hj
    have hj0 := pow_mul_chamberFlowSide_eq L m T K hlev hj.le
    have hj1 := pow_mul_chamberFlowSide_eq L m T K hlev (Nat.succ_le_of_lt hj)
    funext l
    simp only [a, connectionScale]
    rw [dite_eq_left hj0, dite_eq_left hj1, ← mul_assoc (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ),
      ← Complex.ofReal_mul, rpow_half_mul_rpow_sub_succ_div_two hL0,
      linkCongr_siteCast_linkCongr_siteCast_symm (h := hj0)]
  have hak' : ∀ l, a k l = t * (ĉ l : ℂ) := by
    intro l
    rw [show a k l = _ from dite_eq_left rfl, sub_self, zero_div, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
    congr 1
    obtain ⟨x, μ⟩ := l
    simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  have hak : a k = fun l ↦ t * (ĉ l : ℂ) := funext hak'
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos hs (hq0 (k - 1) (by omega)).1
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) (Real.sqrt_nonneg h)
  have hej : ∀ n, n ≤ k → q (k - n) * (L : ℝ) ^ ((n : ℝ) / 2) = q k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := hq (k - (n + 1)) (by omega)
      rw [show k - (n + 1) + 1 = k - n by omega] at h1
      rw [← ih (by omega), h1, Nat.cast_succ, add_div, Real.rpow_add hL0]
      ring
  have hej' : ∀ j < k, q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := fun j hj ↦ by
    have h1 := hej (k - j) (Nat.sub_le k j)
    rwa [Nat.sub_sub_self hj.le] at h1
  have hstop : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖a k l‖ ≤ ‖t‖ * (Cβ / e) := fun l ↦ by
    rw [hak', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ((L ^ k : ℕ) : ℝ) * (‖t‖ * |ĉ l|) = ‖t‖ * (((L ^ k : ℕ) : ℝ) * |ĉ l|) := by ring
      _ ≤ ‖t‖ * (Cβ / e) := mul_le_mul_of_nonneg_left (hĉ l) (norm_nonneg t)
  have hpoly : ‖t‖ * (√h * Cβ) < q k ^ (3 * ε) := by
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact (lt_div_iff₀ (mul_pos (Real.sqrt_pos.2 hh) hCβ)).1 ht
  have hdom := (norm_levelFamily_lt_rpow_of_norm_le L m T K k a hlev ha q he hes0 hes1 hesh
    hCβ.le hε.le hε2 (norm_nonneg t) hstop hpoly hej').2
  have h13 : ∀ j, j < k → 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    have h1 := (hlev j hj).1
    have h2 := (hlev j hj).2
    unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have hB : ∀ j, j < k → IsLocallyGaugeBounded (L ^ j)
      (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
      (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j)) := by
    intro j hj
    have h13' : 13 ≤ L * (L ^ m * chamberFlowSide L m T K j) / (L * L ^ m) := by
      rw [show L * (L ^ m * chamberFlowSide L m T K j) = L * L ^ m * chamberFlowSide L m T K j by
        ring, Nat.mul_div_cancel_left _ (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos L) m))]
      exact h13 j hj
    exact (Extraction.isLocallyGaugeBounded_of_forall_norm_le (ι := Fin 3) (M := L ^ m)
      (R := ((5 * L ^ m : ℕ) : ℝ)) fun l ↦ (hdom j hj l).le).add_seam_of_thirteen_le (L := L)
      (by omega) ⟨chamberFlowSide L m T K j, by ring⟩ h13' (αχ j)
  have H3 := H m T K hLM hodd h4 hM₀ q m₀ αχ k a hk hlev h13 hq0 hq hα hχ hm₀ hm1 ha hB
  rw [hak] at H3
  exact ⟨ha, hak, hB, H3⟩

end AbelianGauge
