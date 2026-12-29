/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatio
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch

/-!
# A witness of the two ratio theorems of one cell at a non-zero probe

QED3.tex 31a47c5 eq:interacting-determinant-telescope (l.17991–17997) at the level family of a
stop probe and eq:interacting-one-cell-free-log (l.18195–18198), both at the constants of the
two theorems named by choice, every hypothesis shown at a displayed datum.

* `fineRatio_levelFamily_and_oneCellFreeLog_of_mem_ball_witness`: the datum, every hypothesis
  of `exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball` and of
  `exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`, both conclusions, and the
  non-zero values.

## References

* QED3.tex 31a47c5: l.948–949, l.17923, l.17991–17997, l.18190, l.18195–18198.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- **Witness of the two ratio theorems of one cell at a non-zero probe** (QED3.tex 31a47c5
eq:interacting-determinant-telescope l.17991–17997 at the level family, and
eq:interacting-one-cell-free-log l.18195–18198), a WITNESS IN THE FORM THAT NAMES THE CONSTANTS
OF THE THEOREMS: the ceiling, the constant `𝒮` and the threshold of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`, and the ceiling and the
threshold of `exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball`, are named
by choice (`Exists.choose`), and every hypothesis of both theorems is a conjunct, shown at a
datum displayed by equations. SAID FIRST, what it does not show: that `N₀` differs from `1` (its
non-zero value follows from the identity `N₀ = e^{ℓ₀}` itself); the curvature of the probe (not
computed); the placed probe of the print (the probe here is the indicator of one link); other
charges, characters or masses than those displayed; that the print's frame or its calibrated
`𝒮` (l.17440) meets the named constants. THE DATUM, for every stop level `k ≥ 1`:
`m = ⌈max M₀ M₀'⌉₊ + 2`, `T = m + 2`, `K = k`; the stop charge
`e_* = min (min (min ē₀ ē₀') 1) ((4 g_1 · 1328 𝒮²)⁻¹)^{1/(2ε)}`, `g_1 = (1 - L⁻¹)⁻¹ + 4/1`;
the charges `q_j = e_* L^{(j-k)/2}`; the antiperiodic characters `α_j = π / q_j` (l.948–949);
the mass `m₀ = L^{-k}` and the lower mass `μ₋ = 1 = L^k m₀`; `e = e_*`, `h = 1`,
`C_β = e_* L^k`; the probe `ĉ` equal to `1` on the link `l₀ = ⟨0, 0⟩` and to `0` elsewhere; the
mark `t = t_x^+/2` (l.17923), real and non-zero. SHOWN, as conjuncts: every hypothesis of the
two theorems at that datum and at their named constants (the conditions on `M = L^m`, `M₀ ≤ M`,
`M₀' ≤ M`, `k ≥ 1`, the level data, the charges below both ceilings, the recursions,
`χ² = 1`, the masses, `h > 0`, `C_β > 0`, `e_* ≤ 1`, `e_* ≤ e √h`, the stop clause, l.18190 at
the named `𝒮`, the mark in the printed disc); the conclusion of the telescope theorem (the
recursion of the family `a`, its top member, its level domains, `N₀ = e^P R`); the conclusion
`N₀ = e^{P + g}`; the values `ĉ l₀ = 1`, `ĉ ⟨0, 1⟩ = 0` (the probe is not constant), `t ≠ 0`,
`a_k l₀ = t ≠ 0` and `N₀ ≠ 0`. Here `N₀` is the fine ratio at the family, `P` the sum of the
accumulated determinant terms, `R` the coarse determinant ratio and `g` the trace-log series at
the seam. -/
theorem fineRatio_levelFamily_and_oneCellFreeLog_of_mem_ball_witness {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (k : ℕ) (hk : 1 ≤ k) :
    let H₁ := exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball hρ hρ1 L hL hL5
      hε hε2
    let H₂ := exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball hρ hρ1 L hL
      hL5 hε hε2
    let ē₀ : ℝ := H₁.choose
    let 𝒮 : ℝ := H₁.choose_spec.2.choose
    let M₀ : ℝ := H₁.choose_spec.2.choose_spec.2.choose
    let ē₀' : ℝ := H₂.choose
    let M₀' : ℝ := H₂.choose_spec.2.choose
    let m : ℕ := ⌈max M₀ M₀'⌉₊ + 2
    let T : ℕ := m + 2
    let K : ℕ := k
    let es : ℝ := min (min (min ē₀ ē₀') 1)
      ((4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2))⁻¹ ^ (1 / (2 * ε)))
    let q : ℕ → ℝ := fun j ↦ es * (L : ℝ) ^ (((j : ℝ) - k) / 2)
    let m₀ : ℝ := ((L : ℝ) ^ k)⁻¹
    let αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ := fun j _ ↦ Real.pi / q j
    let μm : ℝ := 1
    let e : ℝ := es
    let h : ℝ := 1
    let Cβ : ℝ := es * ((L ^ k : ℕ) : ℝ)
    let l₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (Fin 3) := ⟨0, 0⟩
    let ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (Fin 3) → ℝ := fun l ↦ if l = l₀ then 1 else 0
    let t : ℂ := ((q k ^ (3 * ε) / (√h * Cβ) / 2 : ℝ) : ℂ)
    let hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)) :=
      fun _ hj ↦ ⟨hj, Nat.le_add_right _ _⟩
      let a : ∀ j, LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
        fun j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
            L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
          (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
            (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
          else 0
      let N₀ : ℂ :=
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
          (m₀ : ℂ) • 1).det
      let P : ℂ :=
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            k X (fun l ↦ t * (ĉ l : ℂ))
      let R : ℂ :=
          (coarseOperatorC (n := 2)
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
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))).det
      let g : ℂ :=
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k) (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k) (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
              (linkPhaseC (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
              (chamberSitePhase L k (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
              (linkPhaseC (q k) (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
              (chamberSitePhase L k (q k) (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))))) ^ i).trace / i
      (L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧ M₀ ≤ ((L ^ m : ℕ) : ℝ) ∧
        M₀' ≤ ((L ^ m : ℕ) : ℝ)) ∧
      1 ≤ k ∧ (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀ ∧ q j ≤ ē₀') ∧
      (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) ∧
      (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) ∧
      (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) ∧
      0 < m₀ ∧ (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) ∧ 0 < μm ∧ μm ≤ (L : ℝ) ^ k * m₀ ∧
      0 < h ∧ 0 < Cβ ∧ q k ≤ 1 ∧ q k ≤ e * √h ∧
      (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 ∧
      t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)) ∧
      ((∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
            0)).1) ∧
        (a k = fun l ↦ t * (ĉ l : ℂ)) ∧
        (∀ j, j < k → IsLocallyGaugeBounded (L ^ j)
          (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j))) ∧
        N₀ = Complex.exp P * R) ∧
      N₀ = Complex.exp (P + g) ∧
      ĉ l₀ = 1 ∧ ĉ ⟨0, 1⟩ = 0 ∧ t ≠ 0 ∧ a k l₀ = t ∧ N₀ ≠ 0 := by
  intro H₁ H₂ ē₀ 𝒮 M₀ ē₀' M₀' m T K es q m₀ αχ μm e h Cβ l₀ ĉ t hlev a N₀ P R g
  have hē₀ : 0 < ē₀ := H₁.choose_spec.1
  have hē₀' : 0 < ē₀' := H₂.choose_spec.1
  have h𝒮 : 1 ≤ 𝒮 := H₁.choose_spec.2.choose_spec.1
  have HB := H₁.choose_spec.2.choose_spec.2.choose_spec
  have HA := H₂.choose_spec.2.choose_spec
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hLkn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hg₁ : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1 := by
    have h1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hL1)
    have h2 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hA0 : 0 < 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) :=
    mul_pos (mul_pos four_pos hg₁) (mul_pos (by norm_num) (pow_pos (by linarith) 2))
  have hX0 : 0 < (4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2))⁻¹ := inv_pos.2 hA0
  have hes0 : 0 < es :=
    lt_min (lt_min (lt_min hē₀ hē₀') one_pos) (Real.rpow_pos_of_pos hX0 _)
  have hes1 : es ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hesē : es ≤ ē₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hesē' : es ≤ ē₀' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hesX : es ^ (2 * ε) ≤ (4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2))⁻¹ := by
    have h1 := Real.rpow_le_rpow hes0.le (min_le_right _ _ : es ≤ _)
      (by linarith : (0 : ℝ) ≤ 2 * ε)
    rwa [← Real.rpow_mul hX0.le, one_div_mul_cancel (mul_pos two_pos hε).ne',
      Real.rpow_one] at h1
  have hqk : q k = es := by
    change es * (L : ℝ) ^ (((k : ℝ) - k) / 2) = es
    rw [sub_self, zero_div, Real.rpow_zero, mul_one]
  have hq0 : ∀ j, 0 < q j := fun j ↦ mul_pos hes0 (Real.rpow_pos_of_pos hL0 _)
  have hqle : ∀ j, j ≤ k → q j ≤ es := fun j hj ↦ by
    change es * (L : ℝ) ^ (((j : ℝ) - k) / 2) ≤ es
    have h1 : (L : ℝ) ^ (((j : ℝ) - k) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1r
      (by linarith [(by exact_mod_cast hj : (j : ℝ) ≤ k)])
    calc es * (L : ℝ) ^ (((j : ℝ) - k) / 2) ≤ es * 1 := mul_le_mul_of_nonneg_left h1 hes0.le
      _ = es := mul_one es
  have hqs : ∀ j, q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j := fun j ↦ by
    change es * (L : ℝ) ^ ((((j + 1 : ℕ) : ℝ) - k) / 2) =
      (L : ℝ) ^ (1 / 2 : ℝ) * (es * (L : ℝ) ^ (((j : ℝ) - k) / 2))
    have he : (((j + 1 : ℕ) : ℝ) - k) / 2 = 1 / 2 + ((j : ℝ) - k) / 2 := by
      push_cast
      ring
    rw [he, Real.rpow_add hL0]
    ring
  have hαs : ∀ j, αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j := fun j ↦ by
    funext I
    change Real.pi / q (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) * (Real.pi / q j)
    rw [hqs j, Real.rpow_neg hL0.le]
    have h1 := (hq0 j).ne'
    have h2 := (Real.rpow_pos_of_pos hL0 (1 / 2 : ℝ)).ne'
    field_simp
  have hχ : ∀ j, ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := fun j _ ↦
    (cexp_I_mul_mul_pi_div (hq0 j).ne').2
  have hm₀ : 0 < m₀ := inv_pos.2 hLk
  have hm1 : ∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1 := fun j hj ↦ by
    change (L : ℝ) ^ j * ((L : ℝ) ^ k)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one hLk).2 (pow_le_pow_right₀ hL1r hj)
  have hμ : (L : ℝ) ^ k * m₀ = 1 := mul_inv_cancel₀ hLk.ne'
  have hĉ : ∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e := fun l ↦ by
    have h1 : |ĉ l| ≤ 1 := by
      change |(if l = l₀ then (1 : ℝ) else 0)| ≤ 1
      split_ifs <;> simp
    have h2 : Cβ / e = ((L ^ k : ℕ) : ℝ) := mul_div_cancel_left₀ _ hes0.ne'
    rw [h2]
    calc ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ ((L ^ k : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 hLkn.le
      _ = _ := mul_one _
  have hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    rw [hqk]
    have h1 := mul_le_mul_of_nonneg_left hesX hA0.le
    rw [mul_inv_cancel₀ hA0.ne'] at h1
    change 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2
    have e3 : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) =
        4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) / 2 := by ring
    rw [e3]
    linarith
  have hesh : q k ≤ e * √h := by
    rw [hqk]
    change es ≤ es * √1
    exact le_of_eq (by rw [Real.sqrt_one, mul_one])
  have hrad : 0 < q k ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos (hq0 k) _)
      (mul_pos (Real.sqrt_pos.2 (show (0 : ℝ) < h from one_pos)) (mul_pos hes0 hLkn))
  have ht : t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)) := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((q k ^ (3 * ε) / (√h * Cβ) / 2 : ℝ) : ℂ)‖ < q k ^ (3 * ε) / (√h * Cβ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hrad)]
    linarith
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hrad).ne'
  have hm2 : 2 ≤ m := by
    change 2 ≤ ⌈max M₀ M₀'⌉₊ + 2
    omega
  have hLM : L ∣ L ^ m := dvd_pow_self L (by omega)
  have hodd : Odd (L ^ m / L) := by
    have h := Nat.pow_div (show 1 ≤ m by omega) (NeZero.pos L)
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  have h4 : 4 * L < L ^ m :=
    calc 4 * L < 5 * L := by omega
      _ ≤ L * L := Nat.mul_le_mul_right L hL5
      _ = L ^ 2 := (sq L).symm
      _ ≤ L ^ m := Nat.pow_le_pow_right (NeZero.pos L) hm2
  have hMm : max M₀ M₀' ≤ ((L ^ m : ℕ) : ℝ) := by
    have h2 : m < L ^ m := Nat.lt_pow_self hL1
    have h3 : ⌈max M₀ M₀'⌉₊ ≤ m := by
      change ⌈max M₀ M₀'⌉₊ ≤ ⌈max M₀ M₀'⌉₊ + 2
      omega
    calc max M₀ M₀' ≤ (⌈max M₀ M₀'⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast h3.trans h2.le
  have hS4b := HB m T K hLM hodd h4 ((le_max_left _ _).trans hMm) q m₀ αχ k hk hlev
    (fun j hj ↦ ⟨hq0 j, (hqle j hj.le).trans hesē⟩) (fun j _ ↦ hqs j) (fun j _ ↦ hαs j)
    (fun j _ ↦ hχ j) hm₀ hm1 μm one_pos hμ.symm.le e h Cβ one_pos (mul_pos hes0 hLkn)
    (hqk.trans_le hes1) hesh ĉ hĉ hcond t ht
  have hS4a := HA m T K hLM hodd h4 ((le_max_right _ _).trans hMm) q m₀ αχ k hk hlev
    (fun j hj ↦ ⟨hq0 j, (hqle j hj.le).trans hesē'⟩) (fun j _ ↦ hqs j) (fun j _ ↦ hαs j)
    (fun j _ ↦ hχ j) hm₀ (fun j hj ↦ hm1 j hj.le) e h Cβ one_pos (mul_pos hes0 hLkn)
    (hqk.trans_le hes1) hesh ĉ hĉ t ht
  have hc1 : ĉ l₀ = 1 := ite_eq_left rfl
  have hc0 : ĉ ⟨0, 1⟩ = 0 := ite_eq_right (by simp [l₀])
  have hak : a k l₀ = t := (congrFun hS4a.2.1 l₀).trans (by
    rw [hc1, Complex.ofReal_one, mul_one])
  have hN0 : N₀ ≠ 0 := fun h0 ↦
    Complex.exp_ne_zero (P + g) ((show N₀ = Complex.exp (P + g) from hS4b).symm.trans h0)
  exact ⟨⟨hLM, hodd, h4, (le_max_left _ _).trans hMm, (le_max_right _ _).trans hMm⟩, hk, hlev,
    fun j hj ↦ ⟨hq0 j, (hqle j hj.le).trans hesē, (hqle j hj.le).trans hesē'⟩,
    fun j _ ↦ hqs j, fun j _ ↦ hαs j, fun j _ ↦ hχ j, hm₀, hm1, one_pos, hμ.symm.le, one_pos,
    mul_pos hes0 hLkn, hqk.trans_le hes1, hesh, hĉ, hcond, ht, hS4a, hS4b, hc1, hc0, ht0, hak,
    hN0⟩

end AbelianGauge
