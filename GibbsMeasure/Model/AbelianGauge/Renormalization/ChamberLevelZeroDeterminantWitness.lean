/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroDeterminantFactor

/-!
# The level-zero determinant telescope applied at a non-zero connection

Application of `exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul`
(eq:interacting-determinant-telescope with eq:interacting-P-telescope, QED3.tex 31a47c5
l.17991–18027, from the fine ratio, the levels from `0`) (the constants are the theorem's in the
proof; the statement binds them again), at a datum with two levels below the stop and a non-zero
top connection.

* `exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul_witness`.

## References

* QED3.tex 31a47c5: l.17991–18027; l.948–949 (the antiperiodic character).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- Label RV141-c. APPLICATION OF THE TELESCOPE AT A CONSTANT NON-ZERO CONNECTION, k = 2; NOT A
WITNESS IN ITS STATEMENT. Said first: the statement binds the ceiling ē₀ and the threshold M₀
existentially again; they are those of
exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul in the proof only (one
`obtain`, the body applied). What the statement shows: for some ē₀ > 0 and M₀, for EVERY cube
exponent m ≥ 2 with M₀ ≤ L^m and EVERY q₀ > 0 with L^{1/2} q₀ ≤ ē₀, the datum T = m + 2, K = 2, k =
2, q_j = (L^{1/2})^j q₀, m₀ = L⁻¹, α_j = (L^{-1/2})^j π/q₀, a_j = c (L^{1/2})^{k−j} for some c > 0
(c is not shown) satisfies every hypothesis of the theorem at (ē₀, M₀), and its conclusion. Because
the theorem's hypotheses contain the constants only as q_j ≤ ē₀ and M₀ ≤ L^m, this gives at any
other pair of constants, the theorem's own included, a datum (smaller q₀, larger m) at which all
hypotheses hold jointly. It does not show: a stop level other than 2; curvature (the connections are
constants); the level family of a probe; that either side of the conclusion differs from 1; that the
print's frame gives the ceiling and the threshold.
**The level-zero telescope applies at a non-zero connection, the levels from `0`** (application of
`exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul`, QED3.tex 31a47c5
l.17991–18027). WHAT IT DOES NOT SHOW, said first: the stop level is `k = 2` (the levels `0` and
`1` below it) on the sides `K'_j = chamberFlowSide L m (m + 2) 2 j` (`L^3`, `L^2`, `L`); the
connections are constants `a_j = c (L^{1/2})^{k-j}` (no curvature), not the level family of a
probe; the charges `q_j = (L^{1/2})^j q₀`, the antiperiodic characters `α_j = (L^{-1/2})^j π/q₀`
and the mass `m₀ = L⁻¹` are one choice; that the print's frame gives the charge ceiling and the
cube threshold is not shown (they are the theorem's own, taken by `obtain`). STATEMENT: for odd
`L ≥ 5` and `ε > 0`, at the theorem's ceiling `ē₀` and threshold `M₀`, for every cube exponent
`m ≥ 2` with `M₀ ≤ L^m` and every `q₀ > 0` with `L^{1/2} q₀ ≤ ē₀`, there is `c > 0` such that the
datum `T = m + 2`, `K = 2`, `k = 2`, `q_j = (L^{1/2})^j q₀`, `m₀ = L⁻¹`, `α_j = (L^{-1/2})^j π/q₀`,
`a_j = c (L^{1/2})^{k-j}` (so `a_k ≠ 0`) satisfies every hypothesis of the theorem jointly (the
side data, the level data, `13 ≤ K'_j`, the charges, the characters, the masses, the reblocking
`a_j = (a_{j+1})_L` and `a_j + A_χ ∈ G̃_j` below `k`) and its conclusion
`det D_0(a_0 + A_χ)/det D_0(A_χ) = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`. -/
theorem exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul_witness {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ m : ℕ, 2 ≤ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ q₀ : ℝ, 0 < q₀ → (L : ℝ) ^ (1 / 2 : ℝ) * q₀ ≤ ē₀ →
      ∃ (T K k : ℕ) (c : ℝ) (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ),
        T = m + 2 ∧ K = 2 ∧ k = 2 ∧ 0 < c ∧ (∀ j, q j = ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀) ∧
        m₀ = (L : ℝ)⁻¹ ∧
        (∀ j, αχ j = ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j •
          (fun _ ↦ Real.pi / q₀ : Set.powersetCard (Fin 3) 1 → ℝ)) ∧
        (∀ j l, a j l = ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (k - j) : ℝ) : ℂ)) ∧ a k ≠ 0 ∧
        L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧ 1 ≤ k ∧
        ∃ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
        (∀ j, j < k → 13 ≤ chamberFlowSide L m T K j) ∧
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) ∧
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) ∧
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) ∧
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) ∧
        0 < m₀ ∧ (∀ j, j < k → (L : ℝ) ^ j * m₀ ≤ 1) ∧
        (∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
            0)).1) ∧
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
    exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul hρ hρ1 L hL
      (by omega) hε
  refine ⟨ē₀, hē₀, M₀, fun m hm hM₀ q₀ hq₀ hq₀ē ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hs : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hs1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hst : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hs2 : ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c : ℝ, 0 < c ∧ c * L ≤ q₀ ^ (-1 + ε) ∧
      c * (L * (L : ℝ) ^ (1 / 2 : ℝ)) ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q₀) ^ (-1 + ε) :=
    ⟨min (q₀ ^ (-1 + ε) / L)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q₀) ^ (-1 + ε) / (L * (L : ℝ) ^ (1 / 2 : ℝ))),
      lt_min (div_pos (Real.rpow_pos_of_pos hq₀ _) hL0)
        (div_pos (Real.rpow_pos_of_pos (mul_pos hs hq₀) _) (mul_pos hL0 hs)),
      (le_div_iff₀ hL0).1 (min_le_left _ _), (le_div_iff₀ (mul_pos hL0 hs)).1 (min_le_right _ _)⟩
  have hLm : L ^ 2 ≤ L ^ m := Nat.pow_le_pow_right (NeZero.pos L) hm
  have hLM : L ∣ L ^ m := dvd_pow_self L (by omega)
  have hodd : Odd (L ^ m / L) := by
    rw [Nat.div_eq_of_eq_mul_left (NeZero.pos L)
      (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)] : L ^ m = L ^ (m - 1) * L)]
    exact hL.pow
  have h4 : 4 * L < L ^ m :=
    calc 4 * L < L * L := by nlinarith
      _ = L ^ 2 := by ring
      _ ≤ L ^ m := hLm
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = m + 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ → ℝ, ∀ j, q j = ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀ :=
    ⟨fun j ↦ ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀, fun _ ↦ rfl⟩
  obtain ⟨αχ, hα_def⟩ : ∃ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, ∀ j,
      αχ j = ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j •
        (fun _ ↦ Real.pi / q₀ : Set.powersetCard (Fin 3) 1 → ℝ) :=
    ⟨fun j ↦ ((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j •
      (fun _ ↦ Real.pi / q₀ : Set.powersetCard (Fin 3) 1 → ℝ), fun _ ↦ rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ∀ j, LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ,
      ∀ j l, a j l = ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (k - j) : ℝ) : ℂ) :=
    ⟨fun j _ ↦ ((c * ((L : ℝ) ^ (1 / 2 : ℝ)) ^ (k - j) : ℝ) : ℂ), fun _ _ ↦ rfl⟩
  have hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)) := fun j hj ↦
    ⟨by omega, by omega⟩
  have h13 : ∀ j, j < k → 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have hq0 : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₀ := by
    intro j hj
    rw [hq_def]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [pow_zero, one_mul]
      exact ⟨hq₀, (le_mul_of_one_le_left hq₀.le hs1).trans hq₀ē⟩
    · rw [pow_one]
      exact ⟨mul_pos hs hq₀, hq₀ē⟩
  have hq : ∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j := fun j _ ↦ by
    rw [hq_def, hq_def, pow_succ]
    ring
  have hα : ∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j := fun j _ ↦ by
    rw [hα_def, hα_def, pow_succ', mul_smul]
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := by
    intro j _ I
    have key : ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀ *
        (((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j * (Real.pi / q₀)) = Real.pi :=
      calc ((L : ℝ) ^ (1 / 2 : ℝ)) ^ j * q₀ * (((L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j * (Real.pi / q₀))
          = ((L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2) : ℝ)) ^ j * (q₀ * (Real.pi / q₀)) := by
            rw [mul_pow]
            ring
        _ = Real.pi := by
            rw [hst, one_pow, one_mul, mul_div_assoc', mul_div_cancel_left₀ _ hq₀.ne']
    have e : Complex.I * q j * αχ j I = Real.pi * Complex.I := by
      rw [hq_def, hα_def]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm Complex.I, mul_assoc, mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul,
        key]
    rw [e, Complex.exp_pi_mul_I]
    norm_num
  have hm₀ : 0 < (L : ℝ)⁻¹ := inv_pos.2 hL0
  have hm1 : ∀ j, j < k → (L : ℝ) ^ j * (L : ℝ)⁻¹ ≤ 1 := by
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [pow_zero, one_mul]
      exact inv_le_one_of_one_le₀ hL1
    · exact (show (L : ℝ) ^ 1 * (L : ℝ)⁻¹ = 1 by rw [pow_one, mul_inv_cancel₀ hL0.ne']).le
  have ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1 := by
    intro j hj
    funext l
    simp only [connectionScale]
    have e : k - j = k - (j + 1) + 1 := by omega
    rw [ha_def, ha_def, e, pow_succ, ← Complex.ofReal_mul]
    congr 1
    ring
  have hB : ∀ j, j < k → IsLocallyGaugeBounded (L ^ j)
      (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
      (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j)) := by
    intro j hj
    have hA : IsLocallyGaugeBounded (ι := Fin 3) (L ^ j)
        (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ)
        (q j ^ (-1 + ε)) (a j) := by
      refine Extraction.isLocallyGaugeBounded_of_forall_norm_le fun l ↦ ?_
      rw [ha_def, hq_def, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hc (pow_pos hs _)).le]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [hk, Nat.sub_zero, hs2]
        simp only [pow_zero, Nat.cast_one, one_mul]
        exact hc0
      · rw [hk, show (2 : ℕ) - 1 = 1 from rfl]
        simp only [pow_one]
        calc (L : ℝ) * (c * (L : ℝ) ^ (1 / 2 : ℝ)) = c * (L * (L : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ ≤ _ := hc1
    have h13' : 13 ≤ L * (L ^ m * chamberFlowSide L m T K j) / (L * L ^ m) := by
      rw [show L * (L ^ m * chamberFlowSide L m T K j) = L * L ^ m * chamberFlowSide L m T K j by
        ring, Nat.mul_div_cancel_left _ (Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos L) m))]
      exact h13 j hj
    exact hA.add_seam_of_thirteen_le (L := L) (by omega) ⟨chamberFlowSide L m T K j, by ring⟩
      h13' (αχ j)
  have hak : a k ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, 0⟩
    rw [ha_def, Pi.zero_apply, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_eq_zero] at h0
    exact hc.ne' h0
  exact ⟨T, K, k, c, q, (L : ℝ)⁻¹, αχ, a, hT, hK, hk, hc, hq_def, rfl, hα_def, ha_def, hak, hLM,
    hodd, h4, by omega, hlev, h13, hq0, hq, hα, hχ, hm₀, hm1, ha, hB,
    H m T K hLM hodd h4 hM₀ q (L : ℝ)⁻¹ αχ k a (by omega) hlev h13 hq0 hq hα hχ hm₀ hm1 ha hB⟩

end AbelianGauge
