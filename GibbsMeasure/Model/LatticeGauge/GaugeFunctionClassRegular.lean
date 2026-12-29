/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTowerSecondOrder

/-!
# Regular gauge functions lie in the class `Λ_k(U, α)`

T. Bałaban, CMP 98 (1985), §F, (166)–(167), (176)–(177) and Proposition 10 ((203)–(204)): a gauge
function `v` with gauge gradient at most `η a` and values within `a` of `1` ((176)–(177)) lies in
the class `Λ_k(U, K a)` of (166)–(167): Proposition 10 at `u₁ = 1` bounds the values and the
gauge gradients of all its levels, and the relative transports from the block centres along the
contours, of length at most `d L`, follow from the gradients of the next finer level.

* `levelGaugeAverage_one`, `isGaugeAverageClass_one`: the trivial gauge transformation.
* `IsGaugeAverageClass.mono`: the class grows with `α`.
* `exists_isGaugeAverageClass_of_gaugeGradientLE`: (176)–(177) give (166)–(167) with `α = K a`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} [NeZero L] [NeZero N]

variable (A F L N) in
/-- **The averages of the trivial gauge transformation are trivial on every level.** -/
@[simp]
theorem levelGaugeAverage_one (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) (j : Fin (k + 1)),
      levelGaugeAverage A F L N k U 1 j = 1 := by
  induction k with
  | zero =>
    intro U j
    induction j using Fin.lastCases with
    | last => exact levelGaugeAverage_last 0 U 1
    | cast i => exact i.elim0
  | succ k ih =>
    intro U j
    induction j using Fin.lastCases with
    | last => exact levelGaugeAverage_last (k + 1) U 1
    | cast i =>
      rw [levelGaugeAverage_succ_castSucc]
      have h : gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U)
          (1 : (ι → ZMod (towerSize L N (k + 1))) → Aˣ) = 1 := gaugeTransformAverage_one _
      rw [h]
      exact ih _ i

/-- **The trivial gauge transformation lies in the class `Λ_k(U, 0)`.** -/
theorem isGaugeAverageClass_one (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) (η : ℝ) :
    IsGaugeAverageClass A F L N k U 1 0 η where
  values j x := by simp [levelGaugeAverage_one]
  transports j z n _ Γ _ := by
    rw [levelGaugeAverage_one]
    have h := relTransport_one (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U j.succ)
      (torusBlockCenter L (towerSize L N j) z) Γ
    simp only [h, Units.val_one, sub_self, norm_zero, zero_mul, le_refl]

/-- **The class grows with `α`** (at a spacing `η ≥ 0`). -/
theorem IsGaugeAverageClass.mono {k : ℕ}
    {U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A}
    {v : (ι → ZMod (towerSize L N k)) → Aˣ} {α α' η : ℝ}
    (h : IsGaugeAverageClass A F L N k U v α η) (hαα' : α ≤ α') (hη : 0 ≤ η) :
    IsGaugeAverageClass A F L N k U v α' η where
  values j := (h.values j).mono hαα'
  transports j z n hn Γ hΓ :=
    (h.transports j z n hn Γ hΓ).trans (mul_le_mul_of_nonneg_right hαα' (by positivity))

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the background is small through its plaquettes (`η² b`),
not through (52); `≤` in place of `<`; the whole torus; existential constants.

**Regular gauge functions lie in the class** (CMP 98 (166)–(167) from (176)–(177), by Proposition
10, (203)–(204), at `u₁ = 1`): for `L ≥ 2` there are `a₀, b₀ > 0` and `K ≥ 0`, depending on `d`,
`L` and the algebra only, such that for every choice of contours, every volume with
`2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η ≥ 0` with `L^k η ≤ 1`: if the
plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`) and `v` has gauge gradient
at most `η a` and values within `a` of `1` (`a ≤ a₀`), then `v` lies in `Λ_k(U, K a)`. BINDERS:
`a₀, b₀, K` before the contours, the volume, the depth, the fields, `η`, `a`, `b`. -/
theorem exists_isGaugeAverageClass_of_gaugeGradientLE (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∃ K ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (v : (ι → ZMod (towerSize L N k)) → Aˣ) (η a b : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ a → a ≤ a₀ → 0 ≤ b → b ≤ b₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v (η * a) → GaugeValueLE v a →
        IsGaugeAverageClass A F L N k U v (K * a) η := by
  obtain ⟨a₀, ha₀, b₀, hb₀, α₀, hα₀, C₄, hC₄, C₅, hC₅, hlev⟩ :=
    exists_levelGaugeAverage_mul_inv_le_secondOrder (ι := ι) A hL
  have hC₄' : (0 : ℝ) ≤ C₄ := hC₄
  have hC₅' : (0 : ℝ) ≤ C₅ := hC₅
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + C₄ * (a₀ + b₀) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB]
    nlinarith [ha₀.le, hb₀.le]
  have hB0 : 0 < B := by linarith
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card ι * L := ⟨_, rfl⟩
  have hM0 : (0 : ℝ) ≤ (m₀ : ℝ) + 4 ^ m₀ := by positivity
  have hK0 : (0 : ℝ) ≤ (1 + C₅) + ((m₀ : ℝ) + 4 ^ m₀) * B := by
    have := mul_nonneg hM0 hB0.le
    linarith
  refine ⟨min a₀ (1 / B), lt_min ha₀ (div_pos one_pos hB0), b₀, hb₀,
    (1 + C₅) + ((m₀ : ℝ) + 4 ^ m₀) * B, hK0, ?_⟩
  intro F hF N _ k U v η a b hN hη hσ ha0 ha hb0 hb hp hg hv
  have ha₀' : a ≤ a₀ := ha.trans (min_le_left _ _)
  have haB : a * B ≤ 1 := by
    have h := ha.trans (min_le_right _ _)
    rw [le_div_iff₀ hB0] at h
    exact h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS (m : ℕ) (hm : m ≤ k) : towerSpacingSum L m η ≤ 1 := by
    refine (towerSpacingSum_le hL m hη).trans ?_
    rw [div_le_one (by linarith)]
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hm) hη).trans hσ
    linarith
  have h := hlev F hF N k U v 1 η a b 0 hN hη hσ ha0 ha₀' hb0 hb le_rfl hα₀.le hp hg hv
    (fun _ ↦ (unitary A).one_mem) (isGaugeAverageClass_one k U η)
  simp only [Pi.one_apply, mul_one, levelGaugeAverage_one, inv_one, add_zero] at h
  refine ⟨fun j ↦ ?_, fun j z n hn Γ hΓ ↦ ?_⟩
  · refine (h j).2.mono ?_
    have hSj := hS (k - (j : ℕ)) (Nat.sub_le k j)
    have hS0 := towerSpacingSum_nonneg L (k - (j : ℕ)) hη
    have h1 : C₅ * a * towerSpacingSum L (k - (j : ℕ)) η ≤ C₅ * a :=
      mul_le_of_le_one_right (mul_nonneg hC₅' ha0) hSj
    have h2 : 0 ≤ ((m₀ : ℝ) + 4 ^ m₀) * B * a := by positivity
    nlinarith
  · have hgj := (h j.succ).1
    have hS' := hS (k - (j.succ : ℕ)) (Nat.sub_le k _)
    have hS0 := towerSpacingSum_nonneg L (k - (j.succ : ℕ)) hη
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (L : ℝ) ^ (k - (j.succ : ℕ)) * η *
        (a + C₄ * a * (a + b) * towerSpacingSum L (k - (j.succ : ℕ)) η) := ⟨_, rfl⟩
    rw [← hgdef] at hgj
    have hP' : 0 ≤ (L : ℝ) ^ (k - (j.succ : ℕ)) * η := by positivity
    have hP'1 : (L : ℝ) ^ (k - (j.succ : ℕ)) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le k _)) hη).trans hσ
    have hPP : (L : ℝ) ^ (k - (j.succ : ℕ)) * η ≤ (L : ℝ) ^ (k - (j : ℕ)) * η :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by simp only [Fin.val_succ]; omega))
        hη
    have hab : (a + b) * towerSpacingSum L (k - (j.succ : ℕ)) η ≤ a₀ + b₀ := by nlinarith
    have hin : a + C₄ * a * (a + b) * towerSpacingSum L (k - (j.succ : ℕ)) η ≤ a * B := by
      have := mul_le_mul_of_nonneg_left hab (mul_nonneg hC₄' ha0)
      rw [hB]
      linarith
    have hg0 : 0 ≤ g := by rw [hgdef]; positivity
    have hgB : g ≤ (L : ℝ) ^ (k - (j.succ : ℕ)) * η * (a * B) := by
      rw [hgdef]
      exact mul_le_mul_of_nonneg_left hin hP'
    have hg1 : g ≤ 1 :=
      hgB.trans ((mul_le_mul hP'1 haB (by positivity) zero_le_one).trans_eq (one_mul 1))
    have hrel := norm_relTransport_sub_one_le (e := (Pi.single · 1))
      (norm_toUnits_le_one (levelField A L N k U j.succ)) hg0
      (levelGaugeAverage A F L N k U v j.succ) (torusBlockCenter L (towerSize L N j) z) Γ
      fun l _ ↦ hgj l
    have hlen : Γ.length ≤ m₀ := by
      rw [length_of_mem_contourFamily ((hF n).2 hΓ), hm₀]
      calc ∑ μ, (n μ).natAbs ≤ ∑ _μ : ι, L := Finset.sum_le_sum fun μ _ ↦ by
            obtain ⟨h1, h2⟩ := mem_blockOffsets.1 hn μ
            omega
        _ = Fintype.card ι * L := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpow := one_add_pow_sub_one_le hg0 hg1 Γ.length
    have hl : (Γ.length : ℝ) + 4 ^ Γ.length ≤ (m₀ : ℝ) + 4 ^ m₀ := by
      have h1 : (Γ.length : ℝ) ≤ m₀ := by exact_mod_cast hlen
      have h2 : (4 : ℝ) ^ Γ.length ≤ 4 ^ m₀ := pow_le_pow_right₀ (by norm_num) hlen
      linarith
    calc _ ≤ (1 + g) ^ Γ.length - 1 := hrel
      _ ≤ ((Γ.length : ℝ) + 4 ^ Γ.length) * g := hpow
      _ ≤ ((m₀ : ℝ) + 4 ^ m₀) * g := mul_le_mul_of_nonneg_right hl hg0
      _ ≤ ((m₀ : ℝ) + 4 ^ m₀) * ((L : ℝ) ^ (k - (j : ℕ)) * η * (a * B)) :=
          mul_le_mul_of_nonneg_left (hgB.trans (mul_le_mul_of_nonneg_right hPP
            (by positivity))) hM0
      _ ≤ ((1 + C₅) + ((m₀ : ℝ) + 4 ^ m₀) * B) * a * ((L : ℝ) ^ (k - (j : ℕ)) * η) := by
          have hP : 0 ≤ (L : ℝ) ^ (k - (j : ℕ)) * η := by positivity
          have h3 : 0 ≤ (1 + C₅) * a * ((L : ℝ) ^ (k - (j : ℕ)) * η) := by positivity
          nlinarith

end LatticeGauge
