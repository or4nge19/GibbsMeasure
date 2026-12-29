/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormaliserSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartComposite

/-!
# The tower of the step of a member of `IsBlockAverage` is the member's normalised tower

T. Bałaban, CMP 98 (1985) 17, (63), (89), (90)–(91), (127), (130)–(131), (150), with a member `𝓐`
of `IsBlockAverage` in place of the double-contour average (0.4) of CMP 109; at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. O3 of review
RV95, Ruling 6 (the tower identification), TRANSFERRED to every member.

* `IsBlockAverage.exists_towerStepUnits_eq` — for every member `𝓐` there is a step `S` with the
  one-step bundle `IsStepChart` and the agreement clause of `IsBlockAverage.exists_isStepChart`, and
  a radius `ρ > 0`, fixed before the torus `N`, the depth `K` and the level `j`, such that for
  every Hermitian traceless field `Z` of the finest torus with `L^{K-j} ‖Z‖ ≤ ρ` every level
  `m ∈ [j, K]` of the logarithmic composite `a_m = towerStepChart S Z m` is Hermitian traceless with
  `‖a_m‖ ≤ 2 L^{K-m} ‖Z‖`, the composite of the steps is `towerStepUnits S (exp (i Z)) m =
  exp (i a_m)`, and for `m < K`, at every coarse link `c`,
  `exp (i a_m c) = exp (-ν(a_{m+1})(c₋)) 𝓐 (exp (i a_{m+1})) c exp (ν(a_{m+1})(c₊))`: the rows of
  the composite ARE the member's normalised tower, level by level, run from `exp (i Z)` (the
  recursion form; the member's normalised step and tower are a READING, not a printed object, and
  no new definition is made). The smallness is uniform in the depth in the sense of (130)–(131): it
  is a bound on `L^{K-j} ‖Z‖`, the size of the field on the scale of the level `j`.
* Witnesses: at the double-contour average (0.4) (`M₀ = 1`) and at the Lie mean (`M₀ = 3`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The tower identification for a member of `IsBlockAverage`** (O3 of review RV95, Ruling 6,
in recursion form; CMP 98 (63), (89), (90)–(91), (127), (150) with `𝓐` in place of the printed
average, smallness as in (130)–(131)), TRANSFERRED to every member. At the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (O4). The member's
normalised step `exp (-ν(c₋)) 𝓐 (exp (i Z)) c exp (ν(c₊))` and its tower are a READING, not a
printed object (the normaliser is CMP 98 (62)/(105) with the mean over the contour family of
CMP 109 p. 252); no new definition is made: the levels are the logarithmic composite
`towerStepChart S Z m`. For every
member there are a step `S` with `IsStepChart L M₀ S r B` and the agreement clause on every torus
(as in `IsBlockAverage.exists_isStepChart`), and `ρ > 0`, fixed before `N`, `K` and `j`, such that
for `M₀ ≤ N`, `j ≤ K` and `Z` Hermitian traceless on the finest torus with `L^{K-j} ‖Z‖ ≤ ρ`, every
level `m ∈ [j, K]` is Hermitian traceless with `‖a_m‖ ≤ 2 L^{K-m} ‖Z‖`,
`towerStepUnits S (exp (i Z)) m = exp (i a_m)`, and for `m < K` the level `m` is the normalised
member applied to the level `m + 1`.

What is identified: for the step `S` of the class theorem (existential), the composite
`towerStepUnits S (exp (i Z)) m` and the sequence obtained from `exp (i Z)` by iterating the
normalised member (a READING) — on Hermitian traceless `Z` of the finest torus with
`L^{K-j} ‖Z‖ ≤ ρ` in the sup norm over the whole torus, at the levels `m ∈ [j, K]` only. `ρ` is
fixed before `N`, `K`, `j`; the admissible sup ball shrinks like `L^{-(K-j)}`, the scaling of
(130)–(131). Nothing is said of the un-normalised tower of `𝓐`, of the levels below `j`, of other
fields, or of a background. -/
theorem IsBlockAverage.exists_towerStepUnits_eq
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L M₀ S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((𝓐 M (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((𝓐 (towerSize L N m) (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1))))) := by
  obtain ⟨S, r, B, hS, ρc, hρc, hag⟩ := h𝓐.exists_isStepChart
  obtain ⟨s, hs0, hν⟩ :=
    exists_relativeLogAverageUnits_one_expField_star_eq_neg (ι := ι) (n := n) (L := L)
  have hr := hS.pos
  have hB0 : 0 ≤ B := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M₀ ≤ M ∧ 0 < M := ⟨M₀ + 1, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM.1)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = 1 / (4 * (Fintype.card n + 1)) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀]; positivity
  have hδ₀4 : δ₀ ≤ 1 / 4 := by
    rw [hδ₀]
    gcongr
    linarith [(Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)]
  have hδ₀n : (Fintype.card n : ℝ) * δ₀ < 2 * Real.pi := by
    have h : (Fintype.card n : ℝ) * δ₀ ≤ 1 / 4 := by
      rw [hδ₀, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)]
    linarith [Real.two_le_pi]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ,
      ρ = min (min (r / 8) (1 / (8 * K₂ + 1))) (min (ρc / 4) (min (s / 2) (δ₀ / 2))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min (lt_min (by linarith) (one_div_pos.2 (by linarith)))
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hρ1 : ρ ≤ r / 8 := by
    rw [hρ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (8 * K₂ + 1) := by
    rw [hρ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ ρc / 4 := by
    rw [hρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ s / 2 := by
    rw [hρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ5 : ρ ≤ δ₀ / 2 := by
    rw [hρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨S, r, B, hS, ⟨ρc, hρc, hag⟩, ρ, hρ0, fun N K _ hN j hjK Z hZ htr hZρ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hpow : ∀ m, j ≤ m → (L : ℝ) ^ (K - m) * ‖Z‖ ≤ ρ := fun m hjm ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le_sub_left hjm K))
      (norm_nonneg _)).trans hZρ
  have h1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * ‖Z‖ ≤ (L : ℝ) ^ 2 := by
    rw [← hK₂]
    have hA : 8 * K₂ * ((L : ℝ) ^ (K - j) * ‖Z‖) ≤ 8 * K₂ * (1 / (8 * K₂ + 1)) :=
      mul_le_mul_of_nonneg_left ((hpow j le_rfl).trans hρ2) (by linarith)
    have hB' : 8 * K₂ * (1 / (8 * K₂ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    calc 8 * K₂ * (L : ℝ) ^ (K - j) * ‖Z‖ = 8 * K₂ * ((L : ℝ) ^ (K - j) * ‖Z‖) := by ring
      _ ≤ (L : ℝ) ^ 2 := hA.trans (hB'.trans hL2)
  have h2 : 2 * (L : ℝ) ^ (K - j - 1) * ‖Z‖ ≤ r / 4 := by
    have hq : (L : ℝ) ^ (K - j - 1) * ‖Z‖ ≤ ρ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le _ _)) (norm_nonneg _)).trans
        (hpow j le_rfl)
    linarith
  have hbound : ∀ m, j ≤ m → m ≤ K → ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ :=
    fun m hjm hmK ↦ (hS.norm_towerStepChart_le hL hN (le_refl ‖Z‖) h1 h2 hjm hmK).2
  have hsmall : ∀ m, j ≤ m → m ≤ K → ‖towerStepChart S Z m‖ ≤ 2 * ρ := fun m hjm hmK ↦
    (hbound m hjm hmK).trans (by linarith [hpow m hjm])
  have hstep : ∀ m, j ≤ m → (hmK : m < K) →
      ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
        (ht : towerStepChart S Z (m + 1) ∈
          tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField (towerStepChart S Z (m + 1)))
              (torusBlockCenter L (towerSize L N m) c.site)) *
            ((𝓐 (towerSize L N m) (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
              c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField (towerStepChart S Z (m + 1)))
              (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))) := by
    intro m hjm hmK hs ht c
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hn1 := hsmall (m + 1) (by omega) hmK
    have hlt : ‖towerStepChart S Z (m + 1)‖ < r := by linarith
    have hltc : ‖towerStepChart S Z (m + 1)‖ < ρc := by linarith
    have he := hS.apply_expField hM (z := towerStepChart S Z (m + 1)) (mem_ball_zero_iff.2 hlt)
    have he' := congrArg (fun W ↦ ((W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) he
    have h3 : towerStepChart S Z m =
        stepChart S (towerSize L N m) (towerStepChart S Z (m + 1)) := towerStepChart_of_lt S Z hmK
    rw [h3, ← he']
    exact hag (towerSize L N m) hM _ hs ht hltc c
  have hHT : ∀ m, j ≤ m → m ≤ K → fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
      towerStepChart S Z m ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      rw [towerStepChart_self]
      exact ⟨hZ, htr⟩
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨hs, ht⟩ := ih (by omega)
      have hn1 := hsmall (m + 1) (by omega) hmK
      have hn0 := hsmall m hjm hmK.le
      have hνs : ∀ l, ‖towerStepChart S Z (m + 1) l‖ ≤ s := fun l ↦
        (norm_le_pi_norm (towerStepChart S Z (m + 1)) l).trans (by linarith)
      have hc (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
          star (towerStepChart S Z m c) = towerStepChart S Z m c ∧
            (towerStepChart S Z m c).trace = 0 := by
        have hYc : ‖towerStepChart S Z m c‖ ≤ δ₀ :=
          (norm_le_pi_norm (towerStepChart S Z m) c).trans (by linarith)
        obtain ⟨ha1, ha2⟩ := hν (towerSize L N m) (towerStepChart S Z (m + 1)) hs ht hνs
          (torusBlockCenter L (towerSize L N m) c.site)
        obtain ⟨hb1, hb2⟩ := hν (towerSize L N m) (towerStepChart S Z (m + 1)) hs ht hνs
          (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))
        refine Matrix.star_eq_self_and_trace_eq_zero_of_exp_I_smul_eq (hYc.trans hδ₀4)
          ((mul_le_mul_of_nonneg_left hYc (Nat.cast_nonneg _)).trans_lt hδ₀n) ha1 ha2 hb1 hb2
          (𝓐 (towerSize L N m) (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht) c).2 ?_
        rw [← coe_expField]
        exact hstep m hjm hmK hs ht c
      exact ⟨funext fun c ↦ (hc c).1, fun c ↦ (hc c).2⟩
  intro m hjm hmK
  obtain ⟨hs, ht⟩ := hHT m hjm hmK
  refine ⟨hs, ht, hbound m hjm hmK, ?_, fun hmK' hs' ht' c ↦ hstep m hjm hmK' hs' ht' c⟩
  exact hS.towerStepUnits_expField_eq hN Z hmK fun m' hm' hm'K ↦
    mem_ball_zero_iff.2 (by linarith [hsmall m' (by omega) hm'K])

/-- **Witness at the double-contour average (0.4) of CMP 109** (`M₀ = 1`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): for the member
`torusSpecialUnitaryBlockAverageMap` (`isBlockAverage_torusSpecialUnitaryBlockAverageMap`) the rows
of the composite of its step are, on Hermitian traceless fields with `L^{K-j} ‖Z‖ ≤ ρ`, the levels
of the normalised (0.4) tower `exp (-ν(c₋)) (0.4)(exp (i a_{m+1})) c exp (ν(c₊))`. -/
theorem exists_towerStepUnits_eq_torusSpecialUnitaryBlockAverageMap (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], 1 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
                      (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1))))) :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_towerStepUnits_eq hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed; at a threshold `ω` of `IsLieMeanThreshold`, which
exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`): the rows of the composite of
the step of `lieMeanExtendedBlockAverageMap ω L` are, on Hermitian traceless fields with
`L^{K-j} ‖Z‖ ≤ ρ`, the levels of the normalised Lie-mean tower. -/
theorem exists_towerStepUnits_eq_lieMeanExtendedBlockAverageMap {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 3 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], 3 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((lieMeanExtendedBlockAverageMap ω L (towerSize L N m)
                      (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1))))) :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_towerStepUnits_eq hL

end Member

end LatticeGauge
