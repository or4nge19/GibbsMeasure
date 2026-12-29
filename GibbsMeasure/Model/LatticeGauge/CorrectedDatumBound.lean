/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartCoarseData

/-!
# The bound of the corrected datum

T. Bałaban, CMP 99 (1985), 75, (1.31), (1.35), (1.37) (`reference_docs/10.1007@BF01466594`,
Sect. C: "`|B| < 2 d L α₁` by the assumption (1.35)"); CMP 102 (1985), 255, (20), (42), (75): if
the data `V` on the retained bonds of every level are within `α₁` of the background averages
`Ū^{K-i}(U)`, the corrected datum `B` of (1.31) (`correctedDatum`) satisfies `|B| < 2 d L α₁` for
`α₁` below a constant depending on `d`, `L ≥ 2` and `A` only.

The normaliser at an end point is a contour average of logarithms of relative contour variables
`V(Γ) Ū(Γ)⁻¹` along contours of at most `d ⌊L / 2⌋` steps from a block centre, each within
`d ⌊L / 2⌋ α₁` of `1` (`norm_coe_pathHolonomy_sub_le`); with `log a = a - 1 + O(|a - 1|²)`
(`exists_norm_localLog_sub_sub_le`) the datum is at most `(2 d ⌊L / 2⌋ + 1) α₁ + O(α₁²)`, and
`2 d ⌊L / 2⌋ + 1 ≤ d L + 1 < 2 d L` for `d L ≥ 2`.

* `length_le_mul_half_of_mem_contourFamily`: the contours of an offset of a block of side `L`
  have at most `d ⌊L / 2⌋` steps.
* `norm_relativeLogAverageUnits_le`: the normaliser of fields within `α` on every link.
* `norm_exp_mul_mul_exp_sub_one_le`: three factors near `1`; `real_exp_sub_one_le_mul_exp`.
* `exists_norm_correctedDatum_lt` (**CMP 99a (1.37)**, printed constant `2 d L`).
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- **Three factors near `1`**: `‖e^{a} x e^{b} - 1‖ ≤ e^{‖a‖ + ‖b‖} (1 + ‖x - 1‖) - 1`. -/
theorem norm_exp_mul_mul_exp_sub_one_le (a x b : A) :
    ‖exp a * x * exp b - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) * (1 + ‖x - 1‖) - 1 := by
  refine (norm_mul_sub_one_le _ _).trans ?_
  have h₁ := norm_mul_sub_one_le (exp a) x
  have ha := norm_exp_sub_one_le a
  have hb := norm_exp_sub_one_le b
  have h₂ : 1 + ‖exp a * x - 1‖ ≤ Real.exp ‖a‖ * (1 + ‖x - 1‖) := by
    have := mul_le_mul_of_nonneg_right (show 1 + ‖exp a - 1‖ ≤ Real.exp ‖a‖ by linarith)
      (show (0 : ℝ) ≤ 1 + ‖x - 1‖ by positivity)
    linarith
  have h₃ : 1 + ‖exp b - 1‖ ≤ Real.exp ‖b‖ := by linarith
  have := mul_le_mul h₂ h₃ (by positivity) (by positivity)
  rw [Real.exp_add]
  nlinarith [Real.exp_pos ‖a‖, Real.exp_pos ‖b‖]

variable [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **The contours of an offset of a block of side `L` have at most `d ⌊L / 2⌋` steps.** -/
theorem length_le_mul_half_of_mem_contourFamily [Fintype ι] [DecidableEq ι] {L : ℕ}
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    Γ.length ≤ Fintype.card ι * (L / 2) := by
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  refine length_axialWord_le ho fun μ ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_blockOffsets.1 hn μ
  omega

variable {X : Type*} [AddCommGroup X]

/-- **The normaliser of fields within `α` on every link**: if `‖W l - W₀ l‖ ≤ α` on every link and
`D α ≤ ρ`, `D = d ⌊L / 2⌋`, `ρ`, `C` those of `exists_norm_localLog_sub_sub_le`, the contour
average of the logarithms of the relative contour variables is at most `D α + C (D α)²`. -/
theorem norm_relativeLogAverageUnits_le {L : ℕ} [NeZero L]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) (e : ι → X)
    {ρ C α : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C * ‖a - 1‖ ^ 2)
    (hα : 0 ≤ α) (hρ : (Fintype.card ι * (L / 2) : ℕ) * α ≤ ρ)
    {W₀ W : LatticeLink X ι → unitary A} (hW : ∀ l, ‖((W l : unitary A) : A) - W₀ l‖ ≤ α)
    (y : X) :
    ‖relativeLogAverageUnits e F L (Unitary.toUnits ∘ W₀) (Unitary.toUnits ∘ W) y‖ ≤
      (Fintype.card ι * (L / 2) : ℕ) * α + C * ((Fintype.card ι * (L / 2) : ℕ) * α) ^ 2 := by
  set D : ℝ := ((Fintype.card ι * (L / 2) : ℕ) : ℝ) with hD
  refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
  have hlen : (Γ.length : ℝ) ≤ D := by
    rw [hD]
    exact_mod_cast length_le_mul_half_of_mem_contourFamily hn ((hF n).2 hΓ)
  have hrel : ‖((pathHolonomy e (Unitary.toUnits ∘ W) y Γ *
      (pathHolonomy e (Unitary.toUnits ∘ W₀) y Γ)⁻¹ : Aˣ) : A) - 1‖ ≤ D * α := by
    rw [← map_pathHolonomy, ← map_pathHolonomy, ← map_inv, ← map_mul, Unitary.val_toUnits_apply,
      Submonoid.coe_mul]
    have e1 : ((pathHolonomy e W y Γ : unitary A) : A) *
        (((pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) - 1 =
        (((pathHolonomy e W y Γ : unitary A) : A) - pathHolonomy e W₀ y Γ) *
          (((pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) := by
      have h0 : ((pathHolonomy e W₀ y Γ : unitary A) : A) *
          (((pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
      rw [sub_mul, h0]
    rw [e1, CStarRing.norm_mul_coe_unitary]
    exact (norm_coe_pathHolonomy_sub_le e fun l _ ↦ hW l).trans
      (mul_le_mul_of_nonneg_right hlen hα)
  have hDα : 0 ≤ D * α := by positivity
  have h := hlog _ (hrel.trans hρ)
  have hsq : C * ‖((pathHolonomy e (Unitary.toUnits ∘ W) y Γ *
      (pathHolonomy e (Unitary.toUnits ∘ W₀) y Γ)⁻¹ : Aˣ) : A) - 1‖ ^ 2 ≤ C * (D * α) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrel 2) hC
  have := norm_le_insert' (localLog ℂ A ((pathHolonomy e (Unitary.toUnits ∘ W) y Γ *
      (pathHolonomy e (Unitary.toUnits ∘ W₀) y Γ)⁻¹ : Aˣ) : A))
    (((pathHolonomy e (Unitary.toUnits ∘ W) y Γ *
      (pathHolonomy e (Unitary.toUnits ∘ W₀) y Γ)⁻¹ : Aˣ) : A) - 1)
  linarith

/-! ### The bound (1.37) -/

section Datum

variable {L : ℕ} [NeZero L]

omit [CStarAlgebra A] in
/-- `e^{x} - 1 ≤ x e^{x}`. -/
theorem real_exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

variable (A L) in
/-- **The bound of the corrected datum** (T. Bałaban, CMP 99 (1985), 75, (1.37):
"`|B| < 2 d L α₁` by the assumption (1.35)"; CMP 102 (1985), 255, (42), (75), the printed constant
`2 d L`): there is `c₁ > 0`, depending on `d`, `L ≥ 2` and `A` only, such that for every
`α₁ ≤ c₁`, every choice of contours, volume, depth, background `U`, domains `Ω` and data `V` on
the retained bonds with `|V_b - Ū^{K-i}(U)_b| < α₁` on every retained bond of every level (CMP 99a
(1.35)), the corrected datum (1.31) (`correctedDatum`) satisfies `|B_b| < 2 d L α₁` on every
retained bond. The smallness `α₁ ≤ c₁` is the hypothesis `α₀ + α₁ ≤ c₁` of CMP 99a Theorem 2
(with `c₁` not identified). -/
theorem exists_norm_correctedDatum_lt (hL : 2 ≤ L) :
    ∃ c₁ > 0, ∀ α₁ : ℝ, α₁ ≤ c₁ → ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))),
    IsContourChoice F → ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A),
      (∀ i b, ‖((V i b : unitary A) : A) - (levelFieldN A L N K U i b.1 : A)‖ < α₁) →
      ∀ i b, ‖correctedDatum F U Ω V i b‖ < 2 * Fintype.card ι * L * α₁ := by
  obtain ⟨ρ, hρ, C, hC, hlog⟩ := exists_norm_localLog_sub_sub_le A
  set d : ℕ := Fintype.card ι with hd
  set D : ℝ := ((d * (L / 2) : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set ψ : ℝ → ℝ := fun α ↦ 1 + 2 * (D + C * D ^ 2 * α) *
    Real.exp (2 * (D * α + C * D ^ 2 * α ^ 2)) * (1 + α) with hψ
  set χ : ℝ → ℝ := fun α ↦ ψ α + C * α * ψ α ^ 2 with hχ
  have hψc : Continuous ψ := by rw [hψ]; fun_prop
  have hχc : Continuous χ := by rw [hχ]; fun_prop
  have hχ0 : χ 0 = 1 + 2 * D := by simp [hχ, hψ]
  -- the gap `2 d L - 1 - 2 D ≥ d L - 1`, positive once `d ≥ 1`
  set ε : ℝ := max (2 * (d : ℝ) * L - 1 - 2 * D) 1 with hε
  have hε0 : 0 < ε := lt_max_of_lt_right one_pos
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hχc.continuousAt ε hε0
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1
    ((continuous_id.mul hψc).continuousAt (x := 0)) ρ hρ
  refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) (min (ρ / (D + 1)) 1), lt_min (lt_min (by positivity)
    (by positivity)) (lt_min (by positivity) one_pos),
    fun α hα F hF N K _ U Ω V hV i b ↦ ?_⟩
  have hα0 : 0 < α := (norm_nonneg _).trans_lt (hV i b)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Fintype.card_pos_iff.2 ⟨b.1.dir⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hDL : 2 * D ≤ (d : ℝ) * L := by
    have hN : 2 * (d * (L / 2)) ≤ d * L :=
      calc 2 * (d * (L / 2)) = d * (2 * (L / 2)) := by ring
        _ ≤ d * L := Nat.mul_le_mul_left d (Nat.mul_div_le L 2)
    rw [hD]
    exact_mod_cast hN
  have hεeq : ε = 2 * (d : ℝ) * L - 1 - 2 * D := by
    rw [hε]
    refine max_eq_left ?_
    nlinarith
  have hαδ₁ : dist α 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
    have := hα.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hαδ₂ : dist α 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
    have := hα.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hχα : χ α < 2 * (d : ℝ) * L := by
    have h := h₁ hαδ₁
    rw [Real.dist_eq, hχ0] at h
    have := (abs_lt.1 h).2
    rw [hεeq] at this
    linarith
  have hφα : α * ψ α < ρ := by
    have h := h₂ hαδ₂
    simp only [Real.dist_eq, Pi.mul_apply, id, zero_mul, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hDα : D * α ≤ ρ := by
    have h : α ≤ ρ / (D + 1) := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  -- the normalisers
  set s : ℝ := D * α + C * (D * α) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hdata (j : ℕ) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖((retainedDataField U Ω V j l : unitary A) : A) - (levelFieldN A L N K U j l : A)‖ ≤
        α := by
    unfold retainedDataField
    split_ifs with h hb
    · exact (hV ⟨j, h⟩ ⟨l, hb⟩).le
    · rw [sub_self, norm_zero]; exact hα0.le
    · rw [sub_self, norm_zero]; exact hα0.le
  have hn (y : ι → ZMod (towerSize L N i)) : ‖retainedNormaliser F U Ω V i y‖ ≤ s :=
    norm_relativeLogAverageUnits_le (X := ι → ZMod (towerSize L N (i + 1))) hF
      (Pi.single · 1) hC (fun a ha ↦ (hlog a ha).2) hα0.le hDα (hdata (i + 1)) _
  have hite (P : Prop) [Decidable P] (y : ι → ZMod (towerSize L N i)) :
      ‖(if P then (0 : A) else retainedNormaliser F U Ω V i y)‖ ≤ s := by
    split_ifs
    · rw [norm_zero]; exact hs0
    · exact hn y
  -- the corrected datum: `e^{a} V e^{b} Ū⁻¹ = e^{a} (V Ū⁻¹) e^{Ū b Ū⁻¹}`
  set a₀ : A := -(if b.1.site ∈ levelSites L N K Ω i then 0 else
    retainedNormaliser F U Ω V i b.1.site) with ha₀
  set b₀ : A := if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
    retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1)) with hb₀
  set u₀ : unitary A := levelFieldN A L N K U i b.1 with hu₀
  set x : A := (expUnit a₀ : A) * (V i b : A) * (expUnit b₀ : A) * ((u₀⁻¹ : unitary A) : A)
    with hx
  have h0 : ((u₀⁻¹ : unitary A) : A) * (u₀ : A) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  have hxe : x = exp a₀ * ((V i b : A) * ((u₀⁻¹ : unitary A) : A)) *
      exp ((u₀ : A) * b₀ * ((u₀⁻¹ : unitary A) : A)) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have hc := exp_units_conj (Unitary.toUnits u₀) b₀
    rw [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply] at hc
    rw [hc, hx, coe_expUnit, coe_expUnit]
    simp only [mul_assoc]
    rw [← mul_assoc ((u₀⁻¹ : unitary A) : A) (u₀ : A), h0, one_mul]
  have hb₁ : ‖(u₀ : A) * b₀ * ((u₀⁻¹ : unitary A) : A)‖ = ‖b₀‖ := by
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hV' : ‖(V i b : A) * ((u₀⁻¹ : unitary A) : A) - 1‖ ≤ α := by
    have h1 : (u₀ : A) * ((u₀⁻¹ : unitary A) : A) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have e : (V i b : A) * ((u₀⁻¹ : unitary A) : A) - 1 =
        ((V i b : A) - (u₀ : A)) * ((u₀⁻¹ : unitary A) : A) := by
      rw [sub_mul, h1]
    rw [e, CStarRing.norm_mul_coe_unitary]
    exact (hV i b).le
  have hx1 : ‖x - 1‖ ≤ Real.exp (2 * s) * (1 + α) - 1 := by
    rw [hxe]
    refine (norm_exp_mul_mul_exp_sub_one_le _ _ _).trans ?_
    have ha : ‖a₀‖ ≤ s := (norm_neg _).trans_le (hite _ _)
    have hb : ‖(u₀ : A) * b₀ * ((u₀⁻¹ : unitary A) : A)‖ ≤ s :=
      hb₁.trans_le (hite (b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i)
        (b.1.target (Pi.single · 1)))
    have he : Real.exp (‖a₀‖ + ‖(u₀ : A) * b₀ * ((u₀⁻¹ : unitary A) : A)‖) ≤
        Real.exp (2 * s) :=
      Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul he (show 1 + ‖(V i b : A) * ((u₀⁻¹ : unitary A) : A) - 1‖ ≤ 1 + α by
      linarith) (by positivity) (Real.exp_pos _).le
    linarith
  have ht : Real.exp (2 * s) * (1 + α) - 1 ≤ α * ψ α := by
    have h1 := real_exp_sub_one_le_mul_exp (2 * s)
    have e1 : Real.exp (2 * s) * (1 + α) - 1 = (Real.exp (2 * s) - 1) * (1 + α) + α := by ring
    have e2 : α * ψ α = α + 2 * s * Real.exp (2 * s) * (1 + α) := by
      rw [hψ, hs]
      ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + α by linarith)
    linarith
  have hxρ : ‖x - 1‖ ≤ α * ψ α := hx1.trans ht
  have hlogx := (hlog x (hxρ.trans hφα.le)).2
  have hsq : C * ‖x - 1‖ ^ 2 ≤ C * (α * ψ α) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxρ 2) hC
  have hlx : ‖localLog ℂ A x‖ ≤ α * χ α := by
    have := norm_le_insert' (localLog ℂ A x) (x - 1)
    have e : α * χ α = α * ψ α + C * (α * ψ α) ^ 2 := by rw [hχ]; ring
    rw [e]
    linarith
  have hB : correctedDatum F U Ω V i b = -(I • localLog ℂ A x) := rfl
  rw [hB, norm_neg, norm_smul, Complex.norm_I, one_mul]
  calc ‖localLog ℂ A x‖ ≤ α * χ α := hlx
    _ < α * (2 * (d : ℝ) * L) := mul_lt_mul_of_pos_left hχα hα0
    _ = 2 * (d : ℝ) * L * α := by ring

end Datum

end LatticeGauge
