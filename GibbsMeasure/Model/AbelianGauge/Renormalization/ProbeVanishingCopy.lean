/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCopySeparation
public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents

/-!
# The vanishing cell copy: empty supports and vanishing components

QED3.tex 31a47c5 l.17293–17294: "If the lattice probe vanishes, these sets are empty and
`d_sep = ∞`", and l.19025–19027: "When the lattice probe is zero, `R_tm = 1`, `𝒢 = 0` and the
first separation error is interpreted as zero".

* `image_filter_endpoints_eq_empty_iff`: the blocks of the endpoints of the supporting bonds of a
  link field are empty iff the field is zero.
* `sum_powerset_zsmul_comp_sum_eq_zero_of_eq_zero`: the component `G_S` of any function of the
  marked sum `∑_{c ∈ C} t_c ĉ_c` is zero when one copy in `S` is zero.
* `exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_placement`: the bound of
  the components of at least two cells at an admitted placement, with no hypothesis on the
  copies.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section VanishingCopy

/-- **The blocks of a vanishing probe are empty** (QED3.tex 31a47c5 l.17293–17294: "If the
lattice probe vanishes, these sets are empty"): for a real link field `f` on `(ℤ/n)³` and any
block map `b` (the unit blocks `torusCoarse t N₁`, the polymer cubes `cubeIndex s N`), the image
under `b` of the endpoints of the links where `f ≠ 0` is empty iff `f = 0`. The distance
`ZMod.setTorusSupDist` of an empty set is `0`, where the print has `d_sep = ∞`. -/
theorem image_filter_endpoints_eq_empty_iff {n N : ℕ} [NeZero n]
    (f : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ) (b : (Fin 3 → ZMod n) → Fin 3 → ZMod N) :
    ((univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
        ∃ μ, f ⟨x, μ⟩ ≠ 0 ∨ f ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image b = ∅ ↔ f = 0 := by
  constructor
  · intro h
    funext l
    by_contra hl
    obtain ⟨x, μ⟩ := l
    have hl' : f ⟨x, μ⟩ ≠ 0 := hl
    have hx : x ∈ (univ : Finset (Fin 3 → ZMod n)).filter fun x ↦
        ∃ μ, f ⟨x, μ⟩ ≠ 0 ∨ f ⟨x - Pi.single μ 1, μ⟩ ≠ 0 :=
      mem_filter.2 ⟨mem_univ _, μ, Or.inl hl'⟩
    have hm := mem_image_of_mem b hx
    rw [h] at hm
    exact notMem_empty _ hm
  · rintro rfl
    simp

/-- **The component of a function of the marked sum vanishes at a vanishing copy** (QED3.tex
31a47c5 l.19025–19027: "When the lattice probe is zero, … `𝒢 = 0` and the first separation
error is interpreted as zero"). GENERALISATION, said first: one vanishing copy in `S` suffices
(the print's case is the whole probe zero). For any `Φ` on complex link fields, real copies
`ĉ_c`, marks `t_c` and `c₀ ∈ S` with `ĉ_{c₀} = 0`:
`∑_{C ⊆ S} (-1)^{|S \ C|} • Φ(∑_{c ∈ C} t_c ĉ_c) = 0`. At `Φ = ∑_X 𝔓_k(X, ·)` this is the
component `G_S` of l.18997–19007. -/
theorem sum_powerset_zsmul_comp_sum_eq_zero_of_eq_zero {κ ι M : Type*} [DecidableEq κ]
    [AddCommGroup M] (Φ : (ι → ℂ) → M) (ĉ : κ → ι → ℝ) (t : κ → ℂ) {S : Finset κ} {c₀ : κ}
    (hc₀ : c₀ ∈ S) (h0 : ĉ c₀ = 0) :
    ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • Φ (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ)) = 0 := by
  refine sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero hc₀ fun C hC ↦ ?_
  have hc : c₀ ∉ C := fun hm ↦ notMem_erase c₀ S (hC hm)
  have e : (fun l ↦ ∑ c ∈ insert c₀ C, t c * (ĉ c l : ℂ)) =
      fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ) := by
    funext l
    rw [sum_insert hc, h0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_add]
  exact congrArg Φ e

/-- **The bound of the components of at least two cells at an admitted placement, at every
copy** (QED3.tex 31a47c5 l.18991–19007 with l.17279–17281 and l.19025–19027), a THEOREM. NO
HYPOTHESIS ON THE COPIES, said first: where every copy in `S` is nonzero this is
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement`
(`d(P_c, P_{c'}) ≥ ℓ_*/(8L) - 1`); where a copy in `S` vanishes the component is `0`
(`sum_powerset_zsmul_comp_sum_eq_zero_of_eq_zero`; the print's `d_sep = ∞`, l.17293–17294, and its
first separation error read as zero), and both bounds hold there too. WEAKER than the print
otherwise, as that statement: sup balls, real characters, the existential `a` and `ē₀` not
identified with the print's frame, `‖t_c‖ ≤ τ` with `τ √h C_β < e_*^{3ε}`, `e_* ≤ 1`, `ε ≤ 1`,
one bound `B`, `η ≤ 1`, `p_β` with `D_β^buf = 2r + 4`. Here `ℓ_* = L M K'_k = M r_*` unit blocks
per side (`r_* = L K'_k`). GENERALISATION: `3M ≤ ℓ_*/(8L) - 1` in the place of `6M + 8 ≤ d_sep`
(l.18973). BINDER ORDER: `ρ, L, ε, α_h; ∃ a; ∀ κ` with the two rate conditions; `∃ ē₀; …` as that
statement without the hypothesis on the copies; the rate before the ceiling is the print's order
(l.20877–20880, l.21146–21148); `a` and `ē₀` are uniform in the cells, the marks, the placement,
the torus, the levels and `S`. -/
theorem exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_placement
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ ≤ τ) →
      ∀ S : Finset (Fin 3 → ℕ), S ⊆ F → 1 < #S →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      ∀ G : Finset (Fin 3 → ℕ) → ℂ,
      (∀ C, G C = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ))) →
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
        2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
            ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
            Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) ∧
      ∀ ϑ₀ : ℝ, decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
        ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
          2 ^ #S * 2 * Real.exp 4 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp
              (-(ϑ₀ * (((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1))) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement hρ hρ1 L
      hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ t ht S hSF hS2 h3 G hG ↦ ?_⟩
  by_cases hne : ∀ c ∈ S, ĉ c ≠ 0
  · exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη
      hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ t
      ht S hSF hS2 h3 hne G hG
  push Not at hne
  obtain ⟨c₀, hc₀, h0⟩ := hne
  have hz : ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C = 0 := by
    refine sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero hc₀ fun C hC ↦ ?_
    have hc : c₀ ∉ C := fun hm ↦ notMem_erase c₀ S (hC hm)
    have e : (fun l ↦ ∑ c ∈ insert c₀ C, t c * (ĉ c l : ℂ)) =
        fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ) := by
      funext l
      rw [sum_insert hc, h0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_add]
    rw [hG, hG, e]
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact determinantCalibConst_nonneg CF CPph (by positivity)
  have hK0 : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    norm_num
  have hX1 : (0 : ℝ) ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) :=
    div_nonneg (by linarith) (mul_pos hη (by positivity)).le
  have hX : (0 : ℝ) ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4 :=
    add_nonneg (add_nonneg hX1 (by positivity)) (by norm_num)
  rw [hz, norm_zero]
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg hCd0 (by positivity))) (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
    fun ϑ₀ _ _ ↦ ?_⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCd0)
    (by positivity)) hK0) (pow_nonneg hX 3)) (Real.exp_pos _).le

end VanishingCopy

end AbelianGauge
