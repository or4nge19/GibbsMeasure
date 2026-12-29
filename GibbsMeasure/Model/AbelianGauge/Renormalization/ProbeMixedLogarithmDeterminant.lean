/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCopySeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMixedLogarithm

/-!
# The mixed logarithm with the determinant contribution at an admitted placement

QED3.tex 31a47c5, prop:interacting-mixed-logarithm (l.18969–18989) and its proof (l.18991–19028),
a REDUCTION. PREMISES, named first: the tree representation of the normalized logarithm,
eq:interacting-tree-mixed and the second and third lines of eq:interacting-differentiated-norms,
as in `AbelianGauge.norm_variableSetComponent_le_of_treeLog`. Its two other premises are
discharged: the determinant contribution (l.18997–19007) by
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement` at the cell
copies of an admitted placement, and the placement estimate eq:interacting-probe-separation
(l.17279–17281) by `d_sep = M r_*/(8L) - 1`, `ℓ_* = M r_*` (l.17120).

* `AbelianGauge.exists_fermionThreshold_norm_variableSetComponent_le_of_treeLog`:
  eq:interacting-mixed-logarithm, `sup_{|t|_∞ ≤ t_x/2} |𝒢_S| ≤ ϖ_sep ≤ ϖ_sep^+` for `|S| ≥ 2`,
  with `D(t) = ∑_X 𝔓_k(X, ∑_c t_c ĉ_c)` the accumulated determinant at the cell copies.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: `d_sep` is its printed lower bound `M r_*/(8L) - 1`
(l.17279–17281; the print's `d_sep` is the minimum of the distances `d(P_c, P_{c'})`, here bounded
below by it in the hypothesis `d_sep ≤ d(P_c, P_{c'})`), so that `ϖ_sep = ϖ_sep^+`; `p_β` is any
number at least `((2r + 4)/(η L^k) + 2M + 4)^3`; the remaining hypotheses are those of
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement` (sup
balls, real characters, the existential `a` and `ē₀`, `‖t_c‖ ≤ τ` with `τ √h C_β < e_*^{3ε}`,
`e_* ≤ 1`, `ε ≤ 1`, one bound `B`, `η ≤ 1`, `3M ≤ ℓ_*/(8L) - 1` in the place of `d_sep ≥ 6M + 8`)
and of `norm_variableSetComponent_le_of_treeLog` (the Grassmann norms are real numbers, the
analyticity of `W` and `V₀` on `𝔻(t_x)` is a hypothesis). **prop:interacting-mixed-logarithm
with its determinant contribution discharged** (QED3.tex 31a47c5 l.18969–18989, proof
l.18991–19028), a REDUCTION. PREMISES, named first, at one `(θ, A)` and every mark
`|t|_∞ ≤ t_x/2` of the cells `c ∈ F`: the tree representation `𝒢 = D + W - W(0)`
(l.18992–18995), eq:interacting-tree-mixed (l.18803–18809) and the second and third lines of
eq:interacting-differentiated-norms (l.18537–18543), in the forms of
`norm_variableSetComponent_le_of_treeLog`. The determinant part is
`D(t) = ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_c t_c ĉ_c)` at the cell copies `ĉ_c` of an admitted placement; its
contribution (l.18997–19007) is the second clause of
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement` (a
vanishing copy gives a vanishing component, `Function.variableSetComponent_eq_zero_of_update_eq`),
with `M = L^m`, `K_pol = K₀` (`count₀`) and `ℓ_* = M r_*` (l.17120). BINDER ORDER: as that
statement up to the copies, then the data and hypotheses of
`norm_variableSetComponent_le_of_treeLog`; `a` and `ē₀` are uniform in the cells, the marks, the
placement, the levels and the logarithm. Conclusion: eq:interacting-mixed-logarithm
(l.18974–18978), `sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t)| ≤ ϖ_sep ≤ ϖ_sep^+` for `|S| ≥ 2`. -/
theorem exists_fermionThreshold_norm_variableSetComponent_le_of_treeLog {ρ : ℝ}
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
      ∀ (G D W V₀ : (↥F → ℂ) → ℂ) (NG₁ ρG₁ : ↥F → (↥F → ℂ) → ℝ)
        (NG₂ : ↥F → ↥F → (↥F → ℂ) → ℝ) (d : ↥F → ↥F → ℝ)
        (αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp : ℝ) (N : ℕ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t = D t + W t - W 0) →
      (∀ c c', c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * NG₂ c c' t + 2 * αG * NG₁ c t * ρG₁ c' t * Real.exp (-ϑ₀ * d c c')) →
      (∀ c, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        NG₁ c t ≤ qx * CV * h_G ^ 2 * pβ ∧ ρG₁ c t ≤ qx * CV * h_G ^ 2) →
      (∀ c c', c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        NG₂ c c' t + ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ ≤
          qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6))) →
      AnalyticOnNhd ℂ W (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx) →
      AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx) →
      0 < tx → tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      (∀ c t, 0 ≤ NG₁ c t) → (∀ c t, 0 ≤ ρG₁ c t) → 0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      (∀ S : Finset ↥F, 2 ≤ S.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖Function.variableSetComponent G S t‖ ≤ ϖ) ∧ ϖ ≤ ϖp := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement hρ hρ1
      L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ G D W V₀ NG₁ ρG₁ NG₂ d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp N hD hrep
    hmixed hN₁ hN₂ hW hV₀ htx htxτ hq hsep hNG₁ hρG₁ hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep
    hpβ hN hCW hϖ hϖp ↦ ?_⟩
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Nat.cast_nonneg _
  have hK0 : 0 ≤ Kpol := by
    rw [hKpol, count₀]
    exact div_nonneg (Real.exp_pos _).le (by norm_num)
  have hb0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4 :=
    add_nonneg (add_nonneg (div_nonneg (by linarith)
      (mul_nonneg hη.le (pow_nonneg (Nat.cast_nonneg L) k))) (mul_nonneg two_pos.le hM0))
      (by norm_num)
  have hpβ0 : 0 ≤ pβ := (pow_nonneg hb0 3).trans hpβ
  have hinj : Function.Injective (Subtype.val : ↥F → Fin 3 → ℕ) := Subtype.val_injective
  have hdet : ∀ S : Finset ↥F, 2 ≤ S.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖Function.variableSetComponent D S t‖ ≤
        2 ^ S.card * (2 * Real.exp 4 * Cd * M ^ 3 * Kpol * pβ * Real.exp (-ϑ₀ * dsep)) := by
    intro S hS t ht
    by_cases hz : ∃ c ∈ S, ĉ c = 0
    · obtain ⟨c, hc, hc0⟩ := hz
      have hupd : ∀ (x : ↥F → ℂ) (w : ℂ), D (Function.update x c w) = D x := by
        intro x w
        have hfl : ∀ l, ∑ c' : ↥F, Function.update x c w c' * (ĉ c' l : ℂ) =
            ∑ c' : ↥F, x c' * (ĉ c' l : ℂ) := by
          intro l
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          by_cases hcc : c' = c
          · subst hcc
            simp [hc0]
          · rw [Function.update_of_ne hcc]
        simp only [hD, hfl]
      rw [Function.variableSetComponent_eq_zero_of_update_eq hc hupd t, norm_zero]
      exact mul_nonneg (pow_nonneg two_pos.le _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos 4).le) hCd0) (pow_nonneg hM0 3)) hK0)
        hpβ0) (Real.exp_pos _).le)
    · have hne : ∀ c ∈ S, ĉ c ≠ 0 := fun c hc h0 ↦ hz ⟨c, hc, h0⟩
      obtain ⟨t', ht'₁, ht'₂⟩ : ∃ t' : (Fin 3 → ℕ) → ℂ, (∀ b : ↥F, t' b = t b) ∧
          ∀ c ∉ F, t' c = 0 :=
        ⟨fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0, fun b ↦ dite_eq_left b.2,
          fun c hc ↦ dite_eq_right hc⟩
      have ht'τ : ∀ c ∈ F, ‖t' c‖ ≤ τ := fun c hc ↦
        calc ‖t' c‖ = ‖t ⟨c, hc⟩‖ := congrArg norm (ht'₁ ⟨c, hc⟩)
          _ ≤ tx / 2 := ht _
          _ ≤ τ := htxτ
      have hfield : ∀ (C : Finset (Fin 3 → ℕ)) l,
          ∑ c : ↥F, (if (c : Fin 3 → ℕ) ∈ C then t c else 0) * (ĉ c l : ℂ) =
            ∑ c ∈ C, t' c * (ĉ c l : ℂ) := by
        intro C l
        calc ∑ c : ↥F, (if (c : Fin 3 → ℕ) ∈ C then t c else 0) * (ĉ c l : ℂ)
            = ∑ c : ↥F, if (c : Fin 3 → ℕ) ∈ C then t' c * (ĉ c l : ℂ) else 0 :=
              Finset.sum_congr rfl fun c _ ↦ by
                split_ifs
                · rw [ht'₁ c]
                · rw [zero_mul]
          _ = ∑ c ∈ F, if c ∈ C then t' c * (ĉ c l : ℂ) else 0 :=
              Finset.sum_coe_sort (s := F) (f := fun x ↦ if x ∈ C then t' x * (ĉ x l : ℂ) else 0)
          _ = ∑ c ∈ F ∩ C, t' c * (ĉ c l : ℂ) := Finset.sum_ite_mem F C _
          _ = ∑ c ∈ C, t' c * (ĉ c l : ℂ) :=
              Finset.sum_subset Finset.inter_subset_right fun c hcC hcn ↦ by
                rw [ht'₂ c fun hcF ↦ hcn (Finset.mem_inter.2 ⟨hcF, hcC⟩), zero_mul]
      have hid : Function.variableSetComponent D S t =
          ∑ C ∈ (S.image Subtype.val).powerset, (-1 : ℤ) ^ #(S.image Subtype.val \ C) •
            D (fun b ↦ if (b : Fin 3 → ℕ) ∈ C then t b else 0) := by
        rw [Function.variableSetComponent, Finset.powerset_image,
          Finset.sum_image (g := fun T : Finset ↥F ↦ T.image Subtype.val)
            fun T₁ _ T₂ _ h ↦ Finset.image_injective hinj h]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hc : #(S.image Subtype.val \ T.image Subtype.val) = #(S \ T) := by
          rw [← Finset.image_sdiff _ _ hinj, Finset.card_image_of_injective _ hinj]
        simp only [hc, hinj.mem_finset_image]
        rfl
      have hC9 := (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η
        r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly
        hej ĉ hĉ t' ht'τ (S.image Subtype.val)
        (fun c hc ↦ by
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact b.2)
        (by rw [Finset.card_image_of_injective _ hinj]; omega) h3
        (fun c hc ↦ by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
          exact hne b hb)
        (fun C ↦ D (fun b ↦ if (b : Fin 3 → ℕ) ∈ C then t b else 0))
        (fun C ↦ by simp only [hD, hfield])).2 ϑ₀ hκ2 hϑL
      have hd : ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 = dsep := by
        rw [hdsep, hM, hrs]
        push_cast
        ring
      have hY : 0 ≤ 2 ^ S.card * 2 * Real.exp 4 * Cd * M ^ 3 * Kpol * Real.exp (-(ϑ₀ * dsep)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (pow_nonneg two_pos.le _) two_pos.le) (Real.exp_pos 4).le) hCd0) (pow_nonneg hM0 3))
          hK0) (Real.exp_pos _).le
      rw [hid]
      refine hC9.trans ?_
      rw [Finset.card_image_of_injective _ hinj, hd, ← hM, ← hKpol, neg_mul]
      calc 2 ^ S.card * 2 * Real.exp 4 * Cd * M ^ 3 * Kpol *
            ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 * Real.exp (-(ϑ₀ * dsep))
          = (2 ^ S.card * 2 * Real.exp 4 * Cd * M ^ 3 * Kpol * Real.exp (-(ϑ₀ * dsep))) *
            ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 := by ring
        _ ≤ (2 ^ S.card * 2 * Real.exp 4 * Cd * M ^ 3 * Kpol * Real.exp (-(ϑ₀ * dsep))) * pβ :=
          mul_le_mul_of_nonneg_left hpβ hY
        _ = 2 ^ S.card * (2 * Real.exp 4 * Cd * M ^ 3 * Kpol * pβ * Real.exp (-(ϑ₀ * dsep))) := by
          ring
  exact norm_variableSetComponent_le_of_treeLog hrep hdet hmixed hN₁ hN₂ hdsep.symm.le hW hV₀ htx
    hq hsep hNG₁ hρG₁ hαG hϑ₀ hCV hpβ0 hCd0 hM0 hK0 hN hCW hϖ hϖp

end AbelianGauge
