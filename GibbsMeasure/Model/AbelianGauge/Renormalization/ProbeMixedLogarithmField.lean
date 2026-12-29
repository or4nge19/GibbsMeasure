/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMixedLogarithmDeterminant

/-!
# The mixed logarithm at every field of a set

QED3.tex 31a47c5, prop:interacting-mixed-logarithm (l.18969–18989) and its proof (l.18991–19028),
a REDUCTION, at every field `(θ, A)` of a set: the premises of
`AbelianGauge.exists_fermionThreshold_norm_variableSetComponent_le_of_treeLog` at each field, with
the constants `a` and `ē₀` chosen before the fields.

* `AbelianGauge.exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_treeLog`:
  eq:interacting-mixed-logarithm at every field of the set, in the form of the premises `hmix`, `hϖ`
  of `rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl`.
-/

@[expose] public section

noncomputable section

universe u

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: as
`exists_fermionThreshold_norm_variableSetComponent_le_of_treeLog` (`d_sep` its printed lower bound
`M r_*/(8L) - 1`, `p_β` any number at least `((2r + 4)/(η L^k) + 2M + 4)^3`, the hypotheses of the
determinant statement and of `norm_variableSetComponent_le_of_treeLog`), with its premises at every
field of a set `Ω_sf` of fields `(θ, A)`; the determinant part `D` is one function of the marks for
all fields, as there.
**prop:interacting-mixed-logarithm at every field of a set** (QED3.tex 31a47c5 l.18969–18989,
proof l.18991–19028), a REDUCTION. PREMISES, named first, at every field `x ∈ Ω_sf` and every mark
`|t|_∞ ≤ t_x/2`: the tree representation `𝒢(·; x) = D + W_x - W_x(0)` (l.18992–18995),
eq:interacting-tree-mixed (l.18803–18809) and the second and third lines of
eq:interacting-differentiated-norms (l.18537–18543) for `W_x`, `V_{0,x}`, `N_{G,1,x}`,
`ρ_{G,1,x}`, `N_{G,2,x}`, with `W_x` and `V_{0,x}` analytic on `𝔻(t_x)`. BINDER ORDER: as that
statement up to the copies `ĉ`; then the type of fields, the set `Ω_sf`, the logarithm `𝒢` and the
field-dependent data; `a` and `ē₀` are chosen before every field datum, so they serve every field
of `Ω_sf` at once, and `ϖ_sep` is one number. Conclusion: eq:interacting-mixed-logarithm
(l.18974–18978) at every field of `Ω_sf`, `sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t; x)| ≤ ϖ_sep ≤ ϖ_sep^+`
for `|S| ≥ 2`. -/
theorem exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_treeLog {ρ : ℝ}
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
      ∀ (Ω : Type u) (Ωsf : Set Ω) (G : (↥F → ℂ) → Ω → ℂ) (D : (↥F → ℂ) → ℂ)
        (W V₀ : Ω → (↥F → ℂ) → ℂ) (NG₁ ρG₁ : Ω → ↥F → (↥F → ℂ) → ℝ)
        (NG₂ : Ω → ↥F → ↥F → (↥F → ℂ) → ℝ) (d : ↥F → ↥F → ℝ)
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
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) →
      (∀ x ∈ Ωsf, ∀ c c', c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * NG₂ x c c' t + 2 * αG * NG₁ x c t * ρG₁ x c' t * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ Ωsf, ∀ c, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        NG₁ x c t ≤ qx * CV * h_G ^ 2 * pβ ∧ ρG₁ x c t ≤ qx * CV * h_G ^ 2) →
      (∀ x ∈ Ωsf, ∀ c c', c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        NG₂ x c c' t + ‖iteratedFDeriv ℂ 2 (V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
          qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6))) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (V₀ x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      0 < tx → tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      (∀ x ∈ Ωsf, ∀ c t, 0 ≤ NG₁ x c t) → (∀ x ∈ Ωsf, ∀ c t, 0 ≤ ρG₁ x c t) →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      (∀ x ∈ Ωsf, ∀ S : Finset ↥F, 2 ≤ S.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) ∧ ϖ ≤ ϖp := by
  obtain ⟨a, ha, H⟩ := exists_fermionThreshold_norm_variableSetComponent_le_of_treeLog hρ hρ1 L hL
    hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ Ω Ωsf G D W V₀ NG₁ ρG₁ NG₂ d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp N hD
    hrep hmixed hN₁ hN₂ hW hV₀ htx htxτ hq hsep hNG₁ hρG₁ hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs
    hdsep hpβ hN hCW hϖ hϖp ↦ ⟨fun x hx ↦ (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj
    ej αχ hdata Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0
    hes1 hesh hah hpoly hej ĉ hĉ (fun t ↦ G t x) D (W x) (V₀ x) (NG₁ x) (ρG₁ x) (NG₂ x) d αG ϑ₀
    dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp N hD (hrep x hx) (hmixed x hx) (hN₁ x hx) (hN₂ x hx)
    (hW x hx) (hV₀ x hx) htx htxτ hq hsep (hNG₁ x hx) (hρG₁ x hx) hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol
    hrs hdsep hpβ hN hCW hϖ hϖp).1, ?_⟩⟩
  have harg : dsep - 4 * M - 6 = M * rs / (8 * L) - 4 * M - 7 := by
    rw [hdsep]
    ring
  exact le_of_eq (by rw [hϖ, hϖp, harg])

end AbelianGauge
