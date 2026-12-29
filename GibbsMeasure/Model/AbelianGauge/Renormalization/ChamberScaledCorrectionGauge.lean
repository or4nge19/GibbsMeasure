/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# The local gauge requirement of the scaled correction

[NL1, prop:rgnl-scaled-correction] (QED3.tex:12525–12528 at 31a47c5) asserts
`E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}`; one requirement of `K_{k+1}^{x,ℂ}` is the local real gauge
covariance on the bonds at distance at most one from the polymer (QED3.tex:8656–8664). The scaled
correction is `E_k^* = ∑_{X̄^L = LY} S_L E_k^#(X; 𝒜_L, 𝒞_L)` (eq:rgnl-scaled-correction,
QED3.tex:12510–12514), formed after the restriction of `E_k^#` to the activity legs. This file
carries the gauge covariance of `E_k^#` (eq:rgnl-gauge-symmetry of prop:rgnl-symmetries,
QED3.tex:12261–12270) through that restriction and the reblocking, as in the gauge part of
[RN1, prop:rg-activity-contraction] (`isGaugeCovariant_chamberContraction`).

* `funLeft_comp_monomialSubst_refl`: precomposition intertwines diagonal substitutions.
* `funLeft_lexMap_inr_comp_gaugeSubst`: the restriction to the activity legs intertwines the
  gauge automorphisms of the first-localization and of the activity generators.
* `isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft`: if `E` is gauge covariant at the
  charge `e` on the bonds within `R` steps of its polymers, the reblocked restricted family is
  gauge covariant at `L^{1/2} e` on the bonds within `R' ≥ R` steps of its polymers at the next
  level. At `E = E_k^#` this is a reduction of the gauge clause of `E_k^* ∈ K_{k+1}^{x,ℂ}` to
  eq:rgnl-gauge-symmetry of `E_k^#`, whose instance at the chamber objects is owed (Divergences
  NLM1-8.1-M′).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
* [RN1] *Relevant extraction and contraction of local interactions* (QED3.tex at 31a47c5),
  §2.2 (activity spaces) and prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

open LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer EuclideanSpace

section Relabel

variable {R G J : Type*} [CommRing R]

/-- **Precomposition intertwines diagonal substitutions** (home: `NormalizedMembership`, after
`extendByZero_comp_monomialSubst_refl`): for any `j : G → J` and factors `c ∘ j = c'`,
restricting along `j` after multiplying by `c` is multiplying by `c'` after restricting. -/
theorem funLeft_comp_monomialSubst_refl (j : G → J) {c : J → R} {c' : G → R}
    (hc : ∀ g, c (j g) = c' g) :
    LinearMap.funLeft R R j ∘ₗ monomialSubst (Equiv.refl J) c =
      monomialSubst (Equiv.refl G) c' ∘ₗ LinearMap.funLeft R R j :=
  LinearMap.ext fun v ↦ funext fun g ↦ by
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, monomialSubst, LinearMap.coe_mk,
      AddHom.coe_mk, Equiv.refl_symm, Equiv.refl_apply, hc]

end Relabel

section Restrict

variable {N sc : ℕ} {s B₁ : Type*}

/-- **The restriction to the activity legs intertwines the gauge automorphisms** (home:
`NormalizedMembership`, after `chamberLegScaling_comp_gaugeSubst`): for a site map of the
first-localization generators which is `legSite` on the activity legs,
`(· ∘ inr) ∘ G_λ = G_λ ∘ (· ∘ inr)`. -/
theorem funLeft_lexMap_inr_comp_gaugeSubst (q : ℝ)
    (site : FirstLeg N sc s B₁ ×ₗ Fin 2 → Fin 3 → ZMod N)
    (hsite : ∀ g, site (lexMap Sum.inr g) = legSite (ofLex g).1)
    (lam : (Fin 3 → ZMod N) → ℝ) :
    LinearMap.funLeft ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) site lam =
      gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) :=
  funLeft_comp_monomialSubst_refl _ fun g ↦ by
    simp only [gaugePhase, hsite]
    rfl

end Restrict

section ScaledCorrection

variable {s B₁ : Type*} {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **The local gauge requirement along the scaled correction** ([NL1, eq:rgnl-scaled-correction]
with the gauge part of [RN1, prop:rg-activity-contraction]; reduction of the gauge clause of
`E_k^* ∈ K_{k+1}^{x,ℂ}`, QED3.tex:8656–8664, to eq:rgnl-gauge-symmetry of `E_k^#`,
QED3.tex:12261–12270): let `E` be a family of the first-localization generators, gauge covariant
at the charge `e` on the bonds within `R` steps of its polymers on `dom`, for a site map which is
`legSite` on the activity legs, and let the connection scaling map `dom'` into `dom` (the domain
inclusion eq:rg-scaled-domain-inclusion). Then
`∑_{X̄^L = LY} S_L E(X; 𝒜_L, 𝒞_L)|_{activity legs}` is gauge covariant at `e_{k+1} = L^{1/2} e`
on the bonds within `R' ≥ R` steps of its polymers on `dom'`. The source's radius is `R = n`,
`R' = L n` (distance one at the two levels). -/
theorem isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft (hMN : M * Nc = Nu) {R R' : ℕ}
    (hR : R ≤ R') (e α : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    (site : FirstLeg (n * (L * Nu)) (n * M) s B₁ ×ₗ Fin 2 → Fin 3 → ZMod (n * (L * Nu)))
    (hsite : ∀ g, site (lexMap Sum.inr g) = legSite (ofLex g).1)
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * (L * Nu)) (n * M) s B₁ ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2) site
      (nearLinks R (cubeIndex (n * M) (L * Nc))) dom E) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e)
      (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
      (nearLinks R' (cubeIndex (L * n * M) Nc)) dom'
      (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc))
        (chamberLegScaling (show n * (L * Nu) = L * n * Nu by ring)
          (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
            (Nat.le_mul_of_pos_left n (NeZero.pos L))) L α ∘ₗ
          LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (n * (L * Nu)) (n * M) s →
            FirstLeg (n * (L * Nu)) (n * M) s B₁)))
        (connectionScale L n Nu) E) := by
  have h : L * n * Nu = n * (L * Nu) := by ring
  have hn (X : Finset (Fin 3 → ZMod (L * Nc)))
      {l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3)}
      (hl : l ∈ nearLinks R (cubeIndex (n * M) (L * Nc)) X) :
      (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))).symm l ∈
        nearLinks R' (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) :=
    nearLinks_mono hR _ _ (linkCongr_symm_mem_nearLinks hMN h hl)
  refine IsGaugeCovariant.reblockFamily hG 𝒳 _ _ hdom (gaugeScale L n Nu)
    (fun X _ lam lam' p p₁ h₁ h₂ ↦ ⟨fun l hl ↦ connectionScale_gradient p p₁ lam l
      (h₁ _ (hn X hl)), fun l hl ↦ connectionScale_gradient
        (p.2, p.1) (p₁.2, p₁.1) lam' l (h₂ _ (hn X hl))⟩) fun lam ↦ ?_
  rw [LinearMap.comp_assoc, funLeft_lexMap_inr_comp_gaugeSubst _ _ hsite, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ LinearMap.funLeft ℂ ℂ _)
    (chamberLegScaling_comp_gaugeSubst _ h _ L α e _ lam)

end ScaledCorrection

end AbelianGauge.Extraction
