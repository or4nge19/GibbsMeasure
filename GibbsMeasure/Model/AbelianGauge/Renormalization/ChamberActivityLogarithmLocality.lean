/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConnectionDomainCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroFlat
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSupported
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatAgreement

/-!
# Coefficient locality of the logarithm at the activity legs and the global pullback

QED3.tex 31a47c5 l.13095–13100: "For a local family, agreement means equality under this
identification whenever the two admissible connection pairs agree on `N(X̃)`. It suffices to
compare a smaller connection pair with its global pullback: coefficient locality then changes
the latter to any other admissible pair agreeing on the bonds on which the coefficients depend."
The pieces of that sentence for the logarithm at the activity legs `chamberActivityLogarithmOf`
at a photon fluctuation family:

* `Extraction.AgreeOnFlat.symm`: agreement on flat polymers is symmetric in the two tori.
* `Extraction.mem_splitGaugeDomain_comp_torusReduce`,
  `Extraction.mem_differenceDomain_comp_torusReduce`: the global pullback of a pair of
  `R̃_k^- × 𝔛_k` lies in `R̃_k^- × 𝔛_k` of the larger torus (the factors of
  `mem_connectionDomain_comp_torusReduce`).
* `Extraction.agreeOnMeets_comp_torusReduce_of_forall_meets`: if a pair of the larger torus and
  a pair of the smaller torus have equal lifts on the links meeting a set `B` of covering sites
  that contains the sites over the cubes within one of a covering polymer, then the global
  pullback of the smaller pair and the larger pair agree on the links with an end over the
  cubes of the reduction of the polymer.
* `chamberActivityLogarithmOf_congr_of_agreeOnMeets`,
  `chamberActivityLogarithmOf_congr_of_agreeOnMeets_of_mem`: the logarithm at the activity legs
  reads the connection pair only on those links (the statement inside the proofs of
  `isReadLocal_chamberScaledCorrectionOf` and of its form at the activity space, before the
  reblocking; the texts are sliced from those proofs by the lane's generator).

NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

open LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

open OddCover

/-- **Agreement on flat polymers is symmetric in the two tori** (QED3.tex 31a47c5 l.13095–13097:
the relation is equality under the identification of the common lift): the covering element of
`AgreeOnFlat sc r E₁ E₂` at the exchanged data serves `AgreeOnFlat sc r E₂ E₁`. -/
theorem AgreeOnFlat.symm {sc r N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) : AgreeOnFlat sc r E₂ E₁ :=
  fun X hX hflat B hB₂ hB₁ hBX ζ₂ ζ₁ hζ ↦
    (h X hX (fun x hx y hy μ ↦ (hflat x hx y hy μ).symm) B hB₁ hB₂ hBX ζ₁ ζ₂
      fun l hl ↦ ⟨(hζ l hl).1.symm, (hζ l hl).2.symm⟩).elim fun x hx ↦ ⟨x, hx.2, hx.1⟩

section Pullback

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The split gauge domain is preserved by the pullback along the reduction of the torus**
(QED3.tex 31a47c5 l.12941, "Pullback preserves the parameter polydisc and the connection
domains", for `R̃_k^-` with strict bounds, `splitGaugeDomain`; the first factor of
`mem_connectionDomain_comp_torusReduce` at unequal global and local bounds): for `N ∣ P` and
`M ∣ N`, if `B` on `(ℤ/nN)^ι` is in the domain, so is `B ∘ p` on `(ℤ/nP)^ι`, with the same
constants (`IsSplitGaugeRegular.comp_torusReduce`). -/
theorem mem_splitGaugeDomain_comp_torusReduce {n N P M : ℕ} [NeZero n] [NeZero N] [NeZero P]
    (h : N ∣ P) (hM : M ∣ N) {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hB : B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃) :
    (fun l : LatticeLink (ι → ZMod (n * P)) ι ↦
      B ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩) ∈
        splitGaugeDomain n P M R θ t₁ t₂ t₃ u₁ u₂ u₃ := by
  obtain ⟨t₁', ht₁, t₂', ht₂, t₃', ht₃, u₁', hu₁, u₂', hu₂, u₃', hu₃, hB'⟩ := hB
  exact ⟨t₁', ht₁, t₂', ht₂, t₃', ht₃, u₁', hu₁, u₂', hu₂, u₃', hu₃,
    hB'.comp_torusReduce h hM⟩

omit [Fintype ι] in
/-- **The second connection domain `𝔛_k` is preserved by the pullback along the reduction of
the torus** (QED3.tex 31a47c5 l.12941; the second factor of
`mem_connectionDomain_comp_torusReduce`, `IsDifferenceBounded.comp_torusReduce` with strict
bounds). -/
theorem mem_differenceDomain_comp_torusReduce {m m' : ℕ} (h : m ∣ m') {n : ℕ} {t₁ t₂ : ℝ}
    {C : LatticeLink (ι → ZMod m) ι → ℂ} (hC : C ∈ differenceDomain n t₁ t₂) :
    (fun l : LatticeLink (ι → ZMod m') ι ↦ C ⟨torusReduce ι h l.site, l.dir⟩) ∈
      differenceDomain n t₁ t₂ := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hC'⟩ := hC
  exact ⟨s₁, hs₁, s₂, hs₂, hC'.comp_torusReduce h⟩

end Pullback

/-- **The global pullback of the smaller pair agrees with the larger pair on the links with an
end over the cubes of the polymer** (QED3.tex 31a47c5 l.13097–13100, "It suffices to compare a
smaller connection pair with its global pullback"; the links with an end over the cubes of the
reduction of a covering polymer lift to links meeting every set `B` that contains the sites over
the cubes within one of the polymer, `exists_latticeProj_eq_of_cubeIndex_mem_image`): on the
tori `(ℤ/N')³` and `(ℤ/N'')³`, `N' ∣ N''`, `N'' = s_c K`, if a pair `ζ_t` of the larger torus
and a pair `ζ_s` of the smaller torus have equal lifts on the links meeting `B`, then the pullback
`ζ_s ∘ p` and `ζ_t` agree on the links with an end over the cubes of the reduction of `X̃`. -/
theorem agreeOnMeets_comp_torusReduce_of_forall_meets {sc K N' N'' : ℕ} [NeZero N'']
    [NeZero sc] (hd : N' ∣ N'') (hNK : sc * K = N'') {X B : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    {ζt : (LatticeLink (Fin 3 → ZMod N'') (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N'') (Fin 3) → ℂ)}
    {ζs : (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℂ)}
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζt.1 (linkLatticeProj N'' l) = ζs.1 (linkLatticeProj N' l) ∧
          ζt.2 (linkLatticeProj N'' l) = ζs.2 (linkLatticeProj N' l)) :
    AgreeOnMeets (cubeIndex sc K) (X.image (latticeProj K))
      ((fun l : LatticeLink (Fin 3 → ZMod N'') (Fin 3) ↦
          ζs.1 ⟨torusReduce (Fin 3) hd l.site, l.dir⟩),
        fun l : LatticeLink (Fin 3 → ZMod N'') (Fin 3) ↦
          ζs.2 ⟨torusReduce (Fin 3) hd l.site, l.dir⟩) ζt := by
  intro l hl
  have key : ∃ lt : LatticeLink (Fin 3 → ℤ) (Fin 3),
      lt.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) ∧ linkLatticeProj N'' lt = l := by
    rcases hl with hl | hl
    · have hl' : cubeIndex sc K l.site ∈ X.image (latticeProj K) := hl
      obtain ⟨z, ⟨y, hy, hzy⟩, hz, -⟩ := exists_latticeProj_eq_of_cubeIndex_mem_image hNK hl'
      exact ⟨⟨z, l.dir⟩, Or.inl (Finset.mem_coe.2 (hBX z y hy hzy)), LatticeLink.ext hz rfl⟩
    · have hl' : cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X.image (latticeProj K) := hl
      obtain ⟨z, ⟨y, hy, hzy⟩, hz, -⟩ := exists_latticeProj_eq_of_cubeIndex_mem_image hNK hl'
      refine ⟨⟨z - Pi.single l.dir 1, l.dir⟩, Or.inr ?_, LatticeLink.ext ?_ rfl⟩
      · change z - Pi.single l.dir 1 + Pi.single l.dir 1 ∈ (B : Set (Fin 3 → ℤ))
        rw [sub_add_cancel]
        exact Finset.mem_coe.2 (hBX z y hy hzy)
      · change latticeProj N'' (z - Pi.single l.dir 1) = l.site
        funext μ
        have h1 := congrFun hz μ
        simp only [latticeProj, Pi.add_apply] at h1
        simp only [latticeProj, Pi.sub_apply, Int.cast_sub, h1]
        by_cases hμ : μ = l.dir
        · subst hμ
          simp
        · simp [Pi.single_eq_of_ne hμ]
  obtain ⟨lt, hlt, rfl⟩ := key
  have h := hζ lt hlt
  refine ⟨?_, ?_⟩
  · change ζs.1 ⟨torusReduce (Fin 3) hd (latticeProj N'' lt.site), lt.dir⟩ =
      ζt.1 (linkLatticeProj N'' lt)
    rw [torusReduce_latticeProj]
    exact h.1.symm
  · change ζs.2 ⟨torusReduce (Fin 3) hd (latticeProj N'' lt.site), lt.dir⟩ =
      ζt.2 (linkLatticeProj N'' lt)
    rw [torusReduce_latticeProj]
    exact h.2.symm

end AbelianGauge.Extraction

namespace AbelianGauge

section

open Finset ExteriorAlgebra
open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- REDUCTION, premises first: `hE`, the incoming family reads the connection pair only on the
links with an end over the cubes of its polymer, on a domain `domE`; `hEs`, its values are
supported on the legs of the polymer; `hD`, `hDZ`, the pairs of `D` and their translates by the
photon family at the box points lie in `domE`.
**The logarithm at the activity legs at a photon fluctuation family reads the connection pair
only on the links with an end over the cubes of the polymer** (QED3.tex 31a47c5 l.13097–13100,
"coefficient locality then changes the latter to any other admissible pair agreeing on the bonds
on which the coefficients depend"; the statement inside the proof of
`isReadLocal_chamberScaledCorrectionOf`, before the reblocking): two pairs of `D` that agree on
those links have the same `chamberActivityLogarithmOf`
(`chamberFluctuationLogarithmOf_congr_of_meets`). The proof is that proof's text. -/
theorem chamberActivityLogarithmOf_congr_of_agreeOnMeets (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (Z : ((Fin 3 → ZMod (M *
        K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (hL : Odd L) (hR : 2 * (L * L ^ k) ≤ L ^ k * M) (hk : L * L ^ k ∣ L ^ k * M)
    (hodd : Odd (L ^ k * M / (L * L ^ k)))
    {domE D : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hE : ∀ X, ∀ p ∈ domE, ∀ p₁ ∈ domE,
      (∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
        (cubeIndex (L ^ k * M) (L * K') l.site ∈ X ∨
          cubeIndex (L ^ k * M) (L * K') (l.site + Pi.single l.dir 1) ∈ X) →
          p₁.1 l = p.1 l ∧ p₁.2 l = p.2 l) → extendFamily dom 𝓔 X p₁ = extendFamily dom 𝓔 X p)
    (hEs : ∀ X ζ, extendFamily dom 𝓔 X ζ ∈ supportAlg ℂ
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ})
    (hD : D ⊆ domE)
    (hDZ : ∀ ζ ∈ D, ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L
      (M * K'), Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) →
      (ζ.1 + Z (fun c ↦ (z c : ℝ)) σ,
        ζ.2) ∈ domE)
    (X : Finset (Fin 3 → ZMod (L * K')))
    {p p' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (h : p ∈ D ∧ p' ∈ D ∧ AgreeOnMeets (cubeIndex (L ^ k * M) (L * K')) X p p') :
    chamberActivityLogarithmOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp mₖ 𝓔 X p =
      chamberActivityLogarithmOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp mₖ 𝓔 X p' := by
  unfold chamberActivityLogarithmOf
  refine congrArg _ ?_
  set Sχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hSχ
  exact chamberFluctuationLogarithmOf_congr_of_meets (sc := L ^ k * M) (K := L * K') chamberGamma w
    ρ m chamberGammaFive q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) hL (by ring) hR hk
    hk hodd (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
    (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
    (domE := {p | (p.1 - Sχ, p.2) ∈ domE}) (dom := {p | (p.1 - Sχ, p.2) ∈ D})
    (fun X p hp p₁ hp₁ hpp ↦ by
      have h' := hE X (p.1 - Sχ, p.2) hp (p₁.1 - Sχ, p₁.2) hp₁ fun l hl ↦
        ⟨by simp only [Pi.sub_apply, (hpp l hl).1], (hpp l hl).2⟩
      simp only [h'])
    (fun X ζ ↦ remainder_mem_supportAlg_of_mem
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (X := X)
      (A := Sum.inr ''
        {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ})
      (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) _ _ _ _
      (map_extendByZero_lexMap_mem_supportAlg_image Sum.inr_injective (hEs X _))) _
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X) 𝒳 Z p₀ wW wl 𝒴 Λp
    (fun p hp ↦ hD (show (p.1 - Sχ, p.2) ∈ D from hp)) (fun ζ hζ z σ hσ ↦ by
      have h' := hDZ (ζ.1 - Sχ, ζ.2) hζ z σ hσ
      change (ζ.1 + _ - Sχ, ζ.2) ∈ domE
      rw [add_sub_right_comm]
      exact h') X
    (by
      change (p'.1 + Sχ - Sχ, p'.2) ∈ D
      simpa only [add_sub_cancel_right, Prod.mk.eta] using h.2.1)
    (by
      change (p.1 + Sχ - Sχ, p.2) ∈ D
      simpa only [add_sub_cancel_right, Prod.mk.eta] using h.1)
    fun l hl ↦ ⟨by simp only [Pi.add_apply, (h.2.2 l hl).1], (h.2.2 l hl).2⟩

/-- HYPOTHESES, said first: the incoming family is a member of the chamber activity space; the
photon family is locally regular at every box point with coordinates in `{0, 1}` (`hZbox`, the
print's bound l.13256–13258 with l.11293–11297); the charge conditions `e^{1/4} + e^ε ≤ 1` and
`1 ≤ r₁(e, ε)`.
**The logarithm at the activity legs of a member of the activity space reads the connection
pair only on the links with an end over the cubes of the polymer, on `R̃_k^- × 𝔛_k`** (QED3.tex
31a47c5 l.13097–13100; the statement inside the proof of
`isReadLocal_chamberScaledCorrectionOf_of_mem_chamberActivitySpace`, before the reblocking and
the scaling): two pairs of `splitGaugeDomain ×ˢ differenceDomain` that agree on those links have
the same `chamberActivityLogarithmOf`. The premises of
`chamberActivityLogarithmOf_congr_of_agreeOnMeets` are the read clause and the support clause of
the activity space and `contourDomain_mem` at `t = 1`; the proof is that proof's text. -/
theorem chamberActivityLogarithmOf_congr_of_agreeOnMeets_of_mem (w : Fin 4 → ℝ)
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) (m : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ) {e ε θ κ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M))
    (hL : Odd L) (hR : 2 * (L * L ^ k) ≤ L ^ k * M)
    (hk : L * L ^ k ∣ L ^ k * M) (hodd : Odd (L ^ k * M / (L * L ^ k)))
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Z (fun c ↦ (z c : ℝ)) σ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    {p p' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (hp : p ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hp' : p' ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (h : AgreeOnMeets (cubeIndex (L ^ k * M) (L * K')) X p p') :
    chamberActivityLogarithmOf w ρ L α M k K' Z m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp mₖ 𝓔 X p =
      chamberActivityLogarithmOf w ρ L α M k K' Z m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp mₖ 𝓔 X p' := by
  have hread := (mem_chamberActivitySpace_iff.1 h𝓔).1.2.2.2.2
  have hE : ∀ X, ∀ p ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ p₁ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      (∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
        (cubeIndex (L ^ k * M) (L * K') l.site ∈ X ∨
          cubeIndex (L ^ k * M) (L * K') (l.site + Pi.single l.dir 1) ∈ X) →
          p₁.1 l = p.1 l ∧ p₁.2 l = p.2 l) → extendFamily _ 𝓔 X p₁ = extendFamily _ 𝓔 X p := by
    intro X p hp p₁ hp₁ hpp
    rw [extendFamily_apply_of_mem _ hp₁, extendFamily_apply_of_mem _ hp]
    exact hread X ⟨p₁, hp₁⟩ ⟨p, hp⟩ fun l hl ↦ hpp l hl
  have hdomZ : ∀ ζ ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) →
      (ζ.1 + Z (fun c ↦ (z c : ℝ)) σ,
        ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := fun ζ hζ z σ hσ ↦ by
    have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
      (Set.mem_prod.1 hζ).2 (hZbox z σ hσ) (by rw [norm_one]; exact hr₁)).1
    rwa [one_smul] at h
  have hdom : splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := fun ζ hζ ↦ by
    have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
      (Set.mem_prod.1 hζ).2 (isLocallyRegular_zero (by positivity) (by positivity)
        (by positivity)) (by rw [norm_one]; exact hr₁)).1
    rwa [smul_zero, add_zero] at h
  have hloc := (mem_chamberActivitySpace_iff.1 h𝓔).1.2.1
  refine chamberActivityLogarithmOf_congr_of_agreeOnMeets w ρ L α M k K' Z m e αχ ν' 𝒳 p₀ wW wl 𝒴 Λp
    mₖ 𝓔 hL hR hk hodd hE (fun X ζ ↦ ?_) hdom hdomZ X ⟨hp, hp', h⟩
  by_cases h : ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))
  · rw [extendFamily_apply_of_mem _ h]
    exact mem_supportAlg_of_mem_adjoin_gen (hloc X ⟨ζ, h⟩)
  · rw [extendFamily_apply_of_notMem _ h]
    exact zero_mem _

end

end AbelianGauge
