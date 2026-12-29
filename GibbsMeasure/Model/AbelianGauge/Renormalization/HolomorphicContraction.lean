/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.HolomorphicActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffBound

/-!
# The adjustment and the reblocking on the Banach activity space

The maps of [RN1, prop:rg-activity-contraction] on the activity space of families over the
connection domain (`holomorphicActivitySpace`):

* the adjustment `𝓔 ↦ 𝓔^{nat}` ([RN1, §3.2]) maps the space to itself
  (`adjustFamily_mem_holomorphicActivitySpace`): it is pointwise in the connection, with generator
  images holomorphic on a neighbourhood of the domain; the continuity of its coefficients on the
  domain comes from the universal adjustment, whose coefficients are polynomial in the generator
  images and in the coefficients of the adjusted element (`continuous_repr_adjustFamily`);
* the reblocking `𝓛` ([RN1, eq:rg-reblocked-sum]) maps the space over `dom` to the space over
  `dom'` (`reblockFamily_mem_holomorphicActivitySpace`) when the connection scaling maps `dom'`
  into `dom` and `interior dom'` into `interior dom`, is holomorphic on `interior dom'` and
  continuous on `dom'`, with the norm bound of `activityNorm_reblockFamily_le`. On the open
  domains of [RN1] (`connectionDomain`, `isOpen_connectionDomain`) the second condition is the
  first.

The remainder is `remainderFamily_mem_holomorphicActivitySpace`. At the chamber generators the
composite `𝓔 ↦ 𝓛 (R𝓔)^{nat}` maps the analytic local activity space (`holomorphicActivitySpace`:
the analytic, locality and norm conditions of `K_k^{x,ℂ}`) over `R̃_k × 𝔛_k` into the one over
`R̃_{k+1} × 𝔛_{k+1}` with `‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ 61 c_{sz} c₀ L^{-1/4+3ε/2} ‖𝓔‖_k`
(`chamberContraction_mem_holomorphicActivitySpace`, those clauses of
[RN1, prop:rg-activity-contraction]; the whole proposition into `K_{k+1}^{x,ℂ}` is
`chamberContraction_mem_chamberActivitySpace`, ChamberActivitySpace): the domains are open, so
a member of the space extends to a family holomorphic on the domain
(`extendFamily_mem_activitySpace`) and the bound of
`activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le` applies with `U = dom`; the
read relations are restricted to the domains (`isReadLocal_chamberContraction_of_mapsTo`). In the
norms of the Banach activity spaces (positive weights, `fact_activityLegWeight_pos`) the bound is
`norm_chamberContraction_le`. These take the input domain with enlarged cubes of radius
`R₀ ≥ 4 L M + 7`; on RN1's domains (radius `L M` at both levels) these clauses, with both
inequalities of eq:rg-contraction-norm and eq:rg-contraction-window, are
`norm_chamberContraction_le_of_radius`: the contraction reads `𝓔` only at `0` and at the scaled
connections (`chamberContraction_congr`), which lie in the smaller domain
(`connectionDomain_anti_radius`), and the restriction there has at most the norm of `𝓔`
(`restrictFamily_extendFamily_mem_holomorphicActivitySpace`). With the gauge, charge, lattice and
balance requirements at the same radii it is `chamberContraction_mem_chamberActivitySpace`.
Restriction to the zero external argument commutes with the map
(`chamberContraction_apply_mk_zero`: at `(𝒜, 0)` the map reads `𝓔` only at `(·, 0)`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2, eq:rg-reblocked-sum, prop:rg-activity-contraction.
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

section Adjust

variable {G C D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [NormedAddCommGroup D]
  [NormedSpace ℂ D] (p : Finset G → Prop) [DecidablePred p]

/-- **The coefficients of the adjustment are continuous** in the generator images and the
adjusted element: the universal adjustment on `(G → G → ℂ) × (Finset G → ℂ)` has holomorphic
coefficients (`isAnalyticOn_adjustFamily`), and a family with continuous generator images and
continuous coefficients is its composition with a continuous map. -/
theorem continuous_repr_adjustFamily {T : Type*} [TopologicalSpace T] (𝒮 : Finset (Finset C))
    {img : Finset C → T → G → G → ℂ} {E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)}
    (himg : ∀ X ∈ 𝒮, ∀ g g', Continuous fun ζ ↦ img X ζ g g')
    (hE : ∀ X S, Continuous fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S)
    (X : Finset C) (S : Finset G) :
    Continuous fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (adjustFamily p 𝒮 img E X ζ) S := by
  by_cases hX : X ∉ 𝒮
  · simpa [adjustFamily, hX] using hE X S
  rw [not_not] at hX
  set r := (Pi.basisFun ℂ G).ExteriorAlgebra.repr
  let E₀ : Finset C → (G → G → ℂ) × (Finset G → ℂ) → ExteriorAlgebra ℂ (G → ℂ) :=
    fun _ v ↦ r.symm (Finsupp.equivFunOnFinite.symm v.2)
  let img₀ : Finset C → (G → G → ℂ) × (Finset G → ℂ) → G → G → ℂ := fun _ v ↦ v.1
  have hE₀ : IsAnalyticOn Set.univ E₀ := fun X S ↦
    (Differentiable.differentiableOn (by fun_prop : Differentiable ℂ
      fun v : (G → G → ℂ) × (Finset G → ℂ) ↦ v.2 S)).congr fun v _ ↦ by simp [E₀, r]
  have himg₀ : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun v ↦ img₀ X v g g') Set.univ :=
    fun X _ g g' ↦ Differentiable.differentiableOn (by fun_prop)
  have hcont := ((isAnalyticOn_adjustFamily p hE₀ himg₀ X S).continuousOn).comp_continuous
    (f := fun ζ ↦ (img X ζ, fun T ↦ r (E X ζ) T))
    ((continuous_pi fun g ↦ continuous_pi fun g' ↦ himg X hX g g').prodMk
      (continuous_pi fun T ↦ hE X T)) fun _ ↦ Set.mem_univ _
  refine hcont.congr fun ζ ↦ ?_
  simp [adjustFamily, E₀, img₀, r]

variable {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D} {legs : Finset C → Set G}
  {rd : Finset C → dom → dom → Prop}

/-- **The adjustment maps the activity space to itself** ([RN1, §3.2]), on the families over the
domain, with `‖𝓔^{nat}‖ ≤ 10 ‖𝓔‖` (`activityNorm_adjustFamily_le`): generator images holomorphic
on a neighbourhood `U` of the domain, supported on the legs of the polymer, reading the
connections through `rd`, and inflating the generators by at most `e (1 + 1/30)` on the
domain. -/
theorem adjustFamily_mem_holomorphicActivitySpace {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs rd) {U : Set D} (hdomU : dom ⊆ U)
    (han : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun ζ ↦ img X ζ g g') U)
    (hloc : ∀ X ∈ 𝒮, ∀ ζ : dom, ∀ g ∈ legs X, ∀ g', img X ζ g g' ≠ 0 → g' ∈ legs X)
    (hnorm : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ))
      (ι ℂ (img X ζ g)) ≤ Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ s, p s → s.card ≤ 2) (hrd : ∀ X ∈ 𝒮, ∀ ζ ζ', rd X ζ ζ' → img X ζ = img X ζ') :
    adjustFamily p 𝒮 (fun X (ζ : dom) ↦ img X ζ) E ∈
      holomorphicActivitySpace w κ d dom legs rd := by
  obtain ⟨han', hloc', hcont, hfin, hrd'⟩ := hE
  refine ⟨fun X S ↦ ?_, isLocal_adjustFamily p hloc' hloc, fun X S ↦ ?_,
    (activityNorm_adjustFamily_le p (img := fun X (ζ : dom) ↦ img X ζ) (dom := Set.univ)
      (fun g ↦ NNReal.coe_nonneg (w g)) (fun X hX ζ _ g ↦ hnorm X hX ζ ζ.2 g) hp E).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin),
    isReadLocal_adjustFamily p hrd' fun X hX ζ ζ' h ↦ hrd X hX ζ ζ' h⟩
  · refine (isAnalyticOn_adjustFamily p han' (fun X hX g g' ↦
      (han X hX g g').mono (interior_subset.trans hdomU)) X S).congr fun ζ hζ ↦ ?_
    simp only [extendFamily_apply_of_mem _ (interior_subset hζ), adjustFamily]
  · exact continuous_repr_adjustFamily p 𝒮 (fun X' hX' g g' ↦
      ((han X' hX' g g').continuousOn.mono hdomU).domRestrict) hcont X S

end Adjust

section Reblock

variable {C C' D D' G J : Type*} [DecidableEq C'] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J] [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup D']
  [NormedSpace ℂ D'] {w : G → NNReal} {w' : J → NNReal} {κ κ' : ℝ} {d : Finset C → ℝ}
  {d' : Finset C' → ℝ} {dom : Set D} {dom' : Set D'} {legs : Finset C → Set G}
  {legs' : Finset C' → Set J} {rd : Finset C → dom → dom → Prop}
  {rd' : Finset C' → dom' → dom' → Prop}

/-- **The reblocking maps the activity space over `dom` to the one over `dom'`**
([RN1, eq:rg-reblocked-sum]) when the connection scaling maps `dom'` into `dom` and the open
domain `interior dom'` into `interior dom`, is holomorphic on `interior dom'` and continuous on
`dom'`, the generator map `f` sends the legs of `X` to legs of its class and the read relations
are compatible; the norm is at most `B` under the bound of `activityNorm_reblockFamily_le`. -/
theorem reblockFamily_mem_holomorphicActivitySpace (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) {scale : D' → D}
    (hmaps : Set.MapsTo scale dom' dom) (hint : Set.MapsTo scale (interior dom') (interior dom))
    (hs : DifferentiableOn ℂ scale (interior dom')) (hsc : ContinuousOn scale dom')
    {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs rd)
    (hf : ∀ X ∈ 𝒳, ∀ g ∈ legs X, ∀ j, f (Pi.single g 1) j ≠ 0 → j ∈ legs' (cls X))
    (hrd : ∀ X ∈ 𝒳, ∀ ζ ζ', rd' (cls X) ζ ζ' →
      rd X (Set.MapsTo.restrict scale dom' dom hmaps ζ)
        (Set.MapsTo.restrict scale dom' dom hmaps ζ'))
    {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ Y, ∀ ζ : dom', ∑ X ∈ 𝒳 with cls X = Y, weightedCoeffNorm (Pi.basisFun ℂ J)
      (fun j ↦ (w' j : ℝ))
        (ExteriorAlgebra.map f (E X (Set.MapsTo.restrict scale dom' dom hmaps ζ))) ≤
        B * Real.exp (-κ' * d' Y)) :
    reblockFamily 𝒳 cls f (Set.MapsTo.restrict scale dom' dom hmaps) E ∈
        holomorphicActivitySpace w' κ' d' dom' legs' rd' ∧
      activityNorm (fun j ↦ (w' j : ℝ)) κ' d' Set.univ
        (reblockFamily 𝒳 cls f (Set.MapsTo.restrict scale dom' dom hmaps) E) ≤
          ENNReal.ofReal B := by
  obtain ⟨han, hloc, hcont, -, hrd'⟩ := hE
  have hnorm : activityNorm (fun j ↦ (w' j : ℝ)) κ' d' Set.univ
      (reblockFamily 𝒳 cls f (Set.MapsTo.restrict scale dom' dom hmaps) E) ≤ ENNReal.ofReal B :=
    (activityNorm_le_iff hB).2 fun Y ζ _ ↦
      (weightedCoeffNorm_sum_le (fun j ↦ NNReal.coe_nonneg (w' j)) _ _).trans (hbd Y ζ)
  have hrepr : ∀ x : ExteriorAlgebra ℂ (G → ℂ), ∀ S,
      (Pi.basisFun ℂ J).ExteriorAlgebra.repr (ExteriorAlgebra.map f x) S = ∑ T,
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr x T *
          (Pi.basisFun ℂ J).ExteriorAlgebra.repr
            (ExteriorAlgebra.map f ((Pi.basisFun ℂ G).ExteriorAlgebra T)) S :=
    fun x S ↦ by
      rw [map_eq_sum_repr_smul f x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨⟨fun Y S ↦ ?_, isLocal_reblockFamily 𝒳 cls f _ hf hloc, fun Y S ↦ ?_,
    hnorm.trans_lt ENNReal.ofReal_lt_top, isReadLocal_reblockFamily 𝒳 cls f hrd hrd'⟩, hnorm⟩
  · refine (isAnalyticOn_reblockFamily 𝒳 cls f hs hint han Y S).congr fun ζ hζ ↦ ?_
    have hζ' := interior_subset hζ
    rw [extendFamily_apply_of_mem _ hζ']
    simp only [reblockFamily, extendFamily_apply_of_mem _ (hmaps hζ')]
    rfl
  · obtain ⟨c, hc⟩ : ∃ c : Finset G → ℂ, ∀ x,
        (Pi.basisFun ℂ J).ExteriorAlgebra.repr (ExteriorAlgebra.map f x) S =
          ∑ T, (Pi.basisFun ℂ G).ExteriorAlgebra.repr x T * c T := ⟨_, fun x ↦ hrepr x S⟩
    simp only [reblockFamily, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hc]
    exact continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun T _ ↦
      ((hcont X T).comp (hsc.mapsToRestrict hmaps)).mul continuous_const

end Reblock

/-! ### Restriction to a smaller domain -/

section Restrict

variable {C D G : Type*} [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]
  {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {legs : Finset C → Set G}

/-- **Restriction of a member of the activity space to a smaller domain** (home:
`HolomorphicActivity`): for `dom₂ ⊆ dom`, the restriction to `dom₂` of a member `E` over `dom`
(read through its extension) is a member over `dom₂`, with at most the norm of `E`. -/
theorem restrictFamily_extendFamily_mem_holomorphicActivitySpace {dom dom₂ : Set D}
    (h : dom₂ ⊆ dom) {rd : Finset C → D → D → Prop}
    {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs fun X ζ ζ' ↦ rd X ζ ζ') :
    restrictFamily dom₂ (extendFamily dom E) ∈
        holomorphicActivitySpace w κ d dom₂ legs (fun X ζ ζ' ↦ rd X ζ ζ') ∧
      activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ (restrictFamily dom₂ (extendFamily dom E)) ≤
        activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E := by
  obtain ⟨han, hloc, hcont, hnorm, hrd⟩ := hE
  have hres : ∀ X (ζ : dom₂),
      restrictFamily dom₂ (extendFamily dom E) X ζ = E X (Set.inclusion h ζ) :=
    fun X ζ ↦ extendFamily_apply_of_mem E (h ζ.2)
  have hle : activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
      (restrictFamily dom₂ (extendFamily dom E)) ≤
        activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E :=
    calc _ = activityNorm (fun g ↦ (w g : ℝ)) κ d dom₂ (extendFamily dom E) :=
          activityNorm_restrictFamily _
      _ ≤ activityNorm (fun g ↦ (w g : ℝ)) κ d dom (extendFamily dom E) :=
          iSup_mono fun X ↦ biSup_mono fun ζ hζ ↦ h hζ
      _ = _ := by rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
  refine ⟨⟨fun X S ↦ ?_, fun X ζ ↦ ?_, fun X S ↦ ?_, hle.trans_lt hnorm, fun X ζ ζ' hr ↦ ?_⟩,
    hle⟩
  · refine ((han X S).mono (interior_mono h)).congr fun ζ hζ ↦ ?_
    rw [extendFamily_apply_of_mem _ (interior_subset hζ)]
    rfl
  · rw [hres]
    exact hloc X _
  · simp only [hres]
    exact (hcont X S).comp (continuous_inclusion h)
  · rw [hres, hres]
    exact hrd X _ _ hr

end Restrict

/-! ### The connection domain and its radius -/

section Radius

open LatticeGauge LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ}

/-- **The split gauge domain decreases with the enlargement** (home: `LineDomain`): a
representative on the larger enlarged cubes restricts to the smaller ones. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.anti_radius
    {R R' θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ} {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R' θ t₁ t₂ t₃ u₁ u₂ u₃ B) (hR : R ≤ R') :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, B₁, hB, hre, hB₁, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  exact ⟨ν, hν.mono (enlargedCube_mono hR z₀) le_rfl le_rfl le_rfl⟩

/-- **The connection domain decreases with the enlargement** (home: `Activity`):
`R ≤ R'` gives `R̃(R') × 𝔛 ⊆ R̃(R) × 𝔛`. -/
theorem connectionDomain_anti_radius {R R' θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ} (hR : R ≤ R') :
    connectionDomain (ι := ι) n N M R' θ θ₁ θ₂ θ₃ t₁ t₂ ⊆
      connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ :=
  Set.prod_mono (fun _ ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB⟩ ↦
    ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB.anti_radius hR⟩) le_rfl

end Radius

section Chamber

open LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer SimpleGraph

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **`𝓛 (R𝓔)^{nat}` reads the connections only on the bonds meeting its polymer, on domains**:
`isReadLocal_chamberContraction` for the agreement relations restricted to `dom` and `dom'`, when
the connection scaling maps `dom'` into `dom`. -/
theorem isReadLocal_chamberContraction_of_mapsTo (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (e α ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hmaps : Set.MapsTo (connectionScale L n Nu) dom' dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : IsReadLocal (fun X ζ ζ' ↦ ζ ∈ dom ∧ ζ' ∈ dom ∧
      AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ ζ') 𝓔) :
    IsReadLocal (fun Y ζ ζ' ↦ ζ ∈ dom' ∧ ζ' ∈ dom' ∧
      AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ ζ') (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  unfold chamberContraction
  exact isReadLocal_reblockFamily _ _ _ (fun X _ ζ ζ' h ↦
      ⟨hmaps h.1, hmaps h.2.1, agreeOnMeets_connectionScale hMN h.2.2⟩)
    (isReadLocal_adjustFamily _ (isReadLocal_remainderFamily h𝓔)
      fun X _ ζ ζ' h ↦ chamberChainImg_congr hK hT n e α σ h.2.2)

/-- **The contraction on the analytic local activity spaces** (the analytic, locality and norm
clauses of [RN1, prop:rg-activity-contraction] and eq:rg-contraction-norm, at the chamber
generators; the whole proposition into `K_{k+1}^{x,ℂ}` is
`chamberContraction_mem_chamberActivitySpace`): under RN1's hypotheses (those of
`activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le`), a member `𝓔` of the
activity space over the open domain `R̃_k × 𝔛_k` with enlarged cubes of radius `R₀ ≥ 4 L M + 7`
(smaller than RN1's `R̃_k`, radius `L M`; RN1's domains are
`norm_chamberContraction_le_of_radius`; holomorphic there, local in `activityLegs`, of finite
norm, reading the bonds meeting its polymers) whose extension is gauge covariant on the bonds
near its polymers and charge conjugate for `Cg = map cg` is mapped into the activity space over
`R̃_{k+1} × 𝔛_{k+1}` of radius `R'` (weights at `e_{k+1} = L^{1/2} e`), with
`‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ 61 c_{sz} c₀ L^{-1/4+3ε/2} ‖𝓔‖_k`. The domains being open, the extension
is holomorphic on the domain itself (`extendFamily_mem_activitySpace`, `U = dom`).

The gauge and charge requirements of `K_k^{x,ℂ}` enter as the hypotheses `hG`, `hCg` (AUDIT-2 M6);
the image keeps them (`isGaugeCovariant_chamberContraction_unit`,
`isChargeConjugate_chamberContraction`). -/
theorem chamberContraction_mem_holomorphicActivitySpace (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu) {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)
    (hG : extendFamily _ 𝓔 ∈ gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))))
    (cg : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCg : IsChargeConjugate cg (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (extendFamily _ 𝓔)) :
    restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔)) ∈
      holomorphicActivitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) _
        (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
        (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ.1 ζ'.1) ∧
    activityNorm (fun j ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc) Set.univ
      (restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔))) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κ (size (L * Nc)) Set.univ 𝓔 := by
  have hα0 : 0 ≤ α := by linarith
  have hdom := isOpen_connectionDomain (ι := Fin 3) (n := n) (N := L * Nu) (M := M) (R := R₀)
    (θ₁ := e ^ (-3 / 4 + ε)) (θ₂ := e ^ (-3 / 4 + 2 * ε)) (θ₃ := e ^ (-3 / 4 + 3 * ε))
    (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε)) hα0
  have hdom' := isOpen_connectionDomain (ι := Fin 3) (n := L * n) (N := Nu) (M := M) (R := R')
    (θ₁ := ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
    (θ₂ := ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
    (θ₃ := ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
    (t₁ := ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
    (t₂ := ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) hα0
  have hR₀0 : 0 ≤ R₀ := by
    have : (0 : ℝ) ≤ 4 * L * M := by positivity
    linarith
  have hU : Set.MapsTo (connectionScale L n Nu) (connectionDomain (ι := Fin 3) (L * n) Nu M R' α
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := fun ζ hζ ↦
    (connectionScale_mem he (by linarith) hα0 (NeZero.pos M) hR₀0 hR' hNu hζ).2
  have hK : 5 ≤ L * Nc := by
    have h' : L * M * (13 * L) ≤ L * M * Nc := by
      calc L * M * (13 * L) = 13 * L ^ 2 * M := by ring
        _ ≤ L * Nu := hN
        _ = L * M * Nc := by rw [← hMN]; ring
    have h13 := Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))
    have hNc := Nat.le_mul_of_pos_left Nc (NeZero.pos L)
    have := NeZero.one_le (n := L)
    omega
  have hw : ∀ (c : ℝ), 0 < c → ∀ ξ : ActivityLeg (n * (L * Nu)) (n * M) s,
      ((activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ := fun c hc ξ ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hw' : ∀ ξ : ActivityLeg (L * n * Nu) (L * n * M) s,
      ((activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) ξ := fun ξ ↦ by
    have hc : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
      mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
    exact Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hE := extendFamily_mem_activitySpace hdom h𝓔
  have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) < ⊤ := by
    simpa only [hw e he] using hE.2.1
  have hB := activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le hn hε hεbar hα
    hα1 hL he he4 h160 h9 h90 hMN hN hR₀ hR₀N hR' hNu h𝒳 hκ hLκ hν hσ hE subset_rfl hG
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).ge cg fun X _ ζ hζ ↦ by
      rw [← hCg X (-ζ) (neg_mem_connectionDomain hζ), neg_neg]
  have hnorm := (activityNorm_restrictFamily (dom := connectionDomain (ι := Fin 3) (L * n) Nu M R' α
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) (w := fun j ↦ activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε))
        (ofLex j).1) (κ := κ) (d := size Nc)
      (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔))).le.trans hB
  have hc : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) := by
    unfold sizeConst count₀
    positivity
  have hEq : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) =
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κ (size (L * Nc)) Set.univ 𝓔 := by
    rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hfin.ne, hEq] at hnorm
  refine ⟨(mem_holomorphicActivitySpace_of_isOpen hdom').2 ⟨fun Y S ↦ ?_,
    fun Y ζ ↦ isLocal_chamberContraction hMN hK e α ν σ 𝒳 hE.1.2 Y ζ, ?_, fun Y ζ ζ' h ↦ ?_⟩,
    hnorm⟩
  · refine ((isAnalyticOn_chamberContraction hMN e α ν σ 𝒳 hU hE.1.1) Y S).congr fun ζ hζ ↦ ?_
    rw [extendFamily_apply_of_mem _ hζ]
    rfl
  · simp only [hw']
    refine hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    simpa only [hw e he] using h𝓔.2.2.2.1
  · refine isReadLocal_chamberContraction_of_mapsTo hMN hK e α ν σ 𝒳 hU
      (fun X ζ ζ' h ↦ ?_) Y ζ ζ' ⟨ζ.2, ζ'.2, h⟩
    obtain ⟨h, h', hA⟩ := h
    rw [extendFamily_apply_of_mem _ h, extendFamily_apply_of_mem _ h']
    exact h𝓔.2.2.2.2 X ⟨_, h⟩ ⟨_, h'⟩ hA

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The contraction on the Banach activity spaces** ([RN1, prop:rg-activity-contraction],
eq:rg-contraction-norm, in the norms `‖·‖_k`, `‖·‖_{k+1}` of the activity spaces; the generator
weights are positive, `fact_activityLegWeight_pos`): under the hypotheses of
`chamberContraction_mem_holomorphicActivitySpace`,
`‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ 61 c_{sz} c₀ L^{-1/4+3ε/2} ‖𝓔‖_k`. -/
theorem norm_chamberContraction_le [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]
    (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    [Fact (∀ g : ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu) {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)
    (hG : extendFamily _ 𝓔 ∈ gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))))
    (cg : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCg : IsChargeConjugate cg (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (extendFamily _ 𝓔)) :
    ‖(⟨restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔)),
      (chamberContraction_mem_holomorphicActivitySpace hn hε hεbar hα hα1 hL he he4 h160 h9 h90
        hMN hN hR₀ hR₀N hR' hNu h𝒳 hκ hLκ hν hσ h𝓔 hG cg hCg).1⟩ :
      holomorphicActivitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) _
        (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
        (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ.1 ζ'.1))‖ ≤
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) *
        ‖(⟨𝓔, h𝓔⟩ : holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
          (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
          (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
          fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)‖ := by
  have hmem := chamberContraction_mem_holomorphicActivitySpace hn hε hεbar hα hα1 hL he he4 h160
    h9 h90 hMN hN hR₀ hR₀N hR' hNu h𝒳 hκ hLκ hν hσ h𝓔 hG cg hCg
  have hc : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  have hw : ∀ (c : ℝ), 0 < c → ∀ {T sc : ℕ} (ξ : ActivityLeg T sc s),
      ((activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ := fun c hc _ _ ξ ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hC : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) := by
    unfold sizeConst count₀
    positivity
  rw [norm_holomorphicActivitySpace, norm_holomorphicActivitySpace]
  simp only [hw e he, hw _ hc]
  have hfin := h𝓔.2.2.2.1
  simp only [hw e he] at hfin
  calc _ ≤ (ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * Nc)) Set.univ 𝓔).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hmem.2
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

omit [NeZero M] [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The contraction reads the family only at the scaled connection and at zero**: two families
agreeing at `0` and at `ζ_L` have the same `𝓛 (R𝓔)^{nat}` at `ζ`. -/
theorem chamberContraction_congr (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {E E' : Finset (Fin 3 → ZMod (L * Nc)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {ζ : (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ)}
    (h0 : ∀ X, E X 0 = E' X 0) (hζ : ∀ X, E X (connectionScale L n Nu ζ) =
      E' X (connectionScale L n Nu ζ)) (Y : Finset (Fin 3 → ZMod Nc)) :
    chamberContraction hMN e α ν σ 𝒳 E Y ζ = chamberContraction hMN e α ν σ 𝒳 E' Y ζ := by
  simp only [chamberContraction, reblockFamily, adjustFamily, remainderFamily, h0, hζ]

omit [NeZero M] [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **Restriction to the zero external argument commutes with the map**
([RN1, prop:rg-activity-contraction], last sentence; RNM1.tex:1726–1729): with
`𝓔|₀(X; 𝒜) = 𝓔(X; 𝒜, 0)` (RNM1.tex:533), `(𝓛 (R𝓔)^{nat})|₀ = 𝓛 (R(𝓔|₀))^{nat}`, the right side
being the same map on families without the second connection argument: it is
`chamberContraction` of `𝓔|₀` (read through `ζ ↦ ζ.1`) at the zero external argument, whose chain
images are those of `𝒜 + 0`. The extraction reads `𝓔` at `0 = (0, 0)` and `0_L = 0`
(`connectionScale_fst_zero`). -/
theorem chamberContraction_apply_mk_zero (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    (E : Finset (Fin 3 → ZMod (L * Nc)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod Nc)) (A : LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) :
    chamberContraction hMN e α ν σ 𝒳 E Y (A, 0) =
      chamberContraction hMN e α ν σ 𝒳 (fun X ζ ↦ E X (ζ.1, 0)) Y (A, 0) := by
  refine chamberContraction_congr hMN e α ν σ 𝒳 (fun X ↦ ?_) (fun X ↦ ?_) Y
  · simp only [Prod.fst_zero, Prod.mk_zero_zero]
  · exact congrArg (E X) (connectionScale_fst_zero L n Nu (A, 0))

omit [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc] [Fintype s]
  [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The relative contraction in real form** ([RN1, eq:rg-contraction-window]): for the weights
`w_j = e_j^{1/4-7ε}`, `e_{k+1} = L^{1/2} e_k`, `x ≤ c L^{-1/4+3ε/2} A` gives
`x / w_{k+1} ≤ c L^{-3/8+11ε/2} A / w_k` (`le_window_of_le_contraction`). -/
theorem div_window_le_of_le_contraction {x A c L e ε : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L)
    (he : 0 < e) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hx : x ≤ c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * A) :
    x / (L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) ≤
      c * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2) * (A / e ^ (1 / 4 - 7 * ε)) := by
  have hw : 0 < e ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos he _
  have hW : 0 < (L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) he) _
  have hcancel : e ^ (1 / 4 - 7 * ε) * (A / e ^ (1 / 4 - 7 * ε)) = A := by field_simp
  have h := le_window_of_le_contraction (x := ENNReal.ofReal x) hc hL he hε
    (div_nonneg hA hw.le) (ENNReal.ofReal_le_ofReal (by rw [hcancel]; exact hx))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [div_le_iff₀ hW]
  linarith

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The contraction on the analytic local activity spaces at RN1's radii** (the analytic,
locality and norm clauses of [RN1, prop:rg-activity-contraction], eq:rg-contraction-norm and
eq:rg-contraction-window, at the chamber generators, on RN1's domains `R̃_k × 𝔛_k` with `□†` of
side `(2L + 1) M`, i.e. radius `R = L M` at both levels): under the hypotheses of
`norm_chamberContraction_le` without its radius conditions, a member `𝓔` of
`holomorphicActivitySpace` over `R̃_k × 𝔛_k` is mapped into the one over `R̃_{k+1} × 𝔛_{k+1}` with
`‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} ‖𝓔‖_k ≤ c_fl L^{-1/4+2ε} ‖𝓔‖_k`, `c_fl = 61 c_{sz} c₀`,
and, for the weights `w_j = e_j^{1/4-7ε}` (`e_{k+1} = L^{1/2} e_k`),
`‖𝓛 (R𝓔)^{nat}‖_{k+1} / w_{k+1} ≤ c_fl L^{-3/8+11ε/2} ‖𝓔‖_k / w_k`. The contraction reads `𝓔`
only at `0` and at `ζ_L`, which lie in the smaller domain of radius `4 L M + 7`
(`connectionScale_mem`, from `⌊M/2⌋ + 4 L M + 7 + L ≤ L² M`), so `norm_chamberContraction_le`
applies to the restriction of `𝓔` there, whose norm is at most `‖𝓔‖_k`. -/
theorem norm_chamberContraction_le_of_radius [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]
    (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    [Fact (∀ g : ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M ((L : ℝ) * M) α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)
    (hG : extendFamily _ 𝓔 ∈ gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M ((L : ℝ) * M) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))))
    (cg : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCg : IsChargeConjugate cg (connectionDomain n (L * Nu) M ((L : ℝ) * M) α
        (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔)) :
    ∃ h𝓛 : restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M ((L : ℝ) * M) α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔)) ∈
      holomorphicActivitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) _
        (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
        (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ.1 ζ'.1),
      ‖(⟨_, h𝓛⟩ : holomorphicActivitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) _
        (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
        (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ.1 ζ'.1))‖ ≤
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) *
          ‖(⟨𝓔, h𝓔⟩ : holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
            (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
            (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
              (L * Nc)) fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)‖ ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) *
          ‖(⟨𝓔, h𝓔⟩ : holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
            (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
            (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
              (L * Nc)) fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)‖ ≤
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) *
          ‖(⟨𝓔, h𝓔⟩ : holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
            (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
            (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
              (L * Nc)) fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)‖ ∧
      ‖(⟨_, h𝓛⟩ : holomorphicActivitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) _
        (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
        (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * n * M) Nc) Y ζ.1 ζ'.1))‖ /
          ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) ≤
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) *
          (‖(⟨𝓔, h𝓔⟩ : holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
            (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) _
            (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
              (L * Nc)) fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X ζ.1 ζ'.1)‖ /
            e ^ (1 / 4 - 7 * ε)) := by
  have hα0 : 0 ≤ α := by linarith
  have hL2400 := le_of_le_rpow_large hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ L * Nu := by exact_mod_cast hN
  have hM2 : ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hM20 : (0 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLM : (L : ℝ) ≤ L * M := le_mul_of_one_le_right (by linarith) hM1
  have hR' : ((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1 ≤ (L : ℝ) * M := by
    rw [div_add_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have h13 : (13 : ℝ) * L * M ≤ Nu := by
    have h := hNR
    have hL0 : (0 : ℝ) < L := by linarith
    nlinarith
  have hR₀N : 2 * ((M / 2 : ℕ) + (4 * L * M + 7 : ℝ) + 1) ≤ ((L * Nu : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hNu : 2 * (((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1) ≤ Nu := by nlinarith
  have hsub := connectionDomain_anti_radius (ι := Fin 3) (n := n) (N := L * Nu) (M := M)
    (θ := α) (θ₁ := e ^ (-3 / 4 + ε)) (θ₂ := e ^ (-3 / 4 + 2 * ε)) (θ₃ := e ^ (-3 / 4 + 3 * ε))
    (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε))
    (show (L : ℝ) * M ≤ 4 * L * M + 7 by nlinarith)
  obtain ⟨h𝓔₀, hle₀⟩ := restrictFamily_extendFamily_mem_holomorphicActivitySpace hsub h𝓔
  have hext : ∀ X ζ, ζ ∈ connectionDomain (ι := Fin 3) n (L * Nu) M (4 * L * M + 7) α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) → extendFamily _ (restrictFamily _ (extendFamily _ 𝓔)) X ζ =
        extendFamily _ 𝓔 X ζ := fun X ζ hζ ↦ by
    rw [extendFamily_apply_of_mem _ hζ]
    rfl
  have hG₀ : extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) n (L * Nu) M
      (4 * L * M + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε))
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔)) ∈
      gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
        (connectionDomain n (L * Nu) M (4 * L * M + 7) α (e ^ (-3 / 4 + ε))
          (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :=
    fun X lam lam' p hp p₁ hp₁ h₁ h₂ ↦ by
      rw [hext X p₁ hp₁, hext X p hp]
      exact hG X lam lam' p (hsub hp) p₁ (hsub hp₁) h₁ h₂
  have hCg₀ : IsChargeConjugate cg (connectionDomain n (L * Nu) M (4 * L * M + 7) α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) (extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) n
        (L * Nu) M (4 * L * M + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔))) :=
    fun X ζ hζ ↦ by
      rw [hext X ζ hζ, hext X (-ζ) (neg_mem_connectionDomain hζ)]
      exact hCg X ζ (hsub hζ)
  have hmem := chamberContraction_mem_holomorphicActivitySpace hn hε hεbar hα hα1 hL he he4 h160
    h9 h90 hMN hN le_rfl hR₀N hR' hNu h𝒳 hκ hLκ hν hσ h𝓔₀ hG₀ cg hCg₀
  have key := norm_chamberContraction_le hn hε hεbar hα hα1 hL he he4 h160 h9 h90 hMN hN le_rfl
    hR₀N hR' hNu h𝒳 hκ hLκ hν hσ h𝓔₀ hG₀ cg hCg₀
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) n (L * Nu) M (4 * L * M + 7) α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n (L * Nu) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  have hR₀0 : (0 : ℝ) ≤ 4 * L * M + 7 := by positivity
  have hcc : restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M ((L : ℝ) * M) α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ (restrictFamily
          (connectionDomain (ι := Fin 3) n (L * Nu) M (4 * L * M + 7) α (e ^ (-3 / 4 + ε))
            (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (extendFamily _ 𝓔)))) =
      restrictFamily (connectionDomain (ι := Fin 3) (L * n) Nu M ((L : ℝ) * M) α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberContraction hMN e α ν σ 𝒳 (extendFamily _ 𝓔)) := by
    funext Y ζ
    exact chamberContraction_congr hMN e α ν σ 𝒳 (fun X ↦ hext X 0 h0)
      (fun X ↦ hext X _ (connectionScale_mem he (by linarith) hα0 (NeZero.pos M) hR₀0 hR' hNu
        ζ.2).2) Y
  refine ⟨hcc ▸ hmem.1, ?_⟩
  simp only [norm_holomorphicActivitySpace] at key ⊢
  rw [hcc] at key
  have hA := ENNReal.toReal_mono (activityNorm_lt_top ⟨𝓔, h𝓔⟩).ne hle₀
  have hc : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) := by
    unfold sizeConst count₀
    positivity
  have hc₀ : 0 ≤ 61 * (sizeConst * count₀) := by
    unfold sizeConst count₀
    positivity
  have hx := key.trans (mul_le_mul_of_nonneg_left hA hc)
  exact ⟨hx, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_contraction_le hL1 hε.le) hc₀) ENNReal.toReal_nonneg,
    div_window_le_of_le_contraction hc₀ hL1 he hε.le ENNReal.toReal_nonneg hx⟩

end Chamber

end AbelianGauge.Extraction
