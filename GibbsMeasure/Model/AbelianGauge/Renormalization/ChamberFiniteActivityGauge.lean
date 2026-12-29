/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberChargeBalance

/-!
# Gauge covariance of the localized fluctuation activity

NLM1 §7, the gauge identity of `E_k^#` (`eq:rgnl-gauge-symmetry`, QED3.tex:12320–12354 at
31a47c5): the steps of "the finite operations and integration" (12350–12354) on the localized
fluctuation activity `F = chamberFiniteActivity`, at a global real gauge `Λ`. The generators of
the first localization carry the phases of `firstLegSite` (`e^{iqΛ^u}` on the unit labels, the
phase of the first point on the activity legs); the unit fluctuation generators carry
`e^{iqΛ^u}` (the source's `e^{-ieΛ^u}` on `Ψ̄`, `e^{ieΛ^u}` on `Ψ`).

* `Extraction.map_gaugeSubst_localInteraction`: the local terms `I(X) = 𝓔(X) - [X = □] m ⟨ψ̄, ψ⟩_□`
  are gauge covariant with `𝓔` ("the local mass form [is] gauge invariant", 12348–12349;
  `map_gaugeSubst_diagBilin`).
* `gaugeSubst_comp_pairMap_weakenedFluctuationField_sub_gradient`,
  `map_prodMap_gaugeSubst_fluctuationShift_sub_gradient`: the product of the gauges of the unit
  fluctuation generators and of the first-localization generators carries the shift
  `ψ^# ↦ ψ^# + W_k^#(B - ∇Λ)` to the shift by `W_k^#(B)` (12345–12347;
  `weakenedFluctuationField_sub_gradient`, `ExteriorAlgebra.map_prodMap_fluctuationShift`).

* `Extraction.isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace`,
  `Extraction.isGaugeCovariant_localInteraction_of_mem_chamberActivitySpace`: the normalized
  remainder `R 𝓔'` of the zero extension of `𝓔 ∈ K_k^{x,ℂ}` and its local terms are gauge
  covariant (12348–12349; `IsGaugeCovariant.map_extendByZero`, `IsGaugeCovariant.remainderFamily`,
  `IsGaugeCovariant.localInteraction`).
* `Extraction.map_gaugeSubst_barSign_gaussianForm_diagonal`, `Extraction.det_gaugeSubst_barSign`:
  a real gauge of the unit fluctuation pairs fixes `∑ₜ νₜ ψ̄ₜ ψₜ` and has determinant one (the
  premises `hh`, `hdet` of `isGaugeCovariant_fluctuationActivity` at `h_λ = G_λ`).
* `ExteriorAlgebra.pairMap_diagonal_comp_pairMap_substRows`: a diagonal substitution intertwines
  the substitutions of conjugated rows; the substituted generators carry the row phases.

* The rows of `sub_{Y,B}` (`reconstructionSubstitutionMap`) at a real gauge, from the complex
  forms `bondDifferenceC_gauge`, `reconstructionInC_gauge`, `reconstructionOutC_gauge` of the
  real row covariances ([RN1, eq:rg-reconstruction-gauge-covariance]):
  `reconstructionInC_expLinkC_sub_gradient`, `reconstructionOutC_expLinkC_sub_gradient` and the
  barred `barRow_reconstructionInC_expLinkC_neg_sub_gradient`, `…OutC…`:
  `T_Y(A - ∇Λ) = diag(e^{iqΛ(c_k)}) T_Y(A) diag(e^{-iqΛ})`, `c_k(a)` the image of the centre of the
  block `a` of side `L^k` (the level of the nested phases `τ_k` of `sub_{Y,B}`,
  `nestedPhase_sub_gradient`), the site of the unit labels of `H_k^#` at the source data
  (`firstLegSite`).
* `Extraction.gaugeSubst_comp_reconstructionSubstitutionMap_sub_gradient`: with the unit labels at
  `c_k` and the activity legs at `legSite`, `G_Λ ∘ sub_{Y,B-∇Λ} = sub_{Y,B} ∘ G_Λ` (the commutation
  of 12350–12351 for `sub_{Y,B}`; `Extraction.pairMap_diagonal_comp_localSubstitutionMap`).

* `gaugeSubst_firstLegSite_comp_reconstructionSubstitutionMap_sub_gradient`: the same unit gauge
  (`firstLegSite`, unit site `c_k`) for the rows of `H_k^#` at the source data and for `sub_{Y,B}`.
* `map_prodMap_gaugeSubst_chamberFiniteActivity_sub_gradient`: the gauge identity of `F` at the
  source data (`τ_k`, coarse transports): `(G^u × G)_{λ+λ'} F(Y; A - ∇λ, 𝒞 - ∇λ') = F(Y; A, 𝒞)`
  for a gauge covariant `𝓔`, a gauge invariant `y` and the connection pairs in the domain of `𝓔`
  at the vertices of the weakening parameters (`Localization.localize_congr_of_vertex`,
  `finiteActivity_congr_of_vertex`: the localization only reads the vertices).

* `WeightedEven.val_liftContinuous_map`: the continuous even lift commutes with an automorphism of
  the generators (no continuity needed); `isGaugeCovariant_fluctuationActivity_liftContinuous`:
  hence the gauge covariance of `E^#` at lifted local terms, for a monotone `near` (global at
  `near = univ`).
* `isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient`,
  `…_of_mem_splitGaugeDomain`, `…_of_mem_chamberActivitySpace`: the gauge identity of `E_k^#` at
  the source data for a global real gauge, on `R̃_k^- × 𝔛_k` (`contourDomain_mem` for the domain
  premises), at the incoming `R 𝓔'` of `𝓔 ∈ K_k^{x,ℂ}` and `y = 0`.

These are reductions, NOT the source statement: the source's E_k^# gauge identity relates the two
pairs only on the bonds at distance at most `1` from `Y` (QED3.tex:12266–12270); that local form
is owed (Divergences NLM1-8.1-M′).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm

namespace ExteriorAlgebra

variable {R : Type*} [Field R] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A diagonal substitution intertwines the substitutions of conjugated rows** (home:
`RowSubstitution`, after `pairMap_comp_pairMap_substRows`): if the rows of `U` satisfy
`T₁ j k = φ' j T j k φ k⁻¹`, `Tb₁ j k = φ' j⁻¹ Tb j k φ k` and `φ' = φ` off `U`, then
`D_φ ∘ (subst by T₁, Tb₁) = (subst by T, Tb) ∘ D_{φ'}`, `D_φ = pairMap (diag φ) (diag φ⁻¹)`: the
substituted generators of `U` carry the phases `φ'` of the rows, not `φ`. -/
theorem pairMap_diagonal_comp_pairMap_substRows {φ φ' : κ → R} (hφ : ∀ j, φ j ≠ 0)
    (hφ' : ∀ j, φ' j ≠ 0) {U : Finset κ} (hU : ∀ j ∉ U, φ' j = φ j)
    {T T₁ Tb Tb₁ : Matrix κ κ R} (hT : ∀ j ∈ U, ∀ k, T₁ j k = φ' j * T j k * (φ k)⁻¹)
    (hTb : ∀ j ∈ U, ∀ k, Tb₁ j k = (φ' j)⁻¹ * Tb j k * φ k) :
    pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹) ∘ₗ
        pairMap (substRows U T₁) (substRows U Tb₁) =
      pairMap (substRows U T) (substRows U Tb) ∘ₗ
        pairMap (diagonal φ') (diagonal fun j ↦ (φ' j)⁻¹) := by
  rw [pairMap_comp_pairMap, pairMap_comp_pairMap]
  congr 1 <;> ext k j <;>
    simp only [diagonal_mul, mul_diagonal, substRows, Matrix.of_apply, Matrix.one_apply]
  · by_cases hj : j ∈ U
    · have := hφ k
      have := hφ' j
      simp only [hj, ite_true, hT j hj k]
      field_simp
    · simp only [hj, ite_false, hU j hj]
      split_ifs with hkj
      · rw [hkj, mul_one, one_mul]
      · simp
  · by_cases hj : j ∈ U
    · have := hφ k
      have := hφ' j
      simp only [hj, ite_true, hTb j hj k]
      field_simp
    · simp only [hj, ite_false, hU j hj]
      split_ifs with hkj
      · rw [hkj, mul_one, one_mul]
      · simp

end ExteriorAlgebra

namespace AbelianGauge.Extraction

/-- **The local terms are gauge covariant with the activity** (home: `ActivityGauge`, after
`map_gaugeSubst_diagBilin`): when the unbarred and barred generators over a chamber site `x` sit
at the photon site `pos x`, `G_Λ I(X; F₁) = I(X; F)` whenever `G_Λ F₁(X) = F(X)`, the mass form
`m ⟨ψ̄, ψ⟩_X` being gauge invariant. -/
theorem map_gaugeSubst_localInteraction {C G T V s : Type*} [Finite G] [LinearOrder G]
    [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
    {cube : V → C} {ψ ψb : V × s → G} (pos : V → T)
    (hψ : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψb : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1) (Λ : T → ℝ) (ν : ℝ) (m : ℂ)
    {F F₁ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {X : Finset C}
    (hF : ExteriorAlgebra.map (gaugeSubst q sgn site Λ) (F₁ X) = F X) :
    ExteriorAlgebra.map (gaugeSubst q sgn site Λ) (localInteraction cube ψ ψb ν m F₁ X) =
      localInteraction cube ψ ψb ν m F X := by
  unfold localInteraction
  rw [map_sub, hF]
  split_ifs
  · rw [map_smul, map_gaugeSubst_diagBilin pos hψ hψb]
  · rw [map_zero]

/-- **The local terms keep the gauge requirement** (home: `ActivityGauge` Preservation, after
`IsGaugeCovariant.remainderFamily`): when the unbarred and barred generators over `x` sit at the
photon site `pos x`, the local terms `I(X; ζ) = E(X; ζ) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` of a
gauge-covariant family are gauge covariant (`map_gaugeSubst_localInteraction`). -/
theorem IsGaugeCovariant.localInteraction {C G T ι V s : Type*} [Finite G] [LinearOrder G]
    [AddCommGroup T] [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] {e : ι → T} {q : ℝ}
    {sgn : G → ℤˣ} {site : G → T} {near : Finset C → Set (LatticeLink T ι)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariant e q sgn site near dom E) {cube : V → C} {ψ ψb : V × s → G}
    (pos : V → T) (hψ : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψb : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1) (ν : ℝ) (m : ℂ) :
    IsGaugeCovariant e q sgn site near dom fun X ζ ↦
      localInteraction cube ψ ψb ν m (fun Y ↦ E Y ζ) X :=
  fun X lam lam' p hp p₁ hp₁ h₁ h₂ ↦ map_gaugeSubst_localInteraction pos hψ hψb (lam + lam') ν m
    (hE X lam lam' p hp p₁ hp₁ h₁ h₂)

/-- **A zero extension of the generators keeps the gauge requirement** (home: `ActivityGauge`
Preservation): for an injective relabelling `ρ` with `sgn' ∘ ρ = sgn` and `site' ∘ ρ = site`, the
zero extension of a gauge-covariant family is gauge covariant
(`extendByZero_comp_monomialSubst_refl`). -/
theorem IsGaugeCovariant.map_extendByZero {C G J T ι : Type*} [Finite G] [LinearOrder G]
    [Finite J] [LinearOrder J] [AddCommGroup T] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ}
    {site : G → T} {sgn' : J → ℤˣ} {site' : J → T} {near : Finset C → Set (LatticeLink T ι)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariant e q sgn site near dom E) {ρ : G → J} (hρ : Injective ρ)
    (hsgn : ∀ g, sgn' (ρ g) = sgn g) (hsite : ∀ g, site' (ρ g) = site g) :
    IsGaugeCovariant e q sgn' site' near dom fun X ζ ↦
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ ρ) (E X ζ) := by
  intro X lam lam' p hp p₁ hp₁ h₁ h₂
  beta_reduce
  have hc := extendByZero_comp_monomialSubst_refl hρ
    (c := gaugePhase q sgn site (lam + lam')) (c' := gaugePhase q sgn' site' (lam + lam'))
    fun g ↦ by simp only [gaugePhase, hsgn, hsite]
  rw [← hE X lam lam' p hp p₁ hp₁ h₁ h₂]
  calc ExteriorAlgebra.map (gaugeSubst q sgn' site' (lam + lam'))
        (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ ρ) (E X p₁))
      = ExteriorAlgebra.map (gaugeSubst q sgn' site' (lam + lam') ∘ₗ
          Function.ExtendByZero.linearMap ℂ ℂ ρ) (E X p₁) := by
        rw [← ExteriorAlgebra.map_comp_map]
        rfl
    _ = ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ ρ ∘ₗ
          gaugeSubst q sgn site (lam + lam')) (E X p₁) := by
        rw [gaugeSubst, gaugeSubst, hc]
    _ = _ := by
        rw [← ExteriorAlgebra.map_comp_map]
        rfl

/-- **A real gauge fixes the diagonal quadratic form of the pairs** (home: `ActivityGauge`, after
`gaugeSubst_barSign_eq_pairMap`): `G_Λ (-∑ₜ dₜ ψ̄ₜ ψₜ) = -∑ₜ dₜ ψ̄ₜ ψₜ`
(`map_pairMap_diagonal_gaussianForm_of_apply_eq`); the premise `hh` of
`isGaugeCovariant_fluctuationActivity` at `h_λ = G_λ`. -/
theorem map_gaugeSubst_barSign_gaussianForm_diagonal {κ T : Type*} [Fintype κ] [LinearOrder κ]
    (q : ℝ) (site : κ → T) (Λ : T → ℝ) (d : κ → ℂ) :
    ExteriorAlgebra.map (gaugeSubst q (fun g : κ ×ₗ Fin 2 ↦ barSign (ofLex g).2)
      (fun g ↦ site (ofLex g).1) Λ) (gaussianForm (diagonal d)) = gaussianForm (diagonal d) := by
  rw [gaugeSubst_barSign_eq_pairMap]
  refine map_pairMap_diagonal_gaussianForm_of_apply_eq (fun j ↦ Circle.coe_ne_zero _)
    fun i j ↦ ?_
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, mul_right_comm, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  · rw [diagonal_apply_ne _ h, mul_zero, zero_mul]

/-- **A real gauge of the pairs has determinant one** (home: `ActivityGauge`): the phases
`e^{iqΛ}` of `ψₜ` and `e^{-iqΛ}` of `ψ̄ₜ` cancel (`det_comp_basisFun_pairMap`); the premise
`hdet` of `isGaugeCovariant_fluctuationActivity` at `h_λ = G_λ`. -/
theorem det_gaugeSubst_barSign {κ T : Type*} [Finite κ] [LinearOrder κ] (q : ℝ) (site : κ → T)
    (Λ : T → ℝ) :
    LinearMap.det (gaugeSubst q (fun g : κ ×ₗ Fin 2 ↦ barSign (ofLex g).2)
      (fun g ↦ site (ofLex g).1) Λ) = 1 := by
  have := Fintype.ofFinite κ
  have h := (Pi.basisFun ℂ (κ ×ₗ Fin 2)).det_comp
    (gaugeSubst q (fun g : κ ×ₗ Fin 2 ↦ barSign (ofLex g).2) (fun g ↦ site (ofLex g).1) Λ)
    (Pi.basisFun ℂ (κ ×ₗ Fin 2))
  rw [Module.Basis.det_self, mul_one, gaugeSubst_barSign_eq_pairMap, det_comp_basisFun_pairMap,
    det_diagonal, det_diagonal, ← Finset.prod_mul_distrib] at h
  rw [gaugeSubst_barSign_eq_pairMap, ← h]
  exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (Circle.coe_ne_zero _)

/-- **The remainder of the extended chamber activity is gauge covariant** (the `R𝓔` step of the
gauge identity of `E_k^#`, QED3.tex:12348–12349 at 31a47c5, from the gauge clause of
`𝓔 ∈ K_k^{x,ℂ}`; `IsGaugeCovariant.map_extendByZero`, `IsGaugeCovariant.remainderFamily`): for a
site map of the first-localization generators that is `legSite` on the activity legs (e.g.
`firstLegSite`), the normalized remainder of the zero extension of `𝓔` is gauge covariant at the
charge `e` on the bonds near its polymers, on the connection domain of `K_k`. -/
theorem isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace {n N M K : ℕ} [NeZero n]
    [NeZero N] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*}
    [Fintype B₁] [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)] {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    (site : FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ → Fin 3 → ZMod (n * N))
    (hsite : ∀ g, site (Sum.inr g) = legSite g)
    (cube : ChamberSite (n * N) → Fin 3 → ZMod K) (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) :
    IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2) (fun g ↦ site (ofLex g).1)
      (nearLinks n (cubeIndex (n * M) K))
      (connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (remainderFamily cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))) := by
  have hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (extendFamily _ 𝓔) := (mem_chamberActivitySpace_iff.1 h𝓔).2.1
  exact (hG.map_extendByZero (lexMap_injective Sum.inr_injective) (fun _ ↦ rfl)
    fun _ ↦ hsite _).remainderFamily Prod.fst (fun _ ↦ ⟨rfl, hsite _⟩)
      (fun _ ↦ ⟨rfl, hsite _⟩) 𝒮 ν σs 0

/-- **The chamber local terms are gauge covariant** (the local terms of `F`, QED3.tex:12348–12349
at 31a47c5: `I(X) = (R 𝓔')(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X`, the mass form being gauge invariant;
`isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace`,
`map_gaugeSubst_localInteraction`): for `𝓔 ∈ K_k^{x,ℂ}` and a site map that is `legSite` on the
activity legs. -/
theorem isGaugeCovariant_localInteraction_of_mem_chamberActivitySpace {n N M K : ℕ} [NeZero n]
    [NeZero N] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*}
    [Fintype B₁] [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)] {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    (site : FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ → Fin 3 → ZMod (n * N))
    (hsite : ∀ g, site (Sum.inr g) = legSite g)
    (cube : ChamberSite (n * N) → Fin 3 → ZMod K) (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) (m : ℂ) :
    IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2) (fun g ↦ site (ofLex g).1)
      (nearLinks n (cubeIndex (n * M) K))
      (connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
      localInteraction cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m
        (fun Y ↦ remainderFamily cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) Y ζ) X :=
  (isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace h𝓔 site hsite cube 𝒮 ν σs
    ).localInteraction (ψ := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
      (ψb := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) Prod.fst
      (fun _ ↦ ⟨rfl, hsite _⟩) (fun _ ↦ ⟨rfl, hsite _⟩) ν m

/-- **A diagonal gauge intertwines local substitutions of conjugated rows** (home:
`LocalSubstitution`, after `localSubstitutionMap`): if `φ` is `f ∘ legSite` on the activity legs
and the rows satisfy `T' = diag(φ ∘ inl) T diag(f⁻¹)`, `T̄' = diag(φ ∘ inl)⁻¹ T̄ diag(f)` (each
boundary pair carries the phase of its first point), then
`D_φ ∘ sub(T', T̄') = sub(T, T̄) ∘ D_φ`, `D_φ = pairMap (diag φ) (diag φ⁻¹)`
(`pairMap_diagonal_comp_pairMap_substRows`). -/
theorem pairMap_diagonal_comp_localSubstitutionMap {N sc : ℕ} {s B₁ : Type*} [NeZero N]
    [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁] [LinearOrder (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    {T₁ T₂ T₁b T₂b T₁' T₂' T₁b' T₂b' : Matrix (B₁ × s) (ChamberSite N × s) ℂ}
    {φ : FirstLeg N sc s B₁ → ℂ} (hφ0 : ∀ j, φ j ≠ 0) {f : (Fin 3 → ZMod N) → ℂ}
    (hφ : ∀ x, φ (Sum.inr x) = f (legSite x))
    (h₁ : T₁' = diagonal (fun a ↦ φ (Sum.inl a)) * T₁ * diagonal fun c ↦ (f c.1.1)⁻¹)
    (h₂ : T₂' = diagonal (fun a ↦ φ (Sum.inl a)) * T₂ * diagonal fun c ↦ (f c.1.1)⁻¹)
    (h₁b : T₁b' = diagonal (fun a ↦ (φ (Sum.inl a))⁻¹) * T₁b * diagonal fun c ↦ f c.1.1)
    (h₂b : T₂b' = diagonal (fun a ↦ (φ (Sum.inl a))⁻¹) * T₂b * diagonal fun c ↦ f c.1.1) :
    pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹) ∘ₗ
        localSubstitutionMap p U T₁' T₂' T₁b' T₂b' =
      localSubstitutionMap p U T₁ T₂ T₁b T₂b ∘ₗ
        pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹) := by
  refine pairMap_diagonal_comp_pairMap_substRows hφ0 hφ0 (fun _ _ ↦ rfl) ?_ ?_
  · intro j hj kk
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
    rcases kk with u | c | πα
    · simp [substitutionRows]
    · simp only [Function.Embedding.inl_apply, substitutionRows, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, hφ, h₁, mul_diagonal, diagonal_mul, legSite]
    · simp only [Function.Embedding.inl_apply, substitutionRows, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, hφ, legSite]
      split_ifs
      · rw [h₂, mul_diagonal, diagonal_mul]
      · simp
  · intro j hj kk
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
    rcases kk with u | c | πα
    · simp [substitutionRows]
    · simp only [Function.Embedding.inl_apply, substitutionRows, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, hφ, h₁b, mul_diagonal, diagonal_mul, legSite]
    · simp only [Function.Embedding.inl_apply, substitutionRows, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, hφ, legSite]
      split_ifs
      · rw [h₂b, mul_diagonal, diagonal_mul]
      · simp

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

variable {L N' K sc : ℕ} (k : ℕ) [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')] [NeZero K]
  {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ)

/-- **The fluctuation fields intertwine the gauges** (reduction of "its composition with `H_k^#`
thus gives the same covariance for `W_k^#`", QED3.tex:12345–12347, to the chamber data, NOT the
source statement): with the phases `e^{iqΛ^u}` on the unit fluctuation generators and those of
`firstLegSite` on the generators of the first localization,
`G^u_Λ ∘ (W^#, W̄^#)(B - ∇Λ) = (W^#, W̄^#)(B) ∘ G_Λ` (`weakenedFluctuationField_sub_gradient`,
`barWeakenedFluctuationField_sub_gradient`). -/
theorem gaugeSubst_comp_pairMap_weakenedFluctuationField_sub_gradient
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)] (V V' : Matrix s s ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) Λ ∘ₗ
      pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ c' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'') =
      pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ c' B s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' B s'') ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1) Λ := by
  rw [gaugeSubst_barSign_eq_pairMap,
    gaugeSubst_barSign_eq_pairMap q (fun e ↦ firstLegSite (sc := sc) k (Sum.inl e)) Λ,
    pairMap_comp_pairMap, pairMap_comp_pairMap]
  congr 1 <;> ext e g <;> simp only [diagonal_mul, mul_diagonal]
  · rw [weakenedFluctuationField_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ c' B Λ s''
      (fun e ↦ (Circle.exp (q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) :
        ℂ)) e g,
      ← coe_circleExp_firstLegSite, ← mul_assoc, ← mul_assoc, ← Circle.coe_mul,
      ← Circle.exp_add, firstLegSite, Sum.elim_inl, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  · have hinv (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
        ((Circle.exp (q * Λ (firstLegSite k j)) : ℂ))⁻¹ =
          Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
            Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ))
            (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦
              (Circle.exp (-(q * Λ (legSite g))) : ℂ)) j := by
      rcases j with e | g <;> simp only [firstLegSite, Sum.elim_inl, Sum.elim_inr,
        Circle.exp_neg, Circle.coe_inv]
    rw [barWeakenedFluctuationField_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ B Λ s''
      (fun e ↦ (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift
        e.1))))) : ℂ)) V V' e g, ← hinv,
      ← mul_assoc, ← mul_assoc, ← Circle.coe_inv, ← Circle.coe_mul, ← Circle.exp_neg,
      ← Circle.exp_add, firstLegSite, Sum.elim_inl, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]

/-- **The `W_k^#` shift at a real gauge** (reduction of the gauge covariance of the shift
`ψ^# ↦ ψ^# + W_k^#` in `F`, QED3.tex:12345–12347, to the chamber data, NOT the source
statement): the product `G^u_Λ × G_Λ` of the gauges of the unit fluctuation generators and of the
first-localization generators carries the shift by `W_k^#(B - ∇Λ)` to the shift by `W_k^#(B)`
(`ExteriorAlgebra.map_prodMap_fluctuationShift`). -/
theorem map_prodMap_gaugeSubst_fluctuationShift_sub_gradient
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)] (V V' : Matrix s s ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))) :
    map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) Λ).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1) Λ))
      (fluctuationShift (pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ
          (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ c' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')) x) =
      fluctuationShift (pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ
          (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ c' B s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' B s''))
        (map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
          (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) Λ).prodMap
          (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1) Λ)) x) :=
  map_prodMap_fluctuationShift
    (gaugeSubst_comp_pairMap_weakenedFluctuationField_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ c' V V'
      B Λ s'') x

end AbelianGauge

namespace AffineSignedPerm

section ComplexGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (c : X → ℂˣ) (κ : B → ℂˣ) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} (ψ : X → ℂˣ)

omit [Fintype B] in
/-- **Gauge covariance of the differences at a complex connection** (home: `Reconstruction`
Gauge; the complex form of `bondDifference_gauge`): if the bond phases of `z'` are those of `z`
conjugated by `c : X → ℂˣ`, every difference is conjugated by `diag c`. -/
theorem bondDifferenceC_gauge
    (hz : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1)
    (i : Fin (n + 2)) :
    bondDifferenceC p γ w ρ z' i = diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      bondDifferenceC p γ w ρ z i * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  rw [bondDifferenceC, bondDifferenceC, Matrix.mul_sub, Matrix.sub_mul,
    diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
      (((c x.1)⁻¹ : ℂˣ) : ℂ)) (fun x ↦ (c x.1 : ℂ)),
    diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
      (((c x.1)⁻¹ : ℂˣ) : ℂ)) (fun x ↦ (c x.1 : ℂ))]
  congr 1
  · congr 1
    funext x
    rw [id, Units.inv_mul, one_smul]
  · congr 1
    funext x
    rw [hz, smul_smul]
    congr 1
    ring

omit [AddCommGroup X] [Fintype B] in
/-- The site diagonals of `c` and `c⁻¹` cancel. -/
theorem diagonal_units_mul_diagonal_inv_mul
    (Z : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    diagonal (fun a ↦ (c a.1.1 : ℂ)) * (diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) * Z) = Z := by
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal, ← Matrix.one_mul Z, ← Matrix.mul_assoc,
    Matrix.mul_one, ← diagonal_one]
  congr 2
  funext a
  exact Units.mul_inv (c a.1.1)

variable (Y : Set X) [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

/-- **Gauge covariance of the first row at a complex connection** (home: `Reconstruction` Gauge;
the complex form of `reconstructionIn_gauge`, [RN1, eq:rg-reconstruction-gauge-covariance]): for a
link field gauged by `c : X → ℂˣ` and the phases `ψ c (κ ∘ β)⁻¹`,
`T_Y^{(1)}(z', ψ') = diag(κ)⁻¹ T_Y^{(1)}(z, ψ) diag(c)`. -/
theorem reconstructionInC_gauge
    (hz : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    reconstructionInC p γ w ρ β Y η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
        reconstructionInC p γ w ρ β Y η b μ z ψ * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  have hS : ∑ i, bondDifferenceC p γ w ρ z' i = diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      (∑ i, bondDifferenceC p γ w ρ z i) * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ bondDifferenceC_gauge p γ w ρ c hz i
  have hO : outDiag (s := s) p Y * bondDifferenceC p γ w ρ z' (Fin.last (n + 1)) =
      diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
        (outDiag (s := s) p Y * bondDifferenceC p γ w ρ z (Fin.last (n + 1))) *
          diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
    rw [bondDifferenceC_gauge p γ w ρ c hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← diagonal_mul_outDiag]
    simp only [Matrix.mul_assoc]
  have hQ := blockAverageUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  simp only [reconstructionInC, hS, hO, hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc,
    diagonal_units_mul_diagonal_inv_mul]

/-- **Gauge covariance of the second row with complex phases** (home: `Reconstruction` Gauge; the
complex form of `reconstructionOut_gauge`): `T_Y^{(2)}(ψ') = diag(κ)⁻¹ T_Y^{(2)}(ψ) diag(c)`. -/
theorem reconstructionOutC_gauge :
    reconstructionOutC p γ w ρ β Y η b h (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
        reconstructionOutC p γ w ρ β Y η b h ψ * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  have hW := diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
    (c x.1 : ℂ)) (fun _ ↦ (1 : ℂ)) id (fun x ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)))
  have hW' := diagonal_mul_hoppingMatrix_mul_diagonal (fun _ : X × SignedPerm (Fin (n + 1)) ↦
    (1 : ℂ)) (fun x ↦ (c x.1 : ℂ)) id (fun x ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)))
  simp only [mul_one, one_mul, id, diagonal_one] at hW hW'
  have hQ := blockAverageUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  simp only [reconstructionOutC, hQ, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc, diagonal_mul_outDiag p Y (fun a ↦ (c a.1.1 : ℂ)), Matrix.mul_assoc, hW,
    ← hW']

omit [AddCommGroup X] in
open scoped Kronecker in
/-- **The barred rows commute with the site phases** (home: `Reconstruction` Barred): the
charge conjugation `C⁻¹ · C` acts on the spins, the phases on the sites. -/
theorem barRow_diagonal_mul_mul_diagonal (C C' : Matrix s s ℂ) (d : B → ℂ)
    (d' : X × SignedPerm (Fin (n + 1)) → ℂ)
    (M : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    barRow C C' (diagonal (fun a : B × s ↦ d a.1) * M *
        diagonal (fun x : (X × SignedPerm (Fin (n + 1))) × s ↦ d' x.1)) =
      diagonal (fun a : B × s ↦ d a.1) * barRow C C' M *
        diagonal (fun x : (X × SignedPerm (Fin (n + 1))) × s ↦ d' x.1) := by
  have h1 := diagonal_mul_kronecker_one d C'
  have h2 := diagonal_mul_kronecker_one d' C
  simp only [barRow, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ C'), ← h1, h2]
  simp only [Matrix.mul_assoc]

end ComplexGauge

/-! ### The rows of `sub_{Y,B}` at a real gauge -/

section ChamberRows

open LatticeGauge.Abelian EuclideanSpace

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L N' : ℕ} (k : ℕ) [NeZero (L ^ k * N')] [NeZero N']
  (Y : Set (Fin (n + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (η b μ h q : ℝ)
  (A : LatticeLink (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) → ℂ)
  (Λ : (Fin (n + 1) → ZMod (L ^ k * N')) → ℝ)

omit [NeZero N'] in
/-- **The nested phases of level `k` at a real gauge** (the phases of `sub_{Y,B}`,
`reconstructionSubstitutionMap`): `e^{iqτ_k(A - ∇Λ)}(c) = e^{iqτ_k A}(c) e^{-iqΛ(c)} e^{iqΛ(c_k)}`,
`c_k` the image of the centre of the block of side `L^k` of `c`
(`expPhaseC_nestedPhaseMap_sub_gradient`, `blockIndex_torusLift_eq_torusLift_torusCoarse`). -/
theorem nestedPhase_sub_gradient :
    nestedPhase (L := L) (k := k) (ZMod.torusCast _) q
        (fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y)) =
      fun c ↦ nestedPhase (L := L) (k := k) (ZMod.torusCast _) q
          (fun y ↦ A (LatticeLink.equivCubicalCell.symm y)) c *
        Circle.toUnits (Circle.exp (-(q * Λ c))) *
        (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k)
          (ZMod.torusLift (torusCoarse (L ^ k) N' c))))))))⁻¹ := by
  have hψ := expPhaseC_nestedPhaseMap_sub_gradient (ZMod.torusCast (L ^ k * N')) L k
    (ZMod.torusCast_torusLift _) q A Λ
  simp only [ZMod.torusCast_single] at hψ
  funext c
  have := congrFun hψ (c, 1)
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse] at this
  exact this

/-- **The first row of `sub_{Y,B}` at a real gauge** (reduction of the row covariance
[RN1, eq:rg-reconstruction-gauge-covariance] to the carrier's level-`k` data, NOT the source
statement): `T_Y^{(1)}(A - ∇Λ) = diag(e^{iqΛ(c_k)}) T_Y^{(1)}(A) diag(e^{-iqΛ})`, `c_k(a)` the image
of the centre of the block `a` of side `L^k`. The rows carry the phase of the level-`k` block
centre (`reconstructionInC_gauge`, `nestedPhase_sub_gradient`). -/
theorem reconstructionInC_expLinkC_sub_gradient :
    reconstructionInC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
        (expLinkC q fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y))
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
          (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) (LatticeLink.equivCubicalCell.symm y)) =
      diagonal (fun a : (Fin (n + 1) → ZMod N') × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a.1)))) : ℂ)) *
        reconstructionInC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q fun y ↦ A (LatticeLink.equivCubicalCell.symm y))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A (LatticeLink.equivCubicalCell.symm y)) *
        diagonal (fun x ↦ (Circle.exp (-(q * Λ x.1.1)) : ℂ)) := by
  have hz := expLinkC_sub_gradient (ZMod.torusCast (L ^ k * N')) q A Λ
  simp only [ZMod.torusCast_single] at hz
  rw [hz, nestedPhase_sub_gradient k q A Λ]
  refine (reconstructionInC_gauge (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N')
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * Λ x)))) (fun a ↦ Circle.toUnits (Circle.exp
      (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a)))))))
    _ Y η b μ fun x i ↦ bondPhaseC_mul_gaugeLinkField _ _ _ x i).trans ?_
  simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv,
    ← Circle.exp_neg, neg_neg]

/-- **The second row of `sub_{Y,B}` at a real gauge** (reduction, NOT the source statement):
`T_Y^{(2)}(A - ∇Λ) = diag(e^{iqΛ(c_k)}) T_Y^{(2)}(A) diag(e^{-iqΛ})` at the level-`k` block
centres (`reconstructionOutC_gauge`). -/
theorem reconstructionOutC_expLinkC_sub_gradient :
    reconstructionOutC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b h
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
          (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) (LatticeLink.equivCubicalCell.symm y)) =
      diagonal (fun a : (Fin (n + 1) → ZMod N') × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a.1)))) : ℂ)) *
        reconstructionOutC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A (LatticeLink.equivCubicalCell.symm y)) *
        diagonal (fun x ↦ (Circle.exp (-(q * Λ x.1.1)) : ℂ)) := by
  rw [nestedPhase_sub_gradient k q A Λ]
  refine (reconstructionOutC_gauge (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N')
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * Λ x)))) (fun a ↦ Circle.toUnits (Circle.exp
      (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a)))))))
    _ Y η b h).trans ?_
  simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv,
    ← Circle.exp_neg, neg_neg]

/-- **The barred first row of `sub_{Y,B}` at a real gauge** (reduction, NOT the source
statement): at the reversed connection, `C⁻¹ T_Y^{(1)}(-(A - ∇Λ)) C =
diag(e^{-iqΛ(c_k)}) C⁻¹ T_Y^{(1)}(-A) C diag(e^{iqΛ})` (`reconstructionInC_expLinkC_sub_gradient`
at `-A`, `-Λ`; `barRow_diagonal_mul_mul_diagonal`). -/
theorem barRow_reconstructionInC_expLinkC_neg_sub_gradient (C C' : Matrix s s ℂ) :
    barRow C C' (reconstructionInC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
        (expLinkC q (-fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y)))
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦ (A - fun l ↦
          (gradient (Pi.single · 1) Λ l : ℂ)) (LatticeLink.equivCubicalCell.symm y)))) =
      diagonal (fun a : (Fin (n + 1) → ZMod N') × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a.1))))) : ℂ)) *
        barRow C C' (reconstructionInC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q (-fun y ↦ A (LatticeLink.equivCubicalCell.symm y)))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A (LatticeLink.equivCubicalCell.symm y)))) *
        diagonal (fun x ↦ (Circle.exp (q * Λ x.1.1) : ℂ)) := by
  have hneg : (-fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y)) = fun y ↦ (-A - fun l ↦
        (gradient (Pi.single · 1) (-Λ) l : ℂ)) (LatticeLink.equivCubicalCell.symm y) := by
    funext y
    simp only [Pi.neg_apply, Pi.sub_apply, map_neg, Complex.ofReal_neg]
    ring
  rw [hneg, show (-fun y ↦ A (LatticeLink.equivCubicalCell.symm y)) =
      fun y ↦ (-A) (LatticeLink.equivCubicalCell.symm y) from rfl,
    reconstructionInC_expLinkC_sub_gradient γ w ρ k Y η b μ q (-A) (-Λ)]
  refine (barRow_diagonal_mul_mul_diagonal C C' (fun e ↦ (Circle.exp (q * (-Λ)
    (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))) : ℂ))
    (fun x ↦ (Circle.exp (-(q * (-Λ) x.1)) : ℂ)) _).trans ?_
  simp only [Pi.neg_apply, mul_neg, neg_neg]

/-- **The barred second row of `sub_{Y,B}` at a real gauge** (reduction, NOT the source
statement): `C⁻¹ T_Y^{(2)}(-(A - ∇Λ)) C = diag(e^{-iqΛ(c_k)}) C⁻¹ T_Y^{(2)}(-A) C diag(e^{iqΛ})`. -/
theorem barRow_reconstructionOutC_expLinkC_neg_sub_gradient (C C' : Matrix s s ℂ) :
    barRow C C' (reconstructionOutC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b h
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦ (A - fun l ↦
          (gradient (Pi.single · 1) Λ l : ℂ)) (LatticeLink.equivCubicalCell.symm y)))) =
      diagonal (fun a : (Fin (n + 1) → ZMod N') × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a.1))))) : ℂ)) *
        barRow C C' (reconstructionOutC (ZMod.torusCast _) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A (LatticeLink.equivCubicalCell.symm y)))) *
        diagonal (fun x ↦ (Circle.exp (q * Λ x.1.1) : ℂ)) := by
  have hneg : (-fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y)) = fun y ↦ (-A - fun l ↦
        (gradient (Pi.single · 1) (-Λ) l : ℂ)) (LatticeLink.equivCubicalCell.symm y) := by
    funext y
    simp only [Pi.neg_apply, Pi.sub_apply, map_neg, Complex.ofReal_neg]
    ring
  rw [hneg, show (-fun y ↦ A (LatticeLink.equivCubicalCell.symm y)) =
      fun y ↦ (-A) (LatticeLink.equivCubicalCell.symm y) from rfl,
    reconstructionOutC_expLinkC_sub_gradient γ w ρ k Y η b h q (-A) (-Λ)]
  refine (barRow_diagonal_mul_mul_diagonal C C' (fun e ↦ (Circle.exp (q * (-Λ)
    (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))) : ℂ))
    (fun x ↦ (Circle.exp (-(q * (-Λ) x.1)) : ℂ)) _).trans ?_
  simp only [Pi.neg_apply, mul_neg, neg_neg]

end ChamberRows

end AffineSignedPerm

namespace AbelianGauge.Extraction

section ChamberSubstitution

open LatticeGauge.Abelian EuclideanSpace AffineSignedPerm

/-- **`sub_{Y,B}` commutes with a real gauge at the level-`k` unit phases** (the commutation of
QED3.tex:12350–12351 at 31a47c5 for the carrier's `reconstructionSubstitutionMap`; reduction, NOT
the source statement, which is about the source's `E_k^#`): with the generator phases
`e^{iqΛ(c_k(a))}` on the unit labels, `c_k(a)` the image of the centre of the block `a` of side
`L^k` (the level of the nested phases `τ_k` of `sub_{Y,B}`), and `e^{iqΛ(legSite)}` on the activity
legs, `G_Λ ∘ sub_{Y, B - ∇Λ} = sub_{Y,B} ∘ G_Λ` (`pairMap_diagonal_comp_localSubstitutionMap`,
`reconstructionInC_expLinkC_sub_gradient`, `reconstructionOutC_expLinkC_sub_gradient` and the
barred rows). -/
theorem gaugeSubst_comp_reconstructionSubstitutionMap_sub_gradient {L k N' sc : ℕ} [NeZero L]
    [NeZero N'] [NeZero (L ^ k * N')] {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) → ℂ)
    (Λ : (Fin (2 + 1) → ZMod (L ^ k * N')) → ℝ) :
    gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ Sum.elim (fun a ↦ ZMod.torusCast _
        (blockCenter (L ^ k) (ZMod.torusLift a.1))) legSite (ofLex g).1) Λ ∘ₗ
      reconstructionSubstitutionMap (sc := sc) (ZMod.torusCast _) γ w ρ C C' Y b μ h q
        (fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y)) =
      reconstructionSubstitutionMap (sc := sc) (ZMod.torusCast _) γ w ρ C C' Y b μ h q
          (fun y ↦ A (LatticeLink.equivCubicalCell.symm y)) ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ Sum.elim (fun a ↦ ZMod.torusCast _
          (blockCenter (L ^ k) (ZMod.torusLift a.1))) legSite (ofLex g).1) Λ := by
  have hcol : (fun x : ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) × s ↦
      (Circle.exp (-(q * Λ x.1.1)) : ℂ)) = fun c ↦ ((Circle.exp (q * Λ c.1.1) : ℂ))⁻¹ :=
    funext fun _ ↦ by rw [Circle.exp_neg, Circle.coe_inv]
  have hrow : (fun a : (Fin (2 + 1) → ZMod N') × s ↦ (Circle.exp (-(q * Λ (ZMod.torusCast _
      (blockCenter (L ^ k) (ZMod.torusLift a.1))))) : ℂ)) = fun a ↦ ((Circle.exp (q *
        Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift a.1)))) : ℂ))⁻¹ :=
    funext fun _ ↦ by rw [Circle.exp_neg, Circle.coe_inv]
  rw [gaugeSubst_barSign_eq_pairMap q (Sum.elim (fun a : (Fin (2 + 1) → ZMod N') × s ↦
    ZMod.torusCast (L ^ k * N') (blockCenter (L ^ k) (ZMod.torusLift a.1)))
      (legSite (sc := sc) (s := s))) Λ]
  unfold reconstructionSubstitutionMap
  refine pairMap_diagonal_comp_localSubstitutionMap _ _ (fun _ ↦ Circle.coe_ne_zero _)
    (f := fun y ↦ (Circle.exp (q * Λ y) : ℂ)) (fun _ ↦ rfl) ?_ ?_ ?_ ?_
  · rw [reconstructionInC_expLinkC_sub_gradient, hcol]
    rfl
  · rw [reconstructionOutC_expLinkC_sub_gradient, hcol]
    rfl
  · rw [barRow_reconstructionInC_expLinkC_neg_sub_gradient, hrow]
    rfl
  · rw [barRow_reconstructionOutC_expLinkC_neg_sub_gradient, hrow]
    rfl

end ChamberSubstitution

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction LatticeGauge.Abelian

/-- **One unit gauge for `H_k^#` and `sub_{Y,B}`** (the source's single `λ^u`, "the restriction
to unit sites", QED3.tex:9271, in both the rows of `H_k^#`, 12337–12340, and the commutation
12350–12351; reduction, NOT the source statement, which is about `E_k^#`): the real gauge of the
generators of the first localization at `firstLegSite`, the site of the rows of `H_k^#`, `W_k^#`
and `J_k^#` at the source data (`weakenedSharpShift_sub_gradient`,
`weakenedFluctuationField_sub_gradient`), commutes with `sub_{Y,B}`:
`G_Λ ∘ sub_{Y, A - ∇Λ} = sub_{Y,A} ∘ G_Λ`. With the transported frame (`τ_{k+1}`, unit site
`c_{k+1}(π a)`) the unit rows would carry a second phase (rs104 §4: `i/648` against `1/648` at
`L = 3`, `k = 1`). -/
theorem gaugeSubst_firstLegSite_comp_reconstructionSubstitutionMap_sub_gradient
    {L k N' sc : ℕ} [NeZero L] [NeZero (L * N')] [NeZero (L ^ k * (L * N'))] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    (C C' : Matrix s s ℂ) (Y : Set (Fin 3 → ZMod (L ^ k * (L * N')))) [DecidablePred (· ∈ Y)]
    (b μ h q : ℝ) (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) :
    gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1) Λ ∘ₗ
      reconstructionSubstitutionMap (sc := sc) (ZMod.torusCast _) γ w ρ C C' Y b μ h q
        (fun y ↦ (A - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y)) =
      reconstructionSubstitutionMap (sc := sc) (ZMod.torusCast _) γ w ρ C C' Y b μ h q
          (fun y ↦ A (LatticeLink.equivCubicalCell.symm y)) ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1) Λ :=
  gaugeSubst_comp_reconstructionSubstitutionMap_sub_gradient γ w ρ C C' Y b μ h q A Λ

end AbelianGauge

namespace Localization

variable {B ι E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup E]

omit [Fintype ι] in
/-- **The interpolated terms only read the vertices** (home: `PolydiscLocalization`, after
`interpolate`): for `P` disjoint from `P₀`, `T_P G = Δ_P G (1_{P₀})` evaluates `G` only at points
with coordinates `0` or `1` that vanish outside `P₀ ∪ P`, so two activities agreeing there have
the same `T_P`. -/
theorem interpolate_congr_of_vertex {P₀ P : Finset ι} (hP : Disjoint P₀ P)
    {G G' : (ι → ℂ) → E}
    (h : ∀ t : ι → ℂ, (∀ i, t i = 0 ∨ t i = 1) → (∀ i, t i ≠ 0 → i ∈ P₀ ∪ P) → G t = G' t) :
    interpolate P₀ P G = interpolate P₀ P G' := by
  unfold interpolate mixedFwdDiff
  refine Finset.sum_congr rfl fun t ht ↦ congrArg _ (h _ (fun i ↦ ?_) fun i hi ↦ ?_)
  · have htP := Finset.mem_powerset.1 ht
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [vertex, Pi.single_apply]
    by_cases h1 : i ∈ P₀ <;> by_cases h2 : i ∈ t
    · exact absurd (htP h2) (Finset.disjoint_left.1 hP h1)
    all_goals simp [h1, h2]
  · by_cases h1 : i ∈ P₀
    · exact Finset.mem_union_left _ h1
    by_cases h2 : i ∈ t
    · exact Finset.mem_union_right _ (Finset.mem_powerset.1 ht h2)
    refine absurd ?_ hi
    rw [Pi.add_apply, Finset.sum_apply]
    simp [vertex, Pi.single_apply, h1, h2]

/-- **The localization of `Y` only reads the vertices of its terms** (home: `Localize`, after
`localize`): two families agreeing, for every `X ∈ 𝒳` and `P ⊆ (P₀ X)ᶜ` with `Y' X P = Y`, at the
points with coordinates `0` or `1` that vanish outside `P₀ X ∪ P`, have the same `Loc G (Y)`
(`interpolate_congr_of_vertex`; the interpolated parameters avoid `P₀ X`). -/
theorem localize_congr_of_vertex (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) {G G' : Finset B → (ι → ℂ) → E} (Y : Finset B)
    (h : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → ∀ t : ι → ℂ, (∀ i, t i = 0 ∨ t i = 1) →
      (∀ i, t i ≠ 0 → i ∈ P₀ X ∪ P) → G X t = G' X t) :
    localize 𝒳 P₀ Y' G Y = localize 𝒳 P₀ Y' G' Y := by
  unfold localize
  refine Finset.sum_congr rfl fun X hX ↦ Finset.sum_congr rfl fun P hP ↦ ?_
  have hP' := Finset.mem_powerset.1 (Finset.mem_filter.1 hP).1
  exact interpolate_congr_of_vertex (Finset.disjoint_left.2 fun i h1 h2 ↦
    (Finset.mem_sdiff.1 (hP' h2)).2 h1) (h X hX P hP' (Finset.mem_filter.1 hP).2)

end Localization

namespace AbelianGauge

open Localization

variable {B ι ι₂ T E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E]

/-- **The localized fluctuation activity only reads the first families at the vertices** (home:
`FiniteActivity`, after `finiteActivity`; `localize_congr_of_vertex`): families agreeing at the
points with coordinates `0` or `1` and equal local terms give the same `F(Y)`. -/
theorem finiteActivity_congr_of_vertex (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    {G G' : T → Finset B → (ι → ℂ) → E}
    (hG : ∀ i X (t : ι → ℂ), (∀ j, t j = 0 ∨ t j = 1) → G i X t = G' i X t)
    (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) {I I' : Finset B → E} (hI : ∀ X, I X = I' X)
    (Y : Finset B) :
    finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y =
      finiteActivity 𝒳 P₀ Y' sub G' 𝒴 P₀₂ Y'₂ shift I' Y := by
  have h : firstActivity 𝒳 P₀ Y' sub G = firstActivity 𝒳 P₀ Y' sub G' := funext fun Y ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg _
      (localize_congr_of_vertex 𝒳 P₀ Y' Y fun X _ _ _ _ t ht _ ↦ hG i X t ht)
  rw [finiteActivity, finiteActivity, h, funext hI]

end AbelianGauge

namespace AbelianGauge

open Localization Extraction LatticeGauge.Abelian

section FiniteActivityGauge

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')]
  [NeZero (L ^ k * (L * N'))] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ)
  (ℓ₁ : ℕ) [NeZero ℓ₁] [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
  (V V' : Matrix s s ℂ) (lam lam' : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ)

omit [NeZero (L ^ k)] in
/-- **`sub_{Y,B}` commutes with the product gauge** (the substitution step of `F`, reduction, NOT
the source statement): `G^u × G` commutes with `id × sub_{Y,B}`
(`gaugeSubst_firstLegSite_comp_reconstructionSubstitutionMap_sub_gradient`). -/
theorem map_prodMap_gaugeSubst_map_prodMap_reconstructionSubstitutionMap_sub_gradient
    (Y : Set (Fin 3 → ZMod (L ^ k * (L * N')))) [DecidablePred (· ∈ Y)] (b μ h : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
          (lam + lam')))
      (ExteriorAlgebra.map (LinearMap.id.prodMap (reconstructionSubstitutionMap (sc := sc)
        (ZMod.torusCast _) γ w ρ V V' Y b μ h q fun c ↦ (B - fun l ↦
          (gradient (Pi.single · 1) (lam + lam') l : ℂ)) (LatticeLink.equivCubicalCell.symm c)))
        x) =
      ExteriorAlgebra.map (LinearMap.id.prodMap (reconstructionSubstitutionMap (sc := sc)
        (ZMod.torusCast _) γ w ρ V V' Y b μ h q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)))
        (ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
          (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
          (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
            (lam + lam'))) x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp, LinearMap.prodMap_comp,
    LinearMap.id_comp, LinearMap.comp_id,
    gaugeSubst_firstLegSite_comp_reconstructionSubstitutionMap_sub_gradient]

omit [NeZero (L ^ k * (L * N'))] [NeZero K'] in
/-- **The first families of `F` at a real gauge** (reduction, NOT the source statement): the
product gauge carries the image `map inr Gᵢ(σ, X)` at `(A - ∇λ, 𝒞 - ∇λ')` to that at `(A, 𝒞)`
(`ExteriorAlgebra.map_prodMap_map_inr`, `map_gaugeSubst_weakenedFirstFamily_sub_gradient`). -/
theorem map_prodMap_gaugeSubst_map_inr_weakenedFirstFamily_sub_gradient
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    {near : Finset (Fin 3 → ZMod K) → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3))}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near dom E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hy : ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (y X) = y X)
    (hd : (A, Cc) ∈ dom)
    (hd₁ : (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom)
    (hdZ : (A + Zf fun i ↦ σ (.inl i), Cc) ∈ dom)
    (hdZ₁ : (A - (fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)) + Zf (fun i ↦ σ (.inl i)),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom) (i : Fin 3) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
          (lam + lam')))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf
          (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ))
          (Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) E y i X σ)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf
          A Cc E y i X σ) := by
  rw [ExteriorAlgebra.map_prodMap_map_inr, map_gaugeSubst_weakenedFirstFamily_sub_gradient k γ w ρ
    m Γ q a b' α ℓ₁ V V' Zf A Cc hE y lam lam' X σ hy hd hd₁ hdZ hdZ₁ i]

omit [NeZero L] [NeZero (L ^ k)] [NeZero K] in
/-- **The local terms of `F` at a real gauge** (reduction, NOT the source statement): when
`G 𝓔(X; p₁) = 𝓔(X; p)`, the product gauge carries `map inr I(X; p₁)` to `map inr I(X; p)`
(`map_gaugeSubst_localInteraction`; the ordinary generators over `x` sit at `x.1`). -/
theorem map_prodMap_gaugeSubst_map_inr_localInteraction (ν' : ℝ) (m' : ℂ)
    {F F₁ : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    {X : Finset (Fin 3 → ZMod K)}
    (hF : ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (F₁ X) = F X) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
          (lam + lam')))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * (L * N')) ↦ cubeIndex sc K x.1)
          (ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 0)
          (ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 1) ν' m' F₁ X)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * (L * N')) ↦ cubeIndex sc K x.1)
          (ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 0)
          (ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 1) ν' m' F X) := by
  rw [ExteriorAlgebra.map_prodMap_map_inr, map_gaugeSubst_localInteraction
    (sgn := fun g ↦ barSign (ofLex g).2) (site := fun g ↦ firstLegSite k (ofLex g).1)
    (ψ := ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 0)
    (ψb := ordinaryGen (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) 1) Prod.fst
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) (lam + lam') ν' m' hF]

end FiniteActivityGauge

open ExteriorAlgebra in
/-- **The localized fluctuation activity at a real gauge** (reduction of the gauge identity of
`F` in the proof of `eq:rgnl-gauge-symmetry`, QED3.tex:12345–12354, to the chamber activity at
the source data `τ_k`, `ψ_L = e^{iqτB(z', z)}`, NOT the source statement, which is about
`E_k^#`): at the connections `(A - ∇λ, 𝒞 - ∇λ')`, the product `G^u × G` of the real gauges
`G_{λ+λ'}` of the unit fluctuation generators (site `c_k`) and of the generators of the first
localization (`firstLegSite`) carries `F(Y)` to its value at `(A, 𝒞)`: `sub_{Y,B}` commutes
(`gaugeSubst_firstLegSite_comp_reconstructionSubstitutionMap_sub_gradient`), the shift by
`W_k^#` is intertwined (`map_prodMap_gaugeSubst_fluctuationShift_sub_gradient`), the first
families at the vertices of the weakening parameters are carried to each other
(`map_gaugeSubst_weakenedFirstFamily_sub_gradient`; the localization only reads the vertices,
`finiteActivity_congr_of_vertex`, so the domain premises are needed there only), and the local
terms are gauge covariant (`map_gaugeSubst_localInteraction`). The incoming `𝓔` is gauge covariant
(`hE`, the gauge clause of `𝓔 ∈ K_k^x`) and `y` gauge invariant (`hy`). -/
theorem map_prodMap_gaugeSubst_chamberFiniteActivity_sub_gradient {L k N' K K' sc : ℕ}
    [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')] [NeZero (L ^ k * (L * N'))] [NeZero K]
    [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3))}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near dom E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (lam lam' : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ)
    (hy : ∀ X, ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (y X) = y X)
    (hd : (A, Cc) ∈ dom)
    (hd₁ : (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom)
    (hdZ : ∀ σ, (∀ c, σ c = 0 ∨ σ c = 1) → (A + Zf σ, Cc) ∈ dom)
    (hdZ₁ : ∀ σ, (∀ c, σ c = 0 ∨ σ c = 1) →
      (A - (fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)) + Zf σ,
        Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom)
    (Y : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
          (lam + lam')))
      (chamberFiniteActivity γ w ρ (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b' α ℓ₁ c' V V'
        bT μT hT ν' m' E y 𝒳 Zf (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ),
          Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) Y) =
      chamberFiniteActivity γ w ρ (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b' α ℓ₁ c' V V'
        bT μT hT ν' m' E y 𝒳 Zf (A, Cc) Y := by
  have hB : (A - (fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)).1 +
      (A - (fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)),
        Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)).2 =
      A + Cc - fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ) := funext fun l ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, map_add, Complex.ofReal_add]
    ring
  unfold chamberFiniteActivity
  rw [hB, show (A, Cc).1 + (A, Cc).2 = A + Cc from rfl]
  refine (AlgHom.toLinearMap_apply _ _).symm.trans ?_
  refine (map_finiteActivity _ 𝒳 _ _ _ _ ?_ _ 𝒳 _ _ _ _ ?_ _ Y).trans
    (finiteActivity_congr_of_vertex _ _ _ _ ?_ _ _ _ _ ?_ Y)
  · intro Y x
    simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_map_prodMap_reconstructionSubstitutionMap_sub_gradient
      (k := k) γ w ρ q V V' lam lam' _ bT μT hT (A + Cc) x
  · intro s'' x
    simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_fluctuationShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ c' V V'
      (A + Cc) (lam + lam') s'' x
  · intro i X t ht
    simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_map_inr_weakenedFirstFamily_sub_gradient γ w ρ m Γ q a b' α ℓ₁
      V V' lam lam' Zf A Cc hE y X t (hy X) hd hd₁ (hdZ _ fun c ↦ ht (.inl c))
      (hdZ₁ _ fun c ↦ ht (.inl c)) i
  · intro X
    simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_map_inr_localInteraction q lam lam' ν' m'
      (hE X lam lam' (A, Cc) hd _ hd₁ (fun l _ ↦ rfl) fun l _ ↦ rfl)
end AbelianGauge

namespace ExteriorAlgebra.WeightedEven

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)] [TopologicalSpace X]

/-- **The continuous even lift commutes with an automorphism of the generators** (home:
`FluctuationField`, after `val_liftContinuous`): for a linear map `φ` that is an automorphism
`φe` of the generators, if `f' x = φ_* f x` for every `x`, then `lift f' x = φ_* lift f x` in
value. A continuous lift of either family is carried to one of the other by `mapAlgEquiv φe^{±1}`,
and both lifts are `0` otherwise; no continuity of `f` is used. -/
theorem val_liftContinuous_map (φe : M ≃ₗ[ℂ] M) {φ : M →ₗ[ℂ] M} (hφ : (φe : M →ₗ[ℂ] M) = φ)
    {f f' : X → ExteriorAlgebra ℂ M} (h : ∀ x, f' x = ExteriorAlgebra.map φ (f x)) (x : X) :
    val b w (liftContinuous b w f' x) =
      ExteriorAlgebra.map φ (val b w (liftContinuous b w f x)) := by
  subst hφ
  by_cases hf : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · obtain ⟨G, hG⟩ := hf
    have hf' : ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x :=
      ⟨⟨fun x ↦ mapAlgEquiv b w φe (G x), (mapAlgEquiv b w φe).continuous.comp G.continuous⟩,
        fun x ↦ by rw [h, ← hG]; rfl⟩
    rw [val_liftContinuous_of_exists hf', val_liftContinuous_of_exists ⟨G, hG⟩, h]
  · have hf' : ¬ ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x := by
      rintro ⟨G', hG'⟩
      refine hf ⟨⟨fun x ↦ mapAlgEquiv b w φe.symm (G' x),
        (mapAlgEquiv b w φe.symm).continuous.comp G'.continuous⟩, fun x ↦ ?_⟩
      change ExteriorAlgebra.map (φe.symm : M →ₗ[ℂ] M) (val b w (G' x)) = f x
      rw [hG', h, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp,
        ExteriorAlgebra.map_id, AlgHom.id_apply]
    simp only [liftContinuous, hf, hf', ↓reduceDIte, ContinuousMap.zero_apply, map_zero]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open Extraction LatticeGauge.Abelian MeasureTheory WeightedEven

/-- **Reduction of the local real-gauge covariance of `E^#` at lifted local terms** (home:
`FluctuationField`, after `liftContinuous`; `isGaugeCovariant_fluctuationActivity` at
`V = lift F`, `h_λ = G^u_λ`, `σ = id`): if the unit gauge `G^u_λ` fixes `∑ₜ νₜ ψ̄ₜ ψₜ` with
determinant one and `(G^u × G)_{λ+λ'} F(p₁; t, Φ) = F(p; t, Φ)` at every box point `Φ` for
pairs `p, p₁` in `dom` with `p₁ = (p.1 - ∇λ, p.2 - ∇λ')` on the bonds `near (sup t)`, for a
monotone `near`, then `E^#` of the continuous lifts of `F` is gauge covariant on `dom` for `near`
(the lifts are carried to each other, `WeightedEven.val_liftContinuous_map`: no continuity of `F`
is needed). The global form is `near = univ`. -/
theorem isGaugeCovariant_fluctuationActivity_liftContinuous {κ G L T S ι : Type*} [Fintype κ]
    [LinearOrder κ] [Fintype G] [LinearOrder G] (w : G → ℝ) (wW : ℝ)
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
    {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
    [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
    [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
    [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T] [AddCommGroup S] (e : ι → S) (q : ℝ)
    (sgnu : κ ×ₗ Fin 2 → ℤˣ) (siteu : κ ×ₗ Fin 2 → S) (sgn : G → ℤˣ) (site : G → S)
    (dom : Set ((LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ)))
    {near : Finset (Fin 3 → ZMod n) → Set (LatticeLink S ι)}
    (hnear : ∀ Y X, Y ⊆ X → near Y ⊆ near X)
    (hh : ∀ lam, ExteriorAlgebra.map (gaugeSubst q sgnu siteu lam)
      (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) =
        gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : ∀ lam, LinearMap.det (gaugeSubst q sgnu siteu lam) = 1)
    (sup : T → Finset (Fin 3 → ZMod n))
    (F : (LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ) → T → (∀ l, Ω l) →
      ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (Λ : Finset (Finset (Fin 3 → ZMod n)))
    (hF : ∀ t (lam lam' : S → ℝ), ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near (sup t), p₁.1 l = p.1 l - (gradient e lam l : ℂ)) →
      (∀ l ∈ near (sup t), p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) → ∀ Φ,
      ExteriorAlgebra.map ((gaugeSubst q sgnu siteu (lam + lam')).prodMap
        (gaugeSubst q sgn site (lam + lam'))) (F p₁ t Φ) = F p t Φ) :
    IsGaugeCovariant e q sgn site near dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) :=
  isGaugeCovariant_fluctuationActivity w wW ν μ e q sgn site hnear dom
    (fun lam ↦ gaugeSubstEquiv q sgnu siteu lam) hh hdet
    (fun _ ↦ Homeomorph.refl _) (fun _ ↦ MeasurePreserving.id _) sup _ Λ
    fun t lam lam' p hp p₁ hp₁ h₁ h₂ Φ ↦ by
      refine (val_liftContinuous_map ((gaugeSubstEquiv q sgnu siteu (lam + lam')).prodCongr
        (gaugeSubstEquiv q sgn site (lam + lam'))) ?_
        (fun z ↦ (hF t lam lam' p hp p₁ hp₁ h₁ h₂ z).symm) Φ).symm
      rw [LinearEquiv.coe_prodCongr, coe_gaugeSubstEquiv, coe_gaugeSubstEquiv]


/-- **`E_k^#` at a global real gauge, at the source data** (reduction of eq:rgnl-gauge-symmetry,
QED3.tex:12262, 12266–12270 at 31a47c5, NOT the source statement: there the two pairs agree up to
the gradients only on the bonds at distance at most `1` from `Y`; here on all bonds, `near = univ`):
at `τ_k`, `ψ_L = e^{iqτB(z', z)}` and the unit site `c_k`, for a gauge covariant `𝓔` (`hE`, on its
domain `domE`) and gauge invariant `y`, `G_{λ+λ'} E_k^#(X; A - ∇λ, 𝒞 - ∇λ') = E_k^#(X; A, 𝒞)` for
pairs in a set `dom ⊆ domE` whose pairs stay in `domE` after the shift `A + Z(σ; z)` by the box
field at the vertices `σ` of the weakening parameters (`hdomZ`; on `R̃_k^- × 𝔛_k` both premises
are `contourDomain_mem`, `…_of_mem_splitGaugeDomain`). The local terms are the lifts of `F(z, Y)`,
carried to each other by `G^u × G` at every box point
(`map_prodMap_gaugeSubst_chamberFiniteActivity_sub_gradient`), the unit gauge `G^u` (site `c_k`)
fixing the unit Gaussian form with determinant one (`map_gaugeSubst_barSign_gaussianForm_diagonal`,
`det_gaugeSubst_barSign`; `isGaugeCovariant_fluctuationActivity_liftContinuous`). -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient {L k M K K' sc : ℕ}
    [NeZero L] [NeZero (L ^ k)] [NeZero M] [NeZero (L * (M * K'))]
    [NeZero (L ^ k * (L * (M * K')))] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) →
      Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3))}
    {domE : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near domE E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (hy : ∀ (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) X,
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) lam) (y X) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))} (hdom : dom ⊆ domE)
    (hdomZ : ∀ ζ ∈ dom, ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L
      (M * K'), Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) →
      (ζ.1 + weakenedBasisFluctuation (L ^ k) L M K M K' k b (fun c ↦ (z c : ℝ)) σ, ζ.2) ∈
        domE) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (fun _ ↦ Set.univ) dom
      (chamberFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q a b' α ℓ₁ c'
        V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_fluctuationActivity_liftContinuous wl wW (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Pi.single · 1) q _ _ _ _ dom (fun _ _ _ ↦ le_rfl)
    (fun lam ↦ map_gaugeSubst_barSign_gaussianForm_diagonal q
      (fun u ↦ firstLegSite (sc := sc) k (Sum.inl u)) lam _)
    (fun lam ↦ det_gaugeSubst_barSign q (fun u ↦ firstLegSite (sc := sc) k (Sum.inl u)) lam)
    Subtype.val _ Λ fun t lam lam' p hp p₁ hp₁ h₁ h₂ Φ ↦ by
      obtain rfl : p₁ = (p.1 - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ),
          p.2 - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) :=
        Prod.ext (funext fun l ↦ h₁ l trivial) (funext fun l ↦ h₂ l trivial)
      exact map_prodMap_gaugeSubst_chamberFiniteActivity_sub_gradient (N' := M * K')
        (Zf := weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (Φ c : ℝ)) γ w ρ
        m Γ q a b' α ℓ₁ c' V V' bT μT hT ν' m' hE y 𝒳 p.1 p.2 lam lam' (hy _) (hdom hp)
        (hdom hp₁) (hdomZ p hp Φ) (hdomZ _ hp₁ Φ) t.1


/-- **`E_k^#` at a global real gauge on `R̃_k^- × 𝔛_k`, at the source data** (reduction of
eq:rgnl-gauge-symmetry, QED3.tex:12262, 12266–12270 at 31a47c5, NOT the source statement: global
gauge, `near = univ`): `isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient` on the domain
`R̃_k^- × 𝔛_k` of `E_k^#`, for `𝓔` gauge covariant on a domain containing `R̃_k × 𝔛_k` (`hdomU`).
Both domain premises are `contourDomain_mem` at `t = 1` (charge condition `e^{1/4} + e^ε ≤ 1`,
`r₁ ≥ 1`): for the box field `Z(σ; z)`, regular at the vertices `σ` of the weakening parameters
(`hZbox`; at the chain constants this is `exists_photonConstants_isLocallyRegular_weakenedBasis…`),
and for `Z = 0`. -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient_of_mem_splitGaugeDomain
    {L k M K K' sc : ℕ}
    [NeZero L] [NeZero (L ^ k)] [NeZero M] [NeZero (L * (M * K'))]
    [NeZero (L ^ k * (L * (M * K')))] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) →
      Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3))}
    {domE : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near domE E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (hy : ∀ (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) X,
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) lam) (y X) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ domE)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b (fun c ↦ (z c : ℝ)) σ)) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (fun _ ↦ Set.univ)
      (splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (chamberFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q a b' α ℓ₁ c'
        V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient γ w ρ m Γ q a b' α ℓ₁ c' V V' bT μT hT
    ν' m' hE y hy 𝒳 b p₀ wW wl 𝒴 Λ (fun ζ hζ ↦ hdomU (by
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
        (Set.mem_prod.1 hζ).2 (isLocallyRegular_zero (by positivity) (by positivity)
          (by positivity)) (by rw [norm_one]; exact hr₁)).1
      rwa [smul_zero, add_zero] at h))
    fun ζ hζ z σ hσ ↦ hdomU (by
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
        (Set.mem_prod.1 hζ).2 (hZbox z σ hσ) (by rw [norm_one]; exact hr₁)).1
      rwa [one_smul] at h)

/-- **`E_k^#` at a global real gauge on `R̃_k^- × 𝔛_k`, at the source data and the source
activities** (reduction of eq:rgnl-gauge-symmetry, QED3.tex:12262, 12266–12270 at 31a47c5, NOT
the source statement: global gauge, `near = univ`): `…_of_mem_splitGaugeDomain` at the chamber
generators (`s = Fin 2 ⊕ Fin 2`, `sc = L^k M`, `K = L K'` cubes), the charge `q = e` and the
incoming data of the step: the normalized remainder `R 𝓔'` of the zero extension of
`𝓔 ∈ K_k^{x,ℂ}` (gauge covariant on the level-`k` connection domain,
`isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace` at `firstLegSite`) and `y = 0`.
The premises left are `r₁ ≥ 1` (`contourRadii_le`) and the regularity of the box field at the
vertices (`hZbox`; at the chain constants,
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`). -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient_of_mem_chamberActivitySpace
    {L k M K' : ℕ} [NeZero L] [NeZero (L ^ k)] [NeZero M] [NeZero (L * (M * K'))]
    [NeZero (L ^ k * (L * (M * K')))] [NeZero (L * K')] [NeZero K']
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (c' : ℝ)
    (V V' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {e ε R θ κ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R)
    (cube : ChamberSite (L ^ k * (L * (M * K'))) → Fin 3 → ZMod (L * K'))
    (𝒮 : Finset (Finset (Fin 3 → ZMod (L * K')))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k b (fun c ↦ (z c : ℝ)) σ)) :
    IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (fun _ ↦ Set.univ)
      (splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (chamberFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC e (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) e a b' α ℓ₁ c'
        V V' bT μT hT ν' m'
        (remainderFamily cube (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν σs 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ))) 0 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient_of_mem_splitGaugeDomain γ w ρ m Γ e
    a b' α ℓ₁ c' V V' bT μT hT ν' m'
    (isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace h𝓔 (firstLegSite k)
      (fun _ ↦ rfl) cube 𝒮 ν σs) 0 (fun _ _ ↦ map_zero _) 𝒳 b p₀ wW wl 𝒴 Λ he he1 hε hcharge
    hr₁ subset_rfl hZbox

end AbelianGauge
