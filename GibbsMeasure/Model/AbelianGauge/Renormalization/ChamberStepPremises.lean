/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepExtraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity

/-!
# Two premises of the assembly of the step: the frame order and the evenness of `𝓔⁺`

Route step B7 of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12837–12841: insert
the identifications into prop:rg-step-density-identity; "even exponents commute") needs, besides
lane C9's B2 and B3:

* `AbelianGauge.eventually_pow_frame`: the order of choice of the frozen statements
  (`∀ᶠ M ∈ map (L^·) atTop`, then `∃ ē₀`, then `∀ q` with `L^{1/2} q ≤ ē₀`; QED3.tex 31a47c5
  l.11236–11245, l.6250–6252) from the box frame of the route theorems (`∃ ē₀ ∃ M₀ ∀ q ≤ ē₀ ∀ M`
  with `M ≥ 9`, `L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`).
* `AbelianGauge.Extraction.mem_even_stepActivity`: the outgoing activity
  `𝓔⁺ = 𝓛((R𝓔)^nat + δE^det + E^#)` is even when `𝓔` and `E^#` are and the pair part selected by
  the adjustment has even degree; `AbelianGauge.chamberActivityLogarithm_mem_even`: `E^#` is even.
  With `extendFamily_mem_even_of_mem_chamberActivitySpace` these give the conjunct `∃ h𝓔p` of
  (EX) and (IN).

The exponential identity of commuting even exponents is the host's: `NormedSpace.exp_add` in the
commutative Banach algebra `WeightedEven` and `IsNilpotent.exp_add_of_commute` with
`even_le_center` in the exterior algebra.

## References

* QED3.tex 31a47c5: thm:rgnl-current-step l.12695–12742, its proof l.12744–12848; the step
  activity eq:rgnl-full-step; the order of the constants l.11236–11245, l.6250–6252.
-/

@[expose] public section

noncomputable section

open Finset

namespace ExteriorAlgebra

/-- **A restriction to monomials of even degree is even**: if every selected monomial has even
cardinality, `coeffRestrict p x` is even for every `x`. The printed selector (the pair part
`S.card = 2 ∧ …` of `chamberContraction`) satisfies `hp`; no compiled joint instance. -/
theorem coeffRestrict_mem_even {I : Type*} [Finite I] [LinearOrder I] (p : Finset I → Prop)
    [DecidablePred p] (hp : ∀ T, p T → Even T.card) (x : ExteriorAlgebra ℂ (I → ℂ)) :
    coeffRestrict (Pi.basisFun ℂ I) p x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ)) := by
  refine mem_even_of_repr_eq_zero fun T hT ↦ ?_
  rw [repr_coeffRestrict]
  exact ite_eq_right fun h ↦ Nat.not_even_iff_odd.2 hT (hp T h)

end ExteriorAlgebra

namespace AbelianGauge.Extraction

/-- **The adjustment keeps evenness** ([RN1, eq:rg-adjustment-definition]): `x - x|ₚ + Θ(x|ₚ)` is
even for even `x` when the selected monomials have even degree (`Θ` is a substitution). No
compiled joint instance. -/
theorem adjust_mem_even {G : Type*} [Fintype G] [LinearOrder G] (img : G → G → ℂ)
    (p : Finset G → Prop) [DecidablePred p] (hp : ∀ T, p T → Even T.card)
    {x : ExteriorAlgebra ℂ (G → ℂ)} (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) :
    adjust img p x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  have hr := ExteriorAlgebra.coeffRestrict_mem_even p hp x
  unfold adjust chainHom
  exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ hx hr) (ExteriorAlgebra.map_mem_even _ hr)

/-- **The adjusted family of an even family is even** (selected monomials of even degree). No
compiled joint instance. -/
theorem adjustFamily_mem_even {G C D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C]
    (p : Finset G → Prop) [DecidablePred p] (hp : ∀ T, p T → Even T.card)
    (𝒮 : Finset (Finset C)) (img : Finset C → D → G → G → ℂ)
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) (X : Finset C)
    (ζ : D) : adjustFamily p 𝒮 img E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  unfold adjustFamily
  split_ifs
  · exact adjust_mem_even _ p hp (hE X ζ)
  · exact hE X ζ

/-- **The reblocked family of an even family is even** (`S_L = map f` is a substitution). No
compiled joint instance. -/
theorem reblockFamily_mem_even {C C' D D' G J : Type*} [DecidableEq C'] (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D)
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) (Y : Finset C')
    (ζ : D') :
    reblockFamily 𝒳 cls f scale E Y ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (J → ℂ)) :=
  Subalgebra.sum_mem _ fun X _ ↦ ExteriorAlgebra.map_mem_even f (hE X _)

/-- **The outgoing activity is even** (QED3.tex 31a47c5 eq:rgnl-full-step,
`𝓔⁺ = 𝓛((R𝓔)^nat + δE^det + E^#)`; the conjunct `∃ h𝓔p` of thm:rgnl-current-step in the frozen
typing): if `𝓔` and `E^#` are even and the pair part `P` of the adjustment selects monomials of
even degree, every `𝓔⁺(Y; ζ)` is even. The printed instance (route step B7: the selector of
`chamberContraction`, `chamberActivityLogarithm_mem_even`,
`extendFamily_mem_even_of_mem_chamberActivitySpace`): no compiled joint instance. -/
theorem mem_even_stepActivity {C C' A A' G J V s : Type*} [DecidableEq C] [DecidableEq C']
    [Fintype G] [LinearOrder G] [Fintype V] [Fintype s] (cube : V → C) (ψ ψb : V × s → G)
    (P : Finset G → Prop) [DecidablePred P] [NormedAddCommGroup A]
    (hP : ∀ T, P T → Even T.card) (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : A' → A × A) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (img : Finset C → A × A → G → G → ℂ) (Ed : Finset C → A → ℂ)
    {Esharp 𝓔 : Finset C → A × A → ExteriorAlgebra ℂ (G → ℂ)}
    (hS : ∀ X ζ, Esharp X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)))
    (hE : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) (Y : Finset C')
    (ζ : A') :
    stepActivity cube ψ ψb P 𝒳 cls f scale 𝒮 ν σ img Ed Esharp 𝓔 Y ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (J → ℂ)) := by
  unfold stepActivity
  refine reblockFamily_mem_even 𝒳 cls f scale (fun X ζ ↦ ?_) Y ζ
  simp only [Pi.add_apply]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (adjustFamily_mem_even P hP 𝒮 img
    (fun X ζ ↦ mem_even_remainderFamily cube ψ ψb 𝒮 ν σ 0 hE X ζ) X ζ)
    (Subalgebra.algebraMap_mem _ _)) (hS X ζ)

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction ExteriorAlgebra

/-- **The order of choice of the frozen statements from the box frame** (QED3.tex 31a47c5
l.11236–11245: the cube side `M = L^m` is chosen large first; l.6250–6252: then the charge
ceiling `ē₀`; the frozen typing's `∀ᶠ M ∈ map (L^·) atTop, ∀ [NeZero M], ∃ ē₀ > 0, ∀ q > 0,
L^{1/2} q ≤ ē₀ → …`): a property `P q M` that holds in the box frame of the route theorems — one
ceiling `ē₀` and one threshold `M₀` before the charge `q ≤ ē₀` and every cube side `M ≥ 9` with
`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀` — holds eventually along `M = L^j` with the ceiling
`L^{1/2} ē₀` on the outgoing charge `L^{1/2} q` (`eventually_chamberInverse_conditions` for the
side of `M`). The premise is the form of the box-frame theorems of the route (e.g.
`exists_chargeCeiling_isUnit_det_chamberStep`); no compiled joint instance. -/
theorem eventually_pow_frame {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L)
    {P : ℝ → (M : ℕ) → [NeZero M] → Prop}
    (h : ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ → ∀ (M : ℕ) [NeZero M],
      9 ≤ M → L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → P q M) :
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ q : ℝ, 0 < q → (L : ℝ) ^ (1 / 2 : ℝ) * q ≤ ē₀ → P q M := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ := h
  have hL0 : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  filter_upwards [eventually_chamberInverse_conditions hL hL5 M₀] with M hM
  intro _
  obtain ⟨h9, hLM, hodd, h4, hM₀⟩ := hM
  exact ⟨(L : ℝ) ^ (1 / 2 : ℝ) * ē₀, mul_pos hL0 hē₀, fun q hq hqē ↦
    H q hq (le_of_mul_le_mul_left hqē hL0) M h9 hLM hodd h4 hM₀⟩

/-- **The connected logarithm `E_k^#` at the activity legs is even** (QED3.tex 31a47c5
eq:rgnl-log-activity: the value of the connected logarithm of an even fluctuation integral,
`fluctuationActivity_mem_even`, under the substitution `funLeft (lexMap Sum.inr)`). -/
theorem chamberActivityLogarithm_mem_even (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ)
    [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 X ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
  unfold chamberActivityLogarithm
  refine map_mem_even _ ?_
  apply fluctuationActivity_mem_even

end AbelianGauge
