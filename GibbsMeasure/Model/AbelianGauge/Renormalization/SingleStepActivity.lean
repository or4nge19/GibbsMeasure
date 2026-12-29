/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.ChamberDirac.CoarseTransport

/-!
# The one-connection step activity `Φ_k(m, E)` and the restriction identity

The tuned flow (QED3.tex 31a47c5, eq:rgfl-activity-recursion l.13533–13535) moves the
one-connection activities `E_j = 𝓔_j|₀` by
`E_{j+1} = 𝓛(R E_j)^nat + 𝓛 E_j^det + E_j^*(m_j, E_j) =: Φ_j(m_j, E_j)` (l.13552–13554), "the
corresponding maps proved earlier" (l.13546): the restriction to `𝒞 = 0` of the outgoing activity
`𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*` of the step (eq:rgnl-full-step l.12651–12653) is formed from
`(m, 𝓔|₀)` alone (l.12542–12543 for `E^*`; `δE^det(X; 𝒜, 0) = E^det(X, 𝒜)`, l.12691–12692).

* `Extraction.stepActivity_congr_zero`: the outgoing activity at a scaled pair `(𝒜_L, 0)` reads the
  incoming activity and `E^#` only on the slice `𝒞 = 0` (generic in the step data);
* `chamberActivityLogarithm_congr_zero`: `E_k^#(X; 𝒜, 0)` reads only the slice `𝒞 = 0` of the
  incoming activity (as lane C9's `chamberScaledCorrection_congr_zero` for `E_k^*`);
* `chamberSingleStepActivity` (data): `Φ_k(m, E)` at the chamber step data of the frozen step
  typing (pair-part selector, chain images, the determinant term, `E_k^#` at the incoming mass
  `m`), the outgoing activity of the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` read at `(𝒜', 0)`, as
  `chamberSingleScaledCorrection` for `E_k^*`;
* `stepActivity_apply_zero_eq_chamberSingleStepActivity`: **the restriction identity**
  `𝓔⁺(Y; 𝒜', 0) = Φ_k(m, 𝓔|₀)(Y; 𝒜')` for every pair family on a product domain; no hypothesis
  on the data and no step estimate.

The printed `Φ_j` is used on the unit ball (l.13555–13556); its bounds (eq:rgfl-window-estimates
l.13560–13573, from the "Moreover" sentence of `thm:rgnl-current-step` l.12717–12722 and
eq:rgnl-coupling-Lipschitz l.12534) are not stated here.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

namespace Extraction

/-- **The outgoing activity at `𝒞 = 0` reads only the slice `𝒞 = 0`** (QED3.tex 31a47c5
l.12542–12543, l.12691–12692): when the scaling sends `ζ` to a pair with zero second component,
two incoming families and two connected logarithms that agree on every pair `(a, 0)` give the
same `𝓔⁺(Y; ζ)`. The remainder reads the incoming family at `ζ_L` and at the zero pair, the
adjustment acts pointwise and the determinant term does not see the incoming family. -/
theorem stepActivity_congr_zero {C C' A A' G J V s : Type*} [DecidableEq C] [DecidableEq C']
    [Fintype G] [LinearOrder G] [Fintype V] [Fintype s] [NormedAddCommGroup A] {cube : V → C}
    {ψ ψb : V × s → G} {P : Finset G → Prop} [DecidablePred P] {𝒳 : Finset (Finset C)}
    {cls : Finset C → Finset C'} {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)} {scale : A' → A × A}
    {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ} {img : Finset C → A × A → G → G → ℂ}
    {Ed : Finset C → A → ℂ} {Esharp Esharp' 𝓔 𝓔' : Finset C → A × A → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X a, 𝓔 X (a, 0) = 𝓔' X (a, 0)) (hsharp : ∀ X a, Esharp X (a, 0) = Esharp' X (a, 0))
    {Y : Finset C'} {ζ : A'} (hζ : (scale ζ).2 = 0) :
    stepActivity cube ψ ψb P 𝒳 cls f scale 𝒮 ν σ img Ed Esharp 𝓔 Y ζ =
      stepActivity cube ψ ψb P 𝒳 cls f scale 𝒮 ν σ img Ed Esharp' 𝓔' Y ζ := by
  have hs : scale ζ = ((scale ζ).1, 0) := Prod.ext rfl hζ
  have h0 : ∀ X, 𝓔 X 0 = 𝓔' X 0 := fun X ↦ hE X 0
  simp only [stepActivity, reblockFamily, Pi.add_apply]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [hs, hsharp]
  simp only [adjustFamily, remainderFamily, hE, h0]

end Extraction

/-- **`E_k^#` at `𝒞 = 0` reads only the slice `𝒞 = 0` of the incoming activity** ([NL1,
eq:rgnl-log-activity], QED3.tex 31a47c5 l.12542–12543): two incoming families whose extensions by
zero agree on every pair `(𝒜, 0)` have the same connected logarithm `E_k^#(X; 𝒜, 0)`: the mass
`m(𝓔)` and the extracted coefficients are read at the zero pair, the remainder on the slice of
the second connection (`chamberFluctuationLogarithm_congr_snd`). -/
theorem chamberActivityLogarithm_congr_zero {w : Fin 4 → ℝ} {ρ : ℝ} {L : ℕ} [NeZero L] {α : ℝ}
    {κb : Type*} [Fintype κb] {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {M : ℕ}
    [NeZero M] {k K' : ℕ} [NeZero K'] {m q : ℝ} {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    {ν' : ℝ} {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))} {p₀ : ℝ} [Fact (0 < p₀)] {wW : ℝ}
    {wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ}
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)}
    {τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ)}
    {𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))} {mₖ : ℂ}
    {dom dom' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    {𝓔' : Finset (Fin 3 → ZMod (L * K')) → dom' →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h : ∀ X A, extendFamily dom 𝓔 X (A, 0) = extendFamily dom' 𝓔' X (A, 0))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 X (A, 0) =
      chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔' X
        (A, 0) := by
  have h0 : ∀ X, extendFamily dom 𝓔 X 0 = extendFamily dom' 𝓔' X 0 := fun X ↦ h X 0
  have hm : chamberMassExtraction L k M K' ν' 𝓔 = chamberMassExtraction L k M K' ν' 𝓔' := by
    simp only [chamberMassExtraction, h0]
  simp only [chamberActivityLogarithm, hm]
  exact congrArg _ (chamberFluctuationLogarithm_congr_snd fun X x ↦ by
    simp only [remainderFamily, h, h0])

/-- **The one-connection step activity** `Φ_k(m, E)` (data; QED3.tex 31a47c5
eq:rgfl-activity-recursion l.13533–13535, `Φ_j(m, E) = 𝓛(R E)^nat + 𝓛 E^det + E^*(m, E)`,
l.13552–13554; "the corresponding maps proved earlier", l.13546): for a one-connection family `E`
on `dom₁` (e.g. `E ∈ K_k`) and an incoming mass `m`, the outgoing activity `stepActivity` of the
step at the chamber data of the frozen step typing — the pair-part selector and the chain images
`chamberChainImg` (RV74 F1), the small polymers `d_M(X) ≤ L`, the leg scaling, the determinant
term `chamberDeterminantTerm ρ L M K' k m₀ q αχ` and `E_k^#` = `chamberActivityLogarithm` at the
incoming mass `m` — of the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` (extended by zero), read at
`(𝒜', 0)`. By `stepActivity_apply_zero_eq_chamberSingleStepActivity` it is the restriction to
`𝒞 = 0` of the outgoing activity of every pair family `𝓔` on a product domain with `𝓔|₀ = E`. Its
values off the unit ball are not used by the print (l.13555–13556). -/
def chamberSingleStepActivity (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ) [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m : ℝ) {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 → ℂ) :=
  stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
    (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
    (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
    (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
      (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
    (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
    (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
      (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
      (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
      (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
      (restrictFamily Set.univ fun X
        (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily dom₁ E X ζ.1) X ζ)
    (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
      extendFamily dom₁ E X ζ.1) Y (A, 0)

/-- **The restriction identity of the step** (QED3.tex 31a47c5 l.12542–12543 with l.12691–12692
and l.13544–13546: the restriction to `𝒞 = 0` of `𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*(m, 𝓔)` is
`Φ_k(m, 𝓔|₀)`): for every pair family `𝓔` on a product domain (`(𝒜, 0) ∈ dom → 𝒜 ∈ dom₁`, as for
`connectionDomain` over `gaugeDomain`), the outgoing activity of the step at the chamber data of
the frozen step typing, read at `(𝒜', 0)`, is `chamberSingleStepActivity` of
`𝓔|₀ = restrictZeroFamily dom dom₁ 𝓔` at `𝒜'`. An identity of the carrier's maps: no hypothesis on
the data and no step estimate. -/
theorem stepActivity_apply_zero_eq_chamberSingleStepActivity (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ)
    [NeZero M] (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m : ℝ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (hdom : ∀ A,
      (A, (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈ dom →
        A ∈ dom₁)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
      (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
      (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
        (show L ^ k * M ≤ L * L ^ k * M by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
      (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
      (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
        (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
      (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
      (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ) 𝓔 X ζ)
      (extendFamily dom 𝓔) Y (A, 0) =
    chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m (restrictZeroFamily dom dom₁ 𝓔) Y
      A := by
  have hlift : ∀ X a, extendFamily dom 𝓔 X (a, 0) =
      extendFamily dom₁ (restrictZeroFamily dom dom₁ 𝓔) X a := fun X a ↦
    (extendFamily_restrictZeroFamily 𝓔 hdom X a).symm
  unfold chamberSingleStepActivity
  refine stepActivity_congr_zero ?_ ?_ ?_
  · intro X a
    exact hlift X a
  · intro X a
    refine chamberActivityLogarithm_congr_zero (fun X a ↦ ?_) X a
    rw [extendFamily_apply_of_mem _ (Set.mem_univ _)]
    exact hlift X a
  · exact congrArg Prod.snd (connectionScale_fst_zero L (L ^ k) (M * K') (A, 0))

/-- **The product-domain hypothesis holds at the step's domains** (witness of `hdom` in
`stepActivity_apply_zero_eq_chamberSingleStepActivity` at `dom = R̃_k × 𝔛_k`, `dom₁ = R̃_k`,
[RN1, eq:connection-domains]): `(𝒜, 0) ∈ R̃_k × 𝔛_k → 𝒜 ∈ R̃_k`. -/
theorem mem_gaugeDomain_of_mem_connectionDomain_zero {n N M : ℕ} {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {A : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ}
    (h : (A, 0) ∈ connectionDomain (ι := Fin 3) n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    A ∈ gaugeDomain (ι := Fin 3) n N M R θ θ₁ θ₂ θ₃ :=
  h.1

end AbelianGauge
