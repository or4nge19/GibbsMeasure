/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarksPhotonRows
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# The several-mark logarithm at the gauge-fixed stop field

QED3.tex 31a47c5 eq:interacting-terminal-ratio (l.18094–18107) at the gauge representative
`A^g + c_θ` of the stop density (l.18132–18136) and at the terminal image of the field of the
marks (l.14140–14148, l.19158–19160): the logarithm `𝒢(t; θ, A)` in the binder form read by
prop:interacting-complement (l.19081–19084).

* `AbelianGauge.exists_log_chamberTerminalDensity_gaugeFixed_of_terminalImage`: REDUCTION on the
  terminal image of the marks and the premises of the several-mark statement at the gauge-fixed
  small-field set.

## References

* QED3.tex 31a47c5: l.14140–14148, l.18094–18136, l.19081–19084, l.19158–19160.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The several-mark logarithm at the gauge-fixed stop field with the terminal image of the
marks: QED-FLOW's premise `hG` in its binder form, a REDUCTION** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18094–18107 at the stop, its density read at `A^g + c_θ`,
`A^g = A - ∇λ_A` (the gauge representative of l.18132–18136), with the external field of the marks
`a(t)` and its terminal image (eq:term-iterated-density l.14140–14148; `a(t) = ∑_c t_c dâ_c`,
l.19158–19160)). PREMISES, named first: the terminal image `R (a t)` of the field of the marks is
`∑_i t_i c_i` for every mark (the field of the marks in the class of the stop and its recast
scaled image); then those of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_insertion`
with the set `S` the gauge-fixed image of `{A ∈ terminalSmall N p, dirMean A = 0}`. WEAKER than
the print, said first: those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_insertion`; the data of the density
(charge, mass, polymers, activities, the polymer weights `𝔓_*`) are binders, identified with the
stop data of
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_div_eq_towerFineDensity_div` by the
consumer; the joint continuity of l.18102–18104 is not stated. Conclusion: there is one
`𝒢(t; θ, A)` with `Y(A^g + c_θ; R a(t)) = Y(A^g + c_θ; R a(0)) e^{𝒢(t; θ, A)}` on the polydisc
`|t_i| < r`, for every real twist and every mean-zero `A` of the small-field set: the premise `hG`
of `exists_smallFieldMeasure_representation_of_seamStop` at
`Y_stop F x = chamberTerminalDensity … F (R x)`, `P θ A = A^g + c_θ` and the marks' field `a`.
The row constants are chosen before `μ_k`, `L`, `k`, `N`, the window, the charge, the marks and
the fields. -/
theorem exists_log_chamberTerminalDensity_gaugeFixed_of_terminalImage {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1) (L : ℕ) [NeZero L] (_ : Odd L) (_ : 1 < L) (k : ℕ)
    (_ : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {q : ℝ} (_ : q ≠ 0)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (p : ℝ)
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (_ : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (_ : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 0 < e) (_ : e ≤ 1) (_ : 0 ≤ ε) (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (_ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (_ : εB ≤ e ^ (1 - ε) / 2) (_ : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g)
    (_ : ∀ Z ∈ Pol, Z.Nonempty) (_ : 0 ≤ cκ)
    (_ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (_ : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    {𝒮' : ℝ} (_ : 𝒮₀ ≤ 𝒮')
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮')
    {Mx : ℝ} (_ : ((L ^ k : ℕ) : ℝ)⁻¹ * εB / |q| + M ≤ Mx)
    (_ : (L : ℝ) ^ k * |q| * Mx ≤ 1 / 4)
    (_ : 146 * ((L : ℝ) ^ k * |q| * Mx) * 𝒮' ≤ 1 / 2) (_ : |q| * (3 * sc * Mx) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮' * Real.exp (3 * ((L : ℝ) ^ k * |q| * Mx) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    {F : Type*} (a : (σ → ℂ) → F) (R : F → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (_ : ∀ t, R (a t) = fun l ↦ ∑ i, t i * c i l)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
        A - gradient (Pi.single · 1) (basePointPotential A 0)) ''
        {A | A ∈ terminalSmall (Fin 3) N p ∧ dirMean A = 0},
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      ∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (A - gradient (Pi.single · 1) (basePointPotential A 0) +
                fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) (R (a t)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (A - gradient (Pi.single · 1) (basePointPotential A 0) +
                fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) (R (a 0)) *
              Complex.exp (G t (θ, A)) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_insertion hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun μk hb1 hb2 L _ hb3 hb4 k hb5 N _ T _ sc _ _ Cb _ _ hT cube q hb6
    αχ hb7 εv m Pol 𝔓 𝓔 h𝓔 σ _ _ c r hb8 p hb9 V M hb10 hb11 hb12 𝒮₀ hb13 hb14 e ε C₀ cκ cfl h κ d
    dom hb15 hb16 𝒮 hb17 hb18 g₁ hb19 P εB hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30
    hb31 hb32 hb33 hb34 hb35 hb36 wt _ hb37 K' _ hb38 hb39 hb40 hb41 hb42 hb43 hb44 𝒮' hb45 hb46 Mx
    hb47 hb48 hb49 hb50 Cr hb51 hb52 hb53 F a R hR hb54 ↦ ?_⟩
  obtain ⟨G, -, hG⟩ := H μk hb1 hb2 L hb3 hb4 k hb5 N sc hT cube hb6 αχ hb7 εv m Pol 𝔓 𝓔 h𝓔 c hb8 _
    hb9 V hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27
    hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 K' hb38 hb39 hb40 hb41 hb42 hb43 hb44 hb45
    hb46 hb47 hb48 hb49 hb50 hb51 hb52 hb53 hb54
  refine ⟨fun t x ↦ G t (x.1, x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)),
    fun t ht θ A hA hA0 ↦ ?_⟩
  have h := (hG θ _ ⟨A, ⟨hA, hA0⟩, rfl⟩).2.1 t ht
  rw [hR t, hR 0]
  exact h

end AbelianGauge
