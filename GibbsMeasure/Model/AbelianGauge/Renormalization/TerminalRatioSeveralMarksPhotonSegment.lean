/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarksFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsPhotonSegment

/-!
# prop:interacting-factor at several marks with the real part along the segment

QED3.tex 31a47c5 prop:interacting-factor (l.18077–18107, proof l.18110–18130) at several marks,
with the field rows of eq:interacting-global-field-rows (l.17424–17431) at every mark of the
polydisc discharged at the complex points of the domain `𝒲` (l.17416–17423) through the segment
of l.14879–14882, so that only the imaginary part of the marks enters the transport.

* `AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`: the
  several-mark logarithm `𝒢(t; θ, A)` (REDUCTION).
* `AbelianGauge.exists_chamberTerminalDensity_twist_sum_mark_ne_zero_of_photon_segment`: the
  terminal density has no zero on the polydisc (REDUCTION).

## References

* QED3.tex 31a47c5: l.14871–14882, l.17409–17431, l.18077–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **prop:interacting-factor at several marks with the field rows at every mark discharged,
the real part along the segment and the imaginary part alone in the transport: a REDUCTION**
(QED3.tex 31a47c5 l.18094–18107 on `𝔻(r) × ℝ³ × S`, the factor form l.18088–18091 at every
mark, with eq:interacting-global-field-rows l.17424–17431 at `B(t) = H_k^ph A_θ + 𝒞(t) + A_χ` on
`𝒲`, l.17416–17423, and the segment of l.14879–14882). PREMISES, named first: those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark` WITHOUT its per-mark field
rows, and in their place at every real twist `θ` and every `A ∈ S` the gradient form of
`W = H_k^ph A_θ - c_θ` on the cube neighbourhoods (`q W` within `δ ≤ c_δ L^{-k}` of `d g_j`, the
real part in `R̃_*`, l.17416–17418); the terminal input also at the seam of `-(θ + π)/q` at the
same `𝒮₀` (l.17409–17413); the window `sc K' = L^k N`; `|q| M L^k ≤ c_δ`; the imaginary part of
the marks, `|Im 𝒞(t)| ≤ θ₁` on the polydisc with `L^k |q| θ₁ ≤ 1/4` and the transport bound
`|q| 3 sc θ₁ ≤ 1` (the print's `3 M 𝔦 < 1/4`, l.17423, at `sc = L^k M`); the row constant
`C_r ≥ 𝒮_H`, `C_r ≥ 2𝒮 e^{3 L^k |q| θ₁/2}`, `4 C_r ≤ C₀`. WEAKER than the print, said first:
those of `exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark` and of
`exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` (existential row constants
fixed before the volume, not the calibrated `C^F`; `ρ > 0`, the reference mass `0 < μ_k ≤ 1`;
the Hölder exponent fixed before the constants). The sup bound of the real part enters only the
segment smallness `146 ε_B 𝒮 ≤ 1/2` of the factor statement, not the transport. DISCHARGED: the
field rows at every mark (`exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` at
`𝒞 = ∑_i t_i c_i`, `W = Re H_k^ph A_θ - c_θ`). Conclusion: verbatim that of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark`. The row constants are chosen
before `μ_k`, `L`, `k`, `N`, the window, the charge, the marks and the fields. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment {ρ : ℝ}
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
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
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
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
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
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun μk hμ hμ1 L _ hLo hL k hk N _ T _ sc _ _ Cb _ _ hT cube q hq αχ
    hαχ εv m Pol 𝔓 𝓔 h𝓔 σ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀ hS₀ hsm₀ e ε C₀ cκ cfl h κ d dom hE hm 𝒮
    h𝒮 h2𝒮 g₁ hg₁ P εB hεB0 hsmall he0 he1 hε0 hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb wt _
    hwt K' _ hNK hdvd hodd hN3 h4 hMsc h𝔦c hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP ↦ ?_⟩
  subst hαχ
  refine exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark (P := P) hρ.le hρ1 μk hμ L
    hLo hL k hk N sc hT cube hq α _ rfl εv m Pol 𝔓 𝓔 h𝓔 c hr S h𝔓 V hMc h𝔦 h𝔦μ hS₀ hsm₀ hE hm h𝒮 h2𝒮
    hg₁ hεB0 hsmall he0 he1 hε0 hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb hwt fun θ A hA ↦ ?_
  obtain ⟨hVal, hV, hcP, hcε, hd, ⟨g, δ, hδ, hδℓ, hW⟩, ht⟩ := hP θ A hA
  have h𝒮₀0 : 0 ≤ 𝒮₀ := (NNReal.coe_nonneg _).trans (hS₀ θ)
  refine ⟨hVal, hV, hcP, hcε, hd, fun t htb ↦ ⟨ht t htb, ?_⟩⟩
  obtain ⟨hH, hHb⟩ := H L hLo hL k hk N hT μk hμ hμ1 q hq θ sc K' hNK hdvd hodd hN3 h4 hMsc
    (fun l ↦ A l + θ l.dir / (q * N))
    (fun l ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) l).re -
      θ l.dir / (q * T))
    (fun l ↦ by apply Complex.ext <;> simp [chamberPhotonField]) g δ hδ hδℓ hW
    (fun l ↦ ∑ i, t i * c i l) M (hMc t htb) h𝔦c εB hcε 𝒮₀ h𝒮₀0 (hS₀ θ) (hS' θ)
    (by linarith) hsm₀ 𝒮 h2𝒮 hsmall θ₁ (hθim t htb) hθ₁ htr Cr hCH hCr
  exact ⟨fun j ↦ (hH j).trans hCr₀, fun j ↦ (hHb j).trans hCr₀⟩

/-- **The terminal density has no zero on the polydisc, at several marks: a REDUCTION**
(QED3.tex 31a47c5 l.18092–18093, "In particular `Z_tm` has no zero on the polydisc", read on the
numerator `Y_*^x(A + c_θ; 𝒞(t))` of eq:interacting-terminal-ratio l.18095–18101). PREMISES,
named first: those of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`, and
at least one mark (`σ` nonempty). WEAKER than the print, said first: everything said first
there; the conclusion is for the density `chamberTerminalDensity` at `A_θ`, whose factor form
carries `Z_tm`, not for `Z_tm` itself. Conclusion: at every real twist, every `A ∈ S` and every
mark of the open polydisc of radius `r`, the terminal density is not zero. Proof: the logarithm
of that statement; at one mark and `u = 0` its exponential is `y(0)/y(0)`, so `y(0) ≠ 0`; then
`y(t) = y(0) e^{𝒢(t)}`. -/
theorem exists_chamberTerminalDensity_twist_sum_mark_ne_zero_of_photon_segment {ρ : ℝ}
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
    {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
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
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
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
    ∀ θ : Fin 3 → ℝ, ∀ A ∈ S, ∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) ≠ 0 := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun μk hμ hμ1 L _ hLo hL k hk N _ T _ sc _ _ Cb _ _ hT cube q hq αχ
    hαχ εv m Pol 𝔓 𝓔 h𝓔 σ _ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀ hS₀ hsm₀ e ε C₀ cκ cfl h κ d dom hE hm
    𝒮 h𝒮 h2𝒮 g₁ hg₁ P εB hεB0 hsmall he0 he1 hε0 hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb wt
    _ hwt K' _ hNK hdvd hodd hN3 h4 hMsc h𝔦c hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP ↦ ?_⟩
  obtain ⟨G, -, hG⟩ := @H μk hμ hμ1 L _ hLo hL k hk N _ T _ sc _ _ Cb _ _ hT cube q hq αχ
    hαχ εv m Pol 𝔓 𝓔 h𝓔 σ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀ hS₀ hsm₀ e ε C₀ cκ cfl h κ d dom hE hm 𝒮
    h𝒮 h2𝒮 g₁ hg₁ P εB hεB0 hsmall he0 he1 hε0 hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb wt _
    hwt K' _ hNK hdvd hodd hN3 h4 hMsc h𝔦c hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP
  intro θ A hA t ht
  obtain ⟨-, hGt, hGi⟩ := hG θ A hA
  obtain ⟨i⟩ := ‹Nonempty σ›
  have key : ∀ z : ℂ, Complex.exp (G (Pi.single i 0) (θ, A)) = z / z → z ≠ 0 := by
    intro z hz h
    rw [h, div_zero] at hz
    exact Complex.exp_ne_zero _ hz
  have hd0 := key _ ((hGi i).2 0 (Metric.mem_ball_self hr))
  have hz : (fun l ↦ ∑ j, (0 : σ → ℂ) j * c j l) = fun l ↦ 0 * c i l := by
    funext l
    simp
  rw [hGt t ht, hz]
  exact mul_ne_zero hd0 (Complex.exp_ne_zero _)

end AbelianGauge
