/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarksContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous

/-!
# A several-mark logarithm chosen field by field is jointly continuous

QED3.tex 31a47c5 prop:interacting-factor (l.18101–18106): the normalized terminal ratio "has a
unique continuous logarithm `𝒢(t; θ, A)` that vanishes at zero" (proof l.18141–18150). The
several-mark statements along the photon segment give a logarithm chosen field by field, analytic
in the marks, with the product identity and the single-mark quotient identities. Here: such a
logarithm is continuous in `(t, θ, A)` jointly as soon as the numerator is, and the coefficient
premise of the continuity of the numerator holds for the extension by zero of every member of the
analytic activity space.

In `AbelianGauge`:

* `continuousOn_repr_extendFamily_of_mem_holomorphicActivitySpace`: the coefficients of the
  extension by zero of a member of the analytic activity space are continuous on the domain.
* `continuousOn_log_chamberTerminalDensity_twist_sum_mark_of_analyticOnNhd`: a several-mark
  logarithm in the form of the photon-segment statements is jointly continuous (REDUCTION).

## References

* QED3.tex 31a47c5: l.18101–18106, l.18141–18150.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **The coefficients of the extension by zero of a member of the analytic activity space are
continuous on the domain**: the continuity clause of `holomorphicActivitySpace`, read through
`continuousOn_repr_extendFamily`. It is the coefficient premise of
`continuousOn_chamberTerminalDensity_twist_sum_mark` for the extension by zero of a member; the
family of a member of the real pair space `chamberRealActivitySpace` is one. -/
theorem continuousOn_repr_extendFamily_of_mem_holomorphicActivitySpace {C D G : Type*}
    [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D] {w : G → NNReal} {κ : ℝ}
    {d : Finset C → ℝ} {dom : Set D} {legs : Finset C → Set G}
    {rd : Finset C → dom → dom → Prop} {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs rd) (X : Finset C) (S : Finset G) :
    ContinuousOn (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S)
      dom :=
  continuousOn_repr_extendFamily (mem_holomorphicActivitySpace.1 hE).2.2.1 X S

section SeveralMarksAnalyticLog

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N)
  (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

/-- **A several-mark logarithm in the form of the photon-segment statements is jointly
continuous: a REDUCTION** (QED3.tex 31a47c5 prop:interacting-factor l.18104–18106, proof
l.18141–18150). WEAKER than the print, said first: the items said first in
`continuousOn_chamberTerminalDensity_twist_sum_mark` (continuity only, the polydisc the open ball
of `σ → ℂ` in the sup norm, `S` any set of block fields, the twist the real constant connection
`θ/(q N)`); neither premise is shown here. PREMISES, named first: the numerator
`(t, θ, A) ↦ Y(A_θ; ∑_i t_i c_i)` is continuous on `𝔻(r) × ℝ³ × S` (the conclusion of
`continuousOn_chamberTerminalDensity_twist_sum_mark`); and `G` is a logarithm in the form of the
conclusion of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`:
`G 0 (θ, A) = 0` for all `θ`, `A`, and for every real twist `θ` and every `A ∈ S`,
`t ↦ G t (θ, A)` is analytic on the polydisc,
`Y(A_θ; ∑_i t_i c_i) = Y(A_θ; 0) e^{G t (θ, A)}` at every mark with all coordinates of modulus
below `r`, and at each single mark `u e_i` of the disc
`e^{G (u e_i) (θ, A)} = Y(A_θ; u c_i) / Y(A_θ; 0)`. Conclusion: `(t, θ, A) ↦ G t (θ, A)` is
continuous on `𝔻(r) × ℝ³ × S`. With a mark `i`, the single-mark identity at `u = 0` shows that the
zero-mark density is not zero (otherwise an exponential would vanish), and
`continuousOn_log_chamberTerminalDensity_twist_sum_mark` applies; with no mark the polydisc is a
point and `G` is zero on it. -/
theorem continuousOn_log_chamberTerminalDensity_twist_sum_mark_of_analyticOnNhd
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (hr : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (hY : ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ x.2.2 l + x.2.1 l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, x.1 i * c i l))
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)))
    {G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
    (hG0 : ∀ θ A, G 0 (θ, A) = 0)
    (hG : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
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
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l)) :
    ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ G x.1 x.2)
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i⟩⟩
  · have h0 : (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ G x.1 x.2) = fun _ ↦ 0 := by
      funext x
      exact (congrArg (fun t ↦ G t x.2) (Subsingleton.elim x.1 0)).trans (hG0 x.2.1 x.2.2)
    rw [h0]
    exact continuousOn_const
  · have hy0 : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) ≠ 0 := by
      intro θ A hA h0
      have hz : (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ (0 : ℂ) * c i l) =
          fun l ↦ ∑ j, (0 : σ → ℂ) j * c j l := by
        funext l
        simp
      have h := ((hG θ A hA).2.2 i).2 0 (Metric.mem_ball_self hr)
      rw [hz, h0, div_zero] at h
      exact Complex.exp_ne_zero _ h
    exact continuousOn_log_chamberTerminalDensity_twist_sum_mark ρ μk L k N hT sc cube q α αχ εv m
      Pol 𝔓 𝓔 h𝓔 c hr S hY hy0 (G := G) fun θ A hA ↦ ⟨hG0 θ A, (hG θ A hA).1.continuousOn,
        fun t ht ↦ (hG θ A hA).2.1 t ((pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 ht))⟩

end SeveralMarksAnalyticLog

end AbelianGauge
