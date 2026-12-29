/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTerminalDensityContinuous
public import GibbsMeasure.Mathlib.Analysis.Complex.ParametricLog

/-!
# The logarithm of the terminal ratio at several marks is jointly continuous

QED3.tex 31a47c5 prop:interacting-factor (l.18101–18106, proof l.18136–18150): the normalized
terminal ratio `R_tm(t; θ, A) = Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` "is nonzero, continuous
in `(t, θ, A)`" and "has a unique continuous logarithm `𝒢(t; θ, A)` that vanishes at zero". Here,
at several complex marks `𝒞(t) = ∑_i t_i c_i` on the polydisc of radius `r`, the real twists `θ`
and the block fields of a set `S`:

* `AbelianGauge.continuousOn_chamberTerminalDensity_twist_sum_mark`: the numerator
  `(t, θ, A) ↦ Y(A_θ; ∑_i t_i c_i)` is continuous (REDUCTION on the two-field domain).
* `AbelianGauge.continuousOn_log_chamberTerminalDensity_twist_sum_mark`: a logarithm chosen field
  by field, continuous in `t` and vanishing at zero, is jointly continuous (REDUCTION).
* `AbelianGauge.exists_continuousOn_log_chamberTerminalDensity_twist_sum_mark`: the jointly
  continuous logarithm vanishing at zero, with its uniqueness (REDUCTION).

## References

* QED3.tex 31a47c5: l.10703–10705, l.18095–18106, l.18136–18150.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section SeveralMarksContinuous

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N)
  (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

/-- **The terminal density at several marks is jointly continuous in `(t, θ, A)`: a REDUCTION**
(QED3.tex 31a47c5 l.18136–18139: "the two-field Grassmann integral is analytic", read on the
numerator `Y_*^x(A + c_θ; 𝒞(t))` of eq:interacting-terminal-ratio l.18095–18101). PREMISES, named
first (the print's two-field domain, l.10703–10705): the coefficients of the activities `𝓔` are
continuous on their domain `dom`; `t ↦ ∑_X 𝔓(X, ∑_i t_i c_i)` is continuous on the polydisc; at
every real twist `θ`, every `A ∈ S` and every mark `t` of the polydisc the pair
`(H_k^ph A_θ, ∑_i t_i c_i)` lies in `dom` and `F_∞` is invertible at
`H_k^ph A_θ + ∑_i t_i c_i + A_χ`. WEAKER than the print, said first: continuity only (no
analyticity in `t`); the polydisc is the open ball of radius `r` of `σ → ℂ` in the sup norm and
`S` is any set of block fields on which the premises hold, not the print's
`𝔻(t_x^+) × ℝ³ × {A ∈ V_t(T_*^0) : χ_*(A) = 1}` (that the premises hold there is not shown here);
the twist is the real constant connection `θ/(q N)` of the block lattice. Conclusion:
`(t, θ, A) ↦ Y(A_θ; ∑_i t_i c_i)` is continuous on `𝔻(r) × ℝ³ × S`
(`continuousOn_chamberTerminalDensity_comp` along the continuous data). -/
theorem continuousOn_chamberTerminalDensity_twist_sum_mark (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hc : ∀ X S, ContinuousOn
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) dom)
    {σ : Type*} [Fintype σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {r : ℝ}
    (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (h𝔓 : ContinuousOn (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (hdom : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S, ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
      (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * (N : ℝ))),
        fun l ↦ ∑ i, t i * c i l) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) + (fun l ↦ ∑ i, t i * c i l) +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) + (fun l ↦ ∑ i, t i * c i l) +
          chamberSeamField T αχ))).det ≠ 0) :
    ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ x.2.2 l + x.2.1 l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, x.1 i * c i l))
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)) := by
  have hA : Continuous fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.2.2 l + x.2.1 l.dir / (q * (N : ℝ)) :=
    continuous_pi fun l ↦ ((continuous_apply l).comp (continuous_snd.comp continuous_snd)).add
      (((continuous_apply l.dir).comp (continuous_fst.comp continuous_snd)).div_const _)
  have hC : Continuous fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ∑ i, x.1 i * c i l :=
    continuous_pi fun l ↦ continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul continuous_const
  have h𝔓' : ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, x.1 i * c i l)) (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)) :=
    h𝔓.comp' continuous_fst.continuousOn fun x hx ↦ hx.1
  exact continuousOn_chamberTerminalDensity_comp ρ μk L k N hT sc cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 hc
    hA.continuousOn hC.continuousOn h𝔓' fun x hx ↦ hdom x.2.1 x.2.2 hx.2.2 x.1 hx.1

/-- **A logarithm of the terminal ratio chosen field by field is jointly continuous: a REDUCTION**
(QED3.tex 31a47c5 prop:interacting-factor l.18104–18106, proof l.18141–18150: the continuous
logarithm vanishing at zero is unique, so it is the jointly continuous one). PREMISES, named
first: the numerator `(t, θ, A) ↦ Y(A_θ; ∑_i t_i c_i)` is continuous on `𝔻(r) × ℝ³ × S` (the
conclusion of `continuousOn_chamberTerminalDensity_twist_sum_mark`); the zero-mark density
`Y(A_θ; 0)` does not vanish for `A ∈ S` (l.18138–18139); and `G` is a logarithm chosen field by
field: for every real twist `θ` and every `A ∈ S`, `G 0 (θ, A) = 0`, `t ↦ G t (θ, A)` is
continuous on the polydisc and `Y(A_θ; ∑_i t_i c_i) = Y(A_θ; 0) e^{G t (θ, A)}` there (the form
of the conclusion of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`).
WEAKER than the print, said first: the items said first in
`continuousOn_chamberTerminalDensity_twist_sum_mark`; none of the premises is shown here.
Conclusion: `(t, θ, A) ↦ G t (θ, A)` is continuous on `𝔻(r) × ℝ³ × S`
(`Complex.continuousOn_of_exp_eq_div_of_starConvex` on the ball, star convex about `0`). -/
theorem continuousOn_log_chamberTerminalDensity_twist_sum_mark (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {r : ℝ}
    (hr : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (hY : ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ x.2.2 l + x.2.1 l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, x.1 i * c i l))
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)))
    (hy0 : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) ≠ 0)
    {G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
    (hG : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S, G 0 (θ, A) = 0 ∧
      ContinuousOn (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
            (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, t i * c i l) =
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
            (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
            Complex.exp (G t (θ, A))) :
    ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ G x.1 x.2)
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)) := by
  have hU0 : (0 : σ → ℂ) ∈ Metric.ball (0 : σ → ℂ) r := Metric.mem_ball_self hr
  refine Complex.continuousOn_of_exp_eq_div_of_starConvex
    (G := fun x : (σ → ℂ) × (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      G x.1 x.2)
    ((convex_ball (0 : σ → ℂ) r).starConvex hU0) hU0 hY ?_ ?_ ?_ ?_
  · intro x hx
    exact ((hG x.2.1 x.2.2 hx.2.2).2.2 x.1 hx.1).trans_ne
      (mul_ne_zero (hy0 x.2.1 x.2.2 hx.2.2) (Complex.exp_ne_zero _))
  · intro p hp
    exact (hG p.1 p.2 hp.2).2.1
  · intro p hp
    exact (hG p.1 p.2 hp.2).1
  · intro x hx
    exact eq_div_of_mul_eq (hy0 x.2.1 x.2.2 hx.2.2)
      ((mul_comm _ _).trans ((hG x.2.1 x.2.2 hx.2.2).2.2 x.1 hx.1).symm)

/-- **The jointly continuous logarithm of the terminal ratio at several marks: a REDUCTION**
(QED3.tex 31a47c5 prop:interacting-factor l.18101–18106: "It has a unique continuous logarithm
`𝒢(t; θ, A)` that vanishes at zero"; proof l.18141–18150). PREMISES, named first: the numerator
`(t, θ, A) ↦ Y(A_θ; ∑_i t_i c_i)` is continuous on `𝔻(r) × ℝ³ × S` and has no zero there (the
print's "is nonzero, continuous in `(t, θ, A)`", l.18102–18103). WEAKER than the print, said
first: the items said first in `continuousOn_chamberTerminalDensity_twist_sum_mark`; the
analyticity of `𝒢` in `t` is not stated; neither premise is shown here. Conclusion: there is
`G`, continuous in `(t, θ, A)` on `𝔻(r) × ℝ³ × S`, with `G 0 (θ, A) = 0` for all `θ`, `A` and
`e^{G t (θ, A)} = Y(A_θ; ∑_i t_i c_i) / Y(A_θ; 0)` on that set; and for every `θ` and `A ∈ S`,
every function of `t` that is continuous on the polydisc, vanishes at zero and has the same
exponential there equals `t ↦ G t (θ, A)` on the polydisc
(`Complex.exists_continuousOn_exp_eq_div_of_starConvex_prod`; `Complex.eqOn_of_exp_comp_eqOn` on
the connected ball). -/
theorem exists_continuousOn_log_chamberTerminalDensity_twist_sum_mark (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {r : ℝ}
    (hr : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (hY : ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ x.2.2 l + x.2.1 l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, x.1 i * c i l))
      (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)))
    (hne : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S, ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, t i * c i l) ≠ 0) :
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      ContinuousOn (fun x : (σ → ℂ) × (Fin 3 → ℝ) ×
          (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ G x.1 x.2)
        (Metric.ball 0 r ×ˢ (Set.univ ×ˢ S)) ∧
      (∀ θ A, G 0 (θ, A) = 0) ∧
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ S, ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        Complex.exp (G t (θ, A)) =
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, t i * c i l) /
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * (N : ℝ)))
              (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l)) ∧
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ S, ∀ g : (σ → ℂ) → ℂ, ContinuousOn g (Metric.ball 0 r) → g 0 = 0 →
        (∀ t ∈ Metric.ball (0 : σ → ℂ) r, Complex.exp (g t) =
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * (N : ℝ))) (fun l ↦ ∑ i, t i * c i l) /
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * (N : ℝ)))
              (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l)) →
        Set.EqOn g (fun t ↦ G t (θ, A)) (Metric.ball 0 r) := by
  have hU0 : (0 : σ → ℂ) ∈ Metric.ball (0 : σ → ℂ) r := Metric.mem_ball_self hr
  obtain ⟨G, hGc, hG0, hG⟩ := Complex.exists_continuousOn_exp_eq_div_of_starConvex_prod
    ((convex_ball (0 : σ → ℂ) r).starConvex hU0) hU0 hY
    (fun x hx ↦ hne x.2.1 x.2.2 hx.2.2 x.1 hx.1)
  refine ⟨fun t p ↦ G (t, p), hGc, fun θ A ↦ hG0 (θ, A), fun θ A hA t ht ↦
    hG (t, θ, A) (Set.mk_mem_prod ht (Set.mk_mem_prod (Set.mem_univ θ) hA)),
    fun θ A hA g hg hg0 hge ↦ ?_⟩
  have hc' : ContinuousOn (fun t : σ → ℂ ↦ G (t, θ, A)) (Metric.ball 0 r) :=
    hGc.comp' (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ Set.mk_mem_prod ht (Set.mk_mem_prod (Set.mem_univ θ) hA)
  exact Complex.eqOn_of_exp_comp_eqOn (convex_ball (0 : σ → ℂ) r).isPreconnected hg hc'
    (fun t ht ↦ (hge t ht).trans
      (hG (t, θ, A) (Set.mk_mem_prod ht (Set.mk_mem_prod (Set.mem_univ θ) hA))).symm) hU0
    (hg0.trans (hG0 (θ, A)).symm)

end SeveralMarksContinuous

end AbelianGauge
