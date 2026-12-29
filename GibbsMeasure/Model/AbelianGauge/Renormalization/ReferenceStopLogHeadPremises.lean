/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Head premises of the reference-root frame read off the tree representation

QED3.tex 31a47c5: the normalized logarithm `𝒢` of the stop ratio and its tree representation
`𝒢(t) = ∑_X 𝔓_*(X, 𝒞(t)) + W(t) - W(0)` on `|t|_∞ ≤ t_x/2` (proof of
prop:interacting-mixed-logarithm, l.18991–18995), and the one-cell error
`w_c(t) = 𝒢(t e_c) - ℓ_0(t)` with `|w_c| ≤ 3 e_*^{1/4-9ε}` (prop:interacting-one-cell,
eq:interacting-one-cell-error l.18210–18215). The reference-root frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog` takes, among its
analytic head premises, the regularity of `𝒢` (`P2`, `P3`, `P6`), the regularity of the one-cell
error at fields of nonzero directional mean (`hw1`) and the linear one-cell bound `N_hw`
(`|w_c(y)| ≤ (3/8)|y|/t_x` for `|y| ≤ t_2`). This file derives them from the frame's other
premises, at abstract objects (the frame's `G`, `D`, `W`, `ℓ_0`, `g`, the stop density):

* `AbelianGauge.stopLog_regularity_of_eq_add_sub`: `P2`, `P3`, `P6` and `hw1` from the tree
  representation `hrep`, the analyticity of `W` (`hW`), of the polymer sum `D` with `D(0) = 0`
  and of `ℓ_0`.
* `AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog`: `N_hw` from `P2`, `P6`, the stop
  identity `S_hG` along one mark, the one-cell logarithm package (`hgc`, `hge`, `hg0`, `hgM`) at
  zero directional mean and (`hw1`, `hw1M`) at nonzero mean, by the uniqueness of continuous
  logarithms (`Complex.eqOn_of_exp_comp_eqOn`), the maximum modulus principle and the Schwarz
  lemma (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`), under `16 M₁ ≤ 3` and `4 t_2 ≤ t_x`.
* `AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_closedBall`: the one-cell error bound
  `|w_c| ≤ M₁` on the closed disc of radius `t_x/2` at every field where the one-cell logarithm
  package holds, so the premise `hw1M` on the circle of radius `t_x/2` when it holds at every field.

## References

* QED3.tex 31a47c5: l.18210–18215, l.18991–18995.
-/

@[expose] public section

noncomputable section

open Metric Set Function

namespace AbelianGauge

/-- **The regularity head premises of the reference-root frame from the tree representation**
(QED3.tex 31a47c5, proof of prop:interacting-mixed-logarithm l.18991–18995: `𝒢 = ∑_X 𝔓_* + W -
W(0)` on `|t|_∞ ≤ t_x/2`), a THEOREM at abstract objects. For a set `Ω` of fields, functions `G`
(the normalized logarithm), `D` (the polymer sum of the accumulated determinant), `W` (the tree
logarithm) and `ℓ` (the free logarithm), if `G(t, x) = D(t) + W(x, t) - W(x, 0)` for
`|t|_∞ ≤ t_x/2` and `x ∈ Ω` (the frame's `hrep`), `W(x, ·)` is analytic on the polydisc of radius
`t_x` (the frame's `hW`), `D` is analytic on a polydisc of radius `ρ_D > t_x/2` with `D(0) = 0`,
and `ℓ` is analytic on a disc of radius `ρ_ℓ > t_x/2`: then at every `x ∈ Ω`, `G(·, x)` is
differentiable on the open and continuous on the closed polydisc of radius `t_x/2` (the frame's
`P2`, `P3`), `G(0, x) = 0` (`P6`), and the one-cell error `s ↦ G(s e_c, x) - ℓ(s)` is
differentiable on the disc of radius `t_x/2` and continuous on its closure (`hw1`, here at every
`x ∈ Ω`). -/
theorem stopLog_regularity_of_eq_add_sub {σ X : Type*} [Fintype σ] [DecidableEq σ] (Ω : Set X)
    (G : (σ → ℂ) → X → ℂ) (D : (σ → ℂ) → ℂ) (W : X → (σ → ℂ) → ℂ) (ℓ : ℂ → ℂ)
    {tx ρD ρℓ : ℝ} (htx : 0 < tx) (hρD : tx / 2 < ρD) (hρℓ : tx / 2 < ρℓ)
    (hrep : ∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0)
    (hW : ∀ x ∈ Ω, AnalyticOnNhd ℂ (W x) (univ.pi fun _ : σ ↦ ball (0 : ℂ) tx))
    (hD : AnalyticOnNhd ℂ D (univ.pi fun _ : σ ↦ ball (0 : ℂ) ρD)) (hD0 : D 0 = 0)
    (hℓ : AnalyticOnNhd ℂ ℓ (ball (0 : ℂ) ρℓ)) :
    (∀ x ∈ Ω, DifferentiableOn ℂ (fun t ↦ G t x) (univ.pi fun _ : σ ↦ ball (0 : ℂ) (tx / 2))) ∧
    (∀ x ∈ Ω, ContinuousOn (fun t ↦ G t x)
      (univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2))) ∧
    (∀ x ∈ Ω, G 0 x = 0) ∧
    ∀ x ∈ Ω, ∀ c, DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ s) (ball 0 (tx / 2)) := by
  have hr2 : tx / 2 < min tx ρD := lt_min (by linarith) hρD
  have hsub : (univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2)) ⊆
      univ.pi fun _ ↦ ball (0 : ℂ) (min tx ρD) :=
    pi_mono fun _ _ ↦ closedBall_subset_ball hr2
  have hf : ∀ x ∈ Ω, DifferentiableOn ℂ (fun t ↦ D t + W x t - W x 0)
      (univ.pi fun _ : σ ↦ ball (0 : ℂ) (min tx ρD)) := fun x hx ↦
    ((hD.differentiableOn.mono (pi_mono fun _ _ ↦ ball_subset_ball (min_le_right _ _))).add
      ((hW x hx).differentiableOn.mono
        (pi_mono fun _ _ ↦ ball_subset_ball (min_le_left _ _)))).sub_const _
  have heq : ∀ x ∈ Ω, EqOn (fun t ↦ G t x) (fun t ↦ D t + W x t - W x 0)
      (univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2)) := fun x hx t ht ↦
    hrep x hx t fun b ↦ mem_closedBall_zero_iff.1 (mem_univ_pi.1 ht b)
  have hball : (univ.pi fun _ : σ ↦ ball (0 : ℂ) (tx / 2)) ⊆
      univ.pi fun _ ↦ closedBall (0 : ℂ) (tx / 2) :=
    pi_mono fun _ _ ↦ ball_subset_closedBall
  have hsingle : ∀ c, ∀ s ∈ closedBall (0 : ℂ) (tx / 2),
      Pi.single c s ∈ univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2) := fun c s hs ↦
    mem_univ_pi.2 fun b ↦ by
      by_cases hb : b = c
      · subst hb
        simpa using hs
      · rw [Pi.single_eq_of_ne hb, mem_closedBall, dist_self]
        linarith
  refine ⟨fun x hx ↦ ((hf x hx).mono (hball.trans hsub)).congr fun t ht ↦ heq x hx (hball ht),
    fun x hx ↦ ((hf x hx).continuousOn.mono hsub).congr (heq x hx), fun x hx ↦ ?_,
    fun x hx c ↦ ?_⟩
  · rw [hrep x hx 0 fun b ↦ by rw [Pi.zero_apply, norm_zero]; linarith, hD0, zero_add, sub_self]
  · have h0 : (0 : σ → ℂ) ∈ univ.pi fun _ : σ ↦ ball (0 : ℂ) (min tx ρD) :=
      mem_univ_pi.2 fun _ ↦ mem_ball_self ((by linarith : (0 : ℝ) < tx / 2).trans hr2)
    have h1 := (hf x hx).comp_update h0 c
    have hφ : DifferentiableOn ℂ
        (fun s ↦ (D (Pi.single c s) + W x (Pi.single c s) - W x 0) - ℓ s)
        (ball (0 : ℂ) (min (min tx ρD) ρℓ)) :=
      (h1.mono (ball_subset_ball (min_le_left _ _))).sub
        (hℓ.differentiableOn.mono (ball_subset_ball (min_le_right _ _)))
    have hc := hφ.diffContOnCl_ball (closedBall_subset_ball (lt_min hr2 hρℓ))
    have hEq : EqOn (fun s ↦ G (Pi.single c s) x - ℓ s)
        (fun s ↦ (D (Pi.single c s) + W x (Pi.single c s) - W x 0) - ℓ s)
        (closedBall (0 : ℂ) (tx / 2)) := fun s hs ↦
      congrArg (· - ℓ s) (heq x hx (hsingle c s hs))
    have hcl : closure (ball (0 : ℂ) (tx / 2)) = closedBall 0 (tx / 2) :=
      closure_ball 0 (by linarith)
    exact ⟨hc.differentiableOn.congr fun s hs ↦ hEq (ball_subset_closedBall hs),
      hc.continuousOn.congr fun s hs ↦ hEq (hcl ▸ hs)⟩

/-- **Witness at non-constant data** for `stopLog_regularity_of_eq_add_sub`: one mark and one
field, `t_x = ρ_D = ρ_ℓ = 1`, the logarithm `G(t, x) = t`, the polymer sum `D = 0`, the tree
logarithm `W(x, t) = t` and `ℓ(s) = s` meet the representation and the analyticity hypotheses,
and `G` is not constant. -/
theorem stopLog_regularity_of_eq_add_sub_witness :
    (∀ x ∈ (univ : Set Unit), ∀ t : Unit → ℂ, (∀ b, ‖t b‖ ≤ 1 / 2) →
      t () = (fun _ : Unit → ℂ ↦ (0 : ℂ)) t + t () - (0 : Unit → ℂ) ()) ∧
    (∀ x ∈ (univ : Set Unit), AnalyticOnNhd ℂ (fun t : Unit → ℂ ↦ t ())
      (univ.pi fun _ : Unit ↦ ball (0 : ℂ) 1)) ∧
    AnalyticOnNhd ℂ (fun _ : Unit → ℂ ↦ (0 : ℂ)) (univ.pi fun _ : Unit ↦ ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ (fun s : ℂ ↦ s) (ball (0 : ℂ) 1) ∧
    (fun t : Unit → ℂ ↦ t ()) (fun _ ↦ 1) ≠ (fun t : Unit → ℂ ↦ t ()) 0 := by
  refine ⟨fun _ _ t _ ↦ by simp, fun _ _ t _ ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt t,
    analyticOnNhd_const, analyticOnNhd_id, by simp⟩

/-- **The linear one-cell bound `N_hw` of the reference-root frame from the one-cell logarithm**
(QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-error l.18210–18215: the
one-cell error `w_c(t) = 𝒢(t e_c) - ℓ_0(t)` is analytic, vanishes at zero and is bounded by
`M₁ = 3 e_*^{1/4-9ε}`; the Schwarz lemma turns this into the frame's linear bound), a THEOREM at
abstract objects, premises named first: the frame's head premises `P2`, `P6`, the stop identity
along one mark (the frame's `S_hG` at `t = s e_c`, `|s| < t_x`), the one-cell logarithm package
`hgc`, `hge`, `hg0`, `hgM` at the fields of zero directional mean (`dm x`), and `hw1`, `hw1M` at the
others; `ℓ` differentiable on the disc of radius `t_x/2` with `ℓ(0) = 0`; `t_x/2 ≤ t_x^+`
(`t_x^+` the radius of the one-cell disc), `4 t_2 ≤ t_x` and `16 M₁ ≤ 3`.
CONCLUSION: the frame's `N_hw`, `|G(y e_c, x) - ℓ(y)| ≤ (3/8)|y|/t_x` for `|y| ≤ t_2`, at every
`x ∈ Ω`. Proof: at zero mean the two continuous logarithms `G(s e_c, x)` and `g_c(x, s)` of the
ratio agree on the disc of radius `t_x/2` (`Complex.eqOn_of_exp_comp_eqOn`; the stop density at
zero is nonzero since its ratio has a logarithm), so `|w_c| ≤ M₁` there by `hgM`; at nonzero mean
`|w_c| ≤ M₁` on the closed disc by the maximum modulus principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le`); then the Schwarz lemma
(`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) on the disc of radius `t_x/2`. -/
theorem norm_stopLog_single_sub_le_of_oneCellLog {σ X : Type*} [Finite σ] [DecidableEq σ]
    (Ω : Set X) (dm : X → Prop) (G : (σ → ℂ) → X → ℂ) (ℓ : ℂ → ℂ) (g : σ → X → ℂ → ℂ)
    (Y : X → (σ → ℂ) → ℂ) {tx txp t₂ M₁ : ℝ} (htx : 0 < tx) (htxp : tx / 2 ≤ txp)
    (ht₂ : 4 * t₂ ≤ tx) (hM₁ : 16 * M₁ ≤ 3)
    (hℓ : DifferentiableOn ℂ ℓ (ball (0 : ℂ) (tx / 2))) (hℓ0 : ℓ 0 = 0)
    (hP2 : ∀ x ∈ Ω, DifferentiableOn ℂ (fun t ↦ G t x)
      (univ.pi fun _ : σ ↦ ball (0 : ℂ) (tx / 2)))
    (hP6 : ∀ x ∈ Ω, G 0 x = 0)
    (hS : ∀ x ∈ Ω, dm x → ∀ c (s : ℂ), ‖s‖ < tx →
      Y x (Pi.single c s) = Y x 0 * Complex.exp (G (Pi.single c s) x))
    (hgc : ∀ x ∈ Ω, dm x → ∀ c, ContinuousOn (g c x) (ball 0 txp))
    (hge : ∀ x ∈ Ω, dm x → ∀ c,
      EqOn (Complex.exp ∘ g c x) (fun s ↦ Y x (Pi.single c s) / Y x 0) (ball 0 txp))
    (hg0 : ∀ x ∈ Ω, dm x → ∀ c, g c x 0 = 0)
    (hgM : ∀ x ∈ Ω, dm x → ∀ c, ∀ s ∈ ball (0 : ℂ) txp, ‖g c x s - ℓ s‖ ≤ M₁)
    (hw1 : ∀ x ∈ Ω, ¬dm x → ∀ c,
      DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ s) (ball 0 (tx / 2)))
    (hw1M : ∀ x ∈ Ω, ¬dm x → ∀ c, ∀ z ∈ sphere (0 : ℂ) (tx / 2),
      ‖G (Pi.single c z) x - ℓ z‖ ≤ M₁) :
    ∀ x ∈ Ω, ∀ c, ∀ y : ℂ, ‖y‖ ≤ t₂ → ‖G (Pi.single c y) x - ℓ y‖ ≤ 3 / 8 * ‖y‖ / tx := by
  intro x hx c y hy
  have := Fintype.ofFinite σ
  have htx2 : 0 < tx / 2 := half_pos htx
  have hmem : ∀ s ∈ ball (0 : ℂ) (tx / 2),
      Pi.single c s ∈ univ.pi fun _ : σ ↦ ball (0 : ℂ) (tx / 2) := fun s hs ↦
    mem_univ_pi.2 fun b ↦ by
      by_cases hb : b = c
      · subst hb
        simpa using hs
      · rw [Pi.single_eq_of_ne hb]
        exact mem_ball_self htx2
  have h1 : DifferentiableOn ℂ (fun s ↦ G (Pi.single c s) x) (ball 0 (tx / 2)) :=
    (hP2 x hx).comp (fun s _ ↦ (hasFDerivAt_single (𝕜 := ℂ) (E := fun _ : σ ↦ ℂ) (i := c)
      s).differentiableAt.differentiableWithinAt) hmem
  have hdiff : DifferentiableOn ℂ (fun s ↦ G (Pi.single c s) x - ℓ s) (ball 0 (tx / 2)) :=
    h1.sub hℓ
  have hw0 : G (Pi.single c 0) x - ℓ 0 = 0 := by rw [Pi.single_zero, hP6 x hx, hℓ0, sub_zero]
  have hbound : ∀ s ∈ ball (0 : ℂ) (tx / 2), ‖G (Pi.single c s) x - ℓ s‖ ≤ M₁ := by
    by_cases hd : dm x
    · have hsub : ball (0 : ℂ) (tx / 2) ⊆ ball 0 txp := ball_subset_ball htxp
      have hY0 : Y x 0 ≠ 0 := by
        intro h0
        have h := hge x hx hd c (mem_ball_self (htx2.trans_le htxp))
        simp only [Function.comp_apply, Pi.single_zero, h0, div_zero] at h
        exact Complex.exp_ne_zero _ h
      have heq : EqOn (fun s ↦ G (Pi.single c s) x) (g c x) (ball 0 (tx / 2)) :=
        Complex.eqOn_of_exp_comp_eqOn (convex_ball (0 : ℂ) (tx / 2)).isPreconnected
          h1.continuousOn ((hgc x hx hd c).mono hsub) (fun s hs ↦ by
            have h2 := hge x hx hd c (hsub hs)
            have h3 := hS x hx hd c s (by have := mem_ball_zero_iff.1 hs; linarith)
            simp only [Function.comp_apply] at h2 ⊢
            rw [h2, h3, mul_div_cancel_left₀ _ hY0])
          (mem_ball_self htx2) (by
            show G (Pi.single c 0) x = g c x 0
            rw [Pi.single_zero, hP6 x hx, hg0 x hx hd c])
      intro s hs
      have hs' : G (Pi.single c s) x = g c x s := heq hs
      rw [hs']
      exact hgM x hx hd c s (hsub hs)
    · intro s hs
      have hfr : frontier (ball (0 : ℂ) (tx / 2)) = sphere 0 (tx / 2) :=
        frontier_ball 0 htx2.ne'
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hw1 x hx hd c)
        (fun z hz ↦ hw1M x hx hd c z (by rwa [hfr] at hz)) (subset_closure hs)
  have hy2 : y ∈ ball (0 : ℂ) (tx / 2) := mem_ball_zero_iff.2 (by linarith)
  have hmaps : MapsTo (fun s ↦ G (Pi.single c s) x - ℓ s) (ball 0 (tx / 2))
      (closedBall ((fun s ↦ G (Pi.single c s) x - ℓ s) 0) M₁) := fun s hs ↦ by
    change dist (G (Pi.single c s) x - ℓ s) (G (Pi.single c 0) x - ℓ 0) ≤ M₁
    rw [hw0, dist_zero_right]
    exact hbound s hs
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hy2
  simp only [hw0, dist_zero_right] at hsch
  have hM : M₁ / (tx / 2) * ‖y‖ = 2 * M₁ * (‖y‖ / tx) := by
    rw [div_div_eq_mul_div]
    ring
  have hR : 3 / 8 * ‖y‖ / tx = 3 / 8 * (‖y‖ / tx) := by ring
  rw [hR]
  calc ‖G (Pi.single c y) x - ℓ y‖ ≤ M₁ / (tx / 2) * ‖y‖ := hsch
    _ = 2 * M₁ * (‖y‖ / tx) := hM
    _ ≤ 3 / 8 * (‖y‖ / tx) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) htx.le)

/-- **Witness at non-constant data** for `norm_stopLog_single_sub_le_of_oneCellLog`: one mark and
one field of zero mean, `t_x = t_x^+ = 1`, `t_2 = 1/4`, `M₁ = 1/8`, the logarithm
`G(t, x) = t/8`, the free logarithm `ℓ = 0`, the one-cell logarithm `g(s) = s/8` and the density
`Y(x, t) = e^{t/8}` meet the stop identity, the one-cell package and the regularity hypotheses,
and `G` is not constant. -/
theorem norm_stopLog_single_sub_le_of_oneCellLog_witness :
    (∀ x ∈ (univ : Set Unit), DifferentiableOn ℂ (fun t : Unit → ℂ ↦ t () / 8)
      (univ.pi fun _ : Unit ↦ ball (0 : ℂ) (1 / 2))) ∧
    (∀ x ∈ (univ : Set Unit), True → ∀ c (s : ℂ), ‖s‖ < 1 →
      Complex.exp ((Pi.single c s : Unit → ℂ) () / 8) =
        Complex.exp ((0 : Unit → ℂ) () / 8) * Complex.exp ((Pi.single c s : Unit → ℂ) () / 8)) ∧
    (∀ x ∈ (univ : Set Unit), True → ∀ c : Unit,
      EqOn (Complex.exp ∘ fun s : ℂ ↦ s / 8)
        (fun s ↦ Complex.exp ((Pi.single c s : Unit → ℂ) () / 8) /
          Complex.exp ((0 : Unit → ℂ) () / 8)) (ball 0 1)) ∧
    (∀ x ∈ (univ : Set Unit), True → ∀ _ : Unit, ∀ s ∈ ball (0 : ℂ) 1,
      ‖s / 8 - (fun _ : ℂ ↦ (0 : ℂ)) s‖ ≤ 1 / 8) ∧
    (fun t : Unit → ℂ ↦ t () / 8) (fun _ ↦ 1) ≠ (fun t : Unit → ℂ ↦ t () / 8) 0 := by
  refine ⟨fun _ _ ↦ (by fun_prop : Differentiable ℂ fun t : Unit → ℂ ↦ t () / 8).differentiableOn,
    fun _ _ _ c s _ ↦ by cases c; simp,
    fun _ _ _ c s _ ↦ by cases c; simp, fun _ _ _ _ s hs ↦ ?_, by norm_num⟩
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [sub_zero, norm_div, h8]
  have := mem_ball_zero_iff.1 hs
  linarith

/-- **The one-cell error on the closed disc of radius `t_x/2` from the one-cell logarithm**
(QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-error l.18210–18215), a
THEOREM at abstract objects. For a set `Ω` of fields, if `G(·, x)` is continuous on the closed
polydisc of radius `t_x/2` with `G(0, x) = 0` (the frame's `P3`, `P6`), the stop identity
`Y(x, s e_c) = Y(x, 0) e^{G(s e_c, x)}` holds for `|s| < t_x` (the frame's `S_hG` along one mark),
and the one-cell logarithm `g_c(x, ·)` is continuous on the disc of radius `t_x^+ > t_x/2` with
`e^{g_c(x, ·)} = Y(x, · e_c)/Y(x, 0)` there, `g_c(x, 0) = 0` and `|g_c(x, s) - ℓ(s)| ≤ M₁` (the
frame's `hgc`, `hge`, `hg0`, `hgM`, here at every `x ∈ Ω`), then `|G(s e_c, x) - ℓ(s)| ≤ M₁` on
the closed disc of radius `t_x/2`. On its boundary circle this is the frame's premise `hw1M`.
Proof: `G(· e_c, x) = g_c(x, ·)` on the closed disc, by the uniqueness of continuous logarithms
(`Complex.eqOn_of_exp_comp_eqOn`). Witness:
`norm_stopLog_single_sub_le_of_oneCellLog_closedBall_witness`. -/
theorem norm_stopLog_single_sub_le_of_oneCellLog_closedBall {σ X : Type*} [Finite σ]
    [DecidableEq σ] (Ω : Set X) (G : (σ → ℂ) → X → ℂ) (ℓ : ℂ → ℂ) (g : σ → X → ℂ → ℂ)
    (Y : X → (σ → ℂ) → ℂ) {tx txp M₁ : ℝ} (htx : 0 < tx) (htxp : tx / 2 < txp)
    (hP3 : ∀ x ∈ Ω, ContinuousOn (fun t ↦ G t x)
      (univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2)))
    (hP6 : ∀ x ∈ Ω, G 0 x = 0)
    (hS : ∀ x ∈ Ω, ∀ c (s : ℂ), ‖s‖ < tx →
      Y x (Pi.single c s) = Y x 0 * Complex.exp (G (Pi.single c s) x))
    (hgc : ∀ x ∈ Ω, ∀ c, ContinuousOn (g c x) (ball 0 txp))
    (hge : ∀ x ∈ Ω, ∀ c,
      EqOn (Complex.exp ∘ g c x) (fun s ↦ Y x (Pi.single c s) / Y x 0) (ball 0 txp))
    (hg0 : ∀ x ∈ Ω, ∀ c, g c x 0 = 0)
    (hgM : ∀ x ∈ Ω, ∀ c, ∀ s ∈ ball (0 : ℂ) txp, ‖g c x s - ℓ s‖ ≤ M₁) :
    ∀ x ∈ Ω, ∀ c, ∀ z ∈ closedBall (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ z‖ ≤ M₁ := by
  intro x hx c z hz
  have htx2 : 0 < tx / 2 := half_pos htx
  have hsub : closedBall (0 : ℂ) (tx / 2) ⊆ ball 0 txp := closedBall_subset_ball htxp
  have hmem : MapsTo (fun s : ℂ ↦ (Pi.single c s : σ → ℂ)) (closedBall (0 : ℂ) (tx / 2))
      (univ.pi fun _ : σ ↦ closedBall (0 : ℂ) (tx / 2)) := fun s hs ↦
    mem_univ_pi.2 fun b ↦ by
      by_cases hb : b = c
      · subst hb
        simpa using hs
      · change (Pi.single c s : σ → ℂ) b ∈ closedBall (0 : ℂ) (tx / 2)
        rw [Pi.single_eq_of_ne hb]
        exact mem_closedBall_self htx2.le
  have h1 : ContinuousOn (fun s ↦ G (Pi.single c s) x) (closedBall 0 (tx / 2)) :=
    (hP3 x hx).comp (fun s _ ↦ (hasFDerivAt_single (𝕜 := ℂ) (E := fun _ : σ ↦ ℂ) (i := c)
      s).continuousAt.continuousWithinAt) hmem
  have hY0 : Y x 0 ≠ 0 := by
    intro h0
    have h := hge x hx c (mem_ball_self (htx2.trans htxp))
    simp only [Function.comp_apply, Pi.single_zero, h0, div_zero] at h
    exact Complex.exp_ne_zero _ h
  have heq : EqOn (fun s ↦ G (Pi.single c s) x) (g c x) (closedBall 0 (tx / 2)) :=
    Complex.eqOn_of_exp_comp_eqOn (convex_closedBall (0 : ℂ) (tx / 2)).isPreconnected
      h1 ((hgc x hx c).mono hsub) (fun s hs ↦ by
        have h2 := hge x hx c (hsub hs)
        have h3 := hS x hx c s (by have := mem_closedBall_zero_iff.1 hs; linarith)
        simp only [Function.comp_apply] at h2 ⊢
        rw [h2, h3, mul_div_cancel_left₀ _ hY0])
      (mem_closedBall_self htx2.le) (by
        show G (Pi.single c 0) x = g c x 0
        rw [Pi.single_zero, hP6 x hx, hg0 x hx c])
  have hz' : G (Pi.single c z) x = g c x z := heq hz
  rw [hz']
  exact hgM x hx c z (hsub hz)

/-- **Witness at non-constant data** for `norm_stopLog_single_sub_le_of_oneCellLog_closedBall`:
one mark and one field, `G(t) = t/8`, `Y(t) = e^{t/8}`, `g(s) = s/8`, `ℓ = 0`, `t_x = 1`,
`t_x^+ = 1`, `M₁ = 1/8`: the continuity, the stop identity, the exponential identity and the bound
of the one-cell logarithm hold together, and `G` is not constant. -/
theorem norm_stopLog_single_sub_le_of_oneCellLog_closedBall_witness :
    (∀ x ∈ (univ : Set Unit), ContinuousOn (fun t : Unit → ℂ ↦ t () / 8)
      (univ.pi fun _ : Unit ↦ closedBall (0 : ℂ) (1 / 2))) ∧
    (∀ x ∈ (univ : Set Unit), ∀ c (s : ℂ), ‖s‖ < 1 →
      Complex.exp ((Pi.single c s : Unit → ℂ) () / 8) =
        Complex.exp ((0 : Unit → ℂ) () / 8) * Complex.exp ((Pi.single c s : Unit → ℂ) () / 8)) ∧
    (∀ x ∈ (univ : Set Unit), ∀ c : Unit,
      EqOn (Complex.exp ∘ fun s : ℂ ↦ s / 8)
        (fun s ↦ Complex.exp ((Pi.single c s : Unit → ℂ) () / 8) /
          Complex.exp ((0 : Unit → ℂ) () / 8)) (ball 0 1)) ∧
    (∀ x ∈ (univ : Set Unit), ∀ _ : Unit, ∀ s ∈ ball (0 : ℂ) 1,
      ‖s / 8 - (fun _ : ℂ ↦ (0 : ℂ)) s‖ ≤ 1 / 8) ∧
    (1 : ℝ) / 2 < 1 ∧
    (fun t : Unit → ℂ ↦ t () / 8) (fun _ ↦ 1) ≠ (fun t : Unit → ℂ ↦ t () / 8) 0 := by
  refine ⟨fun _ _ ↦ (by fun_prop : Continuous fun t : Unit → ℂ ↦ t () / 8).continuousOn,
    fun _ _ c s _ ↦ by cases c; simp, fun _ _ c s _ ↦ by cases c; simp, fun _ _ _ s hs ↦ ?_,
    by norm_num, by norm_num⟩
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [sub_zero, norm_div, h8]
  have := mem_ball_zero_iff.1 hs
  linarith

end AbelianGauge

/-- info: 'AbelianGauge.stopLog_regularity_of_eq_add_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLog_regularity_of_eq_add_sub

/-- info: 'AbelianGauge.stopLog_regularity_of_eq_add_sub_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLog_regularity_of_eq_add_sub_witness

/-- info: 'AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog

/-- info: 'AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_witness

/-- info: 'AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_closedBall

/-- info: 'AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_closedBall_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_stopLog_single_sub_le_of_oneCellLog_closedBall_witness
