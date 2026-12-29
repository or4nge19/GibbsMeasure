/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDeriv
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit

/-!
# Analyticity of the connected tree series

For a family `V s` of elements without constant coefficient whose coefficients in the monomial
basis are analytic on an open set `U`, with `α ρ(V s; w_δ) ≤ 1/2` at every point of `U`, the
connected tree series `W(s) = ∑_{n ≥ 1} T_n(V s, …, V s) / n!` is analytic on `U`
(`ExteriorAlgebra.analyticOnNhd_tsum_connectedTree`): near each point its terms are dominated by
`(N(V t; 1) + 1) 2^{-n}` through the tree bound with one marked element, and a dominated series
of analytic functions is analytic. For marks `s : σ → ℂ`,
`ExteriorAlgebra.analyticOnNhd_of_sub_eq_tsum_connectedTree` gives the analyticity of `W` on the
open polydisc of radius `t_x` when `W - V₀` is the tree series there and `V₀` is analytic there.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).
-/

@[expose] public section

open Finset Filter Topology

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H]

open scoped Matrix.Norms.L2Operator in
/-- **The connected tree series is analytic.** Let the coefficients `s ↦ (V s)_S` be analytic on
the open set `U`, `(V s)_∅ = 0` on `U`, `‖G‖ ≤ γ²` (`L²` operator norm), `γ, α ≥ 0`, an edge
weight `E ≥ 1` with `∑_z ‖G x z‖ E x z ≤ α` and `∑_x ‖G x z‖ E x z ≤ α`, a weight `w_δ ≥ 1` on
the sets of generators, and bounds `M_V p` of `∑_{S ∋ u, #S = p} ‖(V s)_S‖ w_δ(S)` for every
generator `u`, at every `s ∈ U`, with `α ρ(V s; w_δ) ≤ 1/2`,
`ρ(V s; w_δ) = ∑_p (1 + γ)^p M_V(s) p`.
Then `W(s) = ∑_{n ≥ 0} T_{n+1}(V s, …, V s) / (n + 1)!` is analytic on `U`. -/
theorem analyticOnNhd_tsum_connectedTree (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {V : H → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {U : Set H} (hU : IsOpen U)
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) U)
    (hV0 : ∀ s ∈ U, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ)
    (hE1 : ∀ x z, 1 ≤ E x z) (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : H → ℕ → ℝ)
    (hMV0 : ∀ s k, 0 ≤ MV s k)
    (hMV : ∀ s ∈ U, ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ * wδ S ≤ MV s k)
    (hsmall : ∀ s ∈ U,
      α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2) :
    AnalyticOnNhd ℂ (fun s ↦ ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
      ((n + 1).factorial : ℂ)) U := by
  intro t ht
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, N0 = ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V t) S‖ := ⟨_, rfl⟩
  have htend : Tendsto (fun s ↦ ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖) (𝓝 t) (𝓝 N0) := by
    rw [hN0]
    exact tendsto_finsetSum _ fun S _ ↦ ((hV S t ht).continuousAt.norm.tendsto).const_mul _
  have hev : ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ < N0 + 1 :=
    Filter.Eventually.and (hU.mem_nhds ht) (htend.eventually (eventually_lt_nhds (lt_add_one N0)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsubU : Metric.ball t r ⊆ U := fun s hs ↦ (hball s hs).1
  have hγ0 : (0 : ℝ) ≤ 1 + γ := by linarith
  have hterm : ∀ n, ∀ s ∈ Metric.ball t r,
      ‖((n + 1).factorial : ℂ)⁻¹ • connectedTree G (e (n + 1)) (fun _ ↦ V s)‖ ≤
        (N0 + 1) * (1 / 2) ^ n := by
    intro n s hs
    have hsU := hsubU hs
    have hρ0 : 0 ≤ ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q :=
      sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hMV0 s q)
    have hx0 : 0 ≤ α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q :=
      mul_nonneg hα hρ0
    have hNs := (hball s hs).2
    have hNs0 : 0 ≤ ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ :=
      sum_nonneg fun S _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _))
        (norm_nonneg _)
    have hupd : Function.update (fun _ : Fin (n + 1) ↦ V s) 0 (V s) = fun _ ↦ V s :=
      Function.update_eq_self 0 _
    have h := norm_connectedTree_update_le G (e (n + 1)) 0 (V s) (V s) hγ hα hG E hE1 hrow hcol
      wδ hwδ1 (MV s) (hMV0 s) (hMV s hsU) (hV0 s hsU)
    rw [hupd, Nat.add_sub_cancel] at h
    have hnat : (n + 1 - 2).factorial ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    have hc : ((n + 1).factorial : ℝ)⁻¹ * ((n + 1 - 2).factorial : ℝ) ≤ 1 :=
      inv_mul_le_one_of_le₀ (by exact_mod_cast hnat) (Nat.cast_nonneg _)
    have hpow := pow_le_pow_left₀ hx0 (hsmall s hsU) n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc ((n + 1).factorial : ℝ)⁻¹ * ‖connectedTree G (e (n + 1)) (fun _ ↦ V s)‖
        ≤ ((n + 1).factorial : ℝ)⁻¹ * (((n + 1 - 2).factorial : ℝ) * α ^ n *
            ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
              ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖) *
            (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q) ^ n)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = ((n + 1).factorial : ℝ)⁻¹ * ((n + 1 - 2).factorial : ℝ) *
            ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
              ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖) *
            (α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q) ^ n) := by
              ring
      _ ≤ 1 * ((N0 + 1) * (1 / 2) ^ n) :=
          mul_le_mul hc (mul_le_mul hNs.le hpow (pow_nonneg hx0 n) (by linarith))
            (mul_nonneg hNs0 (pow_nonneg hx0 n)) zero_le_one
      _ = (N0 + 1) * (1 / 2) ^ n := one_mul _
  have hbsum : Summable fun n : ℕ ↦ (N0 + 1) * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  have hfan : ∀ n, AnalyticOnNhd ℂ (fun s ↦ ((n + 1).factorial : ℂ)⁻¹ •
      connectedTree G (e (n + 1)) fun _ ↦ V s) (Metric.ball t r) :=
    fun n s hs ↦ (analyticOnNhd_connectedTree_comp G (e (n + 1)) hV s (hsubU hs)).fun_const_smul
  have hW : (fun s ↦ ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
      ((n + 1).factorial : ℂ)) = fun s ↦ ∑' n, ((n + 1).factorial : ℂ)⁻¹ •
        connectedTree G (e (n + 1)) fun _ ↦ V s :=
    funext fun s ↦ tsum_congr fun n ↦ by rw [smul_eq_mul, div_eq_inv_mul]
  rw [hW]
  exact analyticOnNhd_tsum_of_summable Metric.isOpen_ball hfan hbsum hterm t
    (Metric.mem_ball_self hr)

open scoped Matrix.Norms.L2Operator in
/-- **Analyticity of `W` on the polydisc**, a REDUCTION. PREMISES, named first: `W - V₀` is the
connected tree series `∑_{n ≥ 0} T_{n+1}(V s, …, V s) / (n + 1)!` on the open polydisc
`|s|_∞ < t_x` (`hWV`), and `V₀` is analytic there (`hV₀`); with the hypotheses of
`analyticOnNhd_tsum_connectedTree` on that polydisc (the edge weight `e^{ϑ₀ d}`), in the form of
the premises of `norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree`. Conclusion: `W` is
analytic on the open polydisc `|s|_∞ < t_x`. -/
theorem analyticOnNhd_of_sub_eq_tsum_connectedTree (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {σ : Type*} [Fintype σ]
    {V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {W V₀ : (σ → ℂ) → ℂ} {tx : ℝ}
    (hWV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, W s - V₀ s =
      ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) / ((n + 1).factorial : ℂ))
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV0 : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) {ϑ₀ : ℝ} (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : (σ → ℂ) → ℕ → ℝ)
    (hMV0 : ∀ s k, 0 ≤ MV s k)
    (hMV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, ∀ u k,
      ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ * wδ S ≤ MV s k)
    (hsmall : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2) :
    AnalyticOnNhd ℂ W (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) := by
  have hUo : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hser := analyticOnNhd_tsum_connectedTree G e hUo hV hV0 hγ hα hG
    (fun x z ↦ Real.exp (ϑ₀ * d x z)) (fun x z ↦ Real.one_le_exp (mul_nonneg hϑ₀ (hd0 x z)))
    hrow hcol wδ hwδ1 MV hMV0 hMV hsmall
  refine (hser.add hV₀).congr hUo fun s hs ↦ ?_
  simp only [Pi.add_apply]
  rw [← hWV s hs, sub_add_cancel]

end ExteriorAlgebra

/-- info:
'ExteriorAlgebra.analyticOnNhd_tsum_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.analyticOnNhd_tsum_connectedTree

/-- info:
'ExteriorAlgebra.analyticOnNhd_of_sub_eq_tsum_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.analyticOnNhd_of_sub_eq_tsum_connectedTree
