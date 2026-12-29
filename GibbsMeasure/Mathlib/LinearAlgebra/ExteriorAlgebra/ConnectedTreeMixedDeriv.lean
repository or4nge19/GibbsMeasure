/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedSeries
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeDiagonalDeriv
public import GibbsMeasure.Mathlib.Analysis.Analytic.TsumIteratedFDeriv

/-!
# The mixed second derivative of the connected tree series

For a family `V s` of elements without constant coefficient whose coefficients in the monomial
basis are analytic on an open set `U`, with `α ρ(V s; w_δ) ≤ 1/2` at every point of `U`, the
connected tree series `W(s) = ∑_{n ≥ 1} T_n(V s, …, V s) / n!` is differentiated term by term, and
its second derivative along `[y, y']` at `t ∈ U` obeys
`|D²W(t)[y, y']| ≤ 2 N(D²V(t)[y, y']; 1) + 2 α N(DV(t) y; w_P) ρ(DV(t) y'; w_{P'}) e^{-ϑ₀ D}`
(`ExteriorAlgebra.norm_iteratedFDeriv_two_tsum_connectedTree_le`): the terms of the series are
dominated near `t` by `N(V t; 1) + 1` times `2^{-n}`, the second derivative of each term is the
sum of the terms with one or two marked elements, and their partial sums are bounded by
`ExteriorAlgebra.sum_range_inv_factorial_mul_norm_connectedTree_mixed_le`. The norms are the
weighted coefficient sums of that bound. For marks `t : σ → ℂ` and the directions of two
different marks `c ≠ c'`, `ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree`
states the bound for `W - V₀` on the closed polydisc `|t|_∞ ≤ t_x / 2` when `W - V₀` is the tree
series on the open polydisc of radius `t_x`.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).
-/

@[expose] public section

open Finset Function Filter Topology

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H]

open scoped Matrix.Norms.L2Operator in
/-- **The mixed second derivative of the connected tree series.** Let the coefficients
`s ↦ (V s)_S` be analytic on the open set `U`, `(V s)_∅ = 0` on `U`, and let the hypotheses of
`sum_range_inv_factorial_mul_norm_connectedTree_mixed_le` hold, the bounds `M_V s` of `V s`
at every `s ∈ U` with `α ρ(V s; w_δ) ≤ 1/2`, `ρ(V s; w_δ) = ∑_p (1 + γ)^p M_V s p`, and the bounds
`M_C` for the coefficients `D(V_S)(t) y'`. Then, at `t ∈ U`, the second derivative of
`W(s) = ∑_{n ≥ 0} T_{n+1}(V s, …, V s) / (n + 1)!` along `[y, y']` satisfies
`|D²W(t)[y, y']| ≤ 2 N(A; 1) + 2 α N(B; w_P) ρ(C; w_{P'}) e^{-ϑ₀ D}` with
`A_S = D²(V_S)(t)[y, y']`, `B_S = D(V_S)(t) y`, `ρ(C; w_{P'}) = ∑_p (1 + γ)^p M_C p`. -/
theorem norm_iteratedFDeriv_two_tsum_connectedTree_le (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {V : H → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {U : Set H} (hU : IsOpen U)
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) U)
    (hV0 : ∀ s ∈ U, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {ϑ₀ : ℝ} (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (dP dP' : X → ℝ) (D : ℝ) (hD : ∀ x x', D ≤ dP x + d x x' + dP' x')
    (wP wP' wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwP0 : ∀ S, 0 ≤ wP S) (hwP'0 : ∀ S, 0 ≤ wP' S)
    (hwδ1 : ∀ S, 1 ≤ wδ S) (hwP : ∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP (ofLex q).1) ≤ wP S)
    (hwP' : ∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP' (ofLex q).1) ≤ wP' S)
    (hwδ : ∀ S, ∀ q ∈ S, ∀ q' ∈ S, Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ wδ S)
    (MV : H → ℕ → ℝ)
    (hMV0 : ∀ s k, 0 ≤ MV s k)
    (hMV : ∀ s ∈ U, ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ * wδ S ≤ MV s k)
    (hsmall : ∀ s ∈ U,
      α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2)
    {t : H} (ht : t ∈ U) (y y' : H) (MC : ℕ → ℝ) (hMC0 : ∀ k, 0 ≤ MC k)
    (hMC : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y'‖ *
        wP' S ≤ MC k) :
    ‖iteratedFDeriv ℂ 2 (fun s ↦ ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
        ((n + 1).factorial : ℂ)) t ![y, y']‖ ≤
      2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S * ‖iteratedFDeriv ℂ 2
          (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t ![y, y']‖ +
        2 * α * (∑ S, (#S : ℝ) * (1 + γ) ^ #S * (‖fderiv ℂ
            (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y‖ * wP S)) *
          (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
            Real.exp (-(ϑ₀ * D)) := by
  obtain ⟨A, hA⟩ : ∃ A : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ S,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S = iteratedFDeriv ℂ 2
        (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t ![y, y'] :=
    ⟨(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm fun S ↦ iteratedFDeriv ℂ 2
        (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t ![y, y'],
      fun S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨B, hB⟩ : ∃ B : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ S,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S =
        fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y :=
    ⟨(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm fun S ↦
        fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y,
      fun S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨C, hC⟩ : ∃ C : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ S,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr C S =
        fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y' :=
    ⟨(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm fun S ↦
        fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y',
      fun S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  -- the terms are dominated near `t`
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
    have h := norm_connectedTree_update_le G (e (n + 1)) 0 (V s) (V s) hγ hα hG
      (fun x z ↦ Real.exp (ϑ₀ * d x z)) (fun x z ↦ Real.one_le_exp (mul_nonneg hϑ₀ (hd0 x z)))
      hrow hcol wδ hwδ1 (MV s) (hMV0 s) (hMV s hsU) (hV0 s hsU)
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
  have hTan : ∀ n, AnalyticOnNhd ℂ (fun s ↦ connectedTree G (e (n + 1)) fun _ ↦ V s) U :=
    fun n ↦ analyticOnNhd_connectedTree_comp G (e (n + 1)) hV
  have hfan : ∀ n, AnalyticOnNhd ℂ (fun s ↦ ((n + 1).factorial : ℂ)⁻¹ •
      connectedTree G (e (n + 1)) fun _ ↦ V s) (Metric.ball t r) :=
    fun n s hs ↦ (hTan n s (hsubU hs)).fun_const_smul
  -- term-by-term differentiation at `t`
  have hW : (fun s ↦ ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
      ((n + 1).factorial : ℂ)) = fun s ↦ ∑' n, ((n + 1).factorial : ℂ)⁻¹ •
        connectedTree G (e (n + 1)) fun _ ↦ V s :=
    funext fun s ↦ tsum_congr fun n ↦ by rw [smul_eq_mul, div_eq_inv_mul]
  have hs := (hasSum_iteratedFDeriv_of_analyticOnNhd Metric.isOpen_ball hfan hbsum hterm 2
    (Metric.mem_ball_self hr)).mapL
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 ↦ H) ℂ ![y, y'])
  simp only [ContinuousMultilinearMap.apply_apply] at hs
  rw [hW, ← hs.tsum_eq]
  -- the second derivative of each term
  have hV2 : ∀ S, ContDiffAt ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t :=
    fun S ↦ (hV S t ht).contDiffAt
  have hnorm : ∀ n, ‖iteratedFDeriv ℂ 2 (fun s ↦ ((n + 1).factorial : ℂ)⁻¹ •
      connectedTree G (e (n + 1)) fun _ ↦ V s) t ![y, y']‖ ≤ ((n + 1).factorial : ℝ)⁻¹ *
        (∑ i : Fin (n + 1), ‖connectedTree G (e (n + 1)) (update (fun _ ↦ V t) i A)‖ +
          ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i,
            ‖connectedTree G (e (n + 1)) (update (update (fun _ ↦ V t) j C) i B)‖) := by
    intro n
    rw [iteratedFDeriv_const_smul_apply' ((hTan n t ht).contDiffAt), _root_.smul_apply,
      iteratedFDeriv_two_connectedTree_apply G (e (n + 1)) hV2 y y' A B C hA hB hC, norm_smul,
      norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _)
      ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ norm_sum_le _ _))))
      (inv_nonneg.2 (Nat.cast_nonneg _))
  -- the partial sums
  have hA0 : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A ∅ = 0 := by
    rw [hA ∅]
    have h0 : (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hV0 s hs
    rw [(h0.iteratedFDeriv ℂ 2).eq_of_nhds]
    simp
  have hMC' : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr C S‖ * wP' S ≤ MC k := fun u k ↦ by
    simpa only [hC] using hMC u k
  have hpart : ∀ K, ∑ n ∈ range K, ‖iteratedFDeriv ℂ 2 (fun s ↦ ((n + 1).factorial : ℂ)⁻¹ •
      connectedTree G (e (n + 1)) fun _ ↦ V s) t ![y, y']‖ ≤
      2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S * ‖iteratedFDeriv ℂ 2
          (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t ![y, y']‖ +
        2 * α * (∑ S, (#S : ℝ) * (1 + γ) ^ #S * (‖fderiv ℂ
            (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t y‖ * wP S)) *
          (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
            Real.exp (-(ϑ₀ * D)) := by
    intro K
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n ↦ (n.factorial : ℝ)⁻¹ *
        (∑ i : Fin n, ‖connectedTree G (e n) (update (fun _ ↦ V t) i A)‖ +
          ∑ i : Fin n, ∑ j ∈ univ.erase i,
            ‖connectedTree G (e n) (update (update (fun _ ↦ V t) j C) i B)‖) := ⟨_, rfl⟩
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by
      rw [hg]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (add_nonneg
        (sum_nonneg fun i _ ↦ norm_nonneg _)
        (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ norm_nonneg _))
    have h10 := sum_range_inv_factorial_mul_norm_connectedTree_mixed_le G e A B C (V t) hγ hα hG
      d hd0 hds hdt hϑ₀ hrow hcol dP dP' D hD wP wP' wδ hwP0 hwP'0 hwδ1 hwP hwP' hwδ MC (MV t)
      hMC0 (hMV0 t) hMC' (hMV t ht) hA0 (hsmall t ht) (K + 1)
    simp only [hA, hB] at h10
    calc ∑ n ∈ range K, ‖iteratedFDeriv ℂ 2 (fun s ↦ ((n + 1).factorial : ℂ)⁻¹ •
          connectedTree G (e (n + 1)) fun _ ↦ V s) t ![y, y']‖
        ≤ ∑ n ∈ range K, g (n + 1) := sum_le_sum fun n _ ↦ by
          rw [hg]
          exact hnorm n
      _ ≤ ∑ n ∈ range (K + 1), g n := by
          rw [sum_range_succ']
          exact le_add_of_nonneg_right (hg0 0)
      _ ≤ _ := by
          rw [hg]
          exact h10
  exact (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun n ↦ norm_nonneg _) hpart)).trans
    (Real.tsum_le_of_sum_range_le (fun n ↦ norm_nonneg _) hpart)

open scoped Matrix.Norms.L2Operator in
/-- **The mixed second derivative at two marks**, a REDUCTION. PREMISES, named first: `W - V₀` is
the connected tree series `∑_{n ≥ 0} T_{n+1}(V s, …, V s) / (n + 1)!` on the open polydisc
`|s|_∞ < t_x` (`hWV`), the coefficients of `V` are analytic there and `V` has no constant
coefficient there, the bounds `M_V s` hold at each `s` there with `α ρ(V s; w_δ) ≤ 1/2`, the path
condition `d(c, c') ≤ d_P(c, x) + d(x, x') + d_P(c', x')` holds for `c ≠ c'` (`hD`), and `M_C c t`
bounds the coefficients of `∂_c V(t)` with the weight `w_P c` for `|t|_∞ ≤ t_x / 2`. The Grassmann
norms are the weighted coefficient sums `NG₂ c c' t = ∑_S #S (1 + γ)^{#S} |∂_c ∂_{c'} V_S(t)|`,
`NG₁ c t = ∑_S #S (1 + γ)^{#S} |∂_c V_S(t)| w_P c S` and
`ρG₁ c t = ∑_p (1 + γ)^p M_C c t p`, by equations. Conclusion: for `c ≠ c'` and `|t|_∞ ≤ t_x / 2`,
`|∂_c ∂_{c'} (W - V₀)(t)| ≤ 2 NG₂ c c' t + 2 α NG₁ c t ρG₁ c' t e^{-ϑ₀ d(c, c')}`. -/
theorem norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {W V₀ : (σ → ℂ) → ℂ} {tx : ℝ}
    (htx : 0 < tx)
    (hWV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, W s - V₀ s =
      ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) / ((n + 1).factorial : ℂ))
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV0 : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {ϑ₀ : ℝ} (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (dP : σ → X → ℝ) (dσ : σ → σ → ℝ)
    (hD : ∀ c c', c ≠ c' → ∀ x x', dσ c c' ≤ dP c x + d x x' + dP c' x')
    (wP : σ → Finset (X ×ₗ Fin 2) → ℝ) (wδ : Finset (X ×ₗ Fin 2) → ℝ)
    (hwP0 : ∀ c S, 0 ≤ wP c S) (hwδ1 : ∀ S, 1 ≤ wδ S)
    (hwP : ∀ c S, ∀ q ∈ S, Real.exp (ϑ₀ * dP c (ofLex q).1) ≤ wP c S)
    (hwδ : ∀ S, ∀ q ∈ S, ∀ q' ∈ S, Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ wδ S)
    (MV : (σ → ℂ) → ℕ → ℝ)
    (hMV0 : ∀ s k, 0 ≤ MV s k)
    (hMV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, ∀ u k,
      ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S‖ * wδ S ≤ MV s k)
    (hsmall : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2)
    (MC : σ → (σ → ℂ) → ℕ → ℝ) (hMC0 : ∀ c t k, 0 ≤ MC c t k)
    (hMC : ∀ c (t : σ → ℂ), (∀ b, ‖t b‖ ≤ tx / 2) → ∀ u k,
      ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
          (Pi.single c 1)‖ * wP c S ≤ MC c t k)
    {NG₁ ρG₁ : σ → (σ → ℂ) → ℝ} {NG₂ : σ → σ → (σ → ℂ) → ℝ}
    (hNG₂ : ∀ c c' t, NG₂ c c' t = ∑ S, (#S : ℝ) * (1 + γ) ^ #S * ‖iteratedFDeriv ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
        ![Pi.single c 1, Pi.single c' 1]‖)
    (hNG₁ : ∀ c t, NG₁ c t = ∑ S, (#S : ℝ) * (1 + γ) ^ #S * (‖fderiv ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t
        (Pi.single c 1)‖ * wP c S))
    (hρG₁ : ∀ c t, ρG₁ c t = ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC c t q) :
    ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * NG₂ c c' t + 2 * α * NG₁ c t * ρG₁ c' t * Real.exp (-ϑ₀ * dσ c c') := by
  intro c c' hcc' t ht
  have hUo : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have htU : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx :=
    Set.mem_univ_pi.2 fun b ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [ht b]
  have heq : (W - V₀) =ᶠ[𝓝 t] fun s ↦
      ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) / ((n + 1).factorial : ℂ) :=
    Filter.eventually_of_mem (hUo.mem_nhds htU) fun s hs ↦ hWV s hs
  rw [(heq.iteratedFDeriv ℂ 2).eq_of_nhds, hNG₂, hNG₁, hρG₁, neg_mul]
  exact norm_iteratedFDeriv_two_tsum_connectedTree_le G e hUo hV hV0 hγ hα hG d hd0 hds hdt hϑ₀
    hrow hcol (dP c) (dP c') (dσ c c') (hD c c' hcc') (wP c) (wP c') wδ (hwP0 c) (hwP0 c') hwδ1
    (hwP c) (hwP c') hwδ MV hMV0 hMV hsmall htU (Pi.single c 1) (Pi.single c' 1) (MC c' t)
    (hMC0 c' t) (hMC c' t ht)

end ExteriorAlgebra

/-- info:
'ExteriorAlgebra.norm_iteratedFDeriv_two_tsum_connectedTree_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.norm_iteratedFDeriv_two_tsum_connectedTree_le

/-- info:
'ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_of_tsum_connectedTree
