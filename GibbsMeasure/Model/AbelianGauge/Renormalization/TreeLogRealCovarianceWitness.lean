/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TreeLogRealCovariance
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormQuadratic

/-!
# The premises of the tree logarithm at the real covariance hold together

QED3.tex 31a47c5 prop:interacting-tree-log (l.18792–18809) at `G = D_*(u)⁻¹`, in the form
`AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`. A reduction whose
premises cannot hold together says nothing; this file shows that they hold together at an
interaction that is NOT constant on the polydisc.

* `AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle_witness`: every premise
  at the printed covariance data, `t_x = 1`, no polymers (`E^a = 0`, `H = 0`) and the coarse kernel
  `K(s) = κ s_{c₀} E_{j₁ j₂}` on one pair of generators `j₁ = (x₀, 0)`, `j₂ = (x₀, 1)` of one coarse
  site, `κ > 0` small; the conclusion at these data.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **Witness at a non-constant interaction** for
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`: its premises hold together at the
printed data of `l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance_witness`
(`chamberGamma`, the weights `(6, 6√2, 6√2, 6)`, `ρ = b = b₋ = μ = μ₋ = 1`, `ϑ₀ = θ_CT/2`), for
every block side `a`, coarse side `N`, `U(1)` connection `u`, averaging phases of modulus one,
ordered relabelling `eX` of the coarse spinor sites, site `x₀`, mark set `σ` and mark `c₀`, at
`t_x = 1`, `r̄ = (2α_G)⁻¹`, no polymers, the distances `d_J` of the sites, `d_P = 0`, `d = 0`, and
`V_+(s) = -⟨Ψ̄, K(s) Ψ⟩` with `K(s) = κ s_{c₀}` at the pair `(x₀, 0), (x₀, 1)` and `0` elsewhere,
for some `κ > 0`. This `V_+` is NOT constant: its coefficient at the pair has norm `κ ‖s_{c₀}‖`.
The conclusion at these data; the right side of its mixed bound vanishes for `c ≠ c'`, since
`V_+` depends on `s_{c₀}` alone. -/
theorem analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle_witness (a N : ℕ)
    [NeZero a] [NeZero N] {X : Type*} [Fintype X] [LinearOrder X]
    (eX : X ≃ (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) (x₀ : X) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (c₀ : σ) (u : CubicalCell (Fin 3 → ZMod (a * N)) (Fin 3) 1 → Circle)
    (ψ : (Fin 3 → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (e : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ),
      (∀ s, V s = -(∑ j, ∑ j', (if j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) then
        (κ : ℂ) * s c₀ else 0) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j) *
          ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j')))) ∧
      (∀ s, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s)
        {toLex (x₀, 0), toLex (x₀, 1)}‖ = κ * ‖s c₀‖) ∧
      AnalyticOnNhd ℂ (fun s ↦ (0 : ℂ) + ∑' n, connectedTree
          (Matrix.submatrix (coarseOperatorC (n := 2) (ZMod.torusCast (a * N))
            Extraction.chamberGamma ![6, 6 * √2, 6 * √2, 6] 1 (EuclideanSpace.torusCoarse a N)
            ((a : ℝ)⁻¹) 1 1 (fun l ↦ (u l : ℂ)) ψ)⁻¹ eX eX) (e (n + 1)) (fun _ ↦ V s) /
          ((n + 1).factorial : ℂ)) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) 1) ∧
      ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ 1 / 2) →
        ‖iteratedFDeriv ℂ 2 ((fun s ↦ (0 : ℂ) + ∑' n, connectedTree
            (Matrix.submatrix (coarseOperatorC (n := 2) (ZMod.torusCast (a * N))
              Extraction.chamberGamma ![6, 6 * √2, 6 * √2, 6] 1 (EuclideanSpace.torusCoarse a N)
              ((a : ℝ)⁻¹) 1 1 (fun l ↦ (u l : ℂ)) ψ)⁻¹ eX eX) (e (n + 1)) (fun _ ↦ V s) /
            ((n + 1).factorial : ℂ)) - fun _ ↦ (0 : ℂ)) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + √((1 : ℝ)⁻¹ + 1⁻¹)) (fun _ ↦ 1) 0 +
            2 * (2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
              (24 / (1 / (12 * Real.exp 1))) ^ 3) *
              treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + √((1 : ℝ)⁻¹ + 1⁻¹))
                (setDistWeight (1 / (12 * Real.exp 1) / 2) fun _ ↦ 0)
                (if c = c₀ then (-(κ : ℂ)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
                  ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) else 0) *
              treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + √((1 : ℝ)⁻¹ + 1⁻¹))
                (setDistWeight (1 / (12 * Real.exp 1) / 2) fun _ ↦ 0)
                (if c' = c₀ then (-(κ : ℂ)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
                  ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) else 0) *
              Real.exp (-(1 / (12 * Real.exp 1) / 2) * 0) := by
  have hα : 0 < 2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
      (24 / (1 / (12 * Real.exp 1))) ^ 3 := by positivity
  have hh : 0 < 1 + √((1 : ℝ)⁻¹ + 1⁻¹) := by positivity
  have hϑ : 0 ≤ 1 / (12 * Real.exp 1) / 2 := by positivity
  have hj : toLex (x₀, (0 : Fin 2)) ≠ toLex (x₀, 1) := fun h ↦
    zero_ne_one (α := Fin 2) (congrArg (fun q : X ×ₗ Fin 2 ↦ (ofLex q).2) h)
  -- the constants: the weight of the pair, `r̄ = (2α_G)⁻¹` and `κ = r̄/(h_G² w)`
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = diamWeight (1 / (12 * Real.exp 1) / 2)
      (fun q q' : X ×ₗ Fin 2 ↦ ZMod.torusSupDist (eX (ofLex q).1).1 (eX (ofLex q').1).1)
      {toLex (x₀, 0), toLex (x₀, 1)} := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact zero_lt_one.trans_le (one_le_diamWeight hϑ _ _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 * (2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
      (24 / (1 / (12 * Real.exp 1))) ^ 3))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact inv_pos.2 (mul_pos two_pos hα)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = r / ((1 + √((1 : ℝ)⁻¹ + 1⁻¹)) ^ 2 * w) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos hr0 (mul_pos (pow_pos hh 2) hw0)
  have hdiv : ∀ h2 w' r' : ℝ, h2 ≠ 0 → w' ≠ 0 → h2 * (r' / (h2 * w') * w') = r' :=
    fun h2 w' r' h1 h2' ↦ by field_simp
  have hκr : (1 + √((1 : ℝ)⁻¹ + 1⁻¹)) ^ 2 * (κ * w) = r := by
    rw [hκ]
    exact hdiv _ _ _ (pow_pos hh 2).ne' hw0.ne'
  have hsmall : (2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
      (24 / (1 / (12 * Real.exp 1))) ^ 3) * r ≤ 1 / 2 := by
    have hhalf : ∀ α : ℝ, 0 < α → α * (2 * α)⁻¹ ≤ 1 / 2 := fun α h ↦ le_of_eq (by
      rw [mul_inv, ← mul_assoc, mul_comm α, mul_assoc, mul_inv_cancel₀ h.ne', mul_one, one_div])
    rw [hr]
    exact hhalf _ hα
  -- the interaction and its coefficients
  obtain ⟨V, hV⟩ : ∃ V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ s, V s =
      -(∑ j, ∑ j', (if j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) then (κ : ℂ) * s c₀ else 0) •
        (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j) * ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j'))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsum : ∀ c : ℂ, (∑ j, ∑ j', (if j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) then c else 0) •
      (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j) * ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j'))) =
      c • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
        ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) := fun c ↦ by
    rw [Fintype.sum_eq_single (toLex (x₀, 0)) fun j hj ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [ite_eq_right (fun h : j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) ↦ hj h.1), zero_smul]]
    rw [Fintype.sum_eq_single (toLex (x₀, 1)) fun j' hj' ↦ by
      rw [ite_eq_right (fun h : toLex (x₀, 0) = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) ↦ hj' h.2),
        zero_smul]]
    rw [ite_eq_left ⟨rfl, rfl⟩]
  have hVs : ∀ s, V s = (-((κ : ℂ) * s c₀)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
      ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) := fun s ↦ by
    rw [hV, hsum, neg_smul]
  have hVr : ∀ s S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S =
      -((κ : ℂ) * s c₀) * (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
        (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
          ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) S := fun s S ↦ by
    rw [hVs, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoef : ∀ s, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s)
      {toLex (x₀, 0), toLex (x₀, 1)}‖ = κ * ‖s c₀‖ := fun s ↦ by
    rw [hVs, norm_repr_smul_ι_mul_ι, ite_eq_left ⟨hj, rfl⟩, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ0.le]
  -- `ρ_G(V_+(s); w_δ) ≤ r̄` on the polydisc
  have hneg : ∀ (W : Finset (X ×ₗ Fin 2) → ℝ) (h : ℝ) (y : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)),
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) h W (-y) =
        treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) h W y := fun W h y ↦ by
    simp only [treeRootNorm, map_neg, Finsupp.neg_apply, norm_neg]
  have hρb : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) 1,
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + √((1 : ℝ)⁻¹ + 1⁻¹))
        (diamWeight (1 / (12 * Real.exp 1) / 2)
          (fun q q' : X ×ₗ Fin 2 ↦ ZMod.torusSupDist (eX (ofLex q).1).1 (eX (ofLex q').1).1))
        (V s) ≤ r := fun s hs ↦ by
    have hs1 : ‖s c₀‖ < 1 := by
      have h := Set.mem_univ_pi.1 hs c₀
      rwa [Metric.mem_ball, dist_zero_right] at h
    have hK : ‖(κ : ℂ) * s c₀‖ ≤ κ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
      exact mul_le_of_le_one_right hκ0.le hs1.le
    rw [hV, hneg, ← hκr]
    refine treeRootNorm_sum_smul_ι_mul_ι_le (Pi.basisFun ℂ (X ×ₗ Fin 2)) hh.le
      (W := diamWeight (1 / (12 * Real.exp 1) / 2)
        (fun q q' : X ×ₗ Fin 2 ↦ ZMod.torusSupDist (eX (ofLex q).1).1 (eX (ofLex q').1).1))
      (fun S ↦ zero_le_one.trans (one_le_diamWeight hϑ _ S)) _ (mul_nonneg hκ0.le hw0.le)
      fun v ↦ ?_
    rw [Fintype.sum_eq_single (toLex (x₀, 0)) fun j hj ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [ite_eq_right (fun h : j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) ↦ hj h.1), norm_zero,
        zero_mul, ite_self]]
    rw [Fintype.sum_eq_single (toLex (x₀, 1)) fun j' hj' ↦ by
      rw [ite_eq_right (fun h : toLex (x₀, 0) = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) ↦ hj' h.2),
        norm_zero, zero_mul, ite_self]]
    rw [ite_eq_left (show toLex (x₀, (0 : Fin 2)) = toLex (x₀, 0) ∧
      toLex (x₀, (1 : Fin 2)) = toLex (x₀, 1) from ⟨rfl, rfl⟩), ← hw]
    split_ifs
    · exact mul_le_mul_of_nonneg_right hK hw0.le
    · exact mul_nonneg hκ0.le hw0.le
  -- the derivatives along the marks
  have hDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ 1 / 2) → ∀ᶠ z' in 𝓝 (t c'), ∀ S,
      HasDerivAt (fun z ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (V (Function.update (Function.update t c' z') c z)) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (if c = c₀ then (-(κ : ℂ)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
            ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) else 0) S) (t c) := by
    intro c c' _ t _
    refine Filter.Eventually.of_forall fun z' S ↦ ?_
    simp only [hVr]
    by_cases hc : c = c₀
    · have h1 : ∀ z, Function.update (Function.update t c' z') c z c₀ = z := fun z ↦ by
        rw [← hc, Function.update_self]
      simp only [h1]
      rw [ite_eq_left hc, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact (((hasDerivAt_id' (t c)).const_mul (κ : ℂ)).neg.mul_const _).congr_deriv (by ring)
    · have h1 : ∀ z, Function.update (Function.update t c' z') c z c₀ =
          Function.update t c' z' c₀ := fun z ↦ by rw [Function.update_of_ne (Ne.symm hc)]
      simp only [h1]
      rw [ite_eq_right hc, map_zero, Finsupp.zero_apply]
      exact hasDerivAt_const _ _
  have hdDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ 1 / 2) → ∀ S,
      HasDerivAt (fun _ : ℂ ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (if c = c₀ then (-(κ : ℂ)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 0))) *
            ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) else 0) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr 0 S) (t c') :=
    fun c c' _ t _ S ↦ by
      rw [map_zero, Finsupp.zero_apply]
      exact hasDerivAt_const _ _
  -- the printed covariance data
  have hK6 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|(1 : ℝ)| + 1) ≤ 6 := by
    rw [show (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) = 6 from rfl]
    norm_num
  have hμe : (1 : ℝ) ≤ 12 * Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  refine ⟨κ, hκ0, V, hV, hcoef, ?_⟩
  exact analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle (b := 1) (bm := 1) (μ := 1)
    (μm := 1) (ϑ₀ := 1 / (12 * Real.exp 1) / 2) (ρ := 1) (γs := Extraction.chamberGamma)
    (w := ![6, 6 * √2, 6 * √2, 6]) eX isHermitian_chamberGamma
    chamberGamma_mul_add_chamberGamma_mul (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard zero_le_one hK6 one_pos le_rfl one_pos le_rfl hμe hϑ le_rfl u
    ψ hψ rfl e (Pi.basisFun ℂ (Fin 1)) (∅ : Finset Unit) (Ea := fun _ _ ↦ 0)
    (Kc := fun s j j' ↦ if j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1) then (κ : ℂ) * s c₀ else 0)
    (Hf := fun _ ↦ 0) (V := V) (V₀ := fun _ ↦ 0)
    (DVf := fun c _ ↦ if c = c₀ then (-(κ : ℂ)) • (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2)
      (toLex (x₀, 0))) * ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) (toLex (x₀, 1)))) else 0)
    (DDVf := fun _ _ _ ↦ 0)
    (fun s ↦ by
      rw [hV s]
      simp only [Finset.sum_empty, map_zero, add_zero, sub_zero])
    (fun _ ↦ Finset.sum_empty.symm) one_pos
    (fun j j' ↦ by
      by_cases h : j = toLex (x₀, 0) ∧ j' = toLex (x₀, 1)
      · simp only [ite_eq_left h]
        exact ((differentiable_apply c₀).const_mul (κ : ℂ)).differentiableOn
      · simp only [ite_eq_right h]
        exact differentiableOn_const _)
    (fun m j ↦ by
      simp only [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
      exact differentiableOn_const _)
    (fun X hX ↦ absurd hX (Finset.notMem_empty X))
    (fun q q' ↦ ZMod.torusSupDist (eX (ofLex q).1).1 (eX (ofLex q').1).1) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ Nat.cast_nonneg 0) (fun _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ add_nonneg (add_nonneg le_rfl (Nat.cast_nonneg _)) le_rfl) hρb hsmall hDV
    hdDV

end AbelianGauge

/-- info:
'AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle_witness
