/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HodgeSemigroup
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Norm
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.LatticeHeatIntegral

/-!
# Supremum estimates for integrated Hodge heat semigroups

The truncated heat gradient bound and the Hodge cancellation bound a source divergence using
the value and curl of the source. The codifferential uses only directions outside the cell.
-/

@[expose] public section

open NormedSpace MeasureTheory LatticeResolvent

namespace CubicalCochain

variable {X ι M : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  (e : ι → X) (k : ℕ)

/-- Each backward difference of the integrated Hodge heat semigroup is bounded by
`2 sqrt(T)` times a uniform bound on the input. -/
theorem norm_intervalIntegral_exp_hodgeLaplacian_sub_le {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (u : CubicalCell X ι k → M) (hu : ∀ c, ‖u c‖ ≤ a) (x : X)
    (J : Set.powersetCard ι k) (μ : ι) :
    ‖(∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) u ⟨x - e μ, J⟩ -
      (∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) u ⟨x, J⟩‖ ≤
      2 * √T * a := by
  rw [intervalIntegral_exp_hodgeLaplacian_apply, intervalIntegral_exp_hodgeLaplacian_apply]
  let f : X → M := fun y ↦ u ⟨y, J⟩
  let K : (X → M) →L[ℝ] (X → M) :=
    ∫ t in (0 : ℝ)..T, exp ((-t) • latticeLaplacianCLM M e 1)
  have hf : ‖f‖ ≤ a := (pi_norm_le_iff_of_nonneg ha).2 fun y ↦ hu ⟨y, J⟩
  have hD : ‖latticeDerivCLM M e 1 μ * K‖ ≤ 2 * √T :=
    norm_latticeDerivCLM_mul_intervalIntegral_exp_le e (by norm_num) hT μ
  have hbound : ‖((latticeDerivCLM M e 1 μ * K) f) (x - e μ)‖ ≤ 2 * √T * a :=
    (norm_le_pi_norm _ _).trans (((latticeDerivCLM M e 1 μ * K).le_opNorm f).trans
      (mul_le_mul hD hf (norm_nonneg _) (by positivity)))
  simpa only [mul_apply_eq_comp, latticeDerivCLM_apply, inv_one,
    one_smul, sub_add_cancel, norm_sub_rev] using hbound

/-- The integrated heat semigroup of a source divergence is bounded by the value of the
source, with `d - k` backward differences at each output `k`-cell. -/
theorem norm_intervalIntegral_exp_hodgeLaplacian_codiff_le {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (u : CubicalCell X ι (k + 1) → M) (hu : ∀ c, ‖u c‖ ≤ a) (c : CubicalCell X ι k) :
    ‖(∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) (codiff e k u) c‖ ≤
      (Fintype.card ι - k : ℕ) * (2 * √T * a) := by
  rw [intervalIntegral_exp_hodgeLaplacian_codiff]
  exact norm_codiff_apply_le_mul_card_sub _
    (fun x J μ _ ↦ norm_intervalIntegral_exp_hodgeLaplacian_sub_le e (k + 1) hT ha u hu x J μ) c

/-- A derivative of the integrated heat semigroup of a source divergence is controlled by
the value and curl of the source. No bound on its divergence or individual differences is
needed. The cancellation is the positive-degree Hodge identity. -/
theorem norm_coboundary_intervalIntegral_exp_hodgeLaplacian_codiff_le {T a b : ℝ}
    (hT : 0 ≤ T) (hb : 0 ≤ b) (u : CubicalCell X ι (k + 1) → M) (hu : ∀ c, ‖u c‖ ≤ a)
    (hdu : ∀ c, ‖coboundary e (k + 1) u c‖ ≤ b) (c : CubicalCell X ι (k + 1)) :
    ‖coboundary e k ((∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap))
          (codiff e k u)) c‖ ≤
      2 * a + (Fintype.card ι - (k + 1) : ℕ) * (2 * √T * b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hu c)
  have hheat : ‖exp ((-T) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap)
      u c‖ ≤ a := by
    let P : (CubicalCell X ι (k + 1) → M) →L[ℝ] (X → M) :=
      ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ⟨x, c.dirs⟩
    have h : P.comp (hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap =
        (latticeLaplacianCLM M e 1).comp P := by
      ext v x
      change hodgeLaplacian e (k + 1) v ⟨x, c.dirs⟩ =
        latticeLaplacianCLM M e 1 (fun x ↦ v ⟨x, c.dirs⟩) x
      rw [latticeLaplacianCLM_apply_eq_hodgeLaplacian, one_pow, inv_one, one_smul]
      exact hodgeLaplacian_apply_eq_hodgeLaplacian_zero v ⟨x, c.dirs⟩
    have hs := ContinuousLinearMap.comp_exp_of_comp_eq
      (A := (-T) • (hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap)
      (B := (-T) • latticeLaplacianCLM M e 1) (f := P)
      (by rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h])
    have hx := congrFun (congrArg (fun f ↦ f u) hs) c.site
    have hP (v : CubicalCell X ι (k + 1) → M) : P v = fun x ↦ v ⟨x, c.dirs⟩ := by
      funext x
      rfl
    simp only [ContinuousLinearMap.comp_apply, hP] at hx
    rw [hx]
    have hf : ‖fun x ↦ u ⟨x, c.dirs⟩‖ ≤ a :=
      (pi_norm_le_iff_of_nonneg ha).2 fun x ↦ hu ⟨x, c.dirs⟩
    exact (norm_le_pi_norm _ _).trans (((exp ((-T) • latticeLaplacianCLM M e 1)).le_opNorm _).trans
      ((mul_le_mul (norm_exp_neg_smul_latticeLaplacianCLM_le_one e 1 hT) hf
        (norm_nonneg _) zero_le_one).trans_eq (one_mul a)))
  have hR := norm_codiff_apply_le_mul_card_sub
    (fun c ↦ (∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e (k + 2)).toContinuousLinearMap))
        (coboundary e (k + 1) u) c)
    (fun x J μ _ ↦ norm_intervalIntegral_exp_hodgeLaplacian_sub_le e (k + 2)
      hT hb _ hdu x J μ) c
  rw [coboundary_intervalIntegral_exp_hodgeLaplacian_codiff]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans ((add_le_add (hu c) hheat).trans_eq (two_mul a).symm)) hR)

end CubicalCochain

namespace CubicalCochain

variable {ι M : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ} [NeZero n]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- The value estimate preceding rs17 (52.8) and its gradient estimate, at the printed
constants: `4 d m ‖u‖` and `2 ‖u‖ + 4 (d - 1) m ‖d₁ u‖`. The integrated Hodge operator is
the componentwise scalar operator by `intervalIntegral_exp_hodgeLaplacian_apply`. -/
theorem norm_intervalIntegral_exp_hodgeLaplacian_codiff_le_torus {m : ℝ} (hm : 0 ≤ m)
    (u : CubicalCell (ι → ZMod n) ι 1 → M) :
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    (∀ x : ι → ZMod n,
      ‖(∫ t in (0 : ℝ)..m ^ 2,
          exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e 0).toContinuousLinearMap))
            (codiff e 0 u) (CubicalCell.vertexEquiv x)‖ ≤ 4 * Fintype.card ι * m * ‖u‖) ∧
      ∀ c : CubicalCell (ι → ZMod n) ι 1,
      ‖coboundary e 0 ((∫ t in (0 : ℝ)..m ^ 2,
          exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e 0).toContinuousLinearMap))
            (codiff e 0 u)) c‖ ≤
        2 * ‖u‖ + 4 * (Fintype.card ι - 1 : ℕ) * m * ‖coboundary e 1 u‖ := by
  dsimp only
  let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
  constructor
  · intro x
    have h := norm_intervalIntegral_exp_hodgeLaplacian_codiff_le e 0 (sq_nonneg m)
      (norm_nonneg u) u (fun c ↦ norm_le_pi_norm u c) (CubicalCell.vertexEquiv x)
    rw [Nat.sub_zero, Real.sqrt_sq hm] at h
    refine h.trans ?_
    have hprod : 0 ≤ Fintype.card ι * m * ‖u‖ := by positivity
    nlinarith only [hprod]
  · intro c
    have h := norm_coboundary_intervalIntegral_exp_hodgeLaplacian_codiff_le e 0 (sq_nonneg m)
      (norm_nonneg (coboundary e 1 u)) u (fun c ↦ norm_le_pi_norm u c)
      (fun c ↦ norm_le_pi_norm (coboundary e 1 u) c) c
    rw [Real.sqrt_sq hm] at h
    refine h.trans ?_
    have hprod : 0 ≤ (Fintype.card ι - 1 : ℕ) * m * ‖coboundary e 1 u‖ := by positivity
    nlinarith only [hprod]

end CubicalCochain
