/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HodgeGreen
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.Exponential
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolvent
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The integrated heat semigroup of the cubical Hodge Laplacian

On a finite abelian group, the integrated Hodge heat semigroup commutes with the differential
and codifferential. Its Hodge decomposition retains the curl term when estimating a derivative
of a source divergence, the cancellation in rs17 (52.6). All degrees and all finite abelian
groups are allowed. The operators are the existing linear maps, viewed as continuous maps.
-/

@[expose] public section

open NormedSpace MeasureTheory

namespace CubicalCochain

variable {X ι M : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  (e : ι → X) (k : ℕ)

/-- The integrated Hodge heat semigroup is the integrated scalar lattice heat semigroup on
each component. -/
theorem intervalIntegral_exp_hodgeLaplacian_apply (T : ℝ) (u : CubicalCell X ι k → M)
    (c : CubicalCell X ι k) :
    (∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) u c =
      (∫ t in (0 : ℝ)..T, exp ((-t) • LatticeResolvent.latticeLaplacianCLM M e 1))
        (fun x ↦ u ⟨x, c.dirs⟩) c.site := by
  let P : (CubicalCell X ι k → M) →L[ℝ] (X → M) :=
    ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ⟨x, c.dirs⟩
  have h : P.comp (hodgeLaplacianₗ ℝ e k).toContinuousLinearMap =
      (LatticeResolvent.latticeLaplacianCLM M e 1).comp P := by
    ext v x
    change hodgeLaplacian e k v ⟨x, c.dirs⟩ =
      LatticeResolvent.latticeLaplacianCLM M e 1 (fun x ↦ v ⟨x, c.dirs⟩) x
    rw [LatticeResolvent.latticeLaplacianCLM_apply_eq_hodgeLaplacian,
      one_pow, inv_one, one_smul]
    exact hodgeLaplacian_apply_eq_hodgeLaplacian_zero v ⟨x, c.dirs⟩
  have hs := ContinuousLinearMap.comp_intervalIntegral_exp_smul_of_comp_eq
    (A := -(hodgeLaplacianₗ ℝ e k).toContinuousLinearMap)
    (B := -LatticeResolvent.latticeLaplacianCLM M e 1) (f := P)
    (by rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, h]) T
  have hx := congrFun (congrArg (fun f ↦ f u) hs) c.site
  have hP (v : CubicalCell X ι k → M) : P v = fun x ↦ v ⟨x, c.dirs⟩ := by
    funext x
    rfl
  simpa only [smul_neg, ← neg_smul, ContinuousLinearMap.comp_apply, hP] using hx

/-- The integrated Hodge heat semigroup commutes with the cubical differential. -/
theorem intervalIntegral_exp_hodgeLaplacian_coboundary (T : ℝ)
    (u : CubicalCell X ι k → M) :
    (∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap))
        (coboundary e k u) =
      coboundary e k ((∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) u) := by
  have h : (coboundaryₗ ℝ (R := M) e k).toContinuousLinearMap.comp
      (hodgeLaplacianₗ ℝ e k).toContinuousLinearMap =
      (hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap.comp
        (coboundaryₗ ℝ e k).toContinuousLinearMap := by
    ext u c
    exact congrFun (hodgeLaplacian_coboundary (e := e) u).symm c
  have hs := ContinuousLinearMap.comp_intervalIntegral_exp_smul_of_comp_eq
    (A := -(hodgeLaplacianₗ ℝ e k).toContinuousLinearMap)
    (B := -(hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap)
    (f := (coboundaryₗ ℝ (R := M) e k).toContinuousLinearMap)
    (by rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, h]) T
  simpa only [smul_neg, ← neg_smul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', coboundaryₗ_apply] using
      (congrArg (fun f ↦ f u) hs).symm

/-- The integrated Hodge heat semigroup commutes with the cubical codifferential. -/
theorem intervalIntegral_exp_hodgeLaplacian_codiff (T : ℝ)
    (u : CubicalCell X ι (k + 1) → M) :
    (∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) (codiff e k u) =
      codiff e k ((∫ t in (0 : ℝ)..T,
        exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap)) u) := by
  have h : (codiffₗ ℝ (R := M) e k).toContinuousLinearMap.comp
      (hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap =
      (hodgeLaplacianₗ ℝ e k).toContinuousLinearMap.comp
        (codiffₗ ℝ e k).toContinuousLinearMap := by
    ext u c
    exact congrFun (hodgeLaplacian_codiff (e := e) u).symm c
  have hs := ContinuousLinearMap.comp_intervalIntegral_exp_smul_of_comp_eq
    (A := -(hodgeLaplacianₗ ℝ e (k + 1)).toContinuousLinearMap)
    (B := -(hodgeLaplacianₗ ℝ e k).toContinuousLinearMap)
    (f := (codiffₗ ℝ (R := M) e k).toContinuousLinearMap)
    (by rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, h]) T
  simpa only [smul_neg, ← neg_smul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', codiffₗ_apply] using
      (congrArg (fun f ↦ f u) hs).symm

/-- The integrated heat Hodge identity in every positive degree:
`d K d* u = (1 - exp (-T Δ)) u - d* K d u`. At degree one this is the source-divergence
cancellation of rs17 (52.6); the curl of `u` controls the second term. -/
theorem coboundary_intervalIntegral_exp_hodgeLaplacian_codiff (T : ℝ)
    (u : CubicalCell X ι (k + 1) → M) :
    coboundary e k ((∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e k).toContinuousLinearMap)) (codiff e k u)) =
      u - exp ((-T) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap) u -
        codiff e (k + 1) ((∫ t in (0 : ℝ)..T,
          exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e (k + 2)).toContinuousLinearMap))
            (coboundary e (k + 1) u)) := by
  have h := congrArg (fun f ↦ f u) (mul_intervalIntegral_exp_neg_smul
    (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap T)
  change hodgeLaplacian e (k + 1) ((∫ t in (0 : ℝ)..T,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap)) u) =
    u - exp ((-T) • (hodgeLaplacianₗ ℝ (R := M) e (k + 1)).toContinuousLinearMap) u at h
  rw [hodgeLaplacian_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,
    ← intervalIntegral_exp_hodgeLaplacian_coboundary e (k + 1) T u,
    ← intervalIntegral_exp_hodgeLaplacian_codiff e k T u] at h
  exact (eq_sub_iff_add_eq).2 (by simpa only [add_comm] using h)

end CubicalCochain

namespace CubicalCochain

variable {ι M : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ} [NeZero n]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- rs17 (52.6) at heat time `m²` on a periodic lattice, with the componentwise scalar heat
semigroup. The integrated operators also act componentwise by
`intervalIntegral_exp_hodgeLaplacian_apply`. No divergence bound on the input is assumed. -/
theorem coboundary_intervalIntegral_exp_hodgeLaplacian_codiff_torus (m : ℝ)
    (u : CubicalCell (ι → ZMod n) ι 1 → M) :
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    coboundary e 0 ((∫ t in (0 : ℝ)..m ^ 2,
      exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e 0).toContinuousLinearMap))
        (codiff e 0 u)) =
      u - (fun c ↦ exp ((-(m ^ 2)) •
          LatticeResolvent.latticeLaplacianCLM M e 1)
            (fun x ↦ u ⟨x, c.dirs⟩) c.site) -
        codiff e 1 ((∫ t in (0 : ℝ)..m ^ 2,
          exp ((-t) • (hodgeLaplacianₗ ℝ (R := M) e 2).toContinuousLinearMap))
            (coboundary e 1 u)) := by
  dsimp only
  let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
  rw [coboundary_intervalIntegral_exp_hodgeLaplacian_codiff e 0 (m ^ 2) u]
  have hheat : exp ((-(m ^ 2)) •
      (hodgeLaplacianₗ ℝ (R := M) e 1).toContinuousLinearMap) u =
      fun c ↦ exp ((-(m ^ 2)) • LatticeResolvent.latticeLaplacianCLM M e 1)
        (fun x ↦ u ⟨x, c.dirs⟩) c.site := by
    funext c
    let P : (CubicalCell (ι → ZMod n) ι 1 → M) →L[ℝ] ((ι → ZMod n) → M) :=
      ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ⟨x, c.dirs⟩
    have h : P.comp (hodgeLaplacianₗ ℝ e 1).toContinuousLinearMap =
        (LatticeResolvent.latticeLaplacianCLM M e 1).comp P := by
      ext v x
      change hodgeLaplacian e 1 v ⟨x, c.dirs⟩ =
        LatticeResolvent.latticeLaplacianCLM M e 1 (fun x ↦ v ⟨x, c.dirs⟩) x
      rw [LatticeResolvent.latticeLaplacianCLM_apply_eq_hodgeLaplacian,
        one_pow, inv_one, one_smul]
      exact hodgeLaplacian_apply_eq_hodgeLaplacian_zero v ⟨x, c.dirs⟩
    have hs := ContinuousLinearMap.comp_exp_of_comp_eq
      (A := (-(m ^ 2)) • (hodgeLaplacianₗ ℝ e 1).toContinuousLinearMap)
      (B := (-(m ^ 2)) • LatticeResolvent.latticeLaplacianCLM M e 1) (f := P)
      (by rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h])
    have hx := congrFun (congrArg (fun f ↦ f u) hs) c.site
    have hP (v : CubicalCell (ι → ZMod n) ι 1 → M) : P v = fun x ↦ v ⟨x, c.dirs⟩ := by
      funext x
      rfl
    simpa only [ContinuousLinearMap.comp_apply, hP] using hx
  rw [hheat]

end CubicalCochain
