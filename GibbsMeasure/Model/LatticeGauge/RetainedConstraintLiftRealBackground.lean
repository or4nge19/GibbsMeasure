/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftReal

/-!
# The reality of the chart of the retained rows at a background near the flat field

T. Bałaban, CMP 102 (1985), 277, p. 285: the configurations `A′`, `X` take values in the
complexified Lie algebra `𝔤^c`, and on configurations with values in `𝔤` the averaging
`Q_j(U, ·)` (CMP 99 (1985), 389, (3.13)–(3.14), p. 393) is real. Here at every background `U`
whose loops of every level are within `r` of `1` (`TowerLoopsNear`, `r` depending on `A` and `L`
only; pure gauges of `1` are among them): the chart `Φ = structureNewCoordC F U R` of the rows on
the layered space satisfies `Φ(Z⋆) = Φ(Z)⋆` on a ball around `0`, from the holomorphy of each
level at `0` and its agreement with the real coordinates on Hermitian fields near `0`
(`exists_towerNewCoordC`) and the identity principle on the self-adjoint part near `0`
(`AnalyticAt.eventually_apply_star_eq`).

SAID FIRST: the radius `ρ` of the ball is NOT uniform: it is chosen after the contour family, the
volume, the depth, the domains, the rows and the background (at `U = 1` the uniform radius is
that of `exists_structureNewCoordC_star`, from the holomorphy on the whole layered ball,
`exists_structureNewCoordC_domain`, which is not available at `U ≠ 1`).

* `exists_structureNewCoordC_star_of_towerLoopsNear`: the chart is real near `0`;
* `exists_isReal_structureNewCoordC_retainedLift_of_towerLoopsNear`: with the lift of a real
  matrix it is a real chart (`IsLayeredChart.IsReal`), the premise of
  `isReal_retainedLift_of_star_apply` and `isReal_retainedLift_neumann_of_star_apply`
  discharged at a background near the flat field.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.13)–(3.14), p. 393.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, p. 285.
-/

@[expose] public section

open Complex Metric Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

attribute [local instance] instDecidableEqRetainedRows

variable (A L) in
/-- SAID FIRST: the radius `ρ` is chosen after the contour family, the volume, the depth, the
domains, the rows and the background; on the finest torus of the tower (the print's operators
are on `Ω₀` with Dirichlet conditions).

**The chart of the rows is real near `0` at a background near the flat field** (T. Bałaban,
CMP 99 (1985), 389, (3.13)–(3.14), p. 393: `Q_j(U, ·)` is real on configurations with values in
`𝔤`; CMP 102 (1985), 277, p. 285, the configurations with values in `𝔤^c`): there is `r > 0`,
depending on `A` and `L` only, such that for every contour family `F`, tower `N`, `K`, domain
sequence `Ω`, family of rows `R` and background `U` whose loops of every level are within `r` of
`1`, there is `ρ > 0` with `Φ(Z⋆) = Φ(Z)⋆` for `Φ = structureNewCoordC F U R` and every `Z` in the
layered ball of radius `ρ`. -/
theorem exists_structureNewCoordC_star_of_towerLoopsNear [FiniteDimensional ℂ A] :
    ∃ r > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∃ ρ > 0, ∀ Z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
        structureNewCoordC F U R (star (ScaledSup.toFun Z)) =
          star (structureNewCoordC F U R (ScaledSup.toFun Z)) := by
  obtain ⟨r, hr, Hc⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun F N K _ Ω R U hU ↦ ?_⟩
  have han : AnalyticAt ℂ (structureNewCoordC F U R) 0 := by
    refine analyticAt_pi_iff.2 fun j ↦ analyticAt_pi_iff.2 fun b ↦ ?_
    exact analyticAt_pi_iff.1 (Hc N K U hU F (Nat.le_of_lt_succ j.2)).2.1 b.1
  have hreal : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      star x = x → star (structureNewCoordC F U R x) = structureNewCoordC F U R x := by
    have hP : Tendsto (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        fun l ↦ selfAdjointPartL ℝ A (x l)) (𝓝 0) (𝓝 0) :=
      (continuous_pi fun l ↦ (selfAdjointPartL ℝ A).continuous.comp (continuous_apply l)).tendsto'
        0 0 (funext fun l ↦ map_zero _)
    have hev : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ j : Fin (K + 1),
        towerNewCoordC F U (j : ℕ) (fun l ↦ (Y l : A)) =
          fun c ↦ (towerNewCoord F U (j : ℕ) Y c : A) :=
      eventually_all.2 fun j ↦ (Hc N K U hU F (Nat.le_of_lt_succ j.2)).2.2
    filter_upwards [hP.eventually hev] with x hx hxs
    have hxe : (fun l ↦ ((selfAdjointPartL ℝ A (x l) : selfAdjoint A) : A)) = x :=
      funext fun l ↦ by
        have hm : x l ∈ selfAdjoint A := selfAdjoint.mem_iff.2 (congrFun hxs l)
        exact congrArg Subtype.val (selfAdjointPartL_coe (⟨x l, hm⟩ : selfAdjoint A))
    funext j b
    have h := congrFun (hx j) (b : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    rw [hxe] at h
    change star (towerNewCoordC F U (j : ℕ) x b) = towerNewCoordC F U (j : ℕ) x b
    rw [h]
    exact selfAdjoint.mem_iff.1 (towerNewCoord F U (j : ℕ) _ _).2
  have hloc := han.eventually_apply_star_eq hreal
  have hT : Tendsto (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      (ScaledSup.equiv (layerCurlScaling A L K N Ω) Z :
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A)) (𝓝 0) (𝓝 0) := by
    have h := (ScaledSup.equiv (layerCurlScaling A L K N Ω)).continuous.tendsto 0
    rwa [map_zero] at h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hT.eventually hloc)
  exact ⟨ρ, hρ, hball⟩

variable (A L) in
/-- SAID FIRST: the radius `ρ` is chosen after the basis, the contour family, the volume, the
depth, the domains and the background; on the finest torus of the tower with every bond of the
first domain constrained (the print's operators are on `Ω₀` with Dirichlet conditions).

**At a background near the flat field the rows and the lift of a real matrix form a real chart**:
with `r` of `exists_structureNewCoordC_star_of_towerLoopsNear`, for every real basis `b`, contour
family `F`, tower `N`, `K`, domains `Ω` and background `U` whose loops of every level are within
`r` of `1`, there is `ρ > 0` such that for every matrix `H₀` fixed by the entrywise conjugation,
`IsLayeredChart.IsReal Φ_U (retainedLift … b … H₀) ρ`, `Φ_U = structureNewCoordC F U
(retainedBonds …)` on the layered space (`isReal_retainedLift_of_star_apply` with its premise
discharged). No right-inverse property of `H₀` is used. -/
theorem exists_isReal_structureNewCoordC_retainedLift_of_towerLoopsNear
    {κ : Type*} [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] :
    ∃ r > 0, ∀ (b : Module.Basis κ ℝ (selfAdjoint A))
      (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∃ ρ > 0, ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
        H₀.map (starRingEnd ℂ) = H₀ →
        IsLayeredChart.IsReal (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀) ρ := by
  obtain ⟨r, hr, H⟩ := exists_structureNewCoordC_star_of_towerLoopsNear (ι := ι) A L
  refine ⟨r, hr, fun b F N K _ Ω U hU ↦ ?_⟩
  obtain ⟨ρ, hρ, hΦ⟩ := H F N K Ω (retainedBonds L N K Ω) U hU
  exact ⟨ρ, hρ, fun H₀ hH₀ ↦ isReal_retainedLift_of_star_apply
    (Φ := fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z))
    (fun z hz ↦ hΦ z hz) b hH₀⟩

end LatticeGauge
