/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationStar
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftRealBackground

/-!
# The reality of the chart of the retained rows at a background, with a radius before it

T. Bałaban, CMP 102 (1985), 277, p. 285: the configurations `A′`, `X` take values in the
complexified Lie algebra `𝔤^c`, and on configurations with values in `𝔤` the averaging
`Q_j(U, ·)` (CMP 99 (1985), 389, (3.13)–(3.14), p. 393) is real. At `U = 1` the carrier proves
`Φ(Z⋆) = Φ(Z)⋆` on the layered ball of a radius chosen before the volume, the depth and the
domains (`exists_structureNewCoordC_star`, from the holomorphy on that ball,
`exists_structureNewCoordC_domain`); near the flat field it proves it on a ball whose radius is
chosen after the background (`exists_structureNewCoordC_star_of_towerLoopsNear`).

Here the radius is chosen BEFORE the background, from ONE premise: the holomorphy of the chart of
the retained rows on the layered ball of a radius chosen before the contours, the volume, the
depth, the domains and the background, at every background whose loops of every level are within
a radius of `1` (the statement `exists_structureNewCoordC_domain` at a background, CMP 102b
(156)–(157) at `U₀`, which the carrier has at `U₀ = 1` only).

* `exists_structureNewCoordC_star_of_domain` (REDUCTION, the premise named first): `Φ_U(Z⋆) =
  Φ_U(Z)⋆` on the layered ball of that radius, at every such background;
* `exists_isReal_structureNewCoordC_retainedLift_of_domain` (REDUCTION, the same premise): with the
  lift of a real matrix, `IsLayeredChart.IsReal` at that radius.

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

variable (A L) in
/-- REDUCTION, THE PREMISE NAMED FIRST: `hdom`, the holomorphy of the chart of the retained rows
`Φ_U = structureNewCoordC F U (retainedBonds L N K Ω)` on the layered ball of radius `r`
(`layerCurlScaling`), `r` and the radius `r₁` of the loops chosen first, at every contour choice,
volume, depth, separated domain sequence and background whose loops of every level are within
`r₁` of `1`: the first clause of `exists_structureNewCoordC_domain` at a background (T. Bałaban,
CMP 102 (1985), 277, (156)–(157) at `U₀`; NOT ON THE CARRIER off `U₀ = 1`). Said first: on the
finest torus of the tower with every bond of the first domain constrained; the hypothesis on the
background is on its loops (`TowerLoopsNear`), not the print's (3.35)–(3.36).

**The chart of the rows is real on a ball whose radius is chosen before the background**: under
`hdom` there are `r > 0` (the radius of `hdom`) and `r₁ > 0`, chosen after `ι`, `A` and `L` and
before the contours, the volume, the depth, the domains and the background, such that at every
background whose loops of every level are within `r₁` of `1`, `Φ_U(Z⋆) = Φ_U(Z)⋆` for every `Z`
in the layered ball of radius `r`: the identity principle on the self-adjoint part
(`AnalyticOnNhd.apply_star_eq`) on the ball, closed under the star
(`norm_ofFun_star_curlScaling`), from the agreement with the real coordinates on Hermitian fields
near `0` (`exists_towerNewCoordC`). -/
theorem exists_structureNewCoordC_star_of_domain [FiniteDimensional ℂ A]
    (hdom : ∃ r > 0, ∃ r₁ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r₁ U →
        AnalyticOnNhd ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (ball 0 r)) :
    ∃ r > 0, ∃ r₁ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r₁ U →
      ∀ Z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
        structureNewCoordC F U (retainedBonds L N K Ω) (star (ScaledSup.toFun Z)) =
          star (structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) := by
  obtain ⟨r, hr, r₁, hr₁, Hdom⟩ := hdom
  obtain ⟨r₂, hr₂, Hc⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, min r₁ r₂, lt_min hr₁ hr₂, fun F hF N K Mc _ ϱ Ω hΩ hN hϱ U hU Z hZ ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  have han := Hdom F hF N K Mc ϱ Ω hΩ hN hϱ U hU₁
  have hpre : IsPreconnected ((ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r) :=
    (convex_ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r).isPreconnected.image _
      (ScaledSup.equiv (layerCurlScaling A L K N Ω)).continuous.continuousOn
  have h0 : (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ∈
      (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r :=
    ⟨0, mem_ball_self hr, map_zero _⟩
  have hstar : ∀ x ∈ (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
      ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
      star x ∈ (ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨ScaledSup.ofFun _ (star (ScaledSup.toFun Z)), ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_ofFun_star_curlScaling]
    exact mem_ball_zero_iff.1 hZ
  have hf : AnalyticOnNhd ℂ (structureNewCoordC F U (retainedBonds L N K Ω))
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)) ''
        ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact (han Z hZ).comp_of_eq
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm.analyticAt _)
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm_apply_apply Z)
  have hreal : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      star x = x → star (structureNewCoordC F U (retainedBonds L N K Ω) x) =
        structureNewCoordC F U (retainedBonds L N K Ω) x := by
    have hP : Tendsto (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        fun l ↦ selfAdjointPartL ℝ A (x l)) (𝓝 0) (𝓝 0) :=
      (continuous_pi fun l ↦ (selfAdjointPartL ℝ A).continuous.comp (continuous_apply l)).tendsto'
        0 0 (funext fun l ↦ map_zero _)
    have hev : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ j : Fin (K + 1),
        towerNewCoordC F U (j : ℕ) (fun l ↦ (Y l : A)) =
          fun c ↦ (towerNewCoord F U (j : ℕ) Y c : A) :=
      eventually_all.2 fun j ↦ (Hc N K U hU₂ F (Nat.le_of_lt_succ j.2)).2.2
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
  exact hf.apply_star_eq hpre h0 hstar hreal ⟨Z, hZ, rfl⟩

variable (A L) in
/-- REDUCTION, THE PREMISE NAMED FIRST: `hdom` of `exists_structureNewCoordC_star_of_domain`, in
its text. Said first: on the finest torus of the tower with every bond of the first domain
constrained; the background hypothesis is on its loops (`TowerLoopsNear`). No right-inverse
property of `H₀` is used.

**The rows and the lift of a real matrix form a real chart on a ball whose radius is chosen
before the background** (T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.14), p. 393; CMP 102 (1985),
277, p. 285): under `hdom` there are `r > 0`, `r₁ > 0`, chosen after `ι`, `A` and `L` and before
the basis, the contours, the volume, the depth, the domains, the background and `H₀`, such that
at every background whose loops of every level are within `r₁` of `1` and for every matrix `H₀`
fixed by the entrywise conjugation, `IsLayeredChart.IsReal Φ_U (retainedLift … b … H₀) r`
(`isReal_retainedLift_of_star_apply` with its premise discharged at the radius `r`). -/
theorem exists_isReal_structureNewCoordC_retainedLift_of_domain
    {κ : Type*} [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A]
    (hdom : ∃ r > 0, ∃ r₁ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r₁ U →
        AnalyticOnNhd ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (ball 0 r)) :
    ∃ r > 0, ∃ r₁ > 0, ∀ (b : Module.Basis κ ℝ (selfAdjoint A))
      (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r₁ U →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
        H₀.map (starRingEnd ℂ) = H₀ →
        IsLayeredChart.IsReal (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀) r := by
  obtain ⟨r, hr, r₁, hr₁, H⟩ := exists_structureNewCoordC_star_of_domain A L hdom
  refine ⟨r, hr, r₁, hr₁, fun b F hF N K Mc _ ϱ Ω hΩ hN hϱ U hU H₀ hH₀ ↦ ?_⟩
  exact isReal_retainedLift_of_star_apply
    (Φ := fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z))
    (fun z hz ↦ H F hF N K Mc ϱ Ω hΩ hN hϱ U hU z hz) b hH₀

end LatticeGauge
