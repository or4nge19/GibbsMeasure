/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization.Basic
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation

/-!
# Gauge covariance of the root-average derivative

The ROOT average (R) is CMP 109 (2.4), the tilde of CMP 98 (88)/(97).
`levelCoordOfTower` expresses a level of a tower map in a chart at the identity, using the
right-trivialised twist `Y ↦ exp (i Y) U`. `towerAverageDerivOfTower` assembles the derivatives
of its individual link coordinates at zero. The chart is a host `OpenPartialHomeomorph`, so
its coordinate space can be the self-adjoint elements for a unitary group or the traceless
self-adjoint matrices for a special unitary group.

At `Unitary.openPartialHomeomorph` and the double-contour tower `levelFieldN`, these are exactly
`levelCoord` and `towerAverageDeriv`. A derivative assertion requires differentiability; the
row definition retains Mathlib's total `fderiv` convention independently at each link.

Searches: Mathlib `Analysis/Calculus`, `Analysis/CStarAlgebra/Unitary/Connected` and
`Geometry/Manifold`; carrier `TowerMap`, `TowerFluctuation`, `TowerStep`,
`GaugeAverageKernelOfTower`, `LargeField/ExtendedBlockAverage/MemberTowerMap`; lgt
`EuclideanQFT` and `Challenge`. The tower notion is `TowerMap`; the charts are the host
`Unitary.openPartialHomeomorph` and `Unitary.subgroupExpChart`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ}

/-- Differentiating a root-fixing gauge orbit annihilates its tangent in every row of a
covariant tower. This also covers a nondifferentiable row, whose `fderiv` is zero. -/
theorem towerAverageDerivOfTower_eq_zero_of_gaugeCurve [Fintype ι] [LinearOrder ι]
    [NeZero L] [NeZero N]
    (e : OpenPartialHomeomorph G E) {𝒯 : TowerMap ι G L} (h𝒯 : TowerCovariant L 𝒯)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {m : ℕ} (hm : m ≤ K)
    {γ : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → E}
    {v : LatticeLink (ι → ZMod (towerSize L N K)) ι → E}
    (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = 0)
    (u : ℝ → (ι → ZMod (towerSize L N K)) → G)
    (hu : ∀ t, ∀ x ∈ towerRoots L N K m, u t x = 1)
    (hcurve : ∀ᶠ t in 𝓝 (0 : ℝ),
      (fun l ↦ e.symm (γ t l) * U l) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u t) U)
    (he : e 1 = 0) : towerAverageDerivOfTower e 𝒯 U (K - m) v = 0 := by
  classical
  have hi : K - m ≤ K := by omega
  ext c
  rw [towerAverageDerivOfTower_apply]
  by_cases hc : DifferentiableAt ℝ (fun Y ↦ levelCoordOfTower e 𝒯 U (K - m) Y c) 0
  · refine HasFDerivAt.apply_eq_zero_of_eventually_comp_eq_zero hc.hasFDerivAt hγ hγ0 ?_
    filter_upwards [hcurve] with t ht
    have hroot (z : ι → ZMod (towerSize L N (K - m))) :
        u t (levelEmbedN L N K (K - m) z) = 1 :=
      hu t _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    simp only [levelCoordOfTower, ht, h𝒯 N K (u t) U (K - m) hi,
      gaugeTransform_apply, Function.comp_apply, hroot, one_mul, inv_one, mul_one,
      mul_inv_cancel, he]
  · simp [fderiv_zero_of_not_differentiableAt hc]

section Unitary

variable {A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- The double-contour coordinates are the instance of the tower coordinates. -/
theorem levelCoord_eq_levelCoordOfTower
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    levelCoord U i = levelCoordOfTower Unitary.openPartialHomeomorph (levelFieldN A L) U i :=
  rfl

/-- The double-contour linearised average is the instance of the tower linearisation. -/
theorem towerAverageDeriv_eq_towerAverageDerivOfTower
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    towerAverageDeriv U i =
      towerAverageDerivOfTower Unitary.openPartialHomeomorph (levelFieldN A L) U i :=
  rfl

omit [Fintype ι] in
/-- Differentiating covariance at a differentiable level gives the covariant gradient of the
restricted generator on that level. Its root-fixing case is the kernel identity below. -/
theorem towerAverageDerivOfTower_gaugeDirection_of_differentiable [Finite ι]
    [NeZero L] [NeZero N]
    {𝒯 : TowerMap ι (unitary A) L} (h𝒯 : TowerCovariant L 𝒯)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (hU : DifferentiableAt ℝ (levelCoordOfTower Unitary.openPartialHomeomorph 𝒯 U i) 0)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    towerAverageDerivOfTower Unitary.openPartialHomeomorph 𝒯 U i
      (gaugeDirection (Pi.single · 1) U ω) =
        gaugeDirection (Pi.single · 1) (𝒯 N K U i) (ω ∘ levelEmbedN L N K i) := by
  let := Fintype.ofFinite ι
  have hγ0 : gaugeCoord (Pi.single · 1) U ((0 : ℝ) • ω) = 0 := by
    simp [gaugeCoord_zero]
  have hQ : HasFDerivAt (levelCoordOfTower Unitary.openPartialHomeomorph 𝒯 U i)
      (towerAverageDerivOfTower Unitary.openPartialHomeomorph 𝒯 U i)
      (gaugeCoord (Pi.single · 1) U ((0 : ℝ) • ω)) := by
    rw [hγ0]
    exact hasFDerivAt_levelCoordOfTower Unitary.openPartialHomeomorph 𝒯 U i hU
  have hcomp := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
    (F := FineField ι A L N K)
    (E := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    0 hQ (hasDerivAt_gaugeCoord (Pi.single · 1) U ω)
  have hD := hasDerivAt_gaugeCoord (Pi.single · 1) (𝒯 N K U i)
    (ω ∘ levelEmbedN L N K i)
  refine hcomp.unique (hD.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_twistField_gaugeCoord (Pi.single · 1) U ω] with t ht
  funext c
  change Unitary.argSelfAdjoint (𝒯 N K (twistField U
    (gaugeCoord (Pi.single · 1) U (t • ω))) i c * (𝒯 N K U i c)⁻¹) = _
  rw [ht, h𝒯 N K (expGauge ω t) U i hi]
  rfl

/-- The linearised average of any unitary-valued covariant tower annihilates gauge directions
whose generators vanish at the roots. No analyticity premise is used; a derivative assertion
for the whole level is supplied separately by `hasFDerivAt_levelCoordOfTower`. -/
theorem towerAverageDerivOfTower_gaugeDirection [NeZero L] [NeZero N]
    {𝒯 : TowerMap ι (unitary A) L} (h𝒯 : TowerCovariant L 𝒯)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {m : ℕ} (hm : m ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (hω : ∀ x ∈ towerRoots L N K m, ω x = 0) :
    towerAverageDerivOfTower Unitary.openPartialHomeomorph 𝒯 U (K - m)
      (gaugeDirection (Pi.single · 1) U ω) = 0 := by
  apply towerAverageDerivOfTower_eq_zero_of_gaugeCurve Unitary.openPartialHomeomorph h𝒯 U hm
    (hasDerivAt_gaugeCoord (Pi.single · 1) U ω) (by simp [gaugeCoord_zero]) (expGauge ω)
  · intro t x hx
    simp [expGauge, hω x hx, selfAdjoint.expUnitary_zero]
  · exact eventually_twistField_gaugeCoord (Pi.single · 1) U ω
  · exact Unitary.argSelfAdjoint_one

/-- A nonconstant background on a nontrivial tower has nonzero finest linearisation.
The two links displayed in the conclusion witness nonconstancy. -/
theorem exists_nonconstant_towerAverageDerivOfTower_ne_zero :
    ∃ U : LatticeLink (Fin 1 → ZMod (towerSize 2 2 1)) (Fin 1) → unitary ℂ,
      U ⟨0, 0⟩ ≠ U ⟨1, 0⟩ ∧
        towerAverageDerivOfTower Unitary.openPartialHomeomorph (levelFieldN ℂ 2) U 1 ≠ 0 := by
  classical
  let U : LatticeLink (Fin 1 → ZMod (towerSize 2 2 1)) (Fin 1) → unitary ℂ :=
    fun l ↦ if l.site = 0 then -1 else 1
  have h10 : (1 : Fin 1 → ZMod (towerSize 2 2 1)) ≠ 0 := by
    intro h
    have h' := congrFun h 0
    change (1 : ZMod 4) = 0 at h'
    exact (by decide : (1 : ZMod 4) ≠ 0) h'
  refine ⟨U, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun u : unitary ℂ ↦ (u : ℂ)) h
    have h'' := congrArg Complex.re h'
    norm_num [U, h10, Unitary.coe_neg] at h''
  · rw [towerAverageDerivOfTower_self Unitary.openPartialHomeomorph (levelFieldN ℂ 2) U
      (fun V ↦ levelFieldN_self V) (by simpa [Unitary.openPartialHomeomorph] using Real.pi_pos)]
    intro h
    have h' := congrArg (fun f ↦ f (fun _ ↦ (1 : selfAdjoint ℂ)) ⟨0, 0⟩) h
    have h'' := congrArg (fun x : selfAdjoint ℂ ↦ (x : ℂ)) h'
    norm_num at h''

end Unitary

end LatticeGauge
