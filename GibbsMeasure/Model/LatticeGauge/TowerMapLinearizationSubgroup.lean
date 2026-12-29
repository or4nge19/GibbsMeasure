/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup

/-!
# Gauge directions in the linearisation of a subgroup-valued tower

The exponential chart is the existing `Unitary.subgroupExpChart`, on its own Lie algebra `E`.
Gauge directions are the existing `gaugeDirection`, read through the chart's inclusion `j`
and projection `p`. Differentiating a root-fixing gauge orbit gives the kernel identity for
any covariant tower. No regularity of the tower is assumed: at differentiable rows the proof
is the chain rule, and at other rows it uses the zero value of `fderiv`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-- The native subgroup chart reconstructs a gauge orbit from its projected principal
argument on a germ at the identity, for every finite lattice. -/
theorem eventually_twistField_subgroup_gaugeCoord
    {ι X G A E : Type*} [Finite ι] [Finite X] [AddGroup X]
    [Group G] [TopologicalSpace G] [CStarAlgebra A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : G →* unitary A) (j : E →ₗᵢ[ℝ] selfAdjoint A)
    (p : selfAdjoint A →L[ℝ] E) (hφ : Topology.IsEmbedding φ) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range φ)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : G, ‖(φ g : A) - 1‖ < r →
      j (p (Unitary.argSelfAdjoint (φ g))) = Unitary.argSelfAdjoint (φ g))
    (e₀ : ι → X) (U : LatticeLink X ι → G) (ω : X → E) :
    let e := Unitary.subgroupExpChart φ j p hφ hp hexp hrπ hr
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (fun l ↦ e.symm (p (gaugeCoord e₀ (φ ∘ U) (t • fun x ↦ j (ω x)) l)) * U l) =
        gaugeTransform LatticeLink.site (LatticeLink.target e₀)
          (fun x ↦ Unitary.expLift φ j hexp (t • ω x)) U := by
  intro e
  let W := φ ∘ U
  let Ω := fun x ↦ j (ω x)
  let u := fun t : ℝ ↦ fun x ↦ Unitary.expLift φ j hexp (t • ω x)
  have hu (t : ℝ) (x : X) : φ (u t x) = expGauge Ω t x := by
    simp only [u, Unitary.expLift_spec, map_smul, expGauge, Ω]
  have hmap (t : ℝ) :
      (fun l ↦ φ (gaugeTransform LatticeLink.site (LatticeLink.target e₀) (u t) U l)) =
        gaugeTransform LatticeLink.site (LatticeLink.target e₀) (expGauge Ω t) W := by
    funext l
    simp only [gaugeTransform_apply, map_mul, map_inv, hu, W, Function.comp_apply]
  have hnear (l : LatticeLink X ι) : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target e₀)
        (expGauge Ω t) W l * (W l)⁻¹ : unitary A) : A) - 1‖ < r := by
    have hc : ContinuousAt (fun t : ℝ ↦ ‖((gaugeTransform LatticeLink.site
        (LatticeLink.target e₀) (expGauge Ω t) W l * (W l)⁻¹ : unitary A) : A) - 1‖) 0 :=
      ((hasDerivAt_coe_gaugeCurve e₀ W Ω l).continuousAt.sub
      continuousAt_const).norm
    have hz : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e₀)
        (expGauge Ω 0) W l * (W l)⁻¹ : unitary A) : A) - 1‖ < r := by
      simpa [gaugeTransform_apply, expGauge, selfAdjoint.expUnitary_zero] using hr0
    exact hc.eventually (gt_mem_nhds hz)
  filter_upwards [eventually_all.2 hnear, eventually_twistField_gaugeCoord e₀ W Ω] with t ht htW
  funext l
  have hj : j (p (gaugeCoord e₀ W (t • Ω) l)) = gaugeCoord e₀ W (t • Ω) l := by
    have hg := hr (gaugeTransform LatticeLink.site (LatticeLink.target e₀) (u t) U l * (U l)⁻¹)
    have heq : φ (gaugeTransform LatticeLink.site (LatticeLink.target e₀) (u t) U l * (U l)⁻¹) =
        gaugeTransform LatticeLink.site (LatticeLink.target e₀) (expGauge Ω t) W l * (W l)⁻¹ := by
      rw [map_mul, map_inv, congrFun (hmap t) l]
      rfl
    rw [heq] at hg
    exact hg (ht l)
  apply hφ.injective
  change φ (Unitary.expLift φ j hexp (p (gaugeCoord e₀ W (t • Ω) l)) * U l) = _
  rw [map_mul, Unitary.expLift_spec, hj]
  exact (congrFun htW l).trans (congrFun (hmap t) l).symm

variable {ι G A E : Type*} [Fintype ι] [LinearOrder ι] [Group G] [TopologicalSpace G]
  [CStarAlgebra A] [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- Differentiating covariance in the native subgroup chart gives the full projected
covariant gradient. Differentiability is a premise, so the equation concerns a genuine
derivative at the supplied background. -/
theorem towerAverageDerivOfTower_subgroup_gaugeDirection_of_differentiable
    [Finite ι]
    (φ : G →* unitary A) (j : E →ₗᵢ[ℝ] selfAdjoint A)
    (p : selfAdjoint A →L[ℝ] E) (hφ : Topology.IsEmbedding φ) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range φ)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : G, ‖(φ g : A) - 1‖ < r →
      j (p (Unitary.argSelfAdjoint (φ g))) = Unitary.argSelfAdjoint (φ g))
    {𝒯 : TowerMap ι G L} (h𝒯 : TowerCovariant L 𝒯)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {i : ℕ} (hi : i ≤ K)
    (hU : DifferentiableAt ℝ (levelCoordOfTower
      (Unitary.subgroupExpChart φ j p hφ hp hexp hrπ hr) 𝒯 U i) 0)
    (ω : (ι → ZMod (towerSize L N K)) → E) :
    let e := Unitary.subgroupExpChart φ j p hφ hp hexp hrπ hr
    towerAverageDerivOfTower e 𝒯 U i
      (fun l ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ U) (fun x ↦ j (ω x)) l)) =
        fun c ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ 𝒯 N K U i)
          (fun x ↦ j (ω (levelEmbedN L N K i x))) c) := by
  intro e
  let := Fintype.ofFinite ι
  let Ω := fun x ↦ j (ω x)
  let γ := fun t : ℝ ↦ fun l ↦ p (gaugeCoord (Pi.single · 1) (φ ∘ U) (t • Ω) l)
  let u := fun t : ℝ ↦ fun x ↦ Unitary.expLift φ j hexp (t • ω x)
  have hγ : HasDerivAt γ
      (fun l ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ U) Ω l)) 0 :=
    hasDerivAt_pi.2 fun l ↦ p.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_pi.1 (hasDerivAt_gaugeCoord (Pi.single · 1) (φ ∘ U) Ω)) l)
  have hγ0 : γ 0 = 0 := by
    funext l
    simp [γ, gaugeCoord_zero]
  have hQ : HasFDerivAt (levelCoordOfTower e 𝒯 U i)
      (towerAverageDerivOfTower e 𝒯 U i) (γ 0) := by
    rw [hγ0]
    exact hasFDerivAt_levelCoordOfTower e 𝒯 U i hU
  have hcomp := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
    (F := LatticeLink (ι → ZMod (towerSize L N K)) ι → E)
    (E := LatticeLink (ι → ZMod (towerSize L N i)) ι → E) 0 hQ hγ
  have hD : HasDerivAt
      (fun t : ℝ ↦ fun c ↦ p (gaugeCoord (Pi.single · 1) (φ ∘ 𝒯 N K U i)
        (t • fun x ↦ Ω (levelEmbedN L N K i x)) c))
      (fun c ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ 𝒯 N K U i)
        (fun x ↦ Ω (levelEmbedN L N K i x)) c)) 0 :=
    hasDerivAt_pi.2 fun c ↦ p.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_pi.1 (hasDerivAt_gaugeCoord (Pi.single · 1) (φ ∘ 𝒯 N K U i)
        (fun x ↦ Ω (levelEmbedN L N K i x)))) c)
  apply hcomp.unique
  apply hD.congr_of_eventuallyEq
  filter_upwards [eventually_twistField_subgroup_gaugeCoord φ j p hφ hp hexp
    hr0 hrπ hr (Pi.single · 1) U ω] with t ht
  funext c
  change e (𝒯 N K (fun l ↦ e.symm (γ t l) * U l) i c * (𝒯 N K U i c)⁻¹) = _
  rw [ht, h𝒯 N K (u t) U i hi]
  change p (Unitary.argSelfAdjoint (φ
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u t ∘ levelEmbedN L N K i) (𝒯 N K U i) c * (𝒯 N K U i c)⁻¹))) = _
  simp only [gaugeCoord, gaugeTransform_apply, map_mul, map_inv, u, Function.comp_apply,
    Unitary.expLift_spec, map_smul, Ω, Pi.smul_apply]

/-- The kernel identity for a covariant tower valued in a subgroup of a unitary group.
Its domain and range are fields in the subgroup's Lie algebra, with no added coordinates. -/
theorem towerAverageDerivOfTower_subgroup_gaugeDirection
    (φ : G →* unitary A) (j : E →ₗᵢ[ℝ] selfAdjoint A)
    (p : selfAdjoint A →L[ℝ] E) (hφ : Topology.IsEmbedding φ) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range φ)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : G, ‖(φ g : A) - 1‖ < r →
      j (p (Unitary.argSelfAdjoint (φ g))) = Unitary.argSelfAdjoint (φ g))
    {𝒯 : TowerMap ι G L} (h𝒯 : TowerCovariant L 𝒯)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {m : ℕ} (hm : m ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → E)
    (hω : ∀ x ∈ towerRoots L N K m, ω x = 0) :
    towerAverageDerivOfTower (Unitary.subgroupExpChart φ j p hφ hp hexp hrπ hr) 𝒯 U (K - m)
      (fun l ↦ p (gaugeDirection (Pi.single · 1) (fun l ↦ φ (U l)) (fun x ↦ j (ω x)) l)) =
        0 := by
  classical
  let W := fun l ↦ φ (U l)
  let Ω := fun x ↦ j (ω x)
  let γ := fun t : ℝ ↦ fun l ↦ p (gaugeCoord (Pi.single · 1) W (t • Ω) l)
  let u := fun t : ℝ ↦ fun x ↦ Unitary.expLift φ j hexp (t • ω x)
  have hγ : HasDerivAt γ
      (fun l ↦ p (gaugeDirection (Pi.single · 1) W Ω l)) 0 := by
    refine hasDerivAt_pi.2 fun l ↦ ?_
    exact p.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_pi.1
      (hasDerivAt_gaugeCoord (Pi.single · 1) W Ω)) l)
  have hγ0 : γ 0 = 0 := by
    funext l
    simp [γ, gaugeCoord_zero]
  apply towerAverageDerivOfTower_eq_zero_of_gaugeCurve
    (Unitary.subgroupExpChart φ j p hφ hp hexp hrπ hr) h𝒯 U hm hγ hγ0 u
  · intro t x hx
    apply hφ.injective
    simp [u, hω x hx, Unitary.expLift_spec, selfAdjoint.expUnitary_zero]
  · exact eventually_twistField_subgroup_gaugeCoord φ j p hφ hp hexp hr0 hrπ hr
      (Pi.single · 1) U ω
  · change p (Unitary.argSelfAdjoint (φ 1)) = 0
    rw [map_one, Unitary.argSelfAdjoint_one, map_zero]

end LatticeGauge
