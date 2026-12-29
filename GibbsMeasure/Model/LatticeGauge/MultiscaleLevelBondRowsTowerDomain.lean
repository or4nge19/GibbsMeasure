/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellKernelWardDomain
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageCoarse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved

/-!
# The tower rows on a domain are in the class

The tower block-sum averages of the contour family over the block average (0.4) of CMP 109
(1987), on the bonds meeting a domain `S ⊇ Ω₁`, are in `IsLevelBondRowsOn S` at small plaquettes:
the rows of the torus (`exists_isLevelBondRows_towerLevelLineSum_of_plaquette`) restrict to `S`
(`IsLevelBondRows.isLevelBondRowsOn_submatrix`), the corner entries of the gauge average being
onto and its kernel form holding on the torus.

* `IsAveragingKernel.surjective_apply_self`: the corner entries of an averaging kernel within
  `δ < 1` of the axial transport are onto;
* `mulVec_torusDiffMatrix_mulVec_eq_zero_of_averageOn_univ`: the kernel form on the torus, read
  on all sites;
* `exists_isLevelBondRowsOn_towerLevelLineSum_of_plaquette`: the class on `S`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **The corner entries of an averaging kernel are onto** when it is within `δ < 1` of the axial
transport: `M c c` is within `δ` of the unitary `W T(c)`, hence a unit. -/
theorem IsAveragingKernel.surjective_apply_self {o : List ι} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {δ : ℝ}
    (h : IsAveragingKernel o L k Ω U M δ) (hδ : δ < 1) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) : Function.Surjective (M c c) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ κ) with hs | hs
  · exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℂ κ)
  have : Nontrivial (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
    ⟨⟨1, 0, fun h1 ↦ he (by simpa using DFunLike.congr_fun h1 e)⟩⟩
  obtain ⟨W, hW⟩ := h.near c hc
  have hV : ‖M c c - ((Unitary.toUnits (W * layerTransport o L k Ω U c) :
      (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)ˣ) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ <
      ‖(((Unitary.toUnits (W * layerTransport o L k Ω U c))⁻¹ :
        (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)ˣ) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖⁻¹ := by
    have h1 : (((Unitary.toUnits (W * layerTransport o L k Ω U c))⁻¹ :
        (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)ˣ) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
        (((W * layerTransport o L k Ω U c)⁻¹ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := rfl
    rw [h1, CStarRing.norm_coe_unitary, inv_one]
    exact (hW c hc).trans_lt hδ
  intro y
  refine ⟨((((Unitary.toUnits (W * layerTransport o L k Ω U c)).ofNearby (M c c) hV)⁻¹ :
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)ˣ) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y, ?_⟩
  exact DFunLike.congr_fun
    ((Unitary.toUnits (W * layerTransport o L k Ω U c)).ofNearby (M c c) hV).mul_inv y

/-- **The kernel form on the torus, read on all sites**: if `Q (D v) = 0` for every gauge
function `v` of the sites of `univ` with `Q'↾ v = 0`, then `Q (D w) = 0` whenever `Q' w = 0`. -/
theorem mulVec_torusDiffMatrix_mulVec_eq_zero_of_averageOn_univ [DecidableEq κ] {ρ : Type*}
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ}
    (h : ∀ v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      averageOn univ L k Ω Q' *ᵥ v = 0 →
        Q *ᵥ ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ v) = 0)
    (w : (ι → ZMod n) × κ → ℂ) (hw : Q' *ᵥ w = 0) : Q *ᵥ (torusDiffMatrix U *ᵥ w) = 0 := by
  have hv : averageOn univ L k Ω Q' *ᵥ
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ w x.1) = 0 :=
    funext fun i ↦ by
      rw [averageOn_univ_mulVec]
      exact congrFun hw i.1
  have he : (torusDiffMatrix U).submatrix id Subtype.val *ᵥ
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ w x.1) =
      torusDiffMatrix U *ᵥ w := by
    ext r
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) fun x ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  rw [← he]
  exact h _ hv

end Kernel

section Instance

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The tower rows on a domain are in the class at small plaquettes**: the tower block-sum
averages of the contour family over the block average (0.4) of CMP 109 (1987), on the bonds of
the levels meeting a domain `S ⊇ Ω₁`, with the cell kernel of `gaugeAverageKernel`, are in
`IsLevelBondRowsOn S` at `R = 2 (d + 1) L` and every `q > 0`, the constants first (the rows of
CMP 99 (1985), 389, (3.15) on `Ω₀ = S`, at the carrier's reading). The plaquette hypothesis is
read on the whole torus. -/
theorem exists_isLevelBondRowsOn_towerLevelLineSum_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
    ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsLevelBondRowsOn S L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q := by
  obtain ⟨KQ, hKQ, H⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₀, ε₁, hε₁, HP⟩ := exists_gaugeComplementHessian_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨_γa, _CKa, ϱa, εa, -, -, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) 𝒜 hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H'⟩ := H q hq
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min α₁ (min ε₁ (min εa (1 / (D + 1)))) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact lt_min hα₁ (lt_min hε₁ (lt_min hεa (by positivity)))
  have hαα₁ : α ≤ α₁ := by
    rw [hα]
    exact min_le_left _ _
  have hαε₁ : α ≤ ε₁ := by
    rw [hα]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hαa : α ≤ εa := by
    rw [hα]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαD : α ≤ 1 / (D + 1) := by
    rw [hα]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ : 4 * (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * α) < 1 := by
    have e : 4 * (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * α) = D * α := by
      rw [hD]
      ring
    rw [e]
    calc D * α ≤ D * (1 / (D + 1)) := mul_le_mul_of_nonneg_left hαD hD0
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
  refine ⟨α, max ϱ₂ (max ϱ₀ ϱa), max ν₁ (12 * L + 16 * Fintype.card ι + 16), hα0,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW S hS Q hQ ↦ ?_⟩
  have hWle : ∀ β : ℝ, α ≤ β → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        β / layerScale L k Ω p.site ^ 2 := fun β hβ p ↦
    (hW p).trans (div_le_div_of_nonneg_right hβ (by positivity))
  have hNs := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK
    (le_of_max_le_right hN)
  obtain ⟨Qt, hQt⟩ : ∃ Qt : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qt = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) := ⟨_, rfl⟩
  have hcls := H' N K k Ω hgeom hkK (le_of_max_le_left hN) ϱ (le_of_max_le_left hϱ) hsep o ho ho'
    W (hWle α₁ hαα₁) Qt hQt
  have hP := HP N K hNs.1 hNs.2.1 k Ω hkK hgeom hNs.2.2.1 ϱ
    ((le_max_left _ _).trans (le_of_max_le_right hϱ)) hsep W (hWle ε₁ hαε₁) Qt hQt
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 x hx y hy ↦ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_of_max_le_right hϱ)) (by positivity)).trans_lt
        (hsep j h1 h2 x hx y hy)
  have hAK := (Ha N K k Ω hgeom hkK hsepa o ho ho' contourFamily isContourChoice_contourFamily W
    α hα0.le hαa (hWle α le_rfl)).1
  have hQS : Q = Qt.submatrix (fun r : LevelBond S L k Ω × κ ↦
      ((⟨r.1.1, r.1.2.mono (subset_univ S)⟩ :
        LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω), r.2)) id := by
    subst hQ hQt
    rfl
  rw [hQS]
  exact hcls.isLevelBondRowsOn_submatrix hgeom hS (fun c hc ↦ hAK.surjective_apply_self hδ hc)
    (mulVec_torusDiffMatrix_mulVec_eq_zero_of_averageOn_univ hP.2.2.1)

end Instance

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.IsAveragingKernel.surjective_apply_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsAveragingKernel.surjective_apply_self

/-- info:
'LatticeGauge.Multiscale.mulVec_torusDiffMatrix_mulVec_eq_zero_of_averageOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_torusDiffMatrix_mulVec_eq_zero_of_averageOn_univ

/-- info:
'LatticeGauge.Multiscale.exists_isLevelBondRowsOn_towerLevelLineSum_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isLevelBondRowsOn_towerLevelLineSum_of_plaquette
