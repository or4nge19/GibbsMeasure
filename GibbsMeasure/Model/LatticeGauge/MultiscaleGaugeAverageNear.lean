/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingKernelCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet

/-!
# The print's average of gauge transformations from the plaquettes near the positive layers

The kernel `gaugeAverageKernel` (the print's `Q'_j(U)`, T. Bałaban, CMP 99 (1985), 389,
(3.18)–(3.19)) at a field whose plaquettes are small within `rP ℓ(y)` of the sites `y` of positive
layer only: an averaging kernel of the cells, its gauge directions vanish on the sites of layer
`0`, and the `1`-form operator with this average is bounded below.

* `exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near`;
* `eq_zero_of_averageOn_cellKernelMatrix_gaugeAverageKernel_mulVec_eq_zero`;
* `exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near`;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_near`.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped Real Topology

namespace LatticeGauge.Multiscale

open Abelian

section Instance

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- `exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map` from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 4 (d + 1) L`. -/
theorem exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      ∀ rP : ℝ, 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          B) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  obtain ⟨γ, ε₀, hγ, hε₀, hcell⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map
      ι κ ρ hCρ hρ hL ha
  let r : ℝ := 4 * (Fintype.card ι + 1) * L
  refine ⟨γ, ε₀ / (L : ℝ) ^ 2, 2 * r * L, hγ, by positivity,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ rP hrP hU ↦ ?_⟩
  refine hcell N K k Ω hgeom hkK o ho ho' F hF U (L ^ 2 * ε)
    (by positivity) (by rwa [le_div_iff₀ (by positivity), mul_comm] at hε₁)
    (fun c _ hc0 p hp ↦ ?_)
  refine (hU p ⟨c, hc0, hp.trans (mul_le_mul_of_nonneg_right hrP
    (layerScale_pos (by omega) c).le)⟩).trans ?_
  rw [torusDist_comm] at hp
  exact div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested hsep
    (by dsimp only [r]; positivity) le_rfl hp hε

end Instance

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The gauge directions of the print's average vanish on the sites of layer `0`**: its rows at
a site of layer `0` are unit rows (`cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero`). -/
theorem eq_zero_of_averageOn_cellKernelMatrix_gaugeAverageKernel_mulVec_eq_zero {B : Type*}
    [CStarAlgebra B] {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {μ : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ}
    (hμ : averageOn univ L k Ω
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) *ᵥ μ = 0)
    (x : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))})
    (hx : layer k Ω x.1.1 = 0) : μ x = 0 := by
  have hc : layerCorner L k Ω x.1.1 = x.1.1 := by
    ext μ
    simp [layerCorner, blockCorner, hx]
  have hrow : ∀ y : (ι → ZMod (towerSize L N K)) × κ,
      cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) x.1 y =
        if y = x.1 then 1 else 0 := fun y ↦ by
    have h := cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U ρ hx x.1.2 y
    rwa [Prod.mk.eta] at h
  have h := congrFun hμ ⟨x.1, hc, mem_univ _⟩
  simp only [averageOn, mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at h
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by
    rw [hrow, ite_eq_right (fun h ↦ hy (Subtype.ext h)), zero_mul]) (fun h ↦ absurd (mem_univ x) h),
    hrow, ite_eq_left rfl, one_mul] at h
  exact h

/-- **The averaging of the cells and the weighted bound of `(Q' G'² Q'*)⁻¹` at the print's
average**, from the plaquettes within `rP ℓ(y)` of a site `y` of positive layer,
`rP ≥ 4 (d + 1) L`: the form of
`exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map` read from
`exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near`. -/
theorem exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ CK ϱ₀ ε₁ : ℝ, 0 < γ ∧ 0 ≤ CK ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      ∀ rP : ℝ, 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ ∧
        ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
        IsUnit (cornerGreenSq S L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a) ∧
        ∀ f : CornerIndex L k Ω S κ → ℂ,
          ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
              ‖((cornerGreenSq S L k Ω (ρ ∘ U)
                (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ))
                  a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨γ₀, ε₀, ϱ₁, -, hε₀, HM⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ ρ hCρ hρ hL ha
  obtain ⟨γ, CK, ϱ₂, ε₂, hγ, hCK, hε₂, HK⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near (ι := ι)
      (MonoidHom.id (unitary A)) (fun N K F U j x ↦ contourFrame _ L N K F U j x ρ) hC hCρ hρ hL
      ha
  refine ⟨γ, CK, max ϱ₁ ϱ₂, min ε₀ ε₂, hγ, hCK, lt_min hε₀ hε₂,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hεε rP hrP hU ↦ ?_⟩
  have hsepr : ∀ {r : ℝ}, r ≤ max ϱ₁ ϱ₂ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hM := (HM N K k Ω hgeom hkK (hsepr (le_max_left _ _)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) rP hrP hU).1
  have hM' : IsAveragingKernel o L k Ω (fun l ↦ ρ (MonoidHom.id (unitary A) (U l)))
      (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x ρ)
      (Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 * ε) := by
    rw [mul_assoc _ ((L : ℝ) ^ 2) ε]
    exact hM
  have hd : (Fintype.card ι : ℝ) ≤ 4 * ((Fintype.card ι : ℝ) + 1) * L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (one_le_two.trans hL)
    nlinarith only [this, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  exact HK N K k Ω hgeom hkK (hsepr (le_max_right _ _)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) rP (hd.trans hrP) hU hM'

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The `1`-form operator with the print's average is bounded below from the plaquettes near the
positive layers**: the bound of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_plaquette_map` with the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer only, `rP ≥ 4 (d + 1) L + 3`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_near
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖)
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → 4 * L ^ k ≤ towerSize L N K →
      o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B,
      ∀ rP : ℝ, 4 * ((Fintype.card ι : ℝ) + 1) * L + 3 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (ρ ∘ U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
            (levelLineSumMatrix univ o L k Ω (ρ ∘ U)) a *ᵥ v)) := by
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨γ₀, ε₀, ϱ₁, -, hε₀, HM⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ ρ hCρ hρ hL one_pos
  obtain ⟨K₃, ϱ₂, ε₂, hK₃, hε₂, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_near (ι := ι)
      (MonoidHom.id (unitary B)) (fun N K F U j x ↦ contourFrame _ L N K F U j x ρ) hC hCρ hρ hL
      ha
  refine ⟨K₃, max ϱ₁ ϱ₂, min ε₀ ε₂, hK₃, lt_min hε₀ hε₂,
    fun N K _ k Ω o hgeom hkK h4L ho ho' ϱ hϱ hsep F hF U rP hrP hU v ↦ ?_⟩
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hr1 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP :=
    le_trans (le_add_of_nonneg_right (by norm_num)) hrP
  have hr2 : 4 * (Fintype.card ι : ℝ) * L + 3 ≤ rP := le_trans (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith only [this]) hrP
  have hM := (HM N K k Ω hgeom hkK (hsepr ((le_max_left _ _).trans hϱ)) o ho ho' F hF U
    (min ε₀ ε₂) (lt_min hε₀ hε₂).le (min_le_left _ _) rP hr1 hU).1
  have hM' : IsAveragingKernel o L k Ω (fun l ↦ ρ (MonoidHom.id (unitary B) (U l)))
      (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x ρ)
      (Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 * min ε₀ ε₂) := by
    rw [mul_assoc _ ((L : ℝ) ^ 2) (min ε₀ ε₂)]
    exact hM
  exact H N K k Ω o hgeom hkK h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U
    (min ε₀ ε₂) (lt_min hε₀ hε₂).le (min_le_right _ _) rP hr2 hU hM'
    (fun μ hμ x hx ↦
      eq_zero_of_averageOn_cellKernelMatrix_gaugeAverageKernel_mulVec_eq_zero hgeom F U ρ hμ x hx)
    v

attribute [local instance] instDecidableEqLevelBondRows in
/-- `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum` from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer,
`rP ≥ (d + 1) (3 (8 d + 6) + 5 L + 2) + 1`: no hypothesis far from the positive layers. -/
theorem
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_of_near
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ rP : ℝ, ((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L
        + 2) + 1 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
          (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₁, ϱ₁, ε₃, hK₁, hε₃, H1⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_near
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨χ, -, r, hr, H2⟩ :=
    exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add_of_pos (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  -- the smallness of `ε₀` by continuity at `0`
  have hev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < c := fun f hf h0 c hc ↦
    (hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))
  have ev1 := hev (fun ε ↦ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε)
    (by fun_prop) (by simp) (1 / 3) (by norm_num)
  have ev2 := hev (fun ε ↦ 2 * ε) (by fun_prop) (by simp) (stepCompareRadius ι A L)
    (stepCompareRadius_pos L)
  have ev3 := hev (fun ε ↦ 8 * (Fintype.card ι + 1) ^ 2 * ε) (by fun_prop) (by simp) r hr
  have ev4 := hev (fun ε ↦ (Fintype.card ι : ℝ) * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) (by fun_prop) (by simp) 1
    one_pos
  have ev5 := hev (fun ε ↦ ε / (L : ℝ) ^ 2) (by fun_prop) (by simp) (min ε₃ εa)
    (lt_min hε₃ hεa)
  have ev6 := hev (fun ε ↦ K₁ * (16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε) *
            Real.exp (blockSumCompareConst ι A L ε
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
              2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε))) ^ 2)))
    (by unfold blockSumCompareConst; fun_prop) (by simp [blockSumCompareConst]) (1 / 2)
    (by norm_num)
  obtain ⟨ε₀, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hpos⟩ :=
    (((((((ev1.and ev2).and ev3).and ev4).and ev5).and ev6).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have hpos' : 0 < ε₀ := hpos
  have hε₁ : 0 < ε₀ / (L : ℝ) ^ 2 := div_pos hpos' (by positivity)
  have h5' : ε₀ / (L : ℝ) ^ 2 < min ε₃ εa := h5
  refine ⟨8 * K₁, max (max ϱ₁ (((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) :
      ℝ) + 5 * L + 2)) + 1) * L)) ϱa, ε₀ / (L : ℝ) ^ 2, by linarith, hε₁,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U rP hrP hU Q hQ v ↦ ?_⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hr3 : 4 * ((Fintype.card ι : ℝ) + 1) * L + 3 ≤ rP := le_trans (by
    push_cast
    nlinarith only [hd0, hL0', mul_nonneg hd0 hL0', mul_nonneg hd0 hd0]) hrP
  have hr4 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP :=
    le_trans (le_add_of_nonneg_right (by norm_num)) hr3
  obtain ⟨hϱ12, hϱa⟩ := max_le_iff.1 hϱ
  obtain ⟨hϱ1, hϱ2⟩ := max_le_iff.1 hϱ12
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₃ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₃ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p hp).trans (div_le_div_of_nonneg_right (h5'.le.trans (min_le_left _ _)) (sq_nonneg _))
  -- the operator with the covariant line sums at the print's average
  have hS : ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₁ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (fun l ↦
          selfAdjoint.adjointColour b τ hτ hb (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb)))
        (levelLineSumMatrix univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) a *ᵥ
          v)) :=
    H1 N K k Ω o hgeom hkK h4L ho ho' ϱ hϱ1 hsep F hF U rP hr3 hU₃ v
  -- the Landau projection of the print's average at the coupling `a` is a star projection
  obtain ⟨-, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U (ε₀ / (L : ℝ) ^ 2) hε₁.le
    (h5'.le.trans (min_le_right _ _)) rP hr4 hU
  have hP : IsStarProjection (multiscaleLandauProjection univ L k Ω (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (U l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) a) :=
    isStarProjection_multiscaleLandauProjection univ (hKa univ (fun x _ ↦ mem_univ x)).1
  -- the forms of the two operators
  have hT : ∀ Q' : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q' a *ᵥ v)) =
        1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
              (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
                (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ
            (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
              κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q' *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) r‖ ^ 2 := fun Q' ↦ by
    rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective]
    exact re_star_dotProduct_half_gaugeFixed_mulVec ((torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id (Subtype.val :
          {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N
              K)))} → (ι → ZMod (towerSize L N K)) × κ)) (covariantCurlMatrix (Pi.single · 1)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) Q'
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq _
  have hTc := hT (levelLineSumMatrix univ o L k Ω (fun l ↦
    selfAdjoint.adjointColour b τ hτ hb (U l)))
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq] at hTc
  rw [hTc] at hS
  rw [hT Q]
  -- the covariant energy against the print's at the extension of `v`
  have hR0 : (0 : ℝ) ≤ (((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L
      + 2)) := by positivity
  have h3c := H2 N K hN hkK Ω U hpos'.le h1.le h2 h3 le_rfl hN2 le_rfl h4.le
    (fun j _ hj1 y μ hlb p hp ↦ by
      have h := norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near hgeom.nested hsep
        (by omega : 1 ≤ L) hR0 hϱ2 hε₁.le hrP hU hj1 hlb p hp
      rwa [show (L : ℝ) ^ 2 * (ε₀ / (L : ℝ) ^ 2) = ε₀ by field_simp] at h)
    ho ho' ha.le Q hQ (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N
        K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)
  have hext := sum_mul_norm_sq_extend Subtype.val_injective
    (fun x : (((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ (layerScale L k Ω x.1.1 ^ 2)⁻¹) v
  rw [hext] at h3c
  -- the absorption
  have hF0 : 0 ≤ 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
      ∑ x, ‖(multiscaleLandauProjection univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
        (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW0 : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      0 ≤ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a := fun r ↦ by
    unfold levelBondWeight
    exact div_nonneg ha.le (by positivity)
  have hE0 : 0 ≤ ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ (Function.extend
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) r‖ ^ 2 :=
    sum_nonneg fun r _ ↦ mul_nonneg (hW0 r) (sq_nonneg _)
  have hS0 : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  generalize 16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
              2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2) = C' at h3c h6
  clear hr3 hr4 hrP hd0 hL0' hR0
  have := mul_le_mul_of_nonneg_left h3c hK₁.le
  have := mul_le_mul_of_nonneg_right h6.le hS0
  nlinarith [mul_nonneg hK₁.le hF0, mul_nonneg hK₁.le hE0]

attribute [local instance] instDecidableEqLevelBondRows in
/-- `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on` from
the plaquettes within `rP ℓ(y)` of a site `y` of positive layer only: with `rP` and `Sᶜ` separated
from `Ω 1` by more than `rP L + 2`, these are plaquettes of `S` (`T_S` reads `U` near `S` only). -/
theorem
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on_of_near
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ rP : ℝ, ((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L
        + 2) + 1 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_of_near
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨K₃, max ϱ₀ ϱa, min ε₁ εa, hK₃, lt_min hε₁ hεa,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U rP hrP hU S hS hsepS Q hQ v ↦
      ?_⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hr3 : 4 * ((Fintype.card ι : ℝ) + 1) * L + 3 ≤ rP := le_trans (by
    push_cast
    nlinarith only [hd0, hL0', mul_nonneg hd0 hL0', mul_nonneg hd0 hd0]) hrP
  have hr4 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP :=
    le_trans (le_add_of_nonneg_right (by norm_num)) hr3
  obtain ⟨hϱ0, hϱa⟩ := max_le_iff.1 hϱ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p hp).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  obtain ⟨hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U _ (lt_min hε₁ hεa).le
    (min_le_right _ _) rP hr4 hU
  have hBS := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hKS := (hKa S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx).1
  have hKT := (hKa univ fun x _ ↦ mem_univ x).1
  -- the rows of the line sums of the torus that are not rows of `S` vanish on the `1`-forms of `S`
  have hQT : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ,
        ((Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) :
          Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
            (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) r p.1 = 0 := by
    intro r hr p
    have hT := r.1.2
    have hj : (r.1.1.1.1 : ℕ) = 0 := by
      by_contra hj
      exact hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
        IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
    have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
      have hn : ¬ (r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S) :=
        fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
      simpa only [hj, pow_zero, one_smul, not_or] using hn
    have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rcases p.2 with h' | h'
      · rw [h1] at h'
        exact hends.1 h'
      · rw [h1, h2] at h'
        exact hends.2 h'
    simp only [Matrix.of_apply]
    rw [towerLevelLineSum_entry_eq_zero_of_level_zero b U hj _ _ _ _ hp, Complex.ofReal_zero]
  -- the operator on `S` is the compression of the operator of the torus
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) hgeom hS hsepS
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦ cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) hBS hBT hKS hKT Q _
    (by subst hQ; ext r p; rfl) hQT
  have hinj : Function.Injective (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have hsum := sum_extend_zero hinj v
    (fun (x : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) (w : ℂ) ↦
      (layerScale L k Ω x.1.1.1 ^ 2)⁻¹ * ‖w‖ ^ 2) (fun _ ↦ by simp)
  rw [hcomp, star_dotProduct_submatrix_mulVec hinj]
  exact hsum.symm.trans_le (H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U rP hrP
    hU₀ _ rfl
    (Function.extend (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) v 0))

end LatticeGauge.Multiscale
