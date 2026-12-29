/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel

/-!
# The coarse operator `Q' G' Q'*` of Bałaban's averaging

T. Bałaban, CMP 99 (1985), 389, (3.19)–(3.25) and Theorem 3.2: the averaging `Q'_j(U)` of the
colour fields is the linear part of the average of gauge transformations of CMP 98 (1985), 17,
(78)–(80), the contour variable through the averaged fields, averaged over a choice of contours
(`gaugeAverageKernel`: one axial word, or the family of CMP 109 (0.4)). It is an
averaging kernel within `δ = 2 d (d + 4 π (d + 1)²) ε₀` of the axial cell sum
(`isAveragingKernel_gaugeAverageKernel`), so the lower bound of `Q' G' Q'*`, stated once for every
averaging kernel (`sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel`), holds for it with
the factor `1 - 4 δ - δ²` (`sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel`), on the tower
of tori of sides `L^K N`, under the plaquette hypothesis of `exists_norm_gaugeAverageKernel_sub_le`.
-/

@[expose] public section

open Finset Matrix Real SimpleGraph

namespace LatticeGauge

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The lower bound of `Q' G' Q'*` for Bałaban's averaging** `Q'_j(U)` (CMP 99 (1985), 389,
(3.19), Theorem 3.2): with `δ = 2 d (d + 4 π (d + 1)²) ε₀`, `4 δ + δ² ≤ 1` and the hypotheses of
`isCellAverage_gaugeAverageKernel`,
`(1 - 4 δ - δ²) ∑_i ℓ_i^{d+2} ‖f i‖² / (36^d (4 d (6 + d² ε₀²) + a)) ≤ Re ⟨f, Q' G' Q'* f⟩`. -/
theorem sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] [NeZero L]
    [NeZero N] {o : List ι} {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (hδ1 : 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) +
      (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (ρ ∘ U) (cellKernelMatrix L k Ω
      (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ)
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ i, (1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀))
        - (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
        (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) /
          (36 ^ Fintype.card ι *
            (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * (Cρ * ε₀) ^ 2) + a))) *
        ‖f i‖ ^ 2 ≤
      RCLike.re (star f ⬝ᵥ (cornerGreen S L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a *ᵥ f)) := by
  have hLd : (2 : ℝ) ≤ L := by exact_mod_cast hL
  refine sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (mul_nonneg hCρ hε₀)
    (fun c hc p hp ↦ ?_)
    (isAveragingKernel_gaugeAverageKernel_map ρ hCρ hρ hF hgeom hkK hL hN ho ho' hε₀ hC hU)
    (by positivity) hδ1
    ha hγ hQ S hS f
  have he : plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p =
      ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
      map_pathHolonomy]
  rw [he]
  refine (hρ _).trans ((mul_le_mul_of_nonneg_left (hU c hc p ?_) hCρ).trans_eq (by ring))
  refine (torusDist_site_le_of_inCornerBox hp).trans ?_
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ layer k Ω c := by positivity
  have hd : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by nlinarith
  rw [layerScale]
  push_cast
  exact mul_le_mul_of_nonneg_right hd hP

/-- The identity representation specialization, with its original statement. -/
theorem sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel [Nonempty ι] [NeZero L]
    [NeZero N] {o : List ι} {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (hδ1 : 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) +
      (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a γ)
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ i, (1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀)
        - (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2) *
        (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) /
          (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) *
        ‖f i‖ ^ 2 ≤
      RCLike.re (star f ⬝ᵥ (cornerGreen S L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a *ᵥ f)) := by
  have h := sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel_map
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hF hgeom hkK hL hN ho ho' hε₀ hC hU
  simp only [MonoidHom.coe_id, Function.id_comp, one_mul] at h
  delta _root_.id at h
  exact h hδ1 ha hγ hQ S hS f

/-- The nearest-neighbour graph of the torus of side `L^K N`. -/
local notation "𝕋" =>
  addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))

/-- **Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`, for Bałaban's averaging** `Q'_j(U)`
(`gaugeAverageKernel`, CMP 98 (78), CMP 99 (3.19)): with `δ = 2 d (d + 4 π (d + 1)²) ε₀`,
`4 δ + δ² < 1`, the hypotheses of `sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel` and the
rate conditions of `norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower` at the lower bound
`c₀ = (1 - 4 δ - δ²) cornerLowerConst d ε₀ a`, `(Q' G'² Q'*)⁻¹` decays exponentially in the layer
distance between the weighted norms `∑ ‖·‖² / (c₂ ℓ^{d+4})`, uniformly in `N`, `k`, the domains,
`S` and the field. -/
theorem norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_gaugeAverageKernel_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι]
    [Nonempty κ] [NeZero L] [NeZero N] {o : List ι} {Fc : (ι → ℤ) → Finset (List (ι × Bool))}
    (hFc : IsContourChoice Fc)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (hδ1 : 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) +
      (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2 < 1)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (ρ ∘ U) (cellKernelMatrix L k Ω
      (fun c x ↦ gaugeAverageKernel L N K Fc k Ω U c x ρ)) a γ)
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L
      ((1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) -
        (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
        cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a) a γ ε ϱ ε' η < 1)
    (hrate₂ : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond₂ : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (hrate₃ : 0 < ε - Real.log L / (ϱ - 1))
    (hcond₃ : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    {ε'' η'' : ℝ} (hε'' : 0 ≤ ε'') (hη'' : 0 < η'')
    (ha'' : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) -
      ε'' - η'')
    (hcond'' : 2 * Fintype.card ι * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
      (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1))
    (hs'' : cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L
      ((1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) -
        (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
        cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a) a γ ε ϱ ε' η ε'' η'' < 1)
    {F : Finset (ι → ZMod (towerSize L N K))} (hF : F.Nonempty)
    {f g : CornerIndex L k Ω S κ → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K Fc k Ω U c x ρ)) a)⁻¹ *ᵥ f)‖ ≤
      (1 - cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L
        ((1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) -
          (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
          cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a) a γ ε ϱ ε' η ε'' η'')⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L
              ((1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) -
                (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
                cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a) a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L
              ((1 - 4 * (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) -
                (Cρ * (gaugeAverageConst (Fintype.card ι) * ε₀)) ^ 2) *
                cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a) a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) := by
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_gaugeAverageKernel_map ρ hCρ hρ hFc
    hgeom hkK hL hN ho ho' hε₀ hC hU hδ1.le ha hγ hQ S hS
  have hc : 0 < cornerLowerConst (Fintype.card ι) (Cρ * ε₀) a := by
    unfold cornerLowerConst
    positivity
  exact norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower hgeom ha hγ hQ
    (mul_pos (by linarith) hc) S
    (fun v ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by unfold cornerLowerConst; ring))
      (hlow v))
    hε hs hϱ hsep hε' hη ha' hcond hs' hrate₂ hcond₂ hrate₃ hcond₃ hε'' hη'' ha'' hcond'' hs''
    hF hf hg

/-- The identity representation specialization, with its original statement. -/
theorem norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_gaugeAverageKernel [Nonempty ι]
    [Nonempty κ] [NeZero L] [NeZero N] {o : List ι} {Fc : (ι → ℤ) → Finset (List (ι × Bool))}
    (hFc : IsContourChoice Fc)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (hδ1 : 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) +
      (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2 < 1)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K Fc k Ω U)) a γ)
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L
      ((1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) -
        (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2) *
        cornerLowerConst (Fintype.card ι) ε₀ a) a γ ε ϱ ε' η < 1)
    (hrate₂ : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond₂ : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (hrate₃ : 0 < ε - Real.log L / (ϱ - 1))
    (hcond₃ : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    {ε'' η'' : ℝ} (hε'' : 0 ≤ ε'') (hη'' : 0 < η'')
    (ha'' : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) -
      ε'' - η'')
    (hcond'' : 2 * Fintype.card ι * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
      (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1))
    (hs'' : cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L
      ((1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) -
        (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2) *
        cornerLowerConst (Fintype.card ι) ε₀ a) a γ ε ϱ ε' η ε'' η'' < 1)
    {F : Finset (ι → ZMod (towerSize L N K))} (hF : F.Nonempty)
    {f g : CornerIndex L k Ω S κ → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K Fc k Ω U)) a)⁻¹ *ᵥ f)‖ ≤
      (1 - cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L
        ((1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) -
          (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2) *
          cornerLowerConst (Fintype.card ι) ε₀ a) a γ ε ϱ ε' η ε'' η'')⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L
              ((1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) *
                ε₀) - (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) *
                ε₀) ^ 2) * cornerLowerConst (Fintype.card ι) ε₀ a) a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L
              ((1 - 4 * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) *
                ε₀) - (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) *
                ε₀) ^ 2) * cornerLowerConst (Fintype.card ι) ε₀ a) a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) := by
  have h := norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_gaugeAverageKernel_map
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hFc hgeom hkK hL hN ho ho' hε₀ hC hU
  simp only [MonoidHom.coe_id, Function.id_comp, one_mul] at h
  delta _root_.id at h
  exact h hδ1 ha hγ hQ S hS hε hs hϱ hsep hε' hη ha' hcond hs' hrate₂ hcond₂
    hrate₃ hcond₃ hε'' hη'' ha'' hcond'' hs'' hF hf hg

end Multiscale

end LatticeGauge
