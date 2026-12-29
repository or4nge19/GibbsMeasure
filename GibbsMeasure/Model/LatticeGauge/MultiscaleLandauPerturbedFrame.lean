/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSystem
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPerturbed
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupPointwise
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupScale

/-!
# The Landau operators in coordinate sup norms, uniformly at an averaging frame

On the whole torus, the multiscale Green function `G′`, the Landau projection `R` and the right
inverse `H′` of the averaging satisfy uniform coordinate bounds at every uniformly averaging frame:
`|G′ g| + ℓ |D G′ g| ≤ c s` and `ℓ² |R g| ≤ c s` for `ℓ² |g| ≤ s`, and
`|H′ X| + ℓ |D H′ X| + ℓ² |Δ H′ X| ≤ c r` for `|X(j)| ≤ r ℓ_j^d`.

## Main results

* `IsUniformAveragingFrame.exists_norm_multiscaleLandauOperators_le`: the uniform bounds;
  `exists_norm_multiscaleLandauOperators_contourFrame_le`: at the contour frames;
* `Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise`: the perturbed system
  with the four operators bounded pointwise in the weights.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The Landau operators in coordinate sup norms at a uniformly averaging frame** (T. Bałaban,
CMP 99 (1985), 75, (1.91)–(1.98), with CMP 99 (1985), 389, Section 3, coordinate-wise): the
support of the averaging kernel, the invertibility of `B` and of the corner Green matrix, and
uniform constants for `G′ = B⁻¹`, `R` and `H′` (with `D H′` and `Δ H′`) in the weights `1`, `ℓ`,
`ℓ²` and `ℓ_j^{-d}`. -/
theorem IsUniformAveragingFrame.exists_norm_multiscaleLandauOperators_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ cG cP cH ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ cG ∧ 0 ≤ cP ∧ 0 ≤ cH ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ b y, cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z) b y ≠ 0 →
        layerCorner L k Ω y.1 = b.1) ∧
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) ∧
      (∀ (g : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (s : ℝ), 0 ≤ s →
        (∀ y, layerScale L k Ω y.1.1 ^ 2 * ‖g y‖ ≤ s) →
        (∀ x, ‖((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ g) x‖ ≤
            cG * s) ∧
        ∀ p, layerScale L k Ω p.1.1 * ‖((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
          Subtype.val *ᵥ ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ g)) p‖ ≤
              cG * s) ∧
      (∀ (g : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (s : ℝ),
        (∀ y, layerScale L k Ω y.1.1 ^ 2 * ‖g y‖ ≤ s) → ∀ x,
        layerScale L k Ω x.1.1 ^ 2 * ‖(multiscaleLandauProjection univ L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z))
            a *ᵥ g) x‖ ≤ cP * s) ∧
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
        (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
        (∀ x, ‖(multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X) x‖ ≤ cH * r) ∧
        (∀ p, layerScale L k Ω p.1.1 * ‖((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
          Subtype.val *ᵥ (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)) p‖ ≤
              cH * r) ∧
        ∀ x, layerScale L k Ω x.1.1 ^ 2 * ‖(laplacianOn univ (fun l ↦ ρ (φ (U l))) *ᵥ
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)) x‖ ≤
              cH * r := by
  classical
  obtain ⟨CG, ϱG, εG, νG, hCG, hεG, HG⟩ :=
    hΦ.exists_norm_inv_multiscaleOperator_mulVec_le hγ hε₁ hC₀ hCρ hρ hL ha 0
  obtain ⟨CH, ϱH, εH, νH, hCH, hεH, HH⟩ :=
    hΦ.exists_norm_multiscaleLandauMinimizer_mulVec_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨CP, lamP, ϱP, εP, νP, hCP, hlamP, hεP, HP⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (-2)
  obtain ⟨B₃, βK, ϱ₃, ε₃, hB₃, hβK, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  refine ⟨CG * Fintype.card κ, 1 + CP * Fintype.card κ, CH,
    max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)), min (min ε₁ ε₃) (min εG (min εH εP)),
    max νG (max νH νP), by positivity, by positivity, hCH, by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP))) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have h1 : ϱ ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : ϱ₃ ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) := (le_max_right _ _).trans (le_max_left _ _)
  have hG' : ϱG ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hH' : ϱH ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hP' : ϱP ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have e1 : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : ε ≤ ε₃ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have eG : ε ≤ εG := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eH : ε ≤ εH :=
    hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have eP : ε ≤ εP :=
    hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have nG : νG ≤ N := (le_max_left _ _).trans hν
  have nH : νH ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have nP : νP ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  obtain ⟨-, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' h1) o ho ho' F hF U ε hε e1 hU
  have hKu := (hK N K k Ω hgeom hkK hM₀ (hsep' h3) o ho ho' F hF U ε hε e3 hU univ
    (fun x _ ↦ mem_univ x)).1
  have hBu := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ
  have hPc : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField g y‖ ≤ A) → ∀ x,
        layerScale L k Ω x ^ 2 * ‖euclideanField
          (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
              fun y ↦ g y.1) ⟨q, mem_univ _⟩) x‖ ≤ CP * A := fun g A hgA x ↦ by
    have hsrc : ∀ y, ‖euclideanField g y‖ ≤ A * layerScale L k Ω y ^ (-2 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y x)) := fun y ↦ by
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, zpow_ofNat,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2), mul_comm]
      exact hgA y
    have h := (HP N K k Ω hgeom hkK hM₀ nP (hsep' hP') o ho ho' F hF U ε hε eP hU 0 le_rfl
      hlamP.le x g A hsrc x).1
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, zpow_ofNat,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2)] at h
    exact (mul_comm _ _).trans_le h
  have hsrc : ∀ (g : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (s : ℝ),
      (∀ y, layerScale L k Ω y.1.1 ^ 2 * ‖g y‖ ≤ s) → ∀ y,
      layerScale L k Ω y ^ 2 * ‖euclideanField (fun q ↦ g ⟨q, mem_univ _⟩) y‖ ≤
        Fintype.card κ * s := fun g s hg y ↦ by
    refine (mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum _ y) (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ s fun c _ ↦ hg ⟨(y, c), mem_univ _⟩).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, card_univ]
  have hsub : ∀ w : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
      (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val *ᵥ w =
        torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ fun q ↦ w ⟨q, mem_univ _⟩ := fun w ↦ by
    ext p
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      fun q : (ι → ZMod (towerSize L N K)) × κ ↦ mem_univ q.1) _ _ fun _ ↦ rfl
  have hco : ∀ (w : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) x,
      ‖w x‖ ≤ ‖euclideanField (fun q ↦ w ⟨q, mem_univ _⟩) x.1.1‖ := fun w x ↦
    norm_le_norm_euclideanField (fun q ↦ w ⟨q, mem_univ _⟩) x.1.1 x.1.2
  have hco₂ : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) p,
      ‖v p‖ ≤ ‖euclideanField v p.1‖ := fun v p ↦ norm_le_norm_euclideanField v p.1 p.2
  refine ⟨hQ.supp, hBu, hKu, fun g s hs hg ↦ ?_, fun g s hg x ↦ ?_, fun X r hr hX ↦ ?_⟩
  · have e : _ *ᵥ g = _ := inv_multiscaleOperatorOn_univ_mulVec (L := L) (k := k) (Ω := Ω)
      (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a
      fun q ↦ g ⟨q, mem_univ _⟩
    have h := fun x ↦ HG N K k Ω hgeom hkK hM₀ nG (hsep' hG') o ho ho' F hF U ε hε eG hU _ _
      (by positivity) (hsrc g s hg) x
    refine ⟨fun x ↦ ?_, fun p ↦ ?_⟩
    · rw [congrFun e x]
      beta_reduce
      refine (norm_le_norm_euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          fun q ↦ g ⟨q, mem_univ _⟩) x.1.1 x.1.2).trans ?_
      simpa only [pow_zero, one_mul, mul_assoc] using (h x.1.1).1
    · rw [hsub, e]
      refine (mul_le_mul_of_nonneg_left (hco₂ _ p) (layerScale_pos hL0 _).le).trans ?_
      simpa only [Nat.zero_add 1, pow_one, mul_assoc] using (h p.1.1).2 p.1.2
  · have eR : multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ g =
        g - (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ g := by
      rw [sub_mulVec, one_mulVec, sub_sub_cancel]
    have h2 := hPc (fun q ↦ g ⟨q, mem_univ _⟩) _ (hsrc g s hg) x.1.1
    rw [eR, Pi.sub_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine (add_le_add (hg x)
      ((mul_le_mul_of_nonneg_left (hco _ x) (by positivity)).trans h2)).trans (le_of_eq ?_)
    ring
  · have h := HH N K k Ω hgeom hkK hM₀ nH (hsep' hH') o ho ho' F hF U ε hε eH hU X r hr hX
    refine ⟨fun x ↦ (hco _ x).trans (h x.1.1).2.1, fun p ↦ ?_, fun x ↦
      (mul_le_mul_of_nonneg_left (hco _ x) (by positivity)).trans (h x.1.1).2.2.2⟩
    rw [hsub]
    exact (mul_le_mul_of_nonneg_left (hco₂ _ p) (layerScale_pos hL0 _).le).trans
      ((h p.1.1).2.2.1 p.1.2)

/-- **The Landau operators in coordinate sup norms at the contour frames of the tower**: the
`gaugeAverageKernel … ρ` instance of
`IsUniformAveragingFrame.exists_norm_multiscaleLandauOperators_le`, with `M₀ = 0`. -/
theorem exists_norm_multiscaleLandauOperators_contourFrame_le
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ cG cP cH ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ cG ∧ 0 ≤ cP ∧ 0 ≤ cH ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ b y, cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) b y ≠ 0 →
        layerCorner L k Ω y.1 = b.1) ∧
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a) ∧
      (∀ (g : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (s : ℝ), 0 ≤ s →
        (∀ y, layerScale L k Ω y.1.1 ^ 2 * ‖g y‖ ≤ s) →
        (∀ x, ‖((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
            g) x‖ ≤ cG * s) ∧
        ∀ p, layerScale L k Ω p.1.1 * ‖((torusDiffMatrix (fun l ↦ ρ (U l))).submatrix id
          Subtype.val *ᵥ ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
              g)) p‖ ≤ cG * s) ∧
      (∀ (g : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (s : ℝ),
        (∀ y, layerScale L k Ω y.1.1 ^ 2 * ‖g y‖ ≤ s) → ∀ x,
        layerScale L k Ω x.1.1 ^ 2 * ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a *ᵥ g) x‖ ≤
            cP * s) ∧
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
        (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
        (∀ x, ‖(multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a *ᵥ X) x‖ ≤
            cH * r) ∧
        (∀ p, layerScale L k Ω p.1.1 * ‖((torusDiffMatrix (fun l ↦ ρ (U l))).submatrix id
          Subtype.val *ᵥ (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a *ᵥ X))
              p‖ ≤ cH * r) ∧
        ∀ x, layerScale L k Ω x.1.1 ^ 2 * ‖(laplacianOn univ (fun l ↦ ρ (U l)) *ᵥ
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a *ᵥ X))
              x‖ ≤ cH * r := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ
    hL ha
  obtain ⟨cG, cP, cH, ϱ₀, ε₂, ν₀, hcG, hcP, hcH, hε₂, H⟩ :=
    hΦ.exists_norm_multiscaleLandauOperators_le hγ hε₁ (by positivity) hCρ hρ hL ha
  exact ⟨cG, cP, cH, ϱ₀, ε₂, ν₀, hcG, hcP, hcH, hε₂,
    fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF U ε hε hεε hU ↦
      H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep o ho ho' F hF U ε hε hεε hU⟩

/-- Simultaneous bounded representatives of the four Landau operators between
the scaled spaces. These can be fixed before varying any nonlinear data. -/
theorem Multiscale.exists_scaledSup_multiscaleLandauOperators {n : ℕ} [NeZero n]
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    {κE κY κZ : Type*} [Fintype κE] [Fintype κY]
    [Fintype κZ] {SE : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κE ℂ}
    {SY : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κY ℂ}
    {SZ : ScaledSupData ℂ (CornerIndex L k Ω S κ) κZ ℂ} {cG cH cP cK : ℝ} (hcG : 0 ≤ cG)
    (hcH : 0 ≤ cH) (hcP : 0 ≤ cP) (hcK : 0 ≤ cK)
    (hG : ∀ g s, 0 ≤ s → (∀ i, SY.weight i * ‖g i‖ ≤ s) →
      (∀ j, SY.derWeight j * ‖SY.der g j‖ ≤ s) →
      (∀ i, SE.weight i * ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ g) i‖ ≤ cG * s) ∧
        ∀ j, SE.derWeight j * ‖SE.der ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ g) j‖ ≤ cG * s)
    (hH : ∀ r s, 0 ≤ s → (∀ i, SZ.weight i * ‖r i‖ ≤ s) →
      (∀ j, SZ.derWeight j * ‖SZ.der r j‖ ≤ s) →
      (∀ i, SE.weight i * ‖(multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r) i‖ ≤ cH * s) ∧
        ∀ j, SE.derWeight j * ‖SE.der (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r) j‖ ≤ cH * s)
    (hP : ∀ y s, 0 ≤ s → (∀ i, SY.weight i * ‖y i‖ ≤ s) →
      (∀ j, SY.derWeight j * ‖SY.der y j‖ ≤ s) →
      (∀ i, SY.weight i * ‖(multiscaleLandauProjection S L k Ω U Q a *ᵥ y) i‖ ≤ cP * s) ∧
        ∀ j, SY.derWeight j * ‖SY.der (multiscaleLandauProjection S L k Ω U Q a *ᵥ y) j‖ ≤ cP * s)
    (hKp : ∀ r s, 0 ≤ s → (∀ i, SZ.weight i * ‖r i‖ ≤ s) →
      (∀ j, SZ.derWeight j * ‖SZ.der r j‖ ≤ s) →
      (∀ i, SY.weight i *
        ‖(laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r)) i‖ ≤ cK * s) ∧
        ∀ j, SY.derWeight j *
          ‖SY.der (laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r)) j‖ ≤ cK * s) :
    ∃ (G : ScaledSup SY →L[ℂ] ScaledSup SE) (H : ScaledSup SZ →L[ℂ] ScaledSup SE)
      (P : ScaledSup SY →L[ℂ] ScaledSup SY) (K : ScaledSup SZ →L[ℂ] ScaledSup SY),
      (∀ g, ScaledSup.toFun (G g) =
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ScaledSup.toFun g) ∧
      (∀ r, ScaledSup.toFun (H r) =
        multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r) ∧
      (∀ y, ScaledSup.toFun (P y) =
        multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun y) ∧
      (∀ r, ScaledSup.toFun (K r) =
        laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r)) ∧
      ‖G‖ ≤ cG ∧ ‖H‖ ≤ cH ∧ ‖P‖ ≤ cP ∧ ‖K‖ ≤ cK := by
  obtain ⟨G, hGd, hGn⟩ : ∃ G : ScaledSup SY →L[ℂ] ScaledSup SE, (∀ g, ScaledSup.toFun (G g) =
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ScaledSup.toFun g) ∧ ‖G‖ ≤ cG :=
    ⟨ScaledSup.mkCLM
      { toFun := fun g ↦ ScaledSup.ofFun SE
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ScaledSup.toFun g)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) } cG
      (ScaledSup.norm_ofFun_apply_le_mul
        (M := fun g ↦ (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ g) hcG hG),
      fun _ ↦ rfl, ScaledSup.norm_mkCLM_le _ hcG _⟩
  obtain ⟨H, hHd, hHn⟩ : ∃ H : ScaledSup SZ →L[ℂ] ScaledSup SE, (∀ r, ScaledSup.toFun (H r) =
      multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r) ∧ ‖H‖ ≤ cH :=
    ⟨ScaledSup.mkCLM
      { toFun := fun r ↦ ScaledSup.ofFun SE
          (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) } cH
      (ScaledSup.norm_ofFun_apply_le_mul
        (M := fun r ↦ multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r) hcH hH),
      fun _ ↦ rfl, ScaledSup.norm_mkCLM_le _ hcH _⟩
  obtain ⟨P, hPd, hPn⟩ : ∃ P : ScaledSup SY →L[ℂ] ScaledSup SY, (∀ y, ScaledSup.toFun (P y) =
      multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun y) ∧ ‖P‖ ≤ cP :=
    ⟨ScaledSup.mkCLM
      { toFun := fun y ↦ ScaledSup.ofFun SY
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun y)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_smul _ c (ScaledSup.toFun x)) } cP
      (ScaledSup.norm_ofFun_apply_le_mul
        (M := fun y ↦ multiscaleLandauProjection S L k Ω U Q a *ᵥ y) hcP hP),
      fun _ ↦ rfl, ScaledSup.norm_mkCLM_le _ hcP _⟩
  obtain ⟨K, hKd, hKn⟩ : ∃ K : ScaledSup SZ →L[ℂ] ScaledSup SY, (∀ r, ScaledSup.toFun (K r) =
      laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r)) ∧
        ‖K‖ ≤ cK :=
    ⟨ScaledSup.mkCLM
      { toFun := fun r ↦ ScaledSup.ofFun SY
          (laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r))
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          ((congrArg (laplacianOn S U *ᵥ ·)
            (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))).trans (mulVec_add _ _ _))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          ((congrArg (laplacianOn S U *ᵥ ·)
            (mulVec_smul _ c (ScaledSup.toFun x))).trans (mulVec_smul _ c _)) } cK
      (ScaledSup.norm_ofFun_apply_le_mul
        (M := fun r ↦ laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r)) hcK hKp),
      fun _ ↦ rfl, ScaledSup.norm_mkCLM_le _ hcK _⟩
  exact ⟨G, H, P, K, hGd, hHd, hPd, hKd, hGn, hHn, hPn, hKn⟩

open Metric in
/-- **The perturbed multiscale Landau system from pointwise bounds**:
`existsUnique_multiscaleLandauSystem_perturbed` with `G′`, `H′`, `R` and `Δ H′` bounded through
the weights of `SE`, `SY`, `SZ` (`ScaledSup.norm_ofFun_apply_le_mul`). -/
theorem Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise {n : ℕ} [NeZero n]
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) {κE κY κZ : Type*} [Fintype κE] [Fintype κY]
    [Fintype κZ] {SE : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κE ℂ}
    {SY : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κY ℂ}
    {SZ : ScaledSupData ℂ (CornerIndex L k Ω S κ) κZ ℂ} {cG cH cP cK : ℝ} (hcG : 0 ≤ cG)
    (hcH : 0 ≤ cH) (hcP : 0 ≤ cP) (hcK : 0 ≤ cK)
    (hG : ∀ g s, 0 ≤ s → (∀ i, SY.weight i * ‖g i‖ ≤ s) →
      (∀ j, SY.derWeight j * ‖SY.der g j‖ ≤ s) →
      (∀ i, SE.weight i * ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ g) i‖ ≤ cG * s) ∧
        ∀ j, SE.derWeight j * ‖SE.der ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ g) j‖ ≤ cG * s)
    (hH : ∀ r s, 0 ≤ s → (∀ i, SZ.weight i * ‖r i‖ ≤ s) →
      (∀ j, SZ.derWeight j * ‖SZ.der r j‖ ≤ s) →
      (∀ i, SE.weight i * ‖(multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r) i‖ ≤ cH * s) ∧
        ∀ j, SE.derWeight j * ‖SE.der (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r) j‖ ≤ cH * s)
    (hP : ∀ y s, 0 ≤ s → (∀ i, SY.weight i * ‖y i‖ ≤ s) →
      (∀ j, SY.derWeight j * ‖SY.der y j‖ ≤ s) →
      (∀ i, SY.weight i * ‖(multiscaleLandauProjection S L k Ω U Q a *ᵥ y) i‖ ≤ cP * s) ∧
        ∀ j, SY.derWeight j * ‖SY.der (multiscaleLandauProjection S L k Ω U Q a *ᵥ y) j‖ ≤ cP * s)
    (hKp : ∀ r s, 0 ≤ s → (∀ i, SZ.weight i * ‖r i‖ ≤ s) →
      (∀ j, SZ.derWeight j * ‖SZ.der r j‖ ≤ s) →
      (∀ i, SY.weight i *
        ‖(laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r)) i‖ ≤ cK * s) ∧
        ∀ j, SY.derWeight j *
          ‖SY.der (laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ r)) j‖ ≤ cK * s)
    {𝒞 : ScaledSup SE → ScaledSup SZ} {aE : ScaledSup SE → ScaledSup SY}
    {V : ScaledSup SE → ScaledSup SY →L[ℂ] ScaledSup SY} {f : ScaledSup SY}
    (hf : multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun f = ScaledSup.toFun f)
    {r₀ : ScaledSup SZ} {α v ℓr ℓa ℓV br ba : ℝ} (hα : 0 ≤ α)
    (hr : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖(r₀ - 𝒞 l) - (r₀ - 𝒞 m)‖ ≤ ℓr * ‖l - m‖)
    (ha : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖aE l - aE m‖ ≤ ℓa * ‖l - m‖)
    (hV : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖V l - V m‖ ≤ ℓV * ‖l - m‖)
    (hVb : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖V l‖ ≤ v)
    (hrb : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖r₀ - 𝒞 l‖ ≤ br)
    (hab : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖aE l‖ ≤ ba) (hN : cP ^ 2 * v ≤ 1 / 2)
    (hL : cH * ℓr + cG * (2 * (cP * (cK * ℓr + v * cK * ℓr + ℓV * cK * br + ℓa)) +
      4 * (cP ^ 2 * ℓV) * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ 1 / 2)
    (hM : cH * br + cG * (2 * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ α) :
    ∃! l : ScaledSup SE, l ∈ closedBall (0 : ScaledSup SE) α ∧
      multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ ScaledSup.toFun l +
        ScaledSup.toFun (V l (ScaledSup.ofFun SY (laplacianOn S U *ᵥ ScaledSup.toFun l))) +
          ScaledSup.toFun (aE l)) = ScaledSup.toFun f ∧
      averageOn S L k Ω Q *ᵥ ScaledSup.toFun l + ScaledSup.toFun (𝒞 l) = ScaledSup.toFun r₀ := by
  obtain ⟨G, H, P, K, hGd, hHd, hPd, hKd, hGn, hHn, hPn, hKn⟩ :=
    Multiscale.exists_scaledSup_multiscaleLandauOperators S (SE := SE) (SY := SY) (SZ := SZ)
      hcG hcH hcP hcK hG hH hP hKp
  exact existsUnique_multiscaleLandauSystem_perturbed S hgeom hsupp hS hB hK hGd hHd hPd hKd hf
    hα hGn hHn hPn hKn hr ha hV hVb hrb hab hN hL hM

open Metric in
/-- **A joint witness of `Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise`**
at the data of `Multiscale.existsUnique_multiscaleLandauSystem_perturbed_witness` (flat `(ℤ/2)^1`,
one colour, depth `1`, cell sums, `a = 1`), for every choice of scaled supremum norms and every
coarse datum: the pointwise bounds hold with the operator norms as constants
(`ScaledSup.pointwise_le_of_norm_ofFun_apply_le`).
Exercises: (i) premise satisfiability; the perturbations are zero. -/
theorem Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise_witness
    {κE κY : Type*} [Fintype κE] [Fintype κY]
    (U : LatticeLink (Fin 1 → ZMod 2) (Fin 1) →
      unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) (hU : U = 1)
    (Q : Matrix ((Fin 1 → ZMod 2) × Fin 1) ((Fin 1 → ZMod 2) × Fin 1) ℂ)
    (hQ : Q = layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U)
    (SE : ScaledSupData ℂ {x : (Fin 1 → ZMod 2) × Fin 1 // x.1 ∈ (univ : Finset _)} κE ℂ)
    (SY : ScaledSupData ℂ {x : (Fin 1 → ZMod 2) × Fin 1 // x.1 ∈ (univ : Finset _)} κY ℂ)
    (SZ : ScaledSupData ℂ (CornerIndex 2 1 (fun _ ↦ univ) univ (Fin 1)) Empty ℂ)
    (r₀ : ScaledSup SZ) :
    ∃ α : ℝ, ∃! l : ScaledSup SE, l ∈ closedBall (0 : ScaledSup SE) α ∧
      multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ
        (laplacianOn univ U *ᵥ ScaledSup.toFun l +
          ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SY →L[ℂ] ScaledSup SY) l
            (ScaledSup.ofFun SY (laplacianOn univ U *ᵥ ScaledSup.toFun l))) +
          ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SY) l)) =
        ScaledSup.toFun (0 : ScaledSup SY) ∧
      averageOn univ 2 1 (fun _ ↦ univ) Q *ᵥ ScaledSup.toFun l +
        ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SZ) l) = ScaledSup.toFun r₀ := by
  have hgeom : IsMultiscaleGeometry 2 1 (fun _ ↦ (univ : Finset (Fin 1 → ZMod 2))) :=
    isMultiscaleGeometry_const_univ (by norm_num) (by norm_num)
  have hB : IsUnit (multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1) := by
    subst hU hQ
    exact isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos hgeom [0] univ one_pos
  have hK : IsUnit (cornerGreenSq univ 2 1 (fun _ ↦ univ) U Q 1) := by
    subst hQ
    exact isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hsupp : ∀ b y, Q b y ≠ 0 → layerCorner 2 1 (fun _ ↦ univ) y.1 = b.1 := fun b y h ↦ by
    subst hQ
    exact layerCellSumMatrix_apply_ne_zero h
  obtain ⟨G, hGe⟩ : ∃ G : ScaledSup SY →L[ℂ] ScaledSup SE, ∀ g, G g = ScaledSup.ofFun SE
      ((multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1)⁻¹ *ᵥ ScaledSup.toFun g) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ScaledSup.ofFun SE
          ((multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1)⁻¹ *ᵥ ScaledSup.toFun g)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨H, hHe⟩ : ∃ H : ScaledSup SZ →L[ℂ] ScaledSup SE, ∀ r, H r = ScaledSup.ofFun SE
      (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ ScaledSup.ofFun SE
          (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨P, hPe⟩ : ∃ P : ScaledSup SY →L[ℂ] ScaledSup SY, ∀ y, P y = ScaledSup.ofFun SY
      (multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun y) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ ScaledSup.ofFun SY
          (multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun y)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨K, hKe⟩ : ∃ K : ScaledSup SZ →L[ℂ] ScaledSup SY, ∀ r, K r = ScaledSup.ofFun SY
      (laplacianOn univ U *ᵥ
        (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ ScaledSup.ofFun SY (laplacianOn univ U *ᵥ
          (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r))
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          ((congrArg (laplacianOn univ U *ᵥ ·)
            (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))).trans (mulVec_add _ _ _))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          ((congrArg (laplacianOn univ U *ᵥ ·)
            (mulVec_smul _ c (ScaledSup.toFun x))).trans (mulVec_smul _ c _)) }, fun _ ↦ rfl⟩
  have hG := ScaledSup.pointwise_le_of_norm_ofFun_apply_le
    (M := fun g ↦ (multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1)⁻¹ *ᵥ g) (norm_nonneg G)
    fun a ↦ (congrArg norm (hGe a)).symm.trans_le (G.le_opNorm a)
  have hH := ScaledSup.pointwise_le_of_norm_ofFun_apply_le
    (M := fun r ↦ multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ r) (norm_nonneg H)
    fun a ↦ (congrArg norm (hHe a)).symm.trans_le (H.le_opNorm a)
  have hP := ScaledSup.pointwise_le_of_norm_ofFun_apply_le
    (M := fun y ↦ multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ y) (norm_nonneg P)
    fun a ↦ (congrArg norm (hPe a)).symm.trans_le (P.le_opNorm a)
  have hKp := ScaledSup.pointwise_le_of_norm_ofFun_apply_le
    (M := fun r ↦ laplacianOn univ U *ᵥ
      (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ r)) (norm_nonneg K)
    fun a ↦ (congrArg norm (hKe a)).symm.trans_le (K.le_opNorm a)
  refine ⟨_, Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise (𝒞 := 0)
    (aE := 0) (V := 0) (f := 0) (r₀ := r₀) (cG := ‖G‖) (cH := ‖H‖) (cP := ‖P‖) (cK := ‖K‖)
    (v := 0) (ℓr := 0) (ℓa := 0) (ℓV := 0) (br := ‖r₀‖) (ba := 0) univ hgeom hsupp
    (fun _ _ ↦ mem_univ _) hB hK (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hG hH hP hKp (by rw [ScaledSup.toFun_zero, mulVec_zero])
    (by positivity) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (by norm_num) (by norm_num) le_rfl⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauOperators_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauOperators_le

/-- info:
'LatticeGauge.exists_norm_multiscaleLandauOperators_contourFrame_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_multiscaleLandauOperators_contourFrame_le

/-- info:
'LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise

/-- info:
'LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_of_pointwise_witness
