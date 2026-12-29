/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupFormValue

/-!
# The contraction at the Hessian minus a second jet, at uniformly averaging frame families

The class form of `Multiscale.norm_euclideanField_gaugeDefect_sub_sub_le`: the factors of the
contraction `Θ` at `H - Ξ` (`H` the Hessian, `Ξ` Hermitian in the sup form
`‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`) are bounded by the class theorems of
`A = D G′ R`, `𝒲`, `𝒲ᴴ`, `Aᴴ` and of `Ξ`.

* `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_sub_zpow_le`: `Θ : Y_p → Y_p` at `H - Ξ`.
* `IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub`: the a
  priori bound of `t = s + Θ t` and the values of `A t` and `G 𝒲 t` at `H - Ξ`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The contraction `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` at `H - Ξ` in weighted sup norms, `Y_p → Y_p`**: under the
premises of `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le` (REDUCTION on the bound of
`G`, as there), for every Hermitian `Ξ` with
`‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`, every source with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(Θ s)(z)‖ ≤ (C₁ ε_J + C₂ ε_J² τ + C₅ e' (1 + (ε_J + e') τ)) A ℓ(z)^p e^{-r₀ D(z, c₀)}`,
`τ = e^{2 r₀ d} C_G`, `e' = e^{r₀ R L} e`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_sub_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {R : ℝ} (hR : 0 ≤ R) (p : ℤ) :
    ∃ C₁ C₂ C₅ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₅ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
          C₅ * (Real.exp (r₀ * (R * L)) * e) *
            (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
              Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG))) * A *
          layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨C₁, C₂, lam₁, ϱ₁, ε₂₁, ν₁, hC₁, hC₂, hlam₁, hε₂₁, H1⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨C₄, lam₄, ϱ₄, ε₄, ν₄, hC₄, hlam₄, hε₄, H4⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨C₆, lam₆, ϱ₆, ε₆, ν₆, hC₆, hlam₆, hε₆, H6⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha
      (p + 1)
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H3⟩ :=
    hΦ.exists_norm_torusDiff_inv_landau_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_landau_inv_conjTranspose_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (p - 1)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ,
      ϱ₀ = max (2 * R * L) (max ϱ₁ (max ϱ₃ (max ϱ₄ (max ϱ₆ ϱ₇)))) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₁ (min lam₃ (min lam₄ (min lam₆ lam₇))) :=
    ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min ε₂₁ (min ε₃ (min ε₄ (min ε₆ ε₇))) := ⟨_, rfl⟩
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : ℕ, ν₀ = max ν₁ (max ν₃ (max ν₄ (max ν₆ ν₇))) := ⟨_, rfl⟩
  have hL0R : (0 : ℝ) ≤ (L : ℝ) ^ (p + 1).natAbs := by positivity
  have hC₅ : 0 ≤ (L : ℝ) ^ (p + 1).natAbs * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄ +
      C₇ * C₃ * (L : ℝ) ^ (p + 1).natAbs) := by positivity
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₁ (lt_min hlam₃ (lt_min hlam₄ (lt_min hlam₆ hlam₇)))
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂]
    exact lt_min hε₂₁ (lt_min hε₃ (lt_min hε₄ (lt_min hε₆ hε₇)))
  refine ⟨C₁, C₂, (L : ℝ) ^ (p + 1).natAbs * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄ +
      C₇ * C₃ * (L : ℝ) ^ (p + 1).natAbs), lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hC₅, hlam₀0, hε₂0,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG
      hr₀ hr₀l hT Ξ e hΞ he hE s A hs z ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱR : 2 * R * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_left _ _
  have hϱ₁ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_left _ _)
  have hϱ₃ : ϱ₃ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hϱ₄ : ϱ₄ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hϱ₆ : ϱ₆ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hϱ₇ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))
  have hν₁ : ν₁ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_left _ _).trans hν
  have hν₃ : ν₃ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_left _ _)).trans hν
  have hν₄ : ν₄ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hν
  have hν₆ : ν₆ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _)))).trans hν
  have hν₇ : ν₇ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_right _ _)))).trans hν
  have hε₁' : ε ≤ ε₂₁ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_left _ _)
  have hε₃' : ε ≤ ε₃ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_left _ _))
  have hε₄' : ε ≤ ε₄ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hε₆' : ε ≤ ε₆ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_left _ _))))
  have hε₇' : ε ≤ ε₇ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_right _ _))))
  have hr₁ : r₀ ≤ lam₁ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_left _ _)
  have hr₃ : r₀ ≤ lam₃ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_left _ _))
  have hr₄ : r₀ ≤ lam₄ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hr₆ : r₀ ≤ lam₆ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_left _ _))))
  have hr₇ : r₀ ≤ lam₇ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  have hA0 : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) p)
      (Real.exp_pos _))
  have hθ : ∀ θH Lq x e' C₃ C₄ C₆ C₇ εJ' T : ℝ, 0 ≤ Lq → 0 ≤ x → 0 ≤ e' → 0 ≤ C₃ → 0 ≤ C₄ →
      0 ≤ C₆ → 0 ≤ C₇ → 0 ≤ εJ' → 0 ≤ T →
      θH + C₇ * (Lq * x * e' * C₃) + C₆ * εJ' * (T * (Lq * x * e' * C₃)) +
        C₇ * (Lq * x * e' * (T * (C₄ * εJ'))) + C₇ * (Lq * x * e' * (T * (Lq * x * e' * C₃))) ≤
      θH + Lq * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄ + C₇ * C₃ * Lq) * (x * e') *
        (1 + εJ' * T + x * e' * T) := by
    intro θH Lq x e' C₃ C₄ C₆ C₇ εJ' T hLq hx he' hC₃ hC₄ hC₆ hC₇ hεJ' hT
    have hd : θH + Lq * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄ + C₇ * C₃ * Lq) * (x * e') *
        (1 + εJ' * T + x * e' * T) - (θH + C₇ * (Lq * x * e' * C₃) +
          C₆ * εJ' * (T * (Lq * x * e' * C₃)) + C₇ * (Lq * x * e' * (T * (C₄ * εJ'))) +
          C₇ * (Lq * x * e' * (T * (Lq * x * e' * C₃)))) =
        x * e' * (Lq * (C₆ * C₃ + C₇ * C₄ + C₇ * C₃ * Lq) +
          εJ' * T * (Lq * (C₇ * C₃ + C₇ * C₃ * Lq)) +
          x * e' * T * (Lq * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄))) := by ring
    have h0 : 0 ≤ x * e' * (Lq * (C₆ * C₃ + C₇ * C₄ + C₇ * C₃ * Lq) +
        εJ' * T * (Lq * (C₇ * C₃ + C₇ * C₃ * Lq)) +
        x * e' * T * (Lq * (C₇ * C₃ + C₆ * C₃ + C₇ * C₄))) := by positivity
    linarith
  have hT0 : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG := mul_nonneg (Real.exp_pos _).le hCG
  have hcX : 0 ≤ (L : ℝ) ^ (p + 1).natAbs * Real.exp (r₀ * (R * L)) * e :=
    mul_nonneg (mul_nonneg hL0R (Real.exp_pos _).le) he
  have key := Multiscale.norm_euclideanField_gaugeDefect_sub_sub_le
    (multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    (multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ hΞ
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) Tm s
    (fun x ↦ layerScale L k Ω x ^ p * Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)))
    (fun x ↦ layerScale L k Ω x ^ (p + 1) * Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)))
    (fun x ↦ layerScale L k Ω x ^ (p - 1) * Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)))
    (M := A) (θH := C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG))
    (cA := C₃) (cW := C₄ * εJ) (cX := (L : ℝ) ^ (p + 1).natAbs * Real.exp (r₀ * (R * L)) * e)
    (cT := Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) (cAh := C₇) (cWh := C₆ * εJ)
    hA0 hC₃ (mul_nonneg hC₄ hεJ) hcX hT0
    (fun z ↦ (H1 N K k Ω hgeom hkK hM₀ hν₁ (hsep' hϱ₁) o ho ho' F hF U ε hε hε₁' hU εJ hεJ hJ
      c₀ Tm CG r₀ hCG hr₀ hr₁ hT s A hs z).trans_eq (mul_assoc _ _ _))
    (fun l ↦ (H3 N K k Ω hgeom hkK hM₀ hν₃ (hsep' hϱ₃) o ho ho' F hF U ε hε hε₃' hU r₀ hr₀ hr₃
      c₀ s A hs l.1 l.2).trans_eq (mul_assoc _ _ _))
    (fun l ↦ (H4 N K k Ω hgeom hkK hM₀ hν₄ (hsep' hϱ₄) o ho ho' F hF U ε hε hε₄' hU εJ hεJ hJ
      r₀ hr₀ hr₄ c₀ s A hs l.1 l.2).trans_eq (mul_assoc _ _ _))
    (fun v B' hB' hv l ↦ by
      have h := Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom
        (hsep' hϱR) hR le_rfl he Ξ hE (p + 1) hr₀ c₀ v hB'
        (fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm) l
      rw [show p + 1 - 2 = p - 1 by ring] at h
      exact h.trans_eq (by ring))
    (fun v B' hB' hv l ↦ by
      have h := Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner hgeom Tm (p - 1)
        hCG hr₀ c₀ hT v hB' le_rfl (fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm) l.1 l.2
      rw [show p - 1 + 2 = p + 1 by ring] at h
      exact h.trans_eq (by ring))
    (fun v B' hB' hv z ↦ by
      have h := H7 N K k Ω hgeom hkK hM₀ hν₇ (hsep' hϱ₇) o ho ho' F hF U ε hε hε₇' hU r₀ hr₀ hr₇
        c₀ v B' (fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm) z
      rw [show p - 1 + 1 = p by ring] at h
      exact h.trans_eq (mul_assoc _ _ _))
    (fun v B' hB' hv z ↦ by
      have h := H6 N K k Ω hgeom hkK hM₀ hν₆ (hsep' hϱ₆) o ho ho' F hF U ε hε hε₆' hU εJ hεJ hJ
        r₀ hr₀ hr₆ c₀ v B' (fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm) z
      rw [show p + 1 - 1 = p by ring] at h
      exact h.trans_eq (mul_assoc _ _ _)) z
  have hle := hθ (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG))
    ((L : ℝ) ^ (p + 1).natAbs) (Real.exp (r₀ * (R * L))) e C₃ C₄ C₆ C₇ εJ
    (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) hL0R (Real.exp_pos _).le he hC₃ hC₄ hC₆ hC₇
    hεJ hT0
  refine key.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hA0)
    (mul_nonneg (zpow_nonneg (layerScale_pos hL0 z).le p) (Real.exp_pos _).le)).trans_eq ?_)
  ring

/-- **The correction `(A - G 𝒲) t` on the a priori solution of `t = s + Θ t` at `H - Ξ`**: under the
premises of `IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub`
(REDUCTION on the bound of `G`, as there) and for every Hermitian `Ξ` with
`‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`, if
`C₁ ε_J + C₂ ε_J² τ + C₅ e' (1 + (ε_J + e') τ) ≤ 1/2` (`τ = e^{2 r₀ d} C_G`, `e' = e^{r₀ R L} e`),
every solution of `t = s + Θ t` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`, `‖(A t)(x, ν)‖ ≤ C₃ (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}` and
`‖(G 𝒲 t)(x, ν)‖ ≤ τ (C₄ ε_J + C₅ e') (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}`, `𝒲 = (H - Ξ) D G′ R`. -/
theorem IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {R : ℝ} (hR : 0 ≤ R) (p : ℤ) :
    ∃ C₁ C₂ C₃ C₄ C₅ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      0 ≤ C₅ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
        C₅ * (Real.exp (r₀ * (R * L)) * e) *
          (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
            Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField t z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (torusDiffMatrix
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                  fun y ↦ t y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
          C₃ * (2 * A) * layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
        ‖euclideanField (fun l' ↦ (Tm *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                ((multiscaleOperator L k Ω
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                          fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG *
            ((C₄ * εJ + C₅ * (Real.exp (r₀ * (R * L)) * e)) * (2 * A)) *
            layerScale L k Ω x ^ (p - 1 + 2) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨C₁, C₂, C₅a, lam₁, ϱ₁, ε₂₁, ν₁, hC₁, hC₂, hC₅a, hlam₁, hε₂₁, H1⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha hR p
  obtain ⟨C₄, lam₄, ϱ₄, ε₄, ν₄, hC₄, hlam₄, hε₄, H4⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H3⟩ :=
    hΦ.exists_norm_torusDiff_inv_landau_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (2 * R * L) (max ϱ₁ (max ϱ₃ ϱ₄)) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₁ (min lam₃ lam₄) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min ε₂₁ (min ε₃ ε₄) := ⟨_, rfl⟩
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : ℕ, ν₀ = max ν₁ (max ν₃ ν₄) := ⟨_, rfl⟩
  have hL0R : (0 : ℝ) ≤ (L : ℝ) ^ (p + 1).natAbs := by positivity
  have hC₅ : 0 ≤ C₅a + (L : ℝ) ^ (p + 1).natAbs * C₃ := by positivity
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₁ (lt_min hlam₃ hlam₄)
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂]
    exact lt_min hε₂₁ (lt_min hε₃ hε₄)
  refine ⟨C₁, C₂, C₃, C₄, C₅a + (L : ℝ) ^ (p + 1).natAbs * C₃, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hC₃,
    hC₄, hC₅, hlam₀0, hε₂0, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ
      hJ c₀ Tm CG r₀ hCG hr₀ hr₀l hT Ξ e hΞ he hE hθ t s A hts hs ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱR : 2 * R * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_left _ _
  have hϱ₁ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_left _ _)
  have hϱ₃ : ϱ₃ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hϱ₄ : ϱ₄ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hν₁ : ν₁ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_left _ _).trans hν
  have hν₃ : ν₃ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_left _ _)).trans hν
  have hν₄ : ν₄ ≤ N := by
    rw [hν₀] at hν
    exact (le_max_of_le_right (le_max_right _ _)).trans hν
  have hε₁' : ε ≤ ε₂₁ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_left _ _)
  have hε₃' : ε ≤ ε₃ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_left _ _))
  have hε₄' : ε ≤ ε₄ := by
    rw [hε₂] at hεε
    exact hεε.trans (min_le_of_right_le (min_le_right _ _))
  have hr₁ : r₀ ≤ lam₁ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_left _ _)
  have hr₃ : r₀ ≤ lam₃ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_left _ _))
  have hr₄ : r₀ ≤ lam₄ := by
    rw [hlam₀] at hr₀l
    exact hr₀l.trans (min_le_of_right_le (min_le_right _ _))
  have hL0 : 0 < L := by omega
  have hA0 : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) p)
      (Real.exp_pos _))
  have hT0 : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG := mul_nonneg (Real.exp_pos _).le hCG
  have he' : 0 ≤ Real.exp (r₀ * (R * L)) * e := mul_nonneg (Real.exp_pos _).le he
  have hbr : 0 ≤ 1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
      Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) := by
    positivity
  have hθa : C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
      C₅a * (Real.exp (r₀ * (R * L)) * e) *
        (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
          Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hL0R hC₃)) he') hbr)).trans hθ
  have key := fun z ↦ Multiscale.norm_euclideanField_le_div_of_eq_add_of_contract
    (fun x ↦ layerScale L k Ω x ^ p * Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)))
    (fun x ↦ mul_pos (zpow_pos (layerScale_pos hL0 x) p) (Real.exp_pos _))
    (fun u : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦ (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩))
    (θ := C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
      C₅a * (Real.exp (r₀ * (R * L)) * e) *
        (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
          Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)))
    (by linarith)
    (fun u M _ hu x ↦ (H1 N K k Ω hgeom hkK hM₀ hν₁ (hsep' hϱ₁) o ho ho' F hF U ε hε hε₁' hU εJ
      hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₁ hT Ξ e hΞ he hE u M
        (fun y ↦ (hu y).trans_eq (mul_assoc _ _ _).symm) x).trans_eq (mul_assoc _ _ _))
    hts (A := A) (fun y ↦ (hs y).trans_eq (mul_assoc _ _ _)) z
  generalize C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
      C₅a * (Real.exp (r₀ * (R * L)) * e) *
        (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
          Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) = θ
    at key hθa
  have ht : ∀ z : ι → ZMod (towerSize L N K), ‖euclideanField t z‖ ≤
      2 * A * layerScale L k Ω z ^ p * Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) :=
      fun z ↦ by
    refine (key z).trans ?_
    have hw0 := mul_pos (zpow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 z) p) (Real.exp_pos (-(r₀ *
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)))
    have h1θ : 0 < 1 - θ := by linarith
    have hdiv : A / (1 - θ) ≤ 2 * A := by
      rw [div_le_iff₀ h1θ, show 2 * A * (1 - θ) = A + A * (1 - 2 * θ) by ring]
      exact le_add_of_nonneg_right (mul_nonneg hA0 (by linarith))
    exact (mul_le_mul_of_nonneg_right hdiv hw0.le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨ht, fun x ν ↦ ⟨H3 N K k Ω hgeom hkK hM₀ hν₃ (hsep' hϱ₃) o ho ho' F hF U ε hε hε₃' hU r₀
    hr₀ hr₃ c₀ t (2 * A) ht x ν, ?_⟩⟩
  have hsplit : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ)
      (l : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ g) l‖ ≤
      ‖euclideanField ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ g) l‖ +
      ‖euclideanField (Ξ *ᵥ (torusDiffMatrix
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ g)) l‖ := fun g l ↦ by
    rw [Matrix.sub_mul, sub_mulVec, mulVec_mulVec]
    have e1 : ∀ a b : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        euclideanField (a - b) l = euclideanField a l - euclideanField b l := fun a b ↦ by
      ext i
      simp [euclideanField]
    rw [e1]
    exact norm_sub_le _ _
  have h2A : 0 ≤ 2 * A := mul_nonneg zero_le_two hA0
  refine Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner hgeom Tm (p - 1) hCG hr₀
    c₀ hT _ (mul_nonneg (add_nonneg (mul_nonneg hC₄ hεJ) (mul_nonneg hC₅ he')) h2A) le_rfl
    (fun l ↦ ?_) x ν
  refine (hsplit _ l).trans ?_
  have h4 := H4 N K k Ω hgeom hkK hM₀ hν₄ (hsep' hϱ₄) o ho ho' F hF U ε hε hε₄' hU εJ hεJ hJ r₀
    hr₀ hr₄ c₀ t (2 * A) ht l.1 l.2
  have h5 := Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom (hsep' hϱR)
    hR le_rfl he Ξ hE (p + 1) hr₀ c₀ _ (mul_nonneg hC₃ h2A)
    (fun y ↦ H3 N K k Ω hgeom hkK hM₀ hν₃ (hsep' hϱ₃) o ho ho' F hF U ε hε hε₃' hU r₀ hr₀ hr₃ c₀
      t (2 * A) ht y.1 y.2) l
  rw [show p + 1 - 2 = p - 1 by ring] at h5
  refine (add_le_add h4 h5).trans ?_
  have hY := mul_nonneg (mul_nonneg h2A (zpow_nonneg
    (layerScale_pos (k := k) (Ω := Ω) hL0 l.1).le (p - 1)))
    (Real.exp_pos (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))).le
  have hZ := mul_nonneg (mul_nonneg hC₅a he') hY
  refine le_of_le_of_eq (le_add_of_nonneg_right hZ) ?_
  ring

end LatticeGauge

/-- info: 'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_sub_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub
