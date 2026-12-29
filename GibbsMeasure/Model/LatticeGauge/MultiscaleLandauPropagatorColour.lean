/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceHolderSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauGreenColour
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenCell
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGradient

/-!
# The propagator of the gauge directions at an arbitrary colour

Let `G'` be the inverse of the multiscale operator of a unitary colour, `R` its Landau projection,
`D` the covariant differences and `P = D G' R`. The operator `P Pᴴ = D G' R G' Dᴴ` on `1`-forms
raises the power of the scale by two in the sup norms, and its covariant gradient by one. The field
`Pᴴ J = R G' Dᴴ J` of a bounded `1`-form is estimated in a transported Hölder norm, not in the
gradient, and the Schauder step for a Hölder source gives the gradient of `P Pᴴ J`.

* `exists_norm_landauPropagator_zpow_le_contourFrame`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The propagator `P Pᴴ`, `P = D G' R`, in the scale-weighted sup norms with its covariant
gradient, at any colour**: `ρ` is a unitary representation of `unitary A` with
`‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2`, `a > 0` and `q` an integer. There are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`,
`ε₂ > 0`, `ν₀`, bound before the volume, the depth, the geometry and the background, such that at a
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and `‖D⋆ ∂(ρ ∘ W)‖ ≤ ε ℓ⁻³`, `ε ≤ ε₂`, a `1`-form with
`‖J‖ ≤ A₀ ℓ^q e^{-λ D(·, c₀)}`, `0 ≤ λ ≤ λ₀`, has `s = Pᴴ J` at most
`C A₀ ℓ^{q+1} e^{-λ D(·, c₀)}`, `G' R s` at most the same with `ℓ^{q+3}`, `P s` with `ℓ^{q+2}` and
the covariant gradient of `P s` with `ℓ^{q+1}`. No difference of `J` is read. -/
theorem exists_norm_landauPropagator_zpow_le_contourFrame [Nonempty ι]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (W l)) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L N K))
      (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A₀ : ℝ), 0 ≤ A₀ →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField J l‖ ≤
        A₀ * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a
    let D := torusDiffMatrix (fun l ↦ ρ (W l))
    let s := fun w : (ι → ZMod (towerSize L N K)) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Dᴴ *ᵥ J)) y.1) ⟨w, mem_univ _⟩
    let v := G' *ᵥ fun w : (ι → ZMod (towerSize L N K)) × κ ↦
      (R *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩
    ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField s x‖ ≤ C * A₀ * layerScale L k Ω x ^ (q + 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ‖euclideanField v x‖ ≤ C * A₀ * layerScale L k Ω x ^ (q + 3) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ ν : ι, ‖euclideanField (D *ᵥ v) (x, ν)‖ ≤ C * A₀ * layerScale L k Ω x ^ (q + 2) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
        ∀ μ' : ι, ‖euclideanField (D *ᵥ fun z ↦ (D *ᵥ v) ((z.1, ν), z.2)) (x, μ')‖ ≤
          C * A₀ * layerScale L k Ω x ^ (q + 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC₀ : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, lam₁, ϱ₁, hC₁, hlam₁, H₁⟩ := hΦ.exists_norm_inv_conjTranspose_zpow_le hγ ha q
  obtain ⟨C₂, lam₂, ϱ₂, ε₂, ν₂, hC₂, hlam₂, hε₂, H₂⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q + 1)
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H₃⟩ :=
    hΦ.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha q
      (β₀ := 1 / 2) (by norm_num)
  obtain ⟨lam₄, ϱ₄, ε₄, ν₄, hlam₄, hε₄, H₄⟩ :=
    hΦ.exists_norm_covariantStep_inv_landau_le_of_holder hγ hε₁ hC₀ hCρ hρ hL ha (q + 1)
  obtain ⟨C₄, hC₄, H₄⟩ := H₄ (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₅, lam₅, ϱ₅, ε₅, ν₅, hC₅, hlam₅, hε₅, H₅⟩ :=
    exists_norm_inv_multiscaleOperator_landau_zpow_le_contourFrame (ι := ι) ρ hCρ hρ hL ha (q + 1)
  have hL0 : 0 < L := by omega
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = (1 + C₂) * C₁ := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  refine ⟨Cs + C₅ * Cs + C₄ * (Cs + C₃), min (min lam₁ lam₂) (min lam₃ (min lam₄ lam₅)),
    max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)), min (min ε₁ ε₂) (min ε₃ (min ε₄ ε₅)),
    max ν₂ (max ν₃ (max ν₄ ν₅)), by positivity,
    lt_min (lt_min hlam₁ hlam₂) (lt_min hlam₃ (lt_min hlam₄ hlam₅)),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min hε₄ hε₅)),
    fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW hdiv lam hlam hlamle c₀ J A₀ hA₀ hJ ↦ ?_⟩
  simp only [max_le_iff] at hν
  simp only [le_min_iff] at hεε hlamle
  have hsep' {r : ℝ} (hr : r ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅))) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hϱ : ϱ₁ ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)) ∧
      ϱ₂ ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)) ∧ ϱ₃ ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)) ∧
      ϱ₄ ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)) ∧ ϱ₅ ≤ max (max ϱ₁ ϱ₂) (max ϱ₃ (max ϱ₄ ϱ₅)) := by
    simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have ho (μ : ι) : μ ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ μ)
  intro G' R D s v
  have hg := H₁ N K k Ω hgeom hkK (Nat.zero_le _) (hsep' hϱ.1) univ.toList (nodup_toList _) ho
    contourFamily isContourChoice_contourFamily W ε hε hεε.1.1 hW lam hlam hlamle.1.1 c₀ J A₀ hJ
  have hg' := fun x ↦ (H₂ N K k Ω hgeom hkK (Nat.zero_le _) hν.1 (hsep' hϱ.2.1) univ.toList
    (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεε.1.2 hW lam hlam
    hlamle.1.2 c₀ (G' *ᵥ (Dᴴ *ᵥ J)) (C₁ * A₀) hg x).1
  have hs : ∀ x, ‖euclideanField s x‖ ≤ Cs * A₀ * layerScale L k Ω x ^ (q + 1) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun x ↦
    ((norm_euclideanField_mulVec_le_add_one_sub R (G' *ᵥ (Dᴴ *ᵥ J)) x).trans
      (add_le_add (hg x) (hg' x))).trans_eq (by rw [hCs]; ring)
  have hsH := fun x w hw ↦ H₃ N K k Ω hgeom hkK (Nat.zero_le _) hν.2.1 (hsep' hϱ.2.2.1) univ.toList
    (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεε.2.1 hW lam hlam
    hlamle.2.1 c₀ J A₀ hJ x w hw (1 / 2) (by norm_num) le_rfl
  have hv := H₅ N K k Ω hgeom hkK hν.2.2.2 (hsep' hϱ.2.2.2.2) W ε hε hεε.2.2.2 hW lam hlam
    hlamle.2.2.2 c₀ s (Cs * A₀) hs v (Or.inl rfl)
  have hd := H₄ N K k Ω hgeom hkK (Nat.zero_le _) hν.2.2.1 (hsep' hϱ.2.2.2.1) univ.toList
    (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεε.2.2.1 hW hdiv lam
    hlam hlamle.2.2.1 c₀ s (Cs * A₀) (C₃ * A₀) (by positivity) (by positivity) hs hsH
  have key : ∀ {n X Z E : ℝ}, 0 ≤ Z → 0 ≤ E → X ≤ Cs + C₅ * Cs + C₄ * (Cs + C₃) →
      n ≤ X * A₀ * Z * E → n ≤ (Cs + C₅ * Cs + C₄ * (Cs + C₃)) * A₀ * Z * E :=
    fun hZ hE hX h ↦ h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hX hA₀) hZ) hE)
  have hz : ∀ (p : ℤ) x, 0 ≤ layerScale L k Ω x ^ p := fun p x ↦
    zpow_nonneg (layerScale_pos hL0 x).le p
  have h5 : 0 ≤ C₅ * Cs := by positivity
  have h4 : 0 ≤ C₄ * (Cs + C₃) := by positivity
  refine fun x ↦ ⟨key (hz _ x) (Real.exp_pos _).le (by linarith) (hs x),
    key (X := C₅ * Cs) (hz _ x) (Real.exp_pos _).le (by linarith) ((hv x).1.trans_eq ?_),
    fun ν ↦ ⟨key (X := C₅ * Cs) (hz _ x) (Real.exp_pos _).le (by linarith)
      (((hv x).2 ν).trans_eq ?_), fun μ' ↦ ?_⟩⟩
  · rw [show q + 1 + 2 = q + 3 by ring]
    ring
  · rw [show q + 1 + 1 = q + 2 by ring]
    ring
  · have h := hd ν x μ'
    rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at h
    exact key (X := C₄ * (Cs + C₃)) (hz _ x) (Real.exp_pos _).le (by linarith)
      (h.trans_eq (by ring))

end LatticeGauge.Multiscale
