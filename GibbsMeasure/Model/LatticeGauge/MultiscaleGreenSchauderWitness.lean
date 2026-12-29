/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauder
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# A curved joint example of the Schauder step on the range of the Landau projection

The premises of `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`
(the second covariant differences of the scalar Green function at `t = R s`, T. Bałaban, CMP 99
(1985), 389) hold together at the contour frames of the identity representation of the colour
algebra `End(ℂ³)` (`exists_isUniformAveragingFrame_contourFrame`), on the constant domains
`Ω j = univ` of every depth `k`, for every axial order and contour choice, at a curved field: the
colour field `Ad W` of a `U(2)` field with both scale conditions
(`Multiscale.exists_curved_covariantLaplacian_comm_premises`), for every source.

* `exists_norm_covariantStep_inv_landau_le_contourFrame_curved`: that joint example, with the
  plaquette of the colour field that is not `1` stated in the same conclusion.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Joint example of the premises of the Schauder step on the range of the Landau projection, at
a curved field** (`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`
at `p = 0`, `λ = 0`, `c₀ = 0`). Exercises: (i) PREMISE SATISFIABILITY of all its premises together
and (iii) NON-DEGENERACY: the colour field has a plaquette `≠ 1`, stated here. The data: the
contour frames of the identity representation of `End(ℂ³)`
(`exists_isUniformAveragingFrame_contourFrame`, `Cρ = 1`), every torus side `N ≥ max ν₀ 2`, every
depth `k` with the constant domains `Ω j = univ`, every axial order and contour choice, the colour
field `U = Ad W` of a `U(2)` field `W` with `‖U(∂p) - 1‖ ≤ ε₂ ℓ(p)⁻²` and
`‖(D⋆ ∂U)(l)‖ ≤ ε₂ ℓ(l)⁻³` (`Multiscale.exists_curved_covariantLaplacian_comm_premises` at
`α = ε₂`), and EVERY source `s`, with the constants `A = ∑_y ‖s(y)‖` and
`A₁ = L^k ∑_l ‖(∇ s)(l)‖`. The conclusion of the theorem is stated at these data. Regime-dependent:
the smallness `ε₂` of the field and the torus size `N ≥ ν₀`, both met by the choices above. Not
exercised: rates `λ > 0`, and whether `R s ≠ 0` (nothing is stated here about the range of the
Landau projection). -/
theorem exists_norm_covariantStep_inv_landau_le_contourFrame_curved [Nonempty ι] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∃ U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
          unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        ∀ (s : (ι → ZMod (towerSize L N k)) × Fin 3 → ℂ) (ν : ι)
          (x : ι → ZMod (towerSize L N k)) (μ : ι),
        ‖euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
            ((multiscaleOperator L k (fun _ ↦ univ) U
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F U
                (layer k (fun _ ↦ univ) c) z
                  (MonoidHom.id (unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ]
                    EuclideanSpace ℂ (Fin 3)))))) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N k)) × Fin 3 ↦
                (multiscaleLandauProjection univ L k (fun _ ↦ univ) U
                  (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F U
                    (layer k (fun _ ↦ univ) c) z
                      (MonoidHom.id (unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ]
                        EuclideanSpace ℂ (Fin 3)))))) a *ᵥ
                  fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
          C * (∑ y, ‖euclideanField s y‖ +
            (L : ℝ) ^ k * ∑ l, ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))))
    zero_le_one (fun u ↦ (one_mul _).symm.le) hL ha
  have hC₀ : 0 ≤ 1 * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₁, hC, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le hγ hε₁ hC₀ zero_le_one
      (fun u ↦ (one_mul _).symm.le) hL ha 0
  refine ⟨C, max ν₁ 2, hC, fun N _ hN k o ho ho' F hF ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := hL0
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have hM : 2 ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (le_max_right _ _).trans (hN.trans
      (le_mul_of_one_le_left (Nat.zero_le N) (Nat.one_le_pow _ _ hL0)))
  obtain ⟨U, -, hU, hdiv, hcurv⟩ := exists_curved_covariantLaplacian_comm_premises hM hμν
    (k := k) hL1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) hε₂
  refine ⟨U, hcurv, fun s ν x μ ↦ ?_⟩
  have hA : 0 ≤ ∑ y, ‖euclideanField s y‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hA₁ : 0 ≤ (L : ℝ) ^ k * ∑ l, ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖ := by positivity
  refine (H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) ((le_max_left _ _).trans hN) hsep
    o ho ho' F hF U ε₂ hε₂.le le_rfl hU hdiv 0 le_rfl hlam₀.le 0 s _ _ hA hA₁ (fun y ↦ ?_)
    (fun y μ' ↦ ?_) ν x μ).trans_eq ?_
  · simp only [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact single_le_sum (f := fun y ↦ ‖euclideanField s y‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ y)
  · simp only [zero_sub, _root_.zpow_neg_one, zero_mul, neg_zero, Real.exp_zero, mul_one]
    have hℓ := layerScale_pos (k := k)
      (Ω := fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) hL0 y
    have hℓk : layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) y ≤
        (L : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hL1) (layer_le k _ y)
    have h1 : ‖euclideanField (torusDiffMatrix U *ᵥ s) (y, μ')‖ ≤
        ∑ l, ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖ :=
      single_le_sum (f := fun l ↦ ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ (y, μ'))
    have h2 : 1 ≤ (L : ℝ) ^ k *
        (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) y)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hℓ]
      exact hℓk
    calc _ ≤ ∑ l, ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖ := h1
      _ ≤ (∑ l, ‖euclideanField (torusDiffMatrix U *ᵥ s) l‖) * ((L : ℝ) ^ k *
          (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N k)))) y)⁻¹) :=
          le_mul_of_one_le_right (sum_nonneg fun _ _ ↦ norm_nonneg _) h2
      _ = _ := by ring
  · simp only [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]

end LatticeGauge

/-- info:
'LatticeGauge.exists_norm_covariantStep_inv_landau_le_contourFrame_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_covariantStep_inv_landau_le_contourFrame_curved
