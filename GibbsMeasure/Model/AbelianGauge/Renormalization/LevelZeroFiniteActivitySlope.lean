/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroSubvolume

/-!
# The mass slope of the level-zero finite activity

QED3.tex 31a47c5, eq:rgnl-finite-activity (l.11563–11579) at `k = 0`: the mass `m'` enters the
level-zero `F(Y)` only through the local terms `I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` (site measure `1/48`,
l.11009), which the second localization substitutes by `ψ^# ↦ ψ^# + W_0^#(s'') W`,
`ψ̄^# ↦ ψ̄^# + W̄_0^#(s'') W̄`. Summed over all polymers at `s'' = 1`, where `H̄_0 = H_0 = 1`
and the ordinary-leg block of `W_0^#` is `Γ_0(1, B)ᵀ` (l.10986–10992, `Ψ^f = Ψ^c + Γ_0 W`), the
slope of `∑_Y F(Y)` in `m'` has fluctuation part `-⟨W̄, (1/48) Γ_0(1, B) W⟩`.

* `Extraction.diagBilin_one_univ_eq_neg_gaussianForm`: `∫ ψ̄ψ` over all cubes is
  `-gaussianForm` of the diagonal matrix with `ν` on the ordinary legs and `0` on the pair legs.
* `AffineSignedPerm.evalMatrix_one_mul_diagonal_mul_transpose`: `W̄ D Wᵀ = c Γ` for
  `W̄ = evalMatrix 1 δ̄`, `W = evalMatrix Γ δ` and `D = diag(c on the ordinary legs, 0)`.
* `map_fst_sub_map_inl_comp_add_inr`: the fluctuation part of the difference of two
  substituted sums `(inl ∘ P + inr)_* ∑(E + Iᵢ) - inr_* ∑ Iᵢ` (`i = 1, 0`).
* `map_fst_sum_levelZeroFiniteActivity_one_sub_zero`: the slope identity
  `fst_* ∑_Y (F(Y; 1) - F(Y; 0)) = gaussianForm (48⁻¹ Γ_0(1, B))`, `B = 𝒜 + 𝒞`.

This is step 4 of the route of record NV0 (review RV84 F1 (c), RV87 F3) for the nonvanishing of
the level-zero scaled correction; with `IsUnit Γ_0(1, B)`
(`AffineSignedPerm.exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge`) it is the premise
`hD` of `exists_algebraMapInv_val_sum_fluctuationLogarithm_ne` at `det G ≠ 0`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell

namespace AbelianGauge.Extraction

section OrdinaryLegs

variable {V s Q C : Type*} [Fintype V] [Fintype s] [DecidableEq s] [Fintype Q]
  [LinearOrder ((V × s) ⊕ Q)] [DecidableEq C] [Fintype C] (cube : V → C)

/-- **`∫ ψ̄ψ` over all cubes is a Gaussian form on the ordinary legs**: with the ordinary legs
`ψ(a) = (inl a, 0)`, `ψ̄(a) = (inl a, 1)` among the legs `(V × s) ⊕ Q`,
`ν ∑_x ∑_β ψ̄_β(x) ψ_β(x) = -gaussianForm D_ν`, `D_ν = diag(ν on inl, 0 on inr)`. -/
theorem diagBilin_one_univ_eq_neg_gaussianForm (ν : ℝ) :
    diagBilin cube (fun a ↦ (toLex (Sum.inl a, 0) : ((V × s) ⊕ Q) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ =
      -gaussianForm (diagonal (Sum.elim (fun _ : V × s ↦ (ν : ℂ)) 0)) := by
  have hS : sitesOver cube (univ : Finset C) = univ := filter_true_of_mem fun _ _ ↦ mem_univ _
  rw [gaussianForm, neg_neg, diagBilin, hS]
  simp only [diagonal_apply, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sum_const_zero, add_zero,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, gen]

end OrdinaryLegs

end AbelianGauge.Extraction

namespace AffineSignedPerm

/-- **The ordinary-leg contraction of two evaluation matrices**: for `W̄ = evalMatrix 1 δ̄` and
`W = evalMatrix Γ δ` (rows `H̄ = 1`, `H = Γ` at the ordinary legs) and the diagonal `D` with `c`
on the ordinary legs and `0` on the pair legs, `W̄ D Wᵀ = c Γ` (at every decidable equality of the
legs, so that it applies to the one of a linear order). -/
theorem evalMatrix_one_mul_diagonal_mul_transpose {C Q : Type*} [Fintype C] [DecidableEq C]
    [Fintype Q] {dQ : DecidableEq (C ⊕ Q)} (Γ : Matrix C C ℂ) (δ δ' : Matrix Q C ℂ) (c : ℂ) :
    evalMatrix (1 : Matrix C C ℂ) δ' * diagonal (Sum.elim (fun _ : C ↦ c) 0) *
        (evalMatrix Γ δ)ᵀ = c • Γ := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [mul_diagonal, transpose_apply, evalMatrix_apply_inl, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero, Matrix.one_apply, ite_mul,
    one_mul, sum_ite_eq', mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]

end AffineSignedPerm

namespace AbelianGauge

open Extraction AffineSignedPerm

/-- **The fluctuation part of a difference of substituted sums**: for `P : M₂ → M₁` and local
terms `E X + I₁ X`, `E X + I₀ X`, `fst_*` of
`((inl ∘ P + inr)_* ∑(E + I₁) - inr_* ∑ I₁) - ((inl ∘ P + inr)_* ∑(E + I₀) - inr_* ∑ I₀)` is
`P_* Δ - 0_* Δ`, `Δ = ∑ I₁ - ∑ I₀`: the common terms `E` cancel. -/
theorem map_fst_sub_map_inl_comp_add_inr {M₁ M₂ ι : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (P : M₂ →ₗ[ℂ] M₁) (𝒮 : Finset ι)
    (E I₁ I₀ : ι → ExteriorAlgebra ℂ M₂) :
    ExteriorAlgebra.map (LinearMap.fst ℂ M₁ M₂)
        ((ExteriorAlgebra.map (LinearMap.inl ℂ M₁ M₂ ∘ₗ P + LinearMap.inr ℂ M₁ M₂)
            (∑ X ∈ 𝒮, (E X + I₁ X)) -
          ExteriorAlgebra.map (LinearMap.inr ℂ M₁ M₂) (∑ X ∈ 𝒮, I₁ X)) -
        (ExteriorAlgebra.map (LinearMap.inl ℂ M₁ M₂ ∘ₗ P + LinearMap.inr ℂ M₁ M₂)
            (∑ X ∈ 𝒮, (E X + I₀ X)) -
          ExteriorAlgebra.map (LinearMap.inr ℂ M₁ M₂) (∑ X ∈ 𝒮, I₀ X))) =
      ExteriorAlgebra.map P (∑ X ∈ 𝒮, I₁ X - ∑ X ∈ 𝒮, I₀ X) -
        ExteriorAlgebra.map 0 (∑ X ∈ 𝒮, I₁ X - ∑ X ∈ 𝒮, I₀ X) := by
  have hcomp : ∀ (f : M₂ →ₗ[ℂ] M₁ × M₂) (x : ExteriorAlgebra ℂ M₂),
      ExteriorAlgebra.map (LinearMap.fst ℂ M₁ M₂) (ExteriorAlgebra.map f x) =
        ExteriorAlgebra.map (LinearMap.fst ℂ M₁ M₂ ∘ₗ f) x :=
    fun f x ↦ AlgHom.congr_fun (ExteriorAlgebra.map_comp_map f _) x
  have h1 : LinearMap.fst ℂ M₁ M₂ ∘ₗ (LinearMap.inl ℂ M₁ M₂ ∘ₗ P + LinearMap.inr ℂ M₁ M₂) = P := by
    ext v
    simp
  have h2 : LinearMap.fst ℂ M₁ M₂ ∘ₗ LinearMap.inr ℂ M₁ M₂ = 0 := by
    ext v
    simp
  simp only [map_sub, hcomp, h1, h2, sum_add_distrib, map_add]
  abel

section LevelZeroSlope

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The polydisc vertex of all coordinates is the parameter `1`.** -/
theorem vertex_univ_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Localization.vertex (univ : Finset ι) = 1 := by
  funext a
  simp [Localization.vertex]

/-- **The mass slope of the level-zero `∑_Y F(Y)`** (QED3.tex 31a47c5 eq:rgnl-finite-activity
l.11563–11579 at `k = 0`, with eq:rgnl-subvolume-substitution l.12425–12435 at `U = all cubes` and
l.10986–10992): for the source's polymer family (every connected polymer), aligned blocks of side
`ℓ ≤ s_c / 2`, every photon field and connection pair `ζ = (𝒜, 𝒞)`, the fluctuation-generator
part of `∑_Y (F(Y; m' = 1) - F(Y; m' = 0))` is `-⟨W̄, (1/48) Γ_0(1, 𝒜 + 𝒞) W⟩`:
`fst_* ∑_Y (F(Y; 1) - F(Y; 0)) = gaussianForm (48⁻¹ Γ_0(1, B))`. The first activities `E_{≤3}`
do not contain `m'` and cancel (`map_fst_sub_map_inl_comp_add_inr`);
`∑_X (I(X; 1) - I(X; 0)) = -(1/48) ∑ ψ̄ψ` (`sum_localInteraction`,
`diagBilin_one_univ_eq_neg_gaussianForm`); at `s'' = 1`, `H̄_0(1) = H_0(1) = 1`
(`levelZeroDiagonal_one`), and `map_pairMap_gaussianForm` gives `W̄ D Wᵀ = 48⁻¹ Γ_0(1, B)`
(`evalMatrix_one_mul_diagonal_mul_transpose`; the transpose of `W_ord = Γ_0ᵀ` cancels). -/
theorem map_fst_sum_levelZeroFiniteActivity_one_sub_zero [LinearOrder (ActivityLeg N sc s)]
    [LinearOrder (ChamberSite N × s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (h2ℓ : 2 * ℓ ≤ sc)
    (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)) :
    ExteriorAlgebra.map (LinearMap.fst ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
      (∑ Y ∈ 𝒳, (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L 1 Zf 𝒳 ζ Y -
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L 0 Zf 𝒳 ζ Y)) =
      gaussianForm ((48⁻¹ : ℂ) • levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (cubeNeighbours (ι := Fin 3) (N := K)) 1) := by
  have hall : ∀ m' : ℂ, ∑ Y ∈ 𝒳,
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y =
      ∑ Y ∈ 𝒳 with Y ⊆ univ,
        levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y :=
    fun m' ↦ by rw [filter_true_of_mem (s := 𝒳) fun Y _ ↦ subset_univ Y]
  have hsing : ∀ c : Fin 3 → ZMod K, ({c} : Finset (Fin 3 → ZMod K)) ∈ 𝒳 := fun c ↦ (h𝒳 _).2 (by
    rw [coe_singleton, SimpleGraph.induce_singleton_eq_top]; exact SimpleGraph.connected_top)
  rw [sum_sub_distrib, hall 1, hall 0,
    sum_levelZeroFiniteActivity_filter_subset γ w ρ p β ℓ m Γ bL τ q α L hp hNK h2ℓ hL hβ 1 Zf h𝒳
      ζ univ,
    sum_levelZeroFiniteActivity_filter_subset γ w ρ p β ℓ m Γ bL τ q α L hp hNK h2ℓ hL hβ 0 Zf h𝒳
      ζ univ, map_fst_sub_map_inl_comp_add_inr,
    filter_true_of_mem (s := 𝒳) fun Y _ ↦ subset_univ Y,
    sum_localInteraction (cube := fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) hsing,
    sum_localInteraction (cube := fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) hsing,
    diagBilin_one_univ_eq_neg_gaussianForm]
  simp only [Pi.zero_apply, sum_const_zero, add_zero, one_smul, zero_smul, neg_zero, sub_zero,
    neg_neg]
  have h0 : ∀ D : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ,
      ExteriorAlgebra.map (0 : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
        ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)) (gaussianForm D) = 0 := fun D ↦ by
    simp [gaussianForm, map_sum, ExteriorAlgebra.map_apply_ι]
  rw [h0, sub_zero, map_pairMap_gaussianForm]
  congr 1
  unfold levelZeroFluctuationField barLevelZeroFluctuationField
  rw [vertex_univ_eq_one, levelZeroDiagonal_one, one_mul,
    evalMatrix_one_mul_diagonal_mul_transpose]
  congr 1
  push_cast
  norm_num

end LevelZeroSlope

end AbelianGauge
