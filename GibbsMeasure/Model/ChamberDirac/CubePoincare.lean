/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareSharp
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The chamber Poincaré inequality on cubes

Over a quotient `p : ℤ^(n+1) →+ X` of photon sites, the **cube of side `ℓ` at `k₀`** is the
image of the box `Fin ℓ ^ (n + 1)` under `x ↦ k₀ + p x` (`photonCube`). This file owns the
cubes and FBM1's chamber Poincaré inequality on them, for a link field `u` trivial on the bonds
of the box (in particular at zero field): for chamber fields `f`, with `P_E f` the mean over
`E × O` (spin by spin),

  `‖f - P_E f‖²_E ≤ C_P ℓ² (f, 𝓛_u f)_E`,  `C_P = 1/(8 c_*) + 1/λ_int`,

`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))`, in lattice units and counting measure, whenever the box
embeds (`Function.Injective (photonCubeSite p k₀ ℓ)`).

## Main results

* `photonCubeSite_update`: the bond `x → x + e_μ` of the box maps to the link `k → k + p e_μ`.
* `injective_photonCubeSite`: the box embeds when no nonzero vector of `ker p` has all its
  coordinates in `(-ℓ, ℓ)`.
* `sum_norm_sub_mean_sq_le_photonCube`: the photon Poincaré inequality on an embedded cube for
  a link field trivial on the bonds of the box, `‖ξ - ⟨ξ⟩_E‖²_E ≤ (ℓ² / 8) ‖∇_u ξ‖²_E`, the
  differences along the links in `E`. It is the box inequality with the constant `ℓ² / 8`
  (`sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy`): the bonds of the box are links in `E`,
  and the other links in `E` only enlarge the right side.
* `sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube`: FBM1 (chamber-poincare), from
  `sum_norm_sub_mean_sq_le_chamberEnergyOn` with `c_E = ℓ² / 8` and `1 ≤ ℓ²`.

Searched: the carrier's cubes (`latticeCube`, `wrappedCube`, `cubeView`) are the unit cubes
`Fin 2 ^ d` of `ℤ^d` and `(ℤ/2N)^d` for periodic Gibbs measures, not cubes of side `ℓ` over a
quotient `p`; `sum_norm_sub_mean_sq_le_chamberEnergyOn` (FreeCoercivity) left the photon Poincaré
constant on cubes open. `injective_photonCubeSite` is stated for a general `p`, so that this file
does not depend on the tori of `Model/AbelianGauge`.

## References

* FBM1: *Chamber fermion locality and local integration*, §2.3, Proposition 2.4
  (`prop:free-coercivity`, (`chamber-poincare`)).
-/

@[expose] public section

open Finset Function CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The **box `Fin ℓ ^ (n + 1)` placed at `k₀`**: `x ↦ k₀ + p x`. -/
def photonCubeSite (k₀ : X) (ℓ : ℕ) (x : Fin (n + 1) → Fin ℓ) : X :=
  k₀ + p (fun i ↦ (x i : ℤ))

/-- The **cube of side `ℓ` at `k₀`**: the image of the box under `photonCubeSite p k₀ ℓ`. -/
def photonCube [DecidableEq X] (k₀ : X) (ℓ : ℕ) : Finset X :=
  univ.image (photonCubeSite p k₀ ℓ)

/-- The bond `x → x + e_μ` of the box maps to the link `k → k + p e_μ`. -/
theorem photonCubeSite_update (k₀ : X) {ℓ : ℕ} (x : Fin (n + 1) → Fin ℓ) (μ : Fin (n + 1))
    (h : (x μ : ℕ) + 1 < ℓ) :
    photonCubeSite p k₀ ℓ (update x μ ⟨x μ + 1, h⟩) =
      photonCubeSite p k₀ ℓ x + p (Pi.single μ 1) := by
  simp only [photonCubeSite, add_assoc, ← map_add]
  congr 2
  funext i
  by_cases hi : i = μ
  · subst hi
    simp
  · simp [hi]

/-- The box `Fin ℓ ^ (n + 1)` embeds when no nonzero vector of `ker p` has all its coordinates
in `(-ℓ, ℓ)`. -/
theorem injective_photonCubeSite (k₀ : X) {ℓ : ℕ}
    (hp : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| < ℓ) → p v = 0 → v = 0) :
    Injective (photonCubeSite p k₀ ℓ) := by
  intro x y hxy
  simp only [photonCubeSite] at hxy
  have h0 : p ((fun i ↦ (x i : ℤ)) - fun i ↦ (y i : ℤ)) = 0 := by
    rw [map_sub, add_left_cancel hxy, sub_self]
  have hv := hp _ (fun i ↦ by
    have := (x i).2
    have := (y i).2
    simp only [Pi.sub_apply, abs_lt]
    omega) h0
  funext i
  have := congrFun hv i
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  exact Fin.ext (by omega)

variable [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]

/-- **The photon Poincaré inequality on a cube with a link field trivial on its bonds** (FBM1
Prop 2.4, proof): on an embedded cube `E` of side `ℓ`, for a link field `u` equal to `1` on the
bonds of the box, `‖ξ - ⟨ξ⟩_E‖²_E ≤ (ℓ² / 8) ‖∇_u ξ‖²_E`, `⟨ξ⟩_E` the mean over `E` spin by spin
and the differences along the links with both ends in `E`. At zero field `u = 1`. -/
theorem sum_norm_sub_mean_sq_le_photonCube (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (k₀ : X)
    {ℓ : ℕ} [NeZero ℓ] (hinj : Injective (photonCubeSite p k₀ ℓ))
    (hu : ∀ (x : Fin (n + 1) → Fin ℓ) (μ : Fin (n + 1)), (x μ : ℕ) + 1 < ℓ →
      u (linkEquiv (photonCubeSite p k₀ ℓ x, μ)) = 1) (ξ : X × s → ℂ) :
    ∑ k ∈ photonCube p k₀ ℓ, ∑ α, ‖ξ (k, α) - ((photonCube p k₀ ℓ).card : ℂ)⁻¹ *
        ∑ k' ∈ photonCube p k₀ ℓ, ξ (k', α)‖ ^ 2 ≤
      ℓ ^ 2 / 8 * ∑ l with l.1 ∈ photonCube p k₀ ℓ ∧
        l.1 + p (Pi.single l.2 1) ∈ photonCube p k₀ ℓ,
          ∑ α, ‖photonDiff p u ξ l α‖ ^ 2 := by
  set c : ℝ := (Fintype.card (Fin (n + 1) → Fin ℓ) : ℝ) with hc
  set F : s → (Fin (n + 1) → Fin ℓ) → ℂ := fun α x ↦ ξ (photonCubeSite p k₀ ℓ x, α) with hF
  set H : X × Fin (n + 1) → ℝ := fun l ↦ ∑ α, ‖photonDiff p u ξ l α‖ ^ 2 with hH
  have hE : photonCube p k₀ ℓ = univ.image (photonCubeSite p k₀ ℓ) := rfl
  have hφ : ∀ x ∈ (univ : Finset (Fin (n + 1) → Fin ℓ)), ∀ y ∈ univ,
      photonCubeSite p k₀ ℓ x = photonCubeSite p k₀ ℓ y → x = y :=
    fun x _ y _ h ↦ hinj h
  -- the left side is the variance over the box
  have hL : ∑ k ∈ photonCube p k₀ ℓ, ∑ α, ‖ξ (k, α) - ((photonCube p k₀ ℓ).card : ℂ)⁻¹ *
      ∑ k' ∈ photonCube p k₀ ℓ, ξ (k', α)‖ ^ 2 =
        ∑ α, ∑ x, ‖F α x - (c⁻¹ • ∑ y, F α y)‖ ^ 2 := by
    have hcard : ((photonCube p k₀ ℓ).card : ℂ) = (c : ℂ) := by
      rw [hE, card_image_of_injective _ hinj, card_univ, hc, Complex.ofReal_natCast]
    rw [hcard, hE]
    simp only [sum_image hφ]
    rw [sum_comm]
    refine sum_congr rfl fun α _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_inv]
  -- the energy of the box is that of the photon differences along its bonds
  have hbond : ∀ α μ, boxEnergy μ (F α) = ∑ x, if (x μ : ℕ) + 1 < ℓ then
      ‖photonDiff p u ξ (photonCubeSite p k₀ ℓ x, μ) α‖ ^ 2 else 0 := by
    intro α μ
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : (x μ : ℕ) + 1 < ℓ
    · simp only [hx, dite_true, ite_true, hF, photonCubeSite_update p k₀ x μ hx, photonDiff_apply,
        hu x μ hx, Circle.coe_one, one_mul]
    · simp only [hx, dite_false, ite_false]
  set C : (Fin (n + 1) → Fin ℓ) × Fin (n + 1) → Prop := fun q ↦ (q.1 q.2 : ℕ) + 1 < ℓ with hC
  set ψ : (Fin (n + 1) → Fin ℓ) × Fin (n + 1) → X × Fin (n + 1) :=
    fun q ↦ (photonCubeSite p k₀ ℓ q.1, q.2) with hψdef
  have hR : ∑ α, ∑ μ, boxEnergy μ (F α) = ∑ q with C q, H (ψ q) := by
    simp only [hbond]
    rw [sum_filter, Fintype.sum_prod_type]
    calc ∑ α, ∑ μ, ∑ x, (if (x μ : ℕ) + 1 < ℓ then
          ‖photonDiff p u ξ (photonCubeSite p k₀ ℓ x, μ) α‖ ^ 2 else 0)
        = ∑ μ, ∑ x, ∑ α, (if (x μ : ℕ) + 1 < ℓ then
          ‖photonDiff p u ξ (photonCubeSite p k₀ ℓ x, μ) α‖ ^ 2 else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun μ _ ↦ sum_comm
      _ = ∑ x, ∑ μ, ∑ α, (if (x μ : ℕ) + 1 < ℓ then
          ‖photonDiff p u ξ (photonCubeSite p k₀ ℓ x, μ) α‖ ^ 2 else 0) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ ?_
          by_cases hx : (x μ : ℕ) + 1 < ℓ
          · simp only [hx, ite_true, hC, hH, hψdef]
          · simp only [hx, ite_false, sum_const_zero, hC]
  -- the bonds of the box are links in the cube
  have hψ : ∀ q ∈ univ.filter C, ∀ q' ∈ univ.filter C, ψ q = ψ q' → q = q' := by
    intro q _ q' _ h
    simp only [hψdef, Prod.mk.injEq] at h
    exact Prod.ext (hinj h.1) h.2
  have hsub : (univ.filter C).image ψ ⊆ univ.filter fun l : X × Fin (n + 1) ↦
      l.1 ∈ photonCube p k₀ ℓ ∧ l.1 + p (Pi.single l.2 1) ∈ photonCube p k₀ ℓ := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hl
    have hq' : (q.1 q.2 : ℕ) + 1 < ℓ := (mem_filter.1 hq).2
    refine mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ (mem_univ _), ?_⟩
    simp only [hψdef, ← photonCubeSite_update p k₀ q.1 q.2 hq']
    exact mem_image_of_mem _ (mem_univ _)
  have hHle : ∑ q with C q, H (ψ q) ≤ ∑ l with l.1 ∈ photonCube p k₀ ℓ ∧
      l.1 + p (Pi.single l.2 1) ∈ photonCube p k₀ ℓ, H l := by
    rw [← sum_image hψ]
    exact sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  rw [hL]
  calc ∑ α, ∑ x, ‖F α x - (c⁻¹ • ∑ y, F α y)‖ ^ 2
      ≤ ∑ α, ℓ ^ 2 / 8 * ∑ μ, boxEnergy μ (F α) :=
        sum_le_sum fun α _ ↦ sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy (F α)
    _ = ℓ ^ 2 / 8 * ∑ q with C q, H (ψ q) := by rw [← mul_sum, hR]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHle (by positivity)

variable [DecidableEq s] {w : Fin (n + 2) → ℝ}

/-- **FBM1 Proposition 2.4, (chamber-poincare)**: on an embedded cube `E` of side `ℓ`, for a link
field `u` equal to `1` on the bonds of the box (at zero field `u = 1`),
`‖f - P_E f‖²_E ≤ C_P ℓ² (f, 𝓛_u f)_E` with `C_P = 1/(8 c_*) + 1/λ_int` and
`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))`, `P_E f` the mean over `E × O` (spin by spin). -/
theorem sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube (hw0 : ∀ i, 0 < w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (k₀ : X) {ℓ : ℕ} [NeZero ℓ]
    (hinj : Injective (photonCubeSite p k₀ ℓ))
    (hu : ∀ (x : Fin (n + 1) → Fin ℓ) (μ : Fin (n + 1)), (x μ : ℕ) + 1 < ℓ →
      u (linkEquiv (photonCubeSite p k₀ ℓ x, μ)) = 1)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ k ∈ photonCube p k₀ ℓ, ∑ g, ∑ α, ‖f ((k, g), α) - ((photonCube p k₀ ℓ).card : ℂ)⁻¹ *
        ∑ k' ∈ photonCube p k₀ ℓ, clusterMean f (k', α)‖ ^ 2 ≤
      (1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
        (internalGap w)⁻¹) * ℓ ^ 2 * chamberEnergyOn p u w (photonCube p k₀ ℓ) f := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set cs := min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))
  have hcs : 0 < cs := div_pos (lt_min (hw0 _) hlam) (by positivity)
  set E := photonCube p k₀ ℓ
  set En := chamberEnergyOn p u w E f
  have h := sum_norm_sub_mean_sq_le_chamberEnergyOn p u hw0 E
    (by positivity : (0 : ℝ) ≤ ℓ ^ 2 / 8) (sum_norm_sub_mean_sq_le_photonCube p u k₀ hinj hu) f
  have hEn : 0 ≤ En := by
    have h1 := internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergyOn p u
      (fun i ↦ (hw0 i).le) E f
    have h0 : 0 ≤ ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    exact (mul_nonneg hlam.le h0).trans h1
  have hℓ : (1 : ℝ) ≤ ℓ ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ))
  have hC : ℓ ^ 2 / 8 / cs + (internalGap w)⁻¹ ≤ (1 / (8 * cs) + (internalGap w)⁻¹) * ℓ ^ 2 := by
    have e : (ℓ : ℝ) ^ 2 / 8 / cs = 1 / (8 * cs) * ℓ ^ 2 := by
      field_simp
    have hi : (internalGap w)⁻¹ ≤ (internalGap w)⁻¹ * ℓ ^ 2 :=
      le_mul_of_one_le_right (inv_nonneg.2 hlam.le) hℓ
    rw [e, add_mul]
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hC hEn)

end AffineSignedPerm
