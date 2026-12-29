/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedMinimizerLaplacian

/-!
# Coarse fields summed over the coarse bonds

On one multiscale geometry, a read-out of a coarse field `B` whose single-bond bounds decay from
the anchors `a_u` of the coarse bonds is bounded through `β`, a bound of the norms of the colour
vectors of `B`; with the single-bond weight `m_u⁻¹ = L^{-j(u)}` the sum carries `ℓ(x)⁻¹` (values)
or `ℓ(x)⁻²` (covariant differences).

## Main results

* `norm_le_of_anchor_decay`: an additive read-out, summed over the coarse bonds.
* `norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay`,
  `norm_euclideanField_grad_mulVec_le_of_inv_pow_anchor_decay`: the weights `ℓ(x)⁻¹`, `ℓ(x)⁻²`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-! ### A coarse field summed over the coarse bonds -/

section CoarseSum

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- With `2 d log L ≤ (σ / 2) (ϱ - 1)`: if `‖(Δ (M g))(z)‖ ≤ C e^{-σ D(y, a_u)} ‖g‖` for every `g`
living on one coarse bond `u` (anchor `a_u`), then `‖(Δ (M B))(z)‖ ≤ C (2 d κ_σ) β` for every
coarse field `B` whose colour vectors have norm at most `β`. -/
theorem norm_euclideanField_mulVec_mulVec_le_of_anchor_decay (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (Δ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (M : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (z : (ι → ZMod n) × ι) (y : ι → ZMod n) {C β : ℝ} (hC : 0 ≤ C)
    (hK : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) z‖ ≤
        C * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2))
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (hβ : 0 ≤ β)
    (hB : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) :
    ‖euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ B) ⟨b, Or.inl (mem_univ _)⟩) z‖ ≤
      C * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) * β := by
  classical
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hΨ : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) z =
        euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) z +
          euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) z := fun g₁ g₂ ↦ by
    have e : (fun b : ((ι → ZMod n) × ι) × κ ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        (fun b : ((ι → ZMod n) × ι) × κ ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
          fun b : ((ι → ZMod n) × ι) × κ ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩ := by
      rw [mulVec_add]
      rfl
    rw [e, mulVec_add, euclideanField_add]
  have h1 : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((fun _ ↦ (1 : ℝ)) r.1 : ℝ) : ℂ)) *ᵥ B = B := by
    simp only [Complex.ofReal_one, diagonal_one, one_mulVec]
  have hsum := norm_le_sum_mul_of_rows_diagonal_mulVec
    (fun g ↦ euclideanField (Δ *ᵥ fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) z) hΨ _ hK
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) B
  rw [h1] at hsum
  have hterm : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      C * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) * 1 *
        √(∑ i, ‖B (u, i)‖ ^ 2) ≤
      C * β * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) :=
    fun u ↦ by
      rw [mul_one, mul_right_comm C β]
      exact mul_le_mul_of_nonneg_left (hB u) (mul_nonneg hC (Real.exp_pos _).le)
  refine hsum.trans ((sum_le_sum fun u _ ↦ hterm u).trans ?_)
  rw [← mul_sum]
  have hS := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep hσ hcond _ hrc hfib y
  exact (mul_le_mul_of_nonneg_left hS (mul_nonneg hC hβ)).trans_eq (by ring)

omit [DecidableEq κ] in
/-- If `‖(M f_ν)(x)‖ ≤ P` and the componentwise matrix `M₁ = ⊕_ν M` has `‖(M₁ g)(x, ν)‖ ≤ Q`,
then `‖(M (f + g)_ν)(x)‖ ≤ P + Q`. -/
theorem norm_euclideanField_mulVec_add_le_of_componentwise {X : Type*} [Fintype X]
    (M : Matrix (X × κ) (X × κ) ℂ) (f g : (X × ι) × κ → ℂ) (x : X) (ν : ι) {P Q : ℝ}
    (hf : ‖euclideanField (M *ᵥ fun r ↦ f ((r.1, ν), r.2)) x‖ ≤ P)
    (hg : ‖euclideanField ((of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
      M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ g) (x, ν)‖ ≤ Q) :
    ‖euclideanField (M *ᵥ fun r ↦ (f + g) ((r.1, ν), r.2)) x‖ ≤ P + Q := by
  have h (b : (X × ι) × κ) : ((of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
      M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ g) b =
      (M *ᵥ fun r ↦ g ((r.1, b.1.2), r.2)) (b.1.1, b.2) := by
    rw [← sum_ite_component_mul]
    simp only [mulVec, dotProduct, of_apply]
    refine sum_congr rfl fun b' _ ↦ ?_
    simp only [@eq_comm _ b.1.2]
  have hc : euclideanField ((of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
      M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ g) (x, ν) =
      euclideanField (M *ᵥ fun r ↦ g ((r.1, ν), r.2)) x :=
    congrArg (WithLp.toLp 2) (funext fun i ↦ h ((x, ν), i))
  have e : (fun r : X × κ ↦ (f + g) ((r.1, ν), r.2)) =
      (fun r ↦ f ((r.1, ν), r.2)) + fun r ↦ g ((r.1, ν), r.2) := rfl
  rw [e, mulVec_add, euclideanField_add]
  exact (norm_add_le _ _).trans (add_le_add hf ((congrArg norm hc.symm).trans_le hg))

omit [DecidableEq κ] in
/-- An additive map `Ψ` from the coarse fields to a seminormed group with
`‖Ψ g‖ ≤ C e^{-σ D(y, a_u)} ‖g‖` on each coarse bond `u` has `‖Ψ B‖ ≤ C (2 d κ_σ) β` when
`2 d log L ≤ (σ / 2) (ϱ - 1)` and the colour vectors of `B` have norm at most `β`. -/
theorem norm_le_of_anchor_decay (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    {V : Type*} [SeminormedAddCommGroup V]
    (Ψ : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) → V)
    (hΨ : ∀ g₁ g₂, Ψ (g₁ + g₂) = Ψ g₁ + Ψ g₂) (y : ι → ZMod n) {C β : ℝ} (hC : 0 ≤ C)
    (hK : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖Ψ g‖ ≤ C * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2))
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (hβ : 0 ≤ β)
    (hB : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) :
    ‖Ψ B‖ ≤ C * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) * β := by
  classical
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have h1 : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((fun _ ↦ (1 : ℝ)) r.1 : ℝ) : ℂ)) *ᵥ B = B := by
    simp only [Complex.ofReal_one, diagonal_one, one_mulVec]
  have hsum := norm_le_sum_mul_of_rows_diagonal_mulVec Ψ hΨ _ hK (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) B
  rw [h1] at hsum
  have hterm : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      C * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) * 1 *
        √(∑ i, ‖B (u, i)‖ ^ 2) ≤
      C * β * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) :=
    fun u ↦ by
      rw [mul_one, mul_right_comm C β]
      exact mul_le_mul_of_nonneg_left (hB u) (mul_nonneg hC (Real.exp_pos _).le)
  refine hsum.trans ((sum_le_sum fun u _ ↦ hterm u).trans ?_)
  rw [← mul_sum]
  have hS := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep hσ hcond _ hrc hfib y
  exact (mul_le_mul_of_nonneg_left hS (mul_nonneg hC hβ)).trans_eq (by ring)

/-- At separation `ϱ ≥ 2 + 2 log L / λ`, `λ > 0`:
`ℓ(a)⁻¹ e^{-λ D(r(x), a)} ≤ L e^{λ d / 2} ℓ(x)⁻¹ e^{-(λ / 2) D(r(x), a)}`, `r(x)` the corner of
the block of `x`. -/
theorem inv_layerScale_mul_exp_neg_layerDist_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (hϱ : 2 + 2 * Real.log L / lam ≤ ϱ) (a x : ι → ZMod n) :
    (layerScale L k Ω a)⁻¹ *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      L * Real.exp (lam / 2 * Fintype.card ι) * (layerScale L k Ω x)⁻¹ *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) := by
  have key : ∀ s t E E' c : ℝ, 0 < s → 0 < t → (s ^ 2)⁻¹ * E ≤ c * (s ^ 3)⁻¹ * t * E' →
      t⁻¹ * E ≤ c * s⁻¹ * E' := fun s t E E' c hs ht h ↦ by
    have h' := mul_le_mul_of_nonneg_left h (div_pos (pow_pos hs 2) ht).le
    have e1 : s ^ 2 / t * ((s ^ 2)⁻¹ * E) = s ^ 2 * (s ^ 2)⁻¹ * (t⁻¹ * E) := by ring
    have e2 : s ^ 2 / t * (c * (s ^ 3)⁻¹ * t * E') =
        s ^ 2 * (s ^ 2)⁻¹ * (t * t⁻¹) * (c * s⁻¹ * E') := by ring
    rw [e1, e2, mul_inv_cancel₀ (pow_pos hs 2).ne', mul_inv_cancel₀ ht.ne'] at h'
    simpa only [one_mul] using h'
  exact key _ _ _ _ _ (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x)
    (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le a)
    (inv_layerScale_sq_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ a x)

omit [DecidableEq κ] in
/-- With `2 + 2 log L / λ ≤ ϱ` and `2 d log L ≤ (λ / 4) (ϱ - 1)`: single-bond value bounds
`‖(M g)(x, ν)‖ ≤ C m_u⁻¹ e^{-λ D(r(x), a_u)} ‖g‖`, `m_u = L^{j(u)}`, sum to
`‖(M B)(x, ν)‖ ≤ C L e^{λ d / 2} (2 d κ_{λ/2}) ℓ(x)⁻¹ β`. -/
theorem norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (hϱ : 2 + 2 * Real.log L / lam ≤ ϱ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1))
    (M : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (x : ι → ZMod n) (ν : ι) {C β : ℝ} (hC : 0 ≤ C)
    (hK : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2))
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (hβ : 0 ≤ β)
    (hB : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) :
    ‖euclideanField (fun b ↦ (M *ᵥ B) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      C * (L * Real.exp (lam / 2 * Fintype.card ι)) *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)) *
        (layerScale L k Ω x)⁻¹ * β := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hϱ1 : 1 < ϱ := by
    linarith only [hϱ, div_nonneg (mul_nonneg zero_le_two hlog) hlam.le]
  have key : ∀ C m E a b E' S : ℝ, 0 ≤ C → 0 ≤ S → m * E ≤ a * b * E' →
      C * m * E * S ≤ C * a * b * E' * S := fun C m E a b E' S hC hS h ↦ by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) hS
    calc C * m * E * S = C * (m * E) * S := by ring
      _ ≤ C * (a * b * E') * S := h'
      _ = C * a * b * E' * S := by ring
  have hK' : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * (L * Real.exp (lam / 2 * Fintype.card ι)) * (layerScale L k Ω x)⁻¹ *
          Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2) := fun u g hg ↦ by
    have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := by
      rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
    have hkey := inv_layerScale_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ
      (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) x
    rw [hℓa] at hkey
    exact (hK u g hg).trans (key _ _ _ _ _ _ _ hC (Real.sqrt_nonneg _) hkey)
  have hΨ : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      euclideanField (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) =
        euclideanField (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) +
          euclideanField (fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) := fun g₁ g₂ ↦ by
    rw [mulVec_add]
    rfl
  have h := norm_le_of_anchor_decay hgeom hϱ1 hsep (half_pos hlam) hcond
    (fun g ↦ euclideanField (fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)) hΨ
    (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hC (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le))
      (inv_nonneg.2 hℓ.le)) hK' B hβ hB
  exact h.trans_eq (by ring)

omit [DecidableEq κ] in
/-- The same for covariant differences `X`: single-bond bounds
`‖(X (M g)_ν)(x, μ)‖ ≤ C ℓ(x)⁻¹ m_u⁻¹ e^{-λ D(r(x), a_u)} ‖g‖` sum to
`‖(X (M B)_ν)(x, μ)‖ ≤ C L e^{λ d / 2} (2 d κ_{λ/2}) ℓ(x)⁻² β`. -/
theorem norm_euclideanField_grad_mulVec_le_of_inv_pow_anchor_decay
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (hϱ : 2 + 2 * Real.log L / lam ≤ ϱ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1))
    (X : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (M : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (x : ι → ZMod n) (ν μ : ι) {C β : ℝ} (hC : 0 ≤ C)
    (hK : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (X *ᵥ fun s ↦ (M *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * ((layerScale L k Ω x)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (hβ : 0 ≤ β)
    (hB : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) :
    ‖euclideanField (X *ᵥ fun s ↦ (M *ᵥ B) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
      C * (L * Real.exp (lam / 2 * Fintype.card ι)) *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * β := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hϱ1 : 1 < ϱ := by
    linarith only [hϱ, div_nonneg (mul_nonneg zero_le_two hlog) hlam.le]
  have key : ∀ C l m E a b E' S : ℝ, 0 ≤ C → 0 ≤ l → 0 ≤ S → m * E ≤ a * b * E' →
      C * (l * m) * E * S ≤ C * a * (l * b) * E' * S := fun C l m E a b E' S hC hl hS h ↦ by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (mul_nonneg hC hl)) hS
    calc C * (l * m) * E * S = C * l * (m * E) * S := by ring
      _ ≤ C * l * (a * b * E') * S := h'
      _ = C * a * (l * b) * E' * S := by ring
  have hK' : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (X *ᵥ fun s ↦ (M *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * (L * Real.exp (lam / 2 * Fintype.card ι)) *
          ((layerScale L k Ω x)⁻¹ * (layerScale L k Ω x)⁻¹) *
          Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2) := fun u g hg ↦ by
    have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := by
      rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
    have hkey := inv_layerScale_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ
      (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) x
    rw [hℓa] at hkey
    exact (hK u g hg).trans
      (key _ _ _ _ _ _ _ _ hC (inv_nonneg.2 hℓ.le) (Real.sqrt_nonneg _) hkey)
  have hΨ : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      euclideanField (X *ᵥ fun s ↦ (M *ᵥ (g₁ + g₂)) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
          (x, μ) =
        euclideanField (X *ᵥ fun s ↦ (M *ᵥ g₁) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ) +
          euclideanField (X *ᵥ fun s ↦ (M *ᵥ g₂) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (x, μ) := fun g₁ g₂ ↦ by
    have e : (fun s : (ι → ZMod n) × κ ↦
        (M *ᵥ (g₁ + g₂)) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) =
        (fun s : (ι → ZMod n) × κ ↦ (M *ᵥ g₁) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) +
          fun s : (ι → ZMod n) × κ ↦ (M *ᵥ g₂) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩ := by
      rw [mulVec_add]
      rfl
    rw [e, mulVec_add]
    rfl
  have h := norm_le_of_anchor_decay hgeom hϱ1 hsep (half_pos hlam) hcond
    (fun g ↦ euclideanField
      (X *ᵥ fun s ↦ (M *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ)) hΨ
    (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hC (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le))
      (mul_nonneg (inv_nonneg.2 hℓ.le) (inv_nonneg.2 hℓ.le))) hK' B hβ hB
  exact h.trans_eq (by ring)

end CoarseSum

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_le_of_anchor_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_le_of_anchor_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_add_le_of_componentwise'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_add_le_of_componentwise

/-- info:
'LatticeGauge.Multiscale.norm_le_of_anchor_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_of_anchor_decay

/-- info:
'LatticeGauge.Multiscale.inv_layerScale_mul_exp_neg_layerDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inv_layerScale_mul_exp_neg_layerDist_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_grad_mulVec_le_of_inv_pow_anchor_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_grad_mulVec_le_of_inv_pow_anchor_decay
