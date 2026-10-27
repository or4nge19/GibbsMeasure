/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex

/-!
# The small-field gain of the determinant at the connection level

FBM1 Proposition 6.2 (`prop:determinant-small-field-gain`) on the chamber operator: the local
determinant term `Ẽ(Z, A)` as a function of a complex connection `A` (`localDeterminantC`: the
link field `e^{i q A}` and the block maps of the phases `e^{i q τ(A)}`, `expLinkC`, `expPhaseC`)
and its symmetrized term `E^d(Z, A)` (`symmetrizedTerm`) obey

  `|E^d(Z, B + 𝒞) - E^d(Z, 𝒞)| ≤ 8 ε^{1/4} 2π ℓ₁⁻¹ b² q #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`

whenever the disc `t ↦ t B + 𝒞`, `|t| < e^{-1/4}/4`, lies in a domain of connections closed under
`A ↦ -A`, `A ↦ Ā` on which the data are within the distances of
`exists_localDeterminant_blockedPropagatorC` of real data
(`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le`): `f(t) = E^d(Z, t B + 𝒞)` is
holomorphic on the disc and bounded by the activity bound of Proposition 6.1 along the four
curves `±(t B + 𝒞)`, `±(t B̄ + 𝒞̄)` (`norm_symmetrizedTerm_add_sub_le_of_bound`). FBM1's form
`8 C_d M³ e^{1/4} e^{-κ d_M(X)}` needs `r = e^{κ+1}` and the polymer geometry
`#rows(Z) ≤ c_X e^{d_M}`, which are not made here; the large-`d_M` case of FBM1 (the two terms
bounded separately) is `norm_sub_le_eight_mul_rpow_quarter_mul_exp`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Propositions 6.1 and 6.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Metric Complex
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's local determinant term `Ẽ(Z, A)` at a complex connection** `A`: the term of the
polymer propagator `S_y(Z)` of the blocked operator of the link field `e^{i q A}`, with the block
maps `𝒬(A)`, `𝒬♯(A)` of the phases `e^{i q τ(A)}`. -/
def localDeterminantC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] (β : (Fin (n + 1) → ZMod N) → B)
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (ℓ₁ : ℕ)
    (b bL q : ℝ)
    (τ : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →
      (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) : ℂ :=
  localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2)
    (blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      β₁ v.1) (expPhaseC q τ A))
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q τ A))
    (blockedPropagatorC γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q τ A))
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q τ A)) P X' Z)

/-! ### Holomorphy of the connection data along affine curves -/

section Curves

variable {L V : Type*} (q : ℝ)

theorem differentiable_expLinkC_affine (B₀ C₀ : L → ℂ) (l : L) :
    Differentiable ℂ fun t : ℂ ↦ expLinkC q (t • B₀ + C₀) l := by
  simp only [expLinkC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiable_coe_expPhaseC_affine (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)) (B₀ C₀ : L → ℂ) (v : V) :
    Differentiable ℂ fun t : ℂ ↦ (expPhaseC q τ (t • B₀ + C₀) v : ℂ) := by
  simp only [coe_expPhaseC, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiable_coe_inv_expPhaseC_affine (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)) (B₀ C₀ : L → ℂ)
    (v : V) : Differentiable ℂ fun t : ℂ ↦ (((expPhaseC q τ (t • B₀ + C₀) v)⁻¹ : ℂˣ) : ℂ) := by
  simp only [Units.val_inv_eq_inv_val]
  exact (differentiable_coe_expPhaseC_affine q τ B₀ C₀ v).inv fun t ↦
    (expPhaseC q τ (t • B₀ + C₀) v).ne_zero

end Curves

/-! ### The small-field gain -/

/-- **FBM1 Proposition 6.2 on the chamber operator** (the small-field gain of the determinant at
the connection level). With the constants of `exists_localDeterminant_blockedPropagatorC`: for
real reference data as there, a linear phase map `τ`, the coarse involution `1 ⊗ Γ` and a coarse
projection `P` commuting with it, a domain `𝒟` of complex connections closed under `A ↦ -A`,
`A ↦ Ā` on which the data are within `v₁`, `v₂` of the reference data (with the smallness
conditions there, compressed penalty pieces bounded by `q₀` and penalty pieces of range
`(n + 1) L ℓ₁`), and `0 < ε`, `256 ε < 1` with `t B + 𝒞 ∈ 𝒟` for `|t| < e^{-1/4}/4`,

  `|E^d(Z, B + 𝒞) - E^d(Z, 𝒞)|`
  `  ≤ 8 ε^{1/4} · 2π ℓ₁⁻¹ b² q₀ #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`

for the symmetrized term `E^d(Z, ·)` of `localDeterminantC`. -/
theorem exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (P : Matrix (B₁ × s) (B₁ × s) ℂ), P.IsHermitian → P * P = P →
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂ))
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)),
      (∀ A ∈ 𝒟, -A ∈ 𝒟) → (∀ A ∈ 𝒟, star A ∈ 𝒟) →
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A) *
            penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A)) i j‖ ≤ q₀) →
      ∀ v₁ v₂ : ℝ,
      (∀ A ∈ 𝒟, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) -
            chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁) →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q τ A) * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A))
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q τ A) * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q τ A) * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q τ A) * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A)) a x e ≠ 0 →
        torusDist x.1.1 e.1.1 ≤ (n + 1) * (L * ℓ₁)) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ (Bc 𝒞 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (ε : ℝ), 0 < ε →
      256 * ε < 1 → (∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, t • Bc + 𝒞 ∈ 𝒟) →
      ∀ Z : Finset κ',
      ‖symmetrizedTerm (localDeterminantC γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
          ℓ₁ b bL q τ ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) (Bc + 𝒞) -
        symmetrizedTerm (localDeterminantC γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁
          φL ℓ₁ b bL q τ ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) 𝒞‖ ≤
        8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q₀ *
          (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_localDeterminant_blockedPropagatorC γ w ρ
    hn hγ hγγ hw hρ hw0 L hb hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL
    hsmall P hP hPP hSP q τ 𝒟 h𝒟neg h𝒟star q₀ hq₀ hq v₁ v₂ hV₁ hV₂ hPs hvG hrq Bc 𝒞 ε hε hε1
    hcurve Z ↦ ?_⟩
  set Su : Matrix (B₁ × s) (B₁ × s) ℂ := (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ with hSudef
  have hSu : Su.IsHermitian := by
    rw [hSudef, IsHermitian, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
  have hSuSu : Su * Su = 1 := by
    rw [hSudef, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  have hball : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
      starRingEnd ℂ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹ := fun t ht ↦ by
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using ht
  refine norm_symmetrizedTerm_add_sub_le_of_bound hε hε1 fun B₀ C₀ hBC ↦ ?_
  have hmem : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, t • B₀ + C₀ ∈ 𝒟 := fun t ht ↦ by
    have hst : t • star Bc + star 𝒞 = star (starRingEnd ℂ t • Bc + 𝒞) := by
      rw [star_add, star_smul]
      simp
    rcases hBC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcurve t ht
    · rw [smul_neg, ← neg_add]
      exact h𝒟neg _ (hcurve t ht)
    · rw [hst]
      exact h𝒟star _ (hcurve _ (hball t ht))
    · rw [smul_neg, ← neg_add, hst]
      exact h𝒟neg _ (h𝒟star _ (hcurve _ (hball t ht)))
  obtain ⟨-, hd, hbd⟩ := hspec N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hK
    hsc κ' X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Su P hSu hSuSu hP hPP hSP
    (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) isOpen_ball (fun t ↦ expLinkC q (t • B₀ + C₀))
    (fun l ↦ (differentiable_expLinkC_affine q B₀ C₀ l).differentiableOn)
    (fun t _ l ↦ expLinkC_ne_zero q _ l)
    (fun t ↦ blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ (t • B₀ + C₀)))
    (fun t ↦ blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q τ (t • B₀ + C₀)))
    (fun i j ↦ by
      simp only [blockAverageUnits_apply]
      split_ifs
      · exact ((differentiable_coe_expPhaseC_affine q τ B₀ C₀ j.1).mul_const _).differentiableOn
      · exact differentiableOn_const _)
    (fun i j ↦ by
      simp only [blockLiftUnits_apply]
      split_ifs
      · exact (differentiable_coe_inv_expPhaseC_affine q τ B₀ C₀ i.1).differentiableOn
      · exact differentiableOn_const _)
    (fun t _ ↦ kronecker_one_mul_blockLiftUnits _ _ Γ) q₀ hq₀
    (fun t ht ↦ hq _ (hmem t ht)) v₁ v₂ (fun t ht ↦ hV₁ _ (hmem t ht))
    (fun t ht ↦ hV₂ _ (hmem t ht)) (fun t ht ↦ hPs _ (hmem t ht)) hvG hrq
  exact ⟨hd Z, fun t ht ↦ hbd Z t ht⟩

end AffineSignedPerm
