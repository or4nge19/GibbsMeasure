/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSymmetrized
public import GibbsMeasure.Model.ChamberDirac.BlockedWalkHolder
public import GibbsMeasure.Model.ChamberDirac.CoarseResolvent
public import GibbsMeasure.Model.ChamberDirac.TerminalInput

/-!
# The localized coarse families

FBM1 Proposition 4.3 (`prop:coarse-local-family-bounds`) at real connections, for the weakened
families of Proposition 4.1 (`Model/ChamberDirac/BlockedPolymer`,
`Model/ChamberDirac/BlockedSymmetrized`): with the unit-block average `𝒬` (`blockAverage`), its
reverse `𝒬♯` (`blockLift`), the coarse penalty inverse `𝓑_{k,0}` of the block mean `P_L` of the
`L`-blocks of the unit lattice (`coarsePenaltyInverse`), and a distance `d_Y` of the unit blocks
with `ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D`:

* `blockMajorant_coarsePenaltyInverse_zero_le` and its row and column sums: `𝓑_{k,0}` is local to
  the `L`-blocks and its block majorant has row and column sums at most `2/b`
  (`coarsePenaltyInverse_zero`: `𝓑_{k,0} = b⁻¹ (1 - P_L) + (b + b_L)⁻¹ P_L`).
* `exists_blockMajorant_coarseCovariance_le` (weakened-Gamma-bound): the weakened coarse covariance
  `Γ(s) = 𝓑 + a b² 𝓑 𝒬 S^sy(s) 𝒬♯ 𝓑` has `|Γ(s)|(z, z') ≤ C_Γ e^{-ϑ d_Y(z, z')}`, through the
  local sandwich `Matrix.blockMajorant_mul_mul_le_of_local`, and the coarse polymers
  `M(X) = b² 𝒬 S^sy(X) 𝒬♯` have `|M(X)|(z, z') ≤ b² 2^(n+3) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁}
  e^{-ϑ d_Y(z, z')}`.
* `exists_sum_norm_blockedField_le` (weakened-H-bound): `‖b S(s) 𝒬♯‖_{∞ → ∞} ≤
  |b| 2^(n+3) r^{K_c} C ℓ₁`.
* `exists_sum_norm_holderQuotient_mul_blockedField_le` (the Hölder bound of `H(s)`, three
  dimensions): `‖δ_U (b S(s) 𝒬♯)‖_{∞ → ∞} ≤ |b| 16 r^{K_c} (2 + 2 θ + π) C ℓ₁` on short pairs.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3, Proposition 4.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The coarse penalty inverse at `y = 0` -/

section Penalty

variable {V Bc s : Type*} [Fintype V] [DecidableEq V] [DecidableEq Bc] [DecidableEq s]
  [Fintype s] (π : V → Bc) (ψ : V → Circle) (S : Matrix (V × s) (V × s) ℂ) {b c : ℝ}

/-- **The block majorant of `𝓑_{k,0}`**: with `P_L` the block mean of the blocks of `π`,
`|𝓑_{k,0}|(z, z') ≤ b⁻¹ 1[z = z'] + b⁻¹ |E|⁻¹ 1[π z = π z']`, `E = π⁻¹(π z)`. -/
theorem blockMajorant_coarsePenaltyInverse_zero_le (hb : 0 < b) (hc : 0 ≤ c) (z z' : V) :
    blockMajorant Prod.fst Prod.fst (coarsePenaltyInverse S (blockMean (s := s) π ψ) b c 0) z z' ≤
      b⁻¹ * (if z = z' then 1 else 0) +
        b⁻¹ * (if π z = π z' then ((#{v | π v = π z} : ℕ) : ℝ)⁻¹ else 0) := by
  have e : coarsePenaltyInverse S (blockMean (s := s) π ψ) b c 0 =
      ((b⁻¹ : ℝ) : ℂ) • (1 : Matrix (V × s) (V × s) ℂ) -
        ((b⁻¹ - (b + c)⁻¹ : ℝ) : ℂ) • blockMean (s := s) π ψ := by
    rw [coarsePenaltyInverse_zero]
    push_cast
    module
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
  have hκ0 : 0 ≤ b⁻¹ - (b + c)⁻¹ := sub_nonneg.2 (inv_anti₀ hb (by linarith))
  have hκ : b⁻¹ - (b + c)⁻¹ ≤ b⁻¹ := sub_le_self _ (inv_nonneg.2 (by linarith))
  rw [e]
  refine (blockMajorant_sub_le _ _ _ _ z z').trans (add_le_add ?_ ?_)
  · refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hb0]
    exact mul_le_mul_of_nonneg_left (blockMajorant_one_le _ z z') hb0
  · refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hκ0]
    exact mul_le_mul hκ (blockMajorant_blockMean_le π ψ z z') (blockMajorant_nonneg _ _ _ _ _) hb0

/-- **`𝓑_{k,0}` is local to the blocks of `π`.** -/
theorem blockMajorant_coarsePenaltyInverse_zero_eq_zero (hb : 0 < b) (hc : 0 ≤ c) {z z' : V}
    (h : π z ≠ π z') :
    blockMajorant Prod.fst Prod.fst (coarsePenaltyInverse S (blockMean (s := s) π ψ) b c 0) z
      z' = 0 := by
  have hzz : z ≠ z' := fun h' ↦ h (h' ▸ rfl)
  refine le_antisymm ?_ (blockMajorant_nonneg _ _ _ _ _)
  refine (blockMajorant_coarsePenaltyInverse_zero_le π ψ S hb hc z z').trans (le_of_eq ?_)
  rw [ite_eq_right hzz, ite_eq_right h, mul_zero, add_zero]

/-- **The rows of `𝓑_{k,0}`**: `∑_{z'} |𝓑_{k,0}|(z, z') ≤ 2/b`. -/
theorem sum_blockMajorant_coarsePenaltyInverse_zero_le (hb : 0 < b) (hc : 0 ≤ c) (z : V) :
    ∑ z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse S (blockMean (s := s) π ψ) b c 0) z z' ≤ 2 / b := by
  refine (sum_le_sum fun z' _ ↦ blockMajorant_coarsePenaltyInverse_zero_le π ψ S hb hc z z').trans
    (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq univ z, ite_eq_left (mem_univ _),
    sum_ite_card_inv_eq_one]
  ring

/-- **The columns of `𝓑_{k,0}`**: `∑_z |𝓑_{k,0}|(z, z') ≤ 2/b`. -/
theorem sum_blockMajorant_coarsePenaltyInverse_zero_le' (hb : 0 < b) (hc : 0 ≤ c) (z' : V) :
    ∑ z, blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse S (blockMean (s := s) π ψ) b c 0) z z' ≤ 2 / b := by
  refine (sum_le_sum fun z _ ↦ blockMajorant_coarsePenaltyInverse_zero_le π ψ S hb hc z z').trans
    (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' univ z', ite_eq_left (mem_univ _),
    sum_ite_card_inv_eq_one']
  ring

end Penalty

/-! ### The coarse covariance and the coarse polymers -/

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.3, the coarse covariance and the coarse polymers**
(weakened-Gamma-bound): in the setting of the symmetrized polymer propagators
`exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le`, for parameters `|s_□| ≤ r`, a
distance `d_Y` of the unit blocks with the triangle inequality and
`ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D`, the block mean `P_L` of blocks `π` of the unit blocks of
`d_Y`-diameter at most `R`, and `𝓑 = 𝓑_{k,0}` of coefficients `b > 0`, `b_L ≥ 0`, the weakened
coarse covariance `Γ(s) = 𝓑 + a b² 𝓑 𝒬 S^sy(s) 𝒬♯ 𝓑` satisfies
`|Γ(s)|(z, z') ≤ (2/b e^{ϑ R} + 4 |a| 2^(n+3) r^{K_c} C ℓ₁ e^{ϑ D/ℓ₁} e^{2 ϑ R}) e^{-ϑ d_Y(z, z')}`,
and the coarse polymers `M(X) = b² 𝒬 S^sy(X) 𝒬♯` satisfy
`|M(X)|(z, z') ≤ b² 2^(n+3) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁} e^{-ϑ d_Y(z, z')}`. -/
theorem exists_blockMajorant_coarseCovariance_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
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
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 8 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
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
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψ : B₁ → Circle) (R : ℝ), (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
        (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := N) sc k⁆) Z)
      let Q := blockAverage (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁'
      let Q' := blockLift (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁'
      let 𝓑 := coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0
      (∀ z z', blockMajorant Prod.fst Prod.fst
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑) z z' ≤
        (2 / b' * Real.exp (ϑ * R) + 4 * |a| * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * Real.exp (-(ϑ * dY z z'))) ∧
      ∀ Z z z', blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')) z z' ≤
        b' ^ 2 * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) * Real.exp (ϑ / ℓ₁ * D) *
          Real.exp (-(ϑ * dY z z')) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hsym⟩ :=
    exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb
      hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ hδ hu
    hφ₁ hφL hsmall t ht dY D hd htri π ψ R hπ Su a b' c' hb' hc' ↦ ?_⟩
  dsimp only
  obtain ⟨h1, -, h3⟩ := hsym N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hK hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hα : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  have hK₀0 : 0 ≤ (2 : ℝ) ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by positivity
  -- the compressed fine kernels decay
  have hdecay : ∀ (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (x : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) A : ℝ) ≤ x →
      ∀ z z', blockMajorant Prod.fst Prod.fst (blockAverage (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' * A *
          blockLift (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁')
          z z' ≤
        x * Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z')) := fun A x hA z z' ↦ by
    have hc := blockMajorant_blockAverage_mul_mul_blockLift_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' A z z'
    refine le_trans hc ?_
    have hK := blockMajorant_le_of_weightedRowNorm_expWeight_le (p := fun a ↦ β₁ a.1.1)
      (q := fun a ↦ β₁ a.1.1) hα (ℓ := ℓ₁) (dY := dY) (fun a b ↦ hd a.1.1 b.1.1) hA z z'
    refine hK.trans (le_of_eq ?_)
    rw [div_mul_cancel₀ ϑ hℓ₁0.ne']
  -- the coarse penalty inverse
  have hloc : ∀ z z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0) z z' ≠ 0 → dY z z' ≤ R :=
    fun z z' h ↦ hπ z z' (by
      by_contra hne
      exact h (blockMajorant_coarsePenaltyInverse_zero_eq_zero π ψ Su hb' hc' hne))
  have hrow := sum_blockMajorant_coarsePenaltyInverse_zero_le π ψ Su hb' hc'
  have hcol := sum_blockMajorant_coarsePenaltyInverse_zero_le' π ψ Su hb' hc'
  have hpt : ∀ z z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0) z z' ≤
        2 / b' * Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := fun z z' ↦ by
    by_cases h0 : blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0) z z' = 0
    · rw [h0]
      positivity
    have h1' := (single_le_sum (f := fun z' ↦ blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0) z z')
        (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) (mem_univ z')).trans (hrow z)
    have h2 : 1 ≤ Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left (hloc z z' h0) hϑ.le
      linarith only [this]
    calc _ ≤ 2 / b' * 1 := by rw [mul_one]; exact h1'
      _ ≤ 2 / b' * (Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z'))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 / b' * Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := by ring
  refine ⟨fun z z' ↦ ?_, fun Z z z' ↦ ?_⟩
  · have hsand := blockMajorant_mul_mul_le_of_local Prod.fst Prod.fst Prod.fst Prod.fst htri
      hϑ.le (by positivity : 0 ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * Real.exp (ϑ / ℓ₁ * D))
      hloc hloc hrow hcol (hdecay _ _ (h3 t ht)) z z'
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    refine (blockMajorant_add_le _ _ _ _ z z').trans ((add_le_add (hpt z z')
      ((blockMajorant_smul_le _ _ _ _ z z').trans
        (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hsand) (norm_nonneg _)))).trans
        (le_of_eq ?_))
    · simp only [Matrix.mul_assoc]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg b')]
      have hb2 : b' ^ 2 * (2 / b' * (2 / b')) = 4 := by
        field_simp
        ring
      linear_combination (|a| * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * Real.exp (ϑ / ℓ₁ * D)) *
        Real.exp (ϑ * (R + R)) * Real.exp (-(ϑ * dY z z'))) * hb2
  · refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg b')]
    calc _ ≤ b' ^ 2 * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z * Real.exp (ϑ / ℓ₁ * D) *
            Real.exp (-(ϑ * dY z z'))) :=
        mul_le_mul_of_nonneg_left (hdecay _ _ (h1 Z) z z') (sq_nonneg _)
      _ = b' ^ 2 * (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) * Real.exp (ϑ / ℓ₁ * D) *
            Real.exp (-(ϑ * dY z z')) := by ring

end AffineSignedPerm
