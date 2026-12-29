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

Reductions of FBM1 Proposition 4.3 (`prop:coarse-local-family-bounds`; NOT the source statements:
the carrier's row norms and existential constants are uncalibrated, Divergences DEF-W111-SCALE (13))
at real connections, for the weakened families of Proposition 4.1
(`Model/ChamberDirac/BlockedPolymer`, `Model/ChamberDirac/BlockedSymmetrized`): with the unit-block
average `𝒬` (`blockAverage`), its reverse `𝒬♯` (`blockLift`), the coarse penalty inverse `𝓑_{k,0}`
of the block mean `P_L` of the `L`-blocks of the unit lattice (`coarsePenaltyInverse`), and a
distance `d_Y` of the unit blocks with `ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D`:

* `blockMajorant_coarsePenaltyInverse_zero_le` and its row and column sums: `𝓑_{k,0}` is local to
  the `L`-blocks and its block majorant has row and column sums at most `2/b`
  (`coarsePenaltyInverse_zero`: `𝓑_{k,0} = b⁻¹ (1 - P_L) + (b + b_L)⁻¹ P_L`).
* `exists_blockMajorant_coarseCovariance_le` (weakened-Gamma-bound): the weakened coarse covariance
  `Γ(s) = 𝓑 + a b² 𝓑 𝒬 S^sy(s) 𝒬♯ 𝓑` has `|Γ(s)|(z, z') ≤ C_Γ e^{-ϑ d_Y(z, z')}`, through the
  local sandwich `Matrix.blockMajorant_mul_mul_le_of_local`, and the coarse polymers
  `M(X) = b² 𝒬 S^sy(X) 𝒬♯` have `|M(X)|(z, z') ≤ b² 2^(n+3) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁}
  e^{-ϑ d_Y(z, z')}`.
* `exists_sum_norm_blockedField_le` (weakened-H-bound): `‖S(s) 𝒬♯‖_{∞ → ∞} ≤
  2^(n+3) r^{K_c} C ℓ₁`, so `H(s) = b S(s) 𝒬♯` has `‖H(s)‖_{∞ → ∞} ≤ |b| 2^(n+3) r^{K_c} C ℓ₁`.
* `exists_sum_norm_holderQuotient_mul_blockedField_le` (the Hölder bound of `H(s)`, three
  dimensions): `‖δ_U (S(s) 𝒬♯)‖_{∞ → ∞} ≤ 16 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁` on short pairs
  (`exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le`).

The phases of `𝒬`, `𝒬♯` and `P_L` are unimodular: complex connections, and FBM1's factors
`e^{3 𝔦(A)/2}`, are not formalized here.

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

section General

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
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψ : B₁ → Circle) (R : ℝ), (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin (n + 1) → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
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
      hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC,
    fun {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g
      δ hδ hu
    hφ₁ hφL hsmall t ht dY D hd htri π ψ R hπ Su a b' c' hb' hc' ↦ ?_⟩
  dsimp only
  obtain ⟨h1, -, h3⟩ := hsym N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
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

/-! ### The blocked fields -/

/-- **FBM1 Proposition 4.3, the blocked field** (weakened-H-bound): in the setting of the polymer
propagators `exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`, for parameters
`|s_□| ≤ r`, `‖S(s) 𝒬♯‖_{∞ → ∞} ≤ 2^(n+3) r^{K_c} C ℓ₁`, so the weakened blocked field
`H(s) = b S(s) 𝒬♯` has `‖H(s)‖_{∞ → ∞} ≤ |b| 2^(n+3) r^{K_c} C ℓ₁`: the reverse average sums the
rows of `S(s)` (`ChamberDirac.sum_norm_mul_blockLift_apply_le`), whose sums are at most the
weighted row norm. -/
theorem exists_sum_norm_blockedField_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin (n + 1) → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      ∑ e, ‖(weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
            X' (ω.2 0) ∪ walkSupport X' ω.2) 1
          (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t *
        blockLift (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' :
        Matrix _ (B₁ × s) ℂ) x e‖ ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hR⟩ :=
    exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u
      φ₁' φL g δ
    hδ hu hφ₁ hφL hsmall t ht x ↦ ?_⟩
  dsimp only
  obtain ⟨-, -, h3⟩ := hR N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hN := h3 t ht
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hw1 : ∀ i j, 1 ≤ expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) i j := fun i j ↦
    one_le_expWeight (div_nonneg hϑ.le hℓ₁0.le) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hrow : ∀ A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ∑ j, ‖A x j‖ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) A : ℝ) := fun A ↦ by
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := A) hw1 x)
    push_cast at h
    exact h
  exact le_trans (le_trans (sum_norm_mul_blockLift_apply_le (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' _ x) (hrow _)) hN

end General

/-! ### The Hölder bound of the blocked field -/

section Three

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 4.3, the Hölder bound of the blocked field** (three
dimensions; QED3.tex 31a47c5 `prop:coarse-local-family-bounds`, printed `δH` display
l.7799–7800; NOT the source statement: the carrier's `ℓ¹`-weighted pair-row norm and its
existential constants `C`, `ϑ` are uncalibrated, i.e. neither `N_γ` nor the printed `a'`;
Divergences DEF-W111-SCALE (13); the printed display at `a' = 2C` is
`weightedFamilyRows_le_printedFamilyBounds`, PhotonDomainPreservation): in the setting of
`exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le`, the Hölder
quotient on the short pairs (sup distance at most `ℓ₁`, `d_X = max(d_∞, 1)/ℓ₁`: the source's
pairs `0 < d_X < 1` of l.7131–7137 and in addition `d_X = 1` and the generic diagonals, a
stronger coverage) has
`‖δ_U (S(s) 𝒬♯)‖_{∞ → ∞} ≤ 16 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁`, so
the weakened blocked field `H(s) = b S(s) 𝒬♯` has
`‖δ_U H(s)‖_{∞ → ∞} ≤ |b| 16 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁`: `δ_U (S(s) 𝒬♯) = (δ_U S(s)) 𝒬♯`, and
the reverse average sums the rows of `δ_U S(s)`. -/
theorem exists_sum_norm_holderQuotient_mul_blockedField_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ i : Q × s,
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      ∑ e, ‖(holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
        (weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
          1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t *
        blockLift (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁') :
        Matrix (Q × s) (B₁ × s) ℂ) i e‖ ≤ 16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hH⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) hα0 hα1
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g
      δ hδ hu hφ₁
    hφL hsmall Q _ fst snd hshort U θ hU t ht i ↦ ?_⟩
  dsimp only
  have hN := hH N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K
    hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U
      θ hU t ht
  dsimp only at hN
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hw1 : ∀ a x', 1 ≤ expWeight (ϑ / ℓ₁)
      (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
        SignedPerm (Fin 3)) × s).1.1) a x' := fun a x' ↦
    one_le_expWeight (div_nonneg hϑ.le hℓ₁0.le) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hrow : ∀ A : Matrix (Q × s) (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ,
      ∑ j, ‖A i j‖ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)) A : ℝ) := fun A ↦ by
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := A) hw1 i)
    push_cast at h
    exact h
  rw [← Matrix.mul_assoc]
  exact le_trans (le_trans (sum_norm_mul_blockLift_apply_le (s := s)
    (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁' _ i) (hrow _)) hN

end Three

end AffineSignedPerm
