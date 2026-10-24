/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer
public import GibbsMeasure.Model.ChamberDirac.BlockedLevelZero

/-!
# The blocked chamber families are primitive kernels

CV1 §4.2 (`IsPrimitiveKernel`, `Model/AbelianGauge/Renormalization/CoverShell.lean`) asks for
entrywise bounds `‖O(t, t')‖ ≤ C e^{-γ d(t, t')}` in the sup-norm distance of the site supports.
The chamber families of FBM1 (`Model/ChamberDirac/*`) are bounded instead in row norms weighted
by `e^{α d₁(x, x')}`, `d₁` the `ℓ¹` distance of the photon sites (`LatticeGauge.torusDist`).
This file bridges the two.

## Main results

* `AbelianGauge.IsPrimitiveKernel.of_weightedRowNorm` (and `of_weightedColNorm`): a matrix whose
  row (column) norm weighted by `e^{α d}`, `α ≥ 0`, is at most `c` for a distance `d` dominating
  the index distance is primitive with constants `c` and `α` (entries decay like the inverse
  weight, `Matrix.nnnorm_le_weightedRowNorm_div`).
* `AbelianGauge.indexDist_chamber_le_torusDist`: for chamber indices the sup-norm distance of the
  site supports is at most the `ℓ¹` distance of the photon sites, so
  `AbelianGauge.IsPrimitiveKernel.of_weightedRowNorm_torusDist` applies to every chamber matrix
  bounded in the norms of `Model/ChamberDirac/BlockedRowNorm`.
* The instances for the chamber families with exponential weights:
  `AbelianGauge.isPrimitiveKernel_polymerKernel_blockedChamberDirac` (FBM1 Proposition 4.1, the
  polymer propagators `S_y(Z)`, constants `2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` and `ϑ / ℓ₁`),
  `AbelianGauge.isPrimitiveKernel_blockedChamberDirac_inv_of_small` (FBM1 Proposition 3.2, the
  blocked inverse at small connections, constants `2 C ℓ₁` and `ϑ / ℓ₁`) and
  `AbelianGauge.isPrimitiveKernel_levelZeroDirac_inv` (FBM1 (level-zero-kernel), constants
  `C₀₀ (1 + |y|)⁻¹` and `a_z`).

## Not available

The localized coarse families of FBM1 §4.3 (`H_k(s, A)`, `Γ_k(s, A)`, `M_k(X, A)`, built on the
symmetrized family `S^sy`) and the left walk family are not in `Model/ChamberDirac` ("The left
and symmetrized families of FBM1 are not formalized here", `BlockedPolymer`), and no family is
bounded after block compression `𝒬 S 𝒬♯` on the unit lattice: their primitive bounds wait for
those objects. The level-zero polymer family `S_{0,y}(X, A)` at nonzero connection is not in
`Model/ChamberDirac` either (only the zero-field inverse kernel is).

## References

* CV1: *Cover tuning*, §4.2, primitive systems.
* FBM1: *Chamber fermion locality and local integration*, Propositions 3.2, 4.1 and
  (level-zero-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ZMod
open scoped Kronecker NNReal

namespace AbelianGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- **Weighted row norms give primitive kernels**: if the row norm of `O` weighted by
`e^{α d}`, `α ≥ 0`, is at most `c` and `d` dominates the index distance, then
`‖O(i, k)‖ ≤ c e^{-α d(i, k)}`. -/
theorem IsPrimitiveKernel.of_weightedRowNorm {I K 𝕜 : Type*} [Fintype I] [Fintype K]
    [SiteSupport I (ι → ZMod n)] [SiteSupport K (ι → ZMod n)] [SeminormedAddCommGroup 𝕜]
    {O : Matrix I K 𝕜} {α : ℝ} (hα : 0 ≤ α) {d : I → K → ℝ}
    (hd : ∀ i k, (indexDist i k : ℝ) ≤ d i k) {c : ℝ}
    (hO : (weightedRowNorm (expWeight α d) O : ℝ) ≤ c) : IsPrimitiveKernel O c α := by
  intro i k
  have h := nnnorm_le_weightedRowNorm_div i k (expWeight_ne_zero α d i k) (A := O)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nnnorm, coe_expWeight, div_eq_mul_inv,
    ← Real.exp_neg] at h
  refine h.trans (mul_le_mul hO (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    ((NNReal.coe_nonneg _).trans hO))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hd i k) hα

omit [DecidableEq ι] in
/-- **Weighted column norms give primitive kernels**: as `of_weightedRowNorm`, for the column
norm. -/
theorem IsPrimitiveKernel.of_weightedColNorm {I K 𝕜 : Type*} [Fintype I] [Fintype K]
    [SiteSupport I (ι → ZMod n)] [SiteSupport K (ι → ZMod n)] [SeminormedAddCommGroup 𝕜]
    {O : Matrix I K 𝕜} {α : ℝ} (hα : 0 ≤ α) {d : I → K → ℝ}
    (hd : ∀ i k, (indexDist i k : ℝ) ≤ d i k) {c : ℝ}
    (hO : (weightedColNorm (expWeight α d) O : ℝ) ≤ c) : IsPrimitiveKernel O c α := by
  intro i k
  have h := nnnorm_le_weightedColNorm_div i k (expWeight_ne_zero α d i k) (A := O)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nnnorm, coe_expWeight, div_eq_mul_inv,
    ← Real.exp_neg] at h
  refine h.trans (mul_le_mul hO (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    ((NNReal.coe_nonneg _).trans hO))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hd i k) hα

omit [DecidableEq ι] in
/-- The sup-norm distance of the torus is at most its `ℓ¹` distance. -/
theorem torusSupDist_le_torusDist (x y : ι → ZMod n) :
    (torusSupDist x y : ℝ) ≤ LatticeGauge.torusDist x y := by
  have h : torusSupDist x y ≤ ∑ ν, (x ν - y ν).valMinAbs.natAbs :=
    Finset.sup_le fun ν _ ↦ Finset.single_le_sum
      (f := fun ν ↦ (x ν - y ν).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ν)
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  exact h'

omit [DecidableEq ι] in
/-- **The index distance of chamber indices is at most the `ℓ¹` distance of their photon
sites.** -/
theorem indexDist_chamber_le_torusDist {s : Type*} (a b : ((ι → ZMod n) × SignedPerm ι) × s) :
    (indexDist a b : ℝ) ≤ LatticeGauge.torusDist a.1.1 b.1.1 := by
  have h : indexDist a b ≤ torusSupDist a.1.1 b.1.1 :=
    setTorusSupDist_le (by simp [siteSupport_chamber]) (by simp [siteSupport_chamber])
  exact ((Nat.cast_le (α := ℝ)).2 h).trans (torusSupDist_le_torusDist _ _)

/-- **The chamber norms give primitive kernels**: a chamber matrix whose row norm weighted by
`e^{α d₁}`, `d₁` the `ℓ¹` distance of the photon sites, is at most `c` is primitive with
constants `c` and `α`. -/
theorem IsPrimitiveKernel.of_weightedRowNorm_torusDist [NeZero n] {s 𝕜 : Type*} [Fintype s]
    [SeminormedAddCommGroup 𝕜] {O : Matrix (((ι → ZMod n) × SignedPerm ι) × s)
      (((ι → ZMod n) × SignedPerm ι) × s) 𝕜} {α : ℝ} (hα : 0 ≤ α) {c : ℝ}
    (hO : (weightedRowNorm (expWeight α fun x x' : ((ι → ZMod n) × SignedPerm ι) × s ↦
      LatticeGauge.torusDist x.1.1 x'.1.1) O : ℝ) ≤ c) : IsPrimitiveKernel O c α :=
  IsPrimitiveKernel.of_weightedRowNorm hα (fun a b ↦ indexDist_chamber_le_torusDist a b) hO


/-! ### The chamber families -/

section Chamber

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.1 as a primitive system**: the polymer propagators `S(Z)` of
`AffineSignedPerm.exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le` are primitive
kernels with constants `2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` and `ϑ / ℓ₁`, uniformly in the torus. -/
theorem isPrimitiveKernel_polymerKernel_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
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
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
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
      ∀ Z : Finset κ', IsPrimitiveKernel
          (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2)
            (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
              (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
            (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
                (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
                cutoffMatrix sc k) Z)
          (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) (ϑ / ℓ₁):= by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu
    hφ₁ hφL hsmall Z ↦ ?_⟩
  exact IsPrimitiveKernel.of_weightedRowNorm_torusDist (div_nonneg hϑ.le (Nat.cast_nonneg _))
    ((h N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hNK hK
      hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall).1 Z)

/-- **FBM1 Proposition 3.2 as a primitive kernel**: at small connections the blocked inverse of
`AffineSignedPerm.exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` is a primitive
kernel with constants `2 C ℓ₁` and `ϑ / ℓ₁`, uniformly in the torus. -/
theorem isPrimitiveKernel_blockedChamberDirac_inv_of_small (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧ ∀ (N : ℕ) [NeZero N]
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
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
        IsPrimitiveKernel (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹
          (2 * (C * ℓ₁)) (ϑ / ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, h⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk
    hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨hU, hN, -⟩ := h N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall
  exact ⟨hU, IsPrimitiveKernel.of_weightedRowNorm_torusDist
    (div_nonneg hϑ.le (Nat.cast_nonneg _)) hN⟩

/-- **FBM1 (level-zero-kernel) as a primitive kernel**: the level-zero inverse kernel
`F_y(0)⁻¹` of `AffineSignedPerm.exists_norm_levelZeroDirac_inv_apply_le` is a primitive kernel
with constants `C₀₀ (1 + |y|)⁻¹` and `a_z`, uniformly in the torus, the mass and `y`. -/
theorem isPrimitiveKernel_levelZeroDirac_inv (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (hanti : ∀ μ, Γ * γ μ * Γ = -γ μ) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL)
    {B : Type*} [DecidableEq B] :
    ∃ C₀₀, 0 ≤ C₀₀ ∧ ∃ az > 0, ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y) ∧
        IsPrimitiveKernel (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y)⁻¹ (C₀₀ * (1 + |y|)⁻¹) az := by
  obtain ⟨C₀₀, hC₀₀, az, haz, h⟩ := exists_norm_levelZeroDirac_inv_apply_le γ w ρ hγ hγγ hρ hw0 hΓ
    hΓΓ hanti ℓ hbL (B := B)
  refine ⟨C₀₀, hC₀₀, az, haz, fun N _ p hp β hβ m hm y ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h N p hp β hβ m hm y
  refine ⟨hU, fun x x' ↦ (hK x x').trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (indexDist_chamber_le_torusDist x x') haz.le

end Chamber

end AbelianGauge
