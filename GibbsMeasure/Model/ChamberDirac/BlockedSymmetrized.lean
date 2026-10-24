/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer
public import GibbsMeasure.Model.ChamberDirac.BlockedLeftWalk

/-!
# The left and symmetrized polymer propagators of the blocked chamber inverse

FBM1 Proposition 4.1 (`prop:weakened-polymer-propagators`) for the left family and for the
symmetrized family, in the setting of the left walk expansion of
`Model/ChamberDirac/BlockedLeftWalk` (margin `8 (n + 1) L ℓ₁ ≤ s`). The **left polymer
propagators** collect the left walks by their support `X_ω = X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}`,

  `S'(Z) = ∑_{X_ω = Z} (h F_k⁻¹ ⁅F, h⁆)_{ω_j} ⋯ (h F_k⁻¹ ⁅F, h⁆)_{ω₁} (h F_k⁻¹ h)_{ω₀}`

(`Matrix.polymerKernelLeft`), and the **symmetrized** ones are `S^sy(Z) = (S(Z) + S'(Z))/2`.
FBM1's weakened families are `S^#(s) = ∑_Z s^Z S^#(Z)` (`Parametrix.weakenedSum`).

* `exists_weightedRowNorm_polymerKernelLeft_blockedChamberDirac_le`: for `r ≥ 1` with
  `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`, `N(S'(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z}`, `∑_Z S'(Z) = F⁻¹`
  and `N(S'(s)) ≤ 2^(n+3) r^{K_c} C ℓ₁` for `|s_□| ≤ r`.
* `exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero`,
  `polymerKernelLeft_blockedChamberDirac_congr`: `S'(Z)` is supported on the sites of the cutoffs
  of `Z` and reads the link field and the phases only on the enlarged cubes of `Z`.
* `exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le`: the same three bounds for the
  symmetrized family.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Proposition 4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.1, the left polymer propagators**: the left walks of the blocked inverse
grouped by their support `X_ω = X'_{ω₀} ∪ walkSupport X' ω` give left polymer propagators with
`N(S'(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` that add up to `F⁻¹`, and the weakened left family
`S'(s) = ∑_Z s^Z S'(Z)` has `N(S'(s)) ≤ 2^(n+3) r^{K_c} C ℓ₁` for `|s_□| ≤ r`. -/
theorem exists_weightedRowNorm_polymerKernelLeft_blockedChamberDirac_le (hn : 1 ≤ n)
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
      let wt := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
        (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)
      let S' := polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
          X' (ω.2 0) ∪ walkSupport X' ω.2) (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := N) sc k⁆)
      (∀ Z, (weightedRowNorm wt (S' Z) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
        ∑ Z, S' Z = Ring.inverse F ∧
        ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
          (weightedRowNorm wt (weakenedSum S' t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_left_parametrix_blockedChamberDirac γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
      (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ hδ hu
    hφ₁ hφL hsmall ↦ ?_⟩
  intro wt F G S'
  obtain ⟨hSA, hT, hP⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set q : ℝ := 2 ^ (n + 1) * (2 * (C * ℓ₁) * (CC / sc)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hρq : r ^ Kc * q ≤ 1 / 2 := by
    have e : r ^ Kc * q = 2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc / sc * (1 / 2) := by
      rw [hqdef]
      field_simp
      ring
    rw [e]
    calc 2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc / sc * (1 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one hsc0).2 hM) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hq : q ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hq0 hrK) hρq
  have hω0 : ∀ i j, wt i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, wt i k ≤ wt i j * wt j k :=
    expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP
  have hT' := (Real.le_toNNReal_iff_coe_le hq0).2 hT
  have hq1 : q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  have hpq : r.toNNReal ^ Kc * q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  refine ⟨fun Z ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hN := weightedRowNorm_polymerKernelLeft_le hω0 hωm hsupp _ _ hP' hT' hr' hpq Z
    refine (NNReal.coe_le_coe.2 hN).trans ?_
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hpq.le, NNReal.coe_pow,
      NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hq0, NNReal.coe_one]
    have hrZ : 0 < r ^ #Z := by positivity
    rw [div_le_div_iff_of_pos_right hrZ]
    have hden : (1 : ℝ) / 2 ≤ 1 - r ^ Kc * q := by linarith
    calc r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 - r ^ Kc * q))
        ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 / 2)) := by gcongr
      _ = 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by ring
  · rw [sum_polymerKernelLeft hω0 hωm _ _ _ hP' hT' hq1]
    exact (isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm hω0 hωm hSA hP' hT' hq1).2.1.tsum_eq
  · have hN := weightedRowNorm_weakenedSum_polymerKernelLeft_le hω0 hωm hsupp _ _ hP' hT' hr' hpq
      (s := t) fun a ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
        exact ht a
    refine (NNReal.coe_le_coe.2 hN).trans ?_
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
    calc r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁))) =
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * (1 / 2) := by ring
      _ ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * (1 - r ^ Kc * q) :=
          mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)

/-! ### Locality of the left polymer propagators -/

section Locality

variable {N K : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} {κ' : Type*}
  [DecidableEq κ'] {sc : ℕ}
  {G G' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
  {A A' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}

/-- **FBM1 Proposition 4.1, the support of the left polymer propagators**: for any local inverses
`G` and operator `A`, a nonzero entry `S'(Z)(a, b)` of the polymer kernel of the left walks
`(h G ⁅A, h⁆)_{ω_j} ⋯ (h G ⁅A, h⁆)_{ω₁} (h G h)_{ω₀}` has `h_k(a) ≠ 0` and `h_{k'}(b) ≠ 0` for
corners `k`, `k'` with `X'_k, X'_{k'} ⊆ Z`. -/
theorem exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G k * ⁅A, cutoffMatrix (s := s) (N := N) sc k⁆) Z a b ≠ 0) :
    (∃ k, X' k ⊆ Z ∧ cosCubePartition sc k a.1.1 ≠ 0) ∧
      ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k b.1.1 ≠ 0 := by
  obtain ⟨ω, hω, hne⟩ := exists_apply_ne_zero_of_polymerKernelLeft_apply_ne_zero h
  have hX : ∀ i, X' (ω.2 i) ⊆ Z := fun i ↦ hω ▸ subset_union_walkSupport X' ω.2 i
  rw [walkProdLeft] at hne
  have hrow : ∀ (k : Fin (n + 1) → ZMod K)
      (Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s),
      (cutoffMatrix (s := s) (N := N) sc k * Y) a d ≠ 0 → cosCubePartition sc k a.1.1 ≠ 0 :=
    fun k Y d hd h0 ↦ hd (by rw [cutoffMatrix, diagonal_mul, h0, Complex.ofReal_zero, zero_mul])
  refine ⟨?_, ω.2 0, hX 0, fun h0 ↦ hne ?_⟩
  · rcases exists_mem_apply_ne_zero_of_prod_mul_apply_ne_zero hne with
      ⟨d, hd⟩ | ⟨M, hM, d, hd⟩
    · rw [Matrix.mul_assoc] at hd
      exact ⟨ω.2 0, hX 0, hrow _ _ d hd⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hM)
      rw [Matrix.mul_assoc] at hd
      exact ⟨ω.2 j.succ, hX _, hrow _ _ d hd⟩
  · rw [← Matrix.mul_assoc, cutoffMatrix, mul_diagonal, h0, Complex.ofReal_zero, mul_zero]

/-- **FBM1 Proposition 4.1, the left polymer propagators read only their data**: if the local
inverses and the defect commutators agree for the corners `k` with `X'_k ⊆ Z`, the left polymer
kernels of `Z` agree. -/
theorem polymerKernelLeft_cutoff_congr (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (h : ∀ k, X' k ⊆ Z → G k = G' k ∧
      ⁅A, cutoffMatrix (s := s) (N := N) sc k⁆ = ⁅A', cutoffMatrix (s := s) (N := N) sc k⁆) :
    polymerKernelLeft (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G k * ⁅A, cutoffMatrix (s := s) (N := N) sc k⁆) Z =
      polymerKernelLeft (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) (fun k ↦ cutoffMatrix sc k * G' k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G' k * ⁅A', cutoffMatrix (s := s) (N := N) sc k⁆) Z :=
  polymerKernelLeft_congr (fun ω i ↦ subset_union_walkSupport X' ω.2 i) fun k hk ↦
    ⟨by rw [(h k hk).1], by rw [(h k hk).1, (h k hk).2]⟩

/-- **FBM1 Proposition 4.1, the locality of the left polymer propagators of the blocked
inverse**: with `8 (n + 1) L ℓ₁ ≤ s`, the left polymer propagator `S'(Z)` reads the link field and
the phases only on the enlarged cubes `W_k` of the corners `k` with `X'_k ⊆ Z`. -/
theorem polymerKernelLeft_blockedChamberDirac_congr
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (M : ℝ)
    (Γ : Matrix s s ℂ) (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) (hsc : 8 * ((n + 1) * (L * ℓ₁)) ≤ sc)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle} (Z : Finset κ')
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, nbhdCube sc k x → u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ))) ∧
      (∀ v, nbhdCube sc k v.1 → φ₁' v = ψ₁ v) ∧ (∀ v, nbhdCube sc k v.1 → φL v = ψL v)) :
    polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc k)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
        ⁅blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
          (blockMean (fun v ↦ β v.1) φL) c, cutoffMatrix (s := s) (N := N) sc k⁆) Z =
    polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u' (g k) Γ ψ₁ φ₁ ψL c) *
          cutoffMatrix sc k)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u' (g k) Γ ψ₁ φ₁ ψL c) *
        ⁅blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) ψ₁)
          (blockMean (fun v ↦ β v.1) ψL) c, cutoffMatrix (s := s) (N := N) sc k⁆) Z :=
  polymerKernelLeft_cutoff_congr X' Z fun k hk ↦
    ⟨by rw [localBlockedChamberDirac_congr γ w ρ _ _ M _ (g k) Γ φ₁ c (hagree k hk).1
          (hagree k hk).2.1 (hagree k hk).2.2], by
      have e := lie_cutoffMatrix_blockedChamberDirac_congr γ w ρ hp hβ hnest M Γ c hsc k
        (hagree k hk).1 (hagree k hk).2.1 (hagree k hk).2.2
      rw [Ring.lie_def, Ring.lie_def] at e
      rw [Ring.lie_def, Ring.lie_def, ← neg_sub, e, neg_sub]⟩

end Locality

/-! ### The symmetrized family -/

/-- **FBM1 Proposition 4.1, the symmetrized polymer propagators**: in the setting of the left walk
expansion, the averages `S^sy(Z) = (S(Z) + S'(Z))/2` of the right and left polymer propagators
satisfy `N(S^sy(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` and add up to `F⁻¹`, and the weakened
symmetrized family `S^sy(s) = ∑_Z s^Z S^sy(Z)` has `N(S^sy(s)) ≤ 2^(n+3) r^{K_c} C ℓ₁` for
`|s_□| ≤ r`. -/
theorem exists_weightedRowNorm_polymerKernelSym_blockedChamberDirac_le (hn : 1 ≤ n)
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
      let wt := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)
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
      (∀ Z, (weightedRowNorm wt (Ssy Z) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
        ∑ Z, Ssy Z = Ring.inverse F ∧
        ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
          (weightedRowNorm wt (weakenedSum Ssy t) : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ₁, hϑ₁, C₁, hC₁, CV₁, hCV₁, CC₁, hCC₁, hR⟩ :=
    exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s) (B := B) (B₁ := B₁)
  obtain ⟨ϑ₂, hϑ₂, C₂, hC₂, CV₂, hCV₂, CC₂, hCC₂, hL⟩ :=
    exists_weightedRowNorm_polymerKernelLeft_blockedChamberDirac_le γ w ρ hn hγ hγγ hw hρ hw0 L
      hb hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨min ϑ₁ ϑ₂, lt_min hϑ₁ hϑ₂, max C₁ C₂, le_max_of_le_left hC₁, max CV₁ CV₂,
    le_max_of_le_left hCV₁, max CC₁ CC₂, le_max_of_le_left hCC₁, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁
      hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r
      hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  intro wt F G supp Ssy
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  have hC₁C : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hC₂C : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have hM₁ : (2 : ℝ) ^ (n + 3) * CC₁ * (C₁ * ℓ₁) * r ^ Kc ≤ sc := le_trans (by
    gcongr
    · exact le_max_left _ _) hM
  have hM₂ : (2 : ℝ) ^ (n + 3) * CC₂ * (C₂ * ℓ₁) * r ^ Kc ≤ sc := le_trans (by
    gcongr
    · exact le_max_right _ _) hM
  have hs₁ : CV₁ * δ * (C₁ * ℓ₁) ≤ 1 / 2 := le_trans (by
    gcongr
    exact le_max_left _ _) hsmall
  have hs₂ : CV₂ * δ * (C₂ * ℓ₁) ≤ 1 / 2 := le_trans (by
    gcongr
    exact le_max_right _ _) hsmall
  obtain ⟨hR1, hR2, hR3⟩ := hR N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hK (by omega) κ' X' Kc hX' r hr hM₁ u φ₁' φL g δ hδ hu hφ₁ hφL hs₁
  obtain ⟨hL1, hL2, hL3⟩ := hL N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hK hsc κ' X' Kc hX' r hr hM₂ u φ₁' φL g δ hδ hu hφ₁ hφL hs₂
  have hdist0 : ∀ x y : Fin (n + 1) → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmono : ∀ ϑ' : ℝ, min ϑ₁ ϑ₂ ≤ ϑ' →
      ∀ A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      (weightedRowNorm wt A : ℝ) ≤ weightedRowNorm (expWeight (ϑ' / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) A := fun ϑ' h A ↦
    NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right h hℓ₁0.le) (fun _ _ ↦ hdist0 _ _) A)
  have hhalf : ∀ (A A' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (x : ℝ),
      (weightedRowNorm wt A : ℝ) ≤ x → (weightedRowNorm wt A' : ℝ) ≤ x →
      (weightedRowNorm wt ((1 / 2 : ℂ) • (A + A')) : ℝ) ≤ x := fun A A' x hA hA' ↦ by
    have h1 := NNReal.coe_le_coe.2 ((weightedRowNorm_smul_le wt (1 / 2 : ℂ) (A + A')).trans
      (mul_le_mul_of_nonneg_left (weightedRowNorm_add_le (w := wt) (A := A) (B := A'))
        zero_le))
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    push_cast at h1
    rw [h2] at h1
    linarith
  refine ⟨fun Z ↦ hhalf _ _ _ ?_ ?_, ?_, fun t ht ↦ ?_⟩
  · refine (hmono ϑ₁ (min_le_left _ _) _).trans ((hR1 Z).trans ?_)
    gcongr
  · refine (hmono ϑ₂ (min_le_right _ _) _).trans ((hL1 Z).trans ?_)
    gcongr
  · rw [← Finset.smul_sum, Finset.sum_add_distrib, hR2, hL2, ← two_smul ℂ, smul_smul]
    norm_num
    rfl
  · rw [weakenedSum_smul, weakenedSum_add]
    refine hhalf _ _ _ ((hmono ϑ₁ (min_le_left _ _) _).trans ((hR3 t ht).trans ?_))
      ((hmono ϑ₂ (min_le_right _ _) _).trans ((hL3 t ht).trans ?_))
    · gcongr
    · gcongr

end AffineSignedPerm
