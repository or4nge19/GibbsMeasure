/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLocalInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Polymer propagators of the blocked chamber inverse

FBM1 Proposition 4.1 (`prop:weakened-polymer-propagators`), the polymer propagators: in the
setting of the walk expansion of `Model/ChamberDirac/BlockedLocalInverse` (the local inverses
`S_k = res F_aux⁻¹ ext` of FBM1 §3.3), with the support `X_ω = X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}` of a walk
(at most `K_c` cubes per corner), the **polymer propagators**
`S(Z) = ∑_{X_ω = Z} (h S_k h)_{ω₀} (⁅h, F⁆ S_k h)_{ω₁} ⋯`
(`Matrix.polymerKernel`) satisfy, for `r ≥ 1` with `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`,

  `N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z}`,  `∑_Z S(Z) = F⁻¹`,  `N(S(s)) ≤ 2^(n+3) r^{K_c} C ℓ₁`

for the weakened family `S(s) = ∑_Z s^Z S(Z)` with `|s_□| ≤ r` (`Parametrix.weakenedSum`)
(`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`): FBM1 (polymer-propagator-bound)
with `r = e^{κ'}`, `K_c = 27`, (polymer-propagator-sum), and (weakened-propagator-bound) with
`r = M^{α₀}`. The decay is in the number `#Z` of cubes, which bounds FBM1's `d_M(Z) + 1`.

**Locality.** For any local inverses and operator, a nonzero entry `S(Z)(a, b)` has `h_k(a) ≠ 0`
and `h_{k'}(b) ≠ 0` for corners with `X'_k, X'_{k'} ⊆ Z`
(`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`): with `X'_k ⊇` the cube of
`k`, `S(Z)` is supported on the sites of `Z`. With FBM1's `4 L ℓ₁ < s`, `S(Z)` reads the link
field and the phases only on the enlarged cubes `W_k`, `X'_k ⊆ Z`
(`polymerKernel_blockedChamberDirac_congr`): the local inverses read their data only on `W_k`
(`blockedLocalInverse_congr`), and so do the defect commutators `⁅h_k, F⁆`
(`lie_cutoffMatrix_blockedChamberDirac_congr`).

The left and symmetrized families are in `Model/ChamberDirac/BlockedSymmetrized`; the Hölder
bound of the weakened family is in `Model/ChamberDirac/BlockedWalkHolder`.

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

/-- **FBM1 Proposition 4.1, the polymer propagators**: the walks of the blocked inverse grouped by
their support `X_ω = X'_{ω₀} ∪ walkSupport X' ω` give polymer propagators with
`N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` that add up to `F⁻¹`. -/
theorem exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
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
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k) Z) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ', polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k) Z =
        Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k)) t) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC,
    fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM' u φ₁' φL g
      δ hδ hu
    hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set q : ℝ := 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hρq : r ^ Kc * q ≤ 1 / 2 := by
    rw [hqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * (2 ^ (n + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM' (by norm_num)
  have hq : q ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hq0 hrK) hρq
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP
  have hT' := (Real.le_toNNReal_iff_coe_le hq0).2 hT
  have hq1 : q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  obtain ⟨-, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hP' hT' hq1
  have hP1 := (show weightedRowNorm ω (∑ i : Fin (n + 1) → ZMod K, ((1 : Matrix _ _ ℂ) *
      (cutoffMatrix sc i *
      blockedLocalInverse γ w ρ L ℓ₁
        (m + ρ / 2 * ∑ i, w i) sc i u Γ φ₁' φL c *
          cutoffMatrix sc i)).map (‖·‖)) ≤ _ by simpa only [Matrix.one_mul] using hP')
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hpq : r.toNNReal ^ Kc * q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  refine ⟨fun Z ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hN := weightedRowNorm_polymerKernel_le hω0 hωm hsupp 1 _ _ hP1 hT'
      (p := r.toNNReal) (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; exact hr)
      hpq Z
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
  · rw [sum_polymerKernel hω0 hωm _ 1 _ _ hP1 hT' hq1]
    simpa only [Matrix.one_mul] using hsum.tsum_eq
  · have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω0 hωm hsupp 1 _ _ hP1 hT' hr' hpq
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

/-! ### Locality of the polymer propagators -/

section Locality

variable {N K : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

/-- **The local operator of a corner reads the data only on its enlarged cube**: the auxiliary
operator of the corner `k` sees the link field and the phases only at the images of the fold, which
lie over the enlarged cube `W_k` (`chartSite_chartFold_mem_cubeSites`). -/
theorem chartBlockedChamberDirac_congr {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] (M : ℝ) (J sc : ℕ)
    (k : Fin (n + 1) → ZMod K) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)))
    (hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) = u'
        (linkEquiv (x, μ)))
    (hφ₁ : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φ₁' v = ψ₁ v)
        (hφL : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = ψL v) :
    chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c =
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u' Γ ψ₁ ψL c := by
  rw [chartBlockedChamberDirac, chartBlockedChamberDirac,
    chartFoldLinkField_congr fun y μ ↦
      hu _ μ (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ y)]
  congr 2 <;> funext v
  · exact hφ₁ _ (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v.1)
  · exact hφL _ (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v.1)

/-- **The local inverse of a corner reads the data only on its enlarged cube.** -/
theorem blockedLocalInverse_congr {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (k : Fin (n + 1) → ZMod K) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) = u'
        (linkEquiv (x, μ)))
    (hφ₁ : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φ₁' v = ψ₁ v)
        (hφL : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = ψL v) :
    blockedLocalInverse γ w ρ L ℓ₁ M sc k u Γ φ₁' φL c =
      blockedLocalInverse γ w ρ L ℓ₁ M sc k u' Γ ψ₁ ψL c := by
  rw [blockedLocalInverse, blockedLocalInverse,
    chartBlockedChamberDirac_congr γ w ρ M _ sc k Γ c hNK hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2 hu hφ₁
      hφL]

/-- **The defect commutator reads the data only on the enlarged cube**: with
FBM1's `M > 4 L` (`4 L ℓ₁ < s`) the rows of the blocked operator meeting the support of `h_k` read
the link field and the phases within sup distance `2 L ℓ₁` of that support (the sup range `L ℓ₁` of
`F`, then the bonds and the block of the row), inside `W_k = {|c - z_k|_∞ < 3s/2}`, so data
agreeing on `W_k` give the same `⁅h_k, F⁆`. -/
theorem lie_cutoffMatrix_blockedChamberDirac_congr
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (M : ℝ)
    (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ) {sc : ℕ} (hsc : 4 * (L * ℓ₁) < sc)
    (hNK : sc * K = N) (k : Fin (n + 1) → ZMod K)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) = u'
        (linkEquiv (x, μ)))
    (hφ₁ : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φ₁' v = ψ₁ v)
        (hφL : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = ψL v) :
    ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ =
      ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) ψ₁) (blockMean (fun v ↦ β v.1) ψL) c⁆ := by
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by omega
  -- membership in the enlarged cube near the support of the cutoff
  have hW : ∀ {x y : Fin (n + 1) → ZMod N}, cosCubePartition sc k x ≠ 0 →
      ZMod.torusSupDist x y ≤ 2 * (L * ℓ₁) → y ∈ cubeSites sc K (cubeNeighbours k) :=
    fun hx hxy ↦ mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0 hx (by omega) hxy
  ext a b
  unfold cutoffMatrix
  rw [lie_diagonal_apply, lie_diagonal_apply]
  by_cases hdab : cosCubePartition sc k a.1.1 = cosCubePartition sc k b.1.1
  · rw [hdab]
    ring
  set F := blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hF
  set F' := blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) ψ₁)
    (blockMean (fun v ↦ β v.1) ψL) c with hF'
  by_cases h0 : F a b = 0 ∧ F' a b = 0
  · rw [h0.1, h0.2]
  have hab : ZMod.torusSupDist a.1.1 b.1.1 ≤ L * ℓ₁ := by
    rcases not_and_or.1 h0 with h | h
    · exact torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u hLℓ hβ hnest Γ φ₁' φL c h
    · exact torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u' hLℓ hβ hnest Γ ψ₁ ψL c
        h
  -- a site of the support of the cutoff within `R` of `a`
  obtain ⟨x, hx, hxa⟩ : ∃ x : Fin (n + 1) → ZMod N, cosCubePartition sc k x ≠ 0 ∧
      ZMod.torusSupDist x a.1.1 ≤ L * ℓ₁ := by
    by_cases ha : cosCubePartition sc k a.1.1 = 0
    · exact ⟨b.1.1, fun hb ↦ hdab (ha.trans hb.symm), by rw [ZMod.torusSupDist_comm]; exact hab⟩
    · exact ⟨a.1.1, ha, by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _⟩
  have hrow : F a b = F' a b := by
    refine blockedChamberDirac_row_congr p γ w ρ M Γ c a (fun i ↦ bondPhase_congr p a.1
      (fun μ ↦ ⟨hu _ μ (hW hx (by omega)), hu _ μ (hW hx ?_)⟩) i)
      (fun σ e ↦ blockMean_row_congr (fun v ↦ β₁ v.1) (a.1, σ) (fun v hv ↦ hφ₁ v (hW hx ?_)) e)
      (fun σ e ↦ blockMean_row_congr (fun v ↦ β v.1) (a.1, σ) (fun v hv ↦ hφL v (hW hx ?_)) e) b
    · have h1 : ZMod.torusSupDist a.1.1 (a.1.1 - p (Pi.single μ 1)) ≤ 1 := by
        rw [hp]
        exact torusSupDist_sub_single_le a.1.1 μ
      have := ZMod.torusSupDist_triangle x a.1.1 (a.1.1 - p (Pi.single μ 1))
      omega
    · have hv' : β a.1.1 = β v.1 := hnest _ _ hv.symm
      have h1 : ZMod.torusSupDist a.1.1 v.1 ≤ L * ℓ₁ := ZMod.torusSupDist_le_iff.2 fun ν ↦
        (circleDist_lt_of_block_eq (β := β) hp hβ hv' ν).le
      have := ZMod.torusSupDist_triangle x a.1.1 v.1
      omega
    · have hv' : β a.1.1 = β v.1 := hv.symm
      have h1 : ZMod.torusSupDist a.1.1 v.1 ≤ L * ℓ₁ := ZMod.torusSupDist_le_iff.2 fun ν ↦
        (circleDist_lt_of_block_eq (β := β) hp hβ hv' ν).le
      have := ZMod.torusSupDist_triangle x a.1.1 v.1
      omega
  rw [hrow]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] {J sc : ℕ}
  {G G' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
  {A A' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the support of the polymer propagators**: for any local inverses `G`
and operator `A`, a nonzero entry `S(Z)(a, b)` of the polymer kernel of the walks
`(h G h)_{ω₀} (⁅h, A⁆ G h)_{ω₁} ⋯` has `h_k(a) ≠ 0` and `h_{k'}(b) ≠ 0` for corners `k`, `k'` with
`X'_k, X'_{k'} ⊆ Z`. -/
theorem exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) Z a b ≠ 0) :
    (∃ k, X' k ⊆ Z ∧ cosCubePartition sc k a.1.1 ≠ 0) ∧
      ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k b.1.1 ≠ 0 := by
  obtain ⟨ω, hω, hne⟩ := exists_apply_ne_zero_of_polymerKernel_apply_ne_zero h
  have hX : ∀ i, X' (ω.2 i) ⊆ Z := fun i ↦ hω ▸ subset_union_walkSupport X' ω.2 i
  rw [Matrix.one_mul, walkProd] at hne
  have hcol : ∀ (k : Fin (n + 1) → ZMod K)
      (Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s),
      (Y * cutoffMatrix (s := s) (N := N) sc k) d b ≠ 0 → cosCubePartition sc k b.1.1 ≠ 0 :=
    fun k Y d hd h0 ↦ hd (by rw [cutoffMatrix, mul_diagonal, h0, Complex.ofReal_zero, mul_zero])
  refine ⟨⟨ω.2 0, hX 0, fun h0 ↦ hne ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, cutoffMatrix, diagonal_mul, h0, Complex.ofReal_zero,
      zero_mul]
  · rcases exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero hne with
      ⟨d, hd⟩ | ⟨M, hM, d, hd⟩
    · exact ⟨ω.2 0, hX 0, hcol _ _ d hd⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hM
      exact ⟨ω.2 j.succ, hX _, hcol _ _ d hd⟩

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the polymer propagators read only their data**: if the local inverses
and the defect commutators agree for the corners `k` with `X'_k ⊆ Z`, the polymer kernels of `Z`
agree. -/
theorem polymerKernel_cutoff_congr (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (h : ∀ k, X' k ⊆ Z → G k = G' k ∧
      ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ = ⁅cutoffMatrix (s := s) (N := N) sc k, A'⁆) :
    polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (Y := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) Z =
      polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (Y := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G' k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A'⁆ * G' k * cutoffMatrix sc k) Z :=
  polymerKernel_congr (fun ω i ↦ subset_union_walkSupport X' ω.2 i) 1 fun k hk ↦
    ⟨by rw [(h k hk).1], by rw [(h k hk).1, (h k hk).2]⟩

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the locality of the polymer propagators of the blocked inverse**: with
`4 L ℓ₁ < s` (FBM1's `M > 4 L`), the polymer propagator `S(Z)` of the walk expansion reads the link
field and
the phases only on the enlarged cubes `W_k` of the corners `k` with `X'_k ⊆ Z`. -/
theorem polymerKernel_blockedChamberDirac_congr
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (M : ℝ)
    (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ) (hsc : 4 * (L * ℓ₁) < sc)
    (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle} (Z : Finset κ')
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) = u'
          (linkEquiv (x, μ))) ∧
      (∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φ₁' v = ψ₁ v) ∧
          (∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = ψL v)) :
    polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
        (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) _ ℂ)
      (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ L ℓ₁ M sc k u Γ φ₁' φL c *
          cutoffMatrix sc k)
      (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
        blockedLocalInverse γ w ρ L ℓ₁ M sc k u Γ φ₁' φL c * cutoffMatrix sc k) Z =
    polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
        (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) _ ℂ)
      (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ L ℓ₁ M sc k u' Γ ψ₁ ψL c *
          cutoffMatrix sc k)
      (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) ψ₁) (blockMean (fun v ↦ β v.1) ψL) c⁆ *
        blockedLocalInverse γ w ρ L ℓ₁ M sc k u' Γ ψ₁ ψL c * cutoffMatrix sc k) Z :=
  polymerKernel_cutoff_congr X' Z fun k hk ↦
    ⟨blockedLocalInverse_congr γ w ρ M sc k Γ c hNK hdvd hodd (hagree k hk).1 (hagree k hk).2.1
      (hagree k hk).2.2,
      lie_cutoffMatrix_blockedChamberDirac_congr γ w ρ hp hβ hnest M Γ c hsc hNK k (hagree k hk).1
        (hagree k hk).2.1 (hagree k hk).2.2⟩

end Locality

end AffineSignedPerm
