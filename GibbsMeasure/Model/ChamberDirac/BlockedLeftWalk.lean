/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLocalInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left

/-!
# The left walk expansion of the blocked chamber inverse

FBM1 §4.1, the left parametrix `S'_{y,ω} = (h_n S_n)(-C_n h_{n-1} S_{n-1}) ⋯ (-C_1 h_0 S_0) h_0`,
`C_i = -[F, h_i]`, with the local inverses `S_k = res F_aux⁻¹ ext` of
`Model/ChamberDirac/BlockedLocalInverse`.

* `exists_left_parametrix_blockedChamberDirac`: with FBM1's `4 L ℓ₁ < s` the columns of `F` under
  the cutoff `h_k` are columns of the auxiliary operator along the chart
  (`exists_cornerChart_col_eq`), so `h_k S_k F h_k = h_k²` and
  `(∑ h S_k h) F = 1 - ∑ h S_k ⁅F, h⁆` (`Matrix.sum_mul_eq_one_sub`), with
  `N(∑ |h S_k ⁅F, h⁆|) ≤ 2^(n+1) · 2 C ℓ₁ · C_C/s`.
* `exists_isUnit_and_hasSum_walkProdLeft_blockedChamberDirac`: for
  `2^(n+3) C_C C ℓ₁ ≤ s`, `F⁻¹` is the absolutely convergent sum over all walks of
  `(h F_k⁻¹ ⁅F, h⁆)_{ω_j} ⋯ (h F_k⁻¹ ⁅F, h⁆)_{ω₁} (h F_k⁻¹ h)_{ω₀}`
  (`Parametrix.walkProdLeft`), and `N(F⁻¹) ≤ 2^(n+3) C ℓ₁`
  (`Matrix.isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm`).

The left polymer propagators, the weakened left family and the symmetrized family are in
`Model/ChamberDirac/BlockedSymmetrized`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The left parametrix of the blocked inverse** (FBM1 §4.1, the left parametrix): in the
setting of `exists_parametrix_blockedChamberDirac` (FBM1's `4 L ℓ₁ < s`), the local
inverses are left local inverses and `(∑ h F_k⁻¹ h) F = 1 - ∑ h F_k⁻¹ ⁅F, h⁆`, with defects of
norm `N(∑ |h F_k⁻¹ ⁅F, h⁆|) ≤ 2^(n+1) · 2 C ℓ₁ · C_C/s` and first factors of norm
`N(∑ |h F_k⁻¹ h|) ≤ 2^(n+1) · 2 C ℓ₁`. -/
theorem exists_left_parametrix_blockedChamberDirac (hn : 1 ≤ n)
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
      (∑ k : Fin (n + 1) → ZMod K, cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          cutoffMatrix sc k) *
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) =
        1 - ∑ k : Fin (n + 1) → ZMod K, cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          ⁅(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c),
            cutoffMatrix (s := s) (N := N) sc k⁆ ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          ⁅(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c),
            cutoffMatrix (s := s) (N := N) sc k⁆).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (2 * (C * ℓ₁) * (CC / sc)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (2 * (C * ℓ₁)) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC,
    fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦
      ?_⟩
  obtain ⟨hloc, hcomm, -, hP, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : 0 < sc := by omega
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set J := 3 * (sc / (L * ℓ₁)) / 2 with hJw
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J) := window_of_four_mul_lt hdvd hodd hsc
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set Gk := fun k : Fin (n + 1) → ZMod K ↦ blockedLocalInverse γ w ρ L ℓ₁ Mm sc k u Γ φ₁' φL c
    with hGkdef
  set h := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix (s := s) (N := N) sc k with hhdef
  -- the partition of unity
  have hpart : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffMatrix, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← sum_cosCubePartition_sq_eq_one hNK hsc0 hK b.1.1]
      push_cast
      simp [sq]
    · simp [hab]
  -- the columns under the cutoff are columns of the auxiliary operator along the chart
  have hlocL : ∀ k, h k * Gk k * F * h k = h k * h k := fun k ↦
    cutoffDiagonal_mul_chartInverse_mul_mul_cutoffDiagonal (cornerChart (L * ℓ₁) J sc k) (hloc k).1
      fun b hb ↦ exists_cornerChart_col_eq γ w ρ hp hβt hβ₁t Mm hNK hE hwin u Γ φ₁'
        φL c hb
  refine ⟨sum_mul_eq_one_sub hpart hlocL, ?_, hP⟩
  -- the defects of the left parametrix
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        (h k * Gk k * ⁅F, h k⁆) a y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1
      (R := 0) (by simp)
    refine ⟨S, by simpa using hS, fun k hk y ↦ ?_⟩
    have h0 := hS0 k hk a.1.1 fun μ ↦ by simp [circleDist, ZMod.valMinAbs_zero]
    simp [hhdef, cutoffMatrix, Matrix.mul_assoc, diagonal_mul, h0]
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _) hωd
  have hε : ∀ k, weightedRowNorm ω (h k * Gk k * ⁅F, h k⁆) ≤
      (2 * (C * ℓ₁) * (CC / sc)).toNNReal := fun k ↦ by
    rw [Real.le_toNNReal_iff_coe_le (by positivity)]
    have hG : (weightedRowNorm ω (Gk k) : ℝ) ≤ 2 * (C * ℓ₁) := (hloc k).2.2
    have hc : (weightedRowNorm ω ⁅F, h k⁆ : ℝ) ≤ CC / sc := by
      have e : ⁅F, h k⁆ = -⁅h k, F⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
      rw [e, weightedRowNorm_neg]
      exact hcomm k
    have h1 := (weightedRowNorm_mul_le hωm (h k * Gk k) ⁅F, h k⁆).trans
      (mul_le_mul_of_nonneg_right ((weightedRowNorm_mul_le hωm (h k) _).trans
        (mul_le_of_le_one_left zero_le (hh1 k))) zero_le)
    exact (NNReal.coe_le_coe.2 h1).trans (by
      rw [NNReal.coe_mul]
      exact mul_le_mul hG hc (NNReal.coe_nonneg _) (by positivity))
  have hN := weightedRowNorm_sum_map_norm_le_of_card_le hcount hε
  refine (NNReal.coe_le_coe.2 hN).trans (le_of_eq ?_)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  push_cast
  rfl

/-- **FBM1 §4.1, the left walk expansion of the blocked inverse**: in the setting of
`exists_left_parametrix_blockedChamberDirac`, if moreover `2^(n+3) C_C C ℓ₁ ≤ s`, then `F` is
invertible, `F⁻¹` is the absolutely convergent sum over all walks of
`(h F_k⁻¹ ⁅F, h⁆)_{ω_j} ⋯ (h F_k⁻¹ ⁅F, h⁆)_{ω₁} (h F_k⁻¹ h)_{ω₀}`, and `N(F⁻¹) ≤ 2^(n+3) C ℓ₁`. -/
theorem exists_isUnit_and_hasSum_walkProdLeft_blockedChamberDirac (hn : 1 ≤ n)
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
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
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
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        walkProdLeft (fun k ↦ cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
          ⁅(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c),
            cutoffMatrix (s := s) (N := N) sc k⁆) ω.2)
        (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_left_parametrix_blockedChamberDirac γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL
      hsmall ↦ ?_⟩
  obtain ⟨hSA, hT, hP⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  set q : ℝ := 2 ^ (n + 1) * (2 * (C * ℓ₁) * (CC / sc)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by
    rw [hqdef, mul_div_assoc', mul_div_assoc', div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (n + 1) * (2 * (C * ℓ₁) * CC) = 1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hω0 := expWeight_ne_zero (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1)
  have hωm := expWeight_le_mul (div_nonneg hϑ.le hℓ₁0)
    (d := fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  obtain ⟨hU, hsum, hN⟩ := isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm hω0 hωm hSA
    (C := (2 ^ (n + 1) * (2 * (C * ℓ₁))).toNNReal) (q := q.toNNReal)
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP)
    ((Real.le_toNNReal_iff_coe_le hq0).2 hT) (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith only [hq])
  refine ⟨hU, hsum, (NNReal.coe_le_coe.2 hN).trans ?_⟩
  rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith only [hq]), Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hq0,
    NNReal.coe_one, div_le_iff₀ (by linarith only [hq])]
  calc (2 : ℝ) ^ (n + 1) * (2 * (C * ℓ₁)) = 2 ^ (n + 3) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 2 ^ (n + 3) * (C * ℓ₁) * (1 - q) :=
        mul_le_mul_of_nonneg_left (by linarith only [hq]) (by positivity)

end AffineSignedPerm
