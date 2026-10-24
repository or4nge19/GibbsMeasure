/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedParametrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left

/-!
# The left walk expansion of the blocked chamber inverse

FBM1 §4.1, the left parametrix `S'_{y,ω} = (h_n S_n)(-C_n h_{n-1} S_{n-1}) ⋯ (-C_1 h_0 S_0) h_0`,
`C_i = -[F, h_i]`, in the setting of `Model/ChamberDirac/BlockedParametrix`.

* `exists_left_parametrix_blockedChamberDirac`: with `8 (n + 1) L ℓ₁ ≤ s` the columns of `F` over
  the support of `h_k` are those of the local operator `F_k`, so `h_k F_k⁻¹ F h_k = h_k²` and
  `(∑ h F_k⁻¹ h) F = 1 - ∑ h F_k⁻¹ ⁅F, h⁆` (`Matrix.sum_mul_eq_one_sub`), with
  `N(∑ |h F_k⁻¹ ⁅F, h⁆|) ≤ 2^(n+1) · 2 C ℓ₁ · C_C/s`.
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
setting of `exists_parametrix_blockedChamberDirac` with the margin `8 (n + 1) L ℓ₁ ≤ s`, the local
inverses are left local inverses and `(∑ h F_k⁻¹ h) F = 1 - ∑ h F_k⁻¹ ⁅F, h⁆`, with defects of
norm `N(∑ |h F_k⁻¹ ⁅F, h⁆|) ≤ 2^(n+1) · 2 C ℓ₁ · C_C/s` and first factors of norm
`N(∑ |h F_k⁻¹ h|) ≤ 2^(n+1) · 2 C ℓ₁`. -/
theorem exists_left_parametrix_blockedChamberDirac (hn : 1 ≤ n)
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
      (∑ k, cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc k) *
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) =
        1 - ∑ k, cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          ⁅(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c),
            cutoffMatrix (s := s) (N := N) sc k⁆ ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          ⁅(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c),
            cutoffMatrix (s := s) (N := N) sc k⁆).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (2 * (C * ℓ₁) * (CC / sc)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (2 * (C * ℓ₁)) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  have hsc4 : 4 * ((n + 1) * (L * ℓ₁)) ≤ sc := by omega
  obtain ⟨hloc, hcomm, -, hP, -⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc4 u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
    omega
  set R : ℝ := ((n : ℝ) + 1) * ((L * ℓ₁ : ℕ) : ℝ) with hRdef
  have hR8 : 4 * (2 * R) ≤ sc := by
    have : ((8 * ((n + 1) * (L * ℓ₁)) : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc
    rw [hRdef]
    push_cast at this ⊢
    linarith
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    have : (1 : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := by exact_mod_cast hLℓ
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set Fk := fun k : Fin (n + 1) → ZMod K ↦ localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
    (fun v ↦ β₁ v.1) Mm (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c with hFkdef
  set h := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix (s := s) (N := N) sc k with hhdef
  -- the partition of unity
  have hpart : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, one_apply]
    simp only [hhdef, cutoffMatrix, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← sum_cosCubePartition_sq_eq_one hNK hsc0 hK b.1.1]
      push_cast
      simp [sq]
    · simp [hab]
  -- the columns over the support of a cutoff
  have hW : ∀ (k : Fin (n + 1) → ZMod K) (x y : Fin (n + 1) → ZMod N),
      cosCubePartition sc k x ≠ 0 → torusDist x y ≤ 2 * R → nbhdCube sc k y :=
    fun k x y hx hxy ν ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0 hx hR8 hxy ν
  have hcol : ∀ k a b, cosCubePartition sc k b.1.1 ≠ 0 → F a b = Fk k a b := by
    intro k a b hb
    by_cases h0 : F a b = 0 ∧ Fk k a b = 0
    · rw [h0.1, h0.2]
    have hab : torusDist a.1.1 b.1.1 ≤ R := by
      rcases not_and_or.1 h0 with h | h
      · exact torusDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ Mm u hLℓ hβ hnest Γ φ₁' φL c h
      · exact torusDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ Mm
          (localLinkField p (nbhdCube sc k) u (g k)) hLℓ hβ hnest Γ
          (localPhase (nbhdCube sc k) φ₁' φ₁ (g k)) (localPhase (nbhdCube sc k) φL 1 (g k)) c h
    have hba : torusDist b.1.1 a.1.1 ≤ R := by rw [torusDist_comm]; exact hab
    refine localBlockedChamberDirac_row_eq p γ w ρ (fun v v' h ↦ hnest _ _ h) Mm Γ φ₁' φ₁ φL c _
      u (g k) a (hW k _ _ hb (by linarith)) (fun μ ↦ hW k _ _ hb ?_) (fun v hv ↦ hW k _ _ hb ?_) b
    · have h1 : torusDist a.1.1 (a.1.1 - p (Pi.single μ 1)) ≤ 1 := by
        have h := torusDist_add_single_le (a.1.1 - Pi.single μ 1) μ
        rw [sub_add_cancel] at h
        rw [hp, torusDist_comm]
        exact h
      linarith [torusDist_triangle b.1.1 a.1.1 (a.1.1 - p (Pi.single μ 1))]
    · have hv' : β a.1.1 = β v.1 := hv.symm
      have h1 : torusDist a.1.1 v.1 ≤ R := torusDist_le_of_block_eq (β := β) hp hβ hv'
      linarith [torusDist_triangle b.1.1 a.1.1 v.1]
  have hFh : ∀ k, F * h k = Fk k * h k := fun k ↦ by
    ext a b
    simp only [hhdef, cutoffMatrix, mul_diagonal]
    by_cases hb : cosCubePartition sc k b.1.1 = 0
    · simp [hb]
    · rw [hcol k a b hb]
  have hlocL : ∀ k, h k * Ring.inverse (Fk k) * F * h k = h k * h k := fun k ↦ by
    rw [Matrix.mul_assoc (h k * Ring.inverse (Fk k)) F (h k), hFh k, ← Matrix.mul_assoc,
      Matrix.mul_assoc (h k), Ring.inverse_mul_cancel _ (hloc k).1, Matrix.mul_one]
  refine ⟨sum_mul_eq_one_sub hpart hlocL, ?_, hP⟩
  -- the defects of the left parametrix
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        (h k * Ring.inverse (Fk k) * ⁅F, h k⁆) a y = 0 := fun a ↦ by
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
  have hε : ∀ k, weightedRowNorm ω (h k * Ring.inverse (Fk k) * ⁅F, h k⁆) ≤
      (2 * (C * ℓ₁) * (CC / sc)).toNNReal := fun k ↦ by
    rw [Real.le_toNNReal_iff_coe_le (by positivity)]
    have hG : (weightedRowNorm ω (Ring.inverse (Fk k)) : ℝ) ≤ 2 * (C * ℓ₁) := (hloc k).2
    have hc : (weightedRowNorm ω ⁅F, h k⁆ : ℝ) ≤ CC / sc := by
      have e : ⁅F, h k⁆ = -⁅h k, F⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
      rw [e, weightedRowNorm_neg]
      exact hcomm k
    have h1 := (weightedRowNorm_mul_le hωm (h k * Ring.inverse (Fk k)) ⁅F, h k⁆).trans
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
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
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
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        walkProdLeft (fun k ↦ cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
              (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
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
    exists_left_parametrix_blockedChamberDirac γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B)
      (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨hSA, hT, hP⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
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
