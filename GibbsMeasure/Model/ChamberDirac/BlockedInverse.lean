/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Model.ChamberDirac.CubePoincare
public import GibbsMeasure.Model.ChamberDirac.Penalty

/-!
# The blocked chamber operator at zero field: the `L²` inverse bound

FBM1 Proposition 3.1 (`prop:zero-blocked-inverse`), first part: the blocked operator at zero
connection, `F = D₀ + μ + Pen`, `Pen = α_y Π₁ + β_y Π_L`, is invertible on the torus with
`‖F⁻¹‖_{2→2} ≤ L C_I`. In lattice units on `X = (ℤ/N)^(n+1)`, with the lattice mass `m ≥ 0`,
the `L`-blocks cubes of side `ℓ` and the penalty `Pen = ∑ c_a Q_a` on the eigenspaces of the spin
involution `S` (`penaltyPiece`), whose coefficients satisfy `|c_a|² ≤ b Re c_a`,
`Re c_{σ,fine} ≥ 0` and `Re c_{σ,coarse} ≥ κ > 0`:

  `‖f‖ ≤ (A + √B) ‖F f‖`,  `A = κ⁻¹ + 2 C_P ℓ² (√m + √b)² / c_b`,  `B = 2 C_P ℓ² / c_b`,

`C_P = 1/(8 c_*) + 1/λ_int` the chamber Poincaré constant and `c_b` the free coercivity constant
(FBM1 Prop 2.4, `exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq`).

FBM1's proof: with `X = Re ⟨f, F f⟩ = m ‖f‖² + (ρ/2) (f, 𝓛₀ f) + Re ⟨f, Pen f⟩`, the penalty
estimates give `‖Π_L f‖² ≤ X / κ` and `‖Pen f‖² ≤ b X`; then `‖D₀ f‖ ≤ ‖F f‖ + (√m + √b) √X`,
coercivity and Poincaré on each block bound `‖f - Π_L f‖² ≤ C_P ℓ² ‖D₀ f‖² / c_b`, and
`X ≤ ‖f‖ ‖F f‖`.

FBM1's `F_y(0)` is `a⁻¹` times the lattice operator at mesh `a = L^{-k}`, with lattice mass
`m = a μ`, `ℓ = L/a` lattice sites per `L`-block and the coefficients `a v₁(σ y)`, `a v₂(σ y)`
(`blockPenaltyCoeffs a b_k b_L y`), for which `b = a b_k` and `κ = a b_k b_L / (b_k + b_L)`
(`blockPenaltyCoeffs_bounds`); at `y = ∞` all coefficients are `a b_k`. The reduction of
`A + √B` to FBM1's `(L/a) C_I` is arithmetic and is not stated here.

## Main results

* `sum_chamberEnergyOn_fiber_le`: the energies of the blocks of a partition add up to at most the
  chamber energy.
* `sum_norm_sub_blockMean_mulVec_sq_le` (chamber-poincare on a partition into cubes):
  `‖f - Π_L f‖² ≤ C_P ℓ² (f, 𝓛₀ f)`.
* `blockedChamberDirac`, `blockPenaltyCoeffs`, `blockPenaltyCoeffs_bounds`: the blocked operator
  and FBM1's penalty coefficients.
* `exists_isUnit_and_l2_opNorm_inv_le`: the `L²` inverse bound.

## Not proved here

The exponential decay and the Hölder bound (zero-blocked-holder) of Proposition 3.1, and the
level-zero operator `D₀ + μ + b_L Π_L + i γ₅ y`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, Proposition 3.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace AffineSignedPerm

section Partition

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  (p : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
  {s : Type*} [DecidableEq s] [Fintype s] {w : Fin (n + 2) → ℝ}

/-- **The energies of the blocks of a partition add up to at most the chamber energy**: the
internal energies add up exactly, and each bond of type `n + 1` inside a block is counted once. -/
theorem sum_chamberEnergyOn_fiber_le (hw : 0 ≤ w (Fin.last (n + 1))) {B : Type*} [DecidableEq B]
    (β : X → B) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ e ∈ univ.image β, chamberEnergyOn p u w {x | β x = e} f ≤ chamberEnergy p u w f := by
  rw [chamberEnergy_eq_sum_clusterEnergy_add]
  simp only [chamberEnergyOn, Finset.sum_add_distrib]
  have h1 : ∑ e ∈ univ.image β, ∑ k ∈ ({x | β x = e} : Finset X), ∑ α,
      clusterEnergy w (fun g ↦ f ((k, g), α)) = ∑ k, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α))
      := Finset.sum_fiberwise_of_maps_to (fun x _ ↦ mem_image_of_mem β (mem_univ x)) _
  rw [h1]
  refine add_le_add le_rfl ?_
  set t : (X × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun a ↦ ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2
  have h2 : ∀ e ∈ univ.image β, ∑ a with a.1.1 ∈ ({x | β x = e} : Finset X) ∧
      (chamberNeighbor p a.1 (Fin.last (n + 1))).1 ∈ ({x | β x = e} : Finset X), t a ≤
        ∑ a with β a.1.1 = e, t a := fun e _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ha.1) fun _ _ _ ↦ by positivity
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h2).trans (le_of_eq ?_)) (by linarith)
  exact Finset.sum_fiberwise_of_maps_to (g := fun a ↦ β a.1.1)
    (fun a _ ↦ mem_image_of_mem β (mem_univ _)) t

/-- **The chamber Poincaré inequality on a partition into cubes** (FBM1 (chamber-poincare) on
each `L`-block): if every block of `β` is an embedded cube of side `ℓ`, then at zero field
`‖f - Π_L f‖² ≤ C_P ℓ² (f, 𝓛₀ f)`, `Π_L` the mean over the blocks and the clusters. -/
theorem sum_norm_sub_blockMean_mulVec_sq_le (hw0 : ∀ i, 0 < w i) {B : Type*} [DecidableEq B]
    (β : X → B) {ℓ : ℕ} [NeZero ℓ]
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset X) = photonCube p k₀ ℓ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖f a - (blockMean (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *ᵥ f) a‖ ^ 2 ≤
      (1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
        (internalGap w)⁻¹) * ℓ ^ 2 * chamberEnergy p (fun _ ↦ 1) w f := by
  set CP := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
    (internalGap w)⁻¹
  have hCP : 0 ≤ CP := by
    have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
    have : 0 < min (w (Fin.last (n + 1))) (internalGap w) := lt_min (hw0 _) hlam
    positivity
  -- the mean over a block
  have hmean : ∀ a : (X × SignedPerm (Fin (n + 1))) × s,
      (blockMean (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *ᵥ f) a =
        ((#{x | β x = β a.1.1} : ℕ) : ℂ)⁻¹ *
          ∑ k' ∈ ({x | β x = β a.1.1} : Finset X), clusterMean f (k', a.2) := by
    intro a
    rw [blockMean_one_mulVec]
    have hfil : ({v : X × SignedPerm (Fin (n + 1)) | β v.1 = β a.1.1} : Finset _) =
        ({x | β x = β a.1.1} : Finset X) ×ˢ univ := by
      ext v
      simp
    rw [hfil, card_product, card_univ, sum_product]
    simp only [clusterMean, ← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc]
  simp only [hmean]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := univ.image β)
    (fun x _ ↦ mem_image_of_mem β (mem_univ x))]
  calc ∑ e ∈ univ.image β, ∑ k ∈ ({x | β x = e} : Finset X), ∑ g, ∑ α,
        ‖f ((k, g), α) - ((#{x | β x = β k} : ℕ) : ℂ)⁻¹ *
          ∑ k' ∈ ({x | β x = β k} : Finset X), clusterMean f (k', α)‖ ^ 2
      ≤ ∑ e ∈ univ.image β, CP * ℓ ^ 2 * chamberEnergyOn p (fun _ ↦ 1) w {x | β x = e} f := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        obtain ⟨x, -, rfl⟩ := mem_image.1 he
        obtain ⟨k₀, hinj, hE⟩ := hβ x
        have h := sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube p hw0
          (fun _ ↦ 1) k₀ hinj (fun _ _ _ ↦ rfl) f
        rw [← hE] at h
        refine le_of_eq_of_le ?_ h
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hk
        simp only [hk]
    _ = CP * ℓ ^ 2 * ∑ e ∈ univ.image β, chamberEnergyOn p (fun _ ↦ 1) w {x | β x = e} f := by
        rw [Finset.mul_sum]
    _ ≤ CP * ℓ ^ 2 * chamberEnergy p (fun _ ↦ 1) w f :=
        mul_le_mul_of_nonneg_left (sum_chamberEnergyOn_fiber_le p _ (hw0 _).le β f)
          (by positivity)

end Partition

/-! ### The blocked operator -/

/-- **The real inequality closing the argument**: from `x² ≤ A x y + B y²`, `x ≤ (A + √B) y`. -/
theorem le_add_sqrt_mul_of_sq_le {x y A B : ℝ} (hy : 0 ≤ y) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : x ^ 2 ≤ A * x * y + B * y ^ 2) : x ≤ (A + √B) * y := by
  rcases le_or_gt x ((A + √B) * y) with h' | h'
  · exact h'
  exfalso
  have hsB := Real.sqrt_nonneg B
  have hsq := Real.sq_sqrt hB
  have h1 : √B * y ≤ x := by nlinarith [mul_nonneg hA hy]
  have hx : 0 < x := lt_of_le_of_lt (by positivity) h'
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hsB hy), mul_nonneg hA hx.le,
    mul_lt_mul_of_pos_left h' hx]

/-- **FBM1's penalty coefficients** in lattice units at mesh `a` (FBM1 §1): on the eigenspace
`γ₅ = σ` the fine coefficient `a v₁(σ y)` and the coarse coefficient `a v₂(σ y)`, so that
`∑ c_a Q_a = a (α_y Π₁ + β_y Π_L)` with `b = b_k`, `c = b_L` (`penaltyLight`, `penaltySum`). -/
def blockPenaltyCoeffs (a b c y : ℝ) (x : Bool × Bool) : ℂ :=
  (a : ℂ) * if x.2 then penaltySum b c (if x.1 then y else -y)
    else penaltyLight b (if x.1 then y else -y)

/-- **FBM1's penalty coefficients satisfy the penalty hypotheses**: `|c_x|² ≤ (a b) Re c_x`,
`Re c_{σ, fine} ≥ 0`, `Re c_{σ, coarse} ≥ a b c / (b + c)` (FBM1 L838–852). -/
theorem blockPenaltyCoeffs_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (y : ℝ) :
    (∀ x, ‖blockPenaltyCoeffs a b c y x‖ ^ 2 ≤ a * b * (blockPenaltyCoeffs a b c y x).re) ∧
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b c y (σ, false)).re) ∧
      ∀ σ, a * (b * c / (b + c)) ≤ (blockPenaltyCoeffs a b c y (σ, true)).re := by
  have hL : ∀ t, 0 ≤ (penaltyLight b t).re := fun t ↦ by
    have h := sq_norm_penaltyLight hb t
    nlinarith [sq_nonneg ‖penaltyLight b t‖]
  refine ⟨fun x ↦ ?_, fun σ ↦ ?_, fun σ ↦ ?_⟩
  · simp only [blockPenaltyCoeffs, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, mul_pow,
      Complex.re_ofReal_mul]
    split_ifs
    · nlinarith [sq_norm_penaltySum_le hb hc y, sq_nonneg a,
        mul_le_mul_of_nonneg_left (sq_norm_penaltySum_le hb hc y) (sq_nonneg a)]
    · nlinarith [mul_le_mul_of_nonneg_left (sq_norm_penaltySum_le hb hc (-y)) (sq_nonneg a)]
    · nlinarith [sq_norm_penaltyLight hb y]
    · nlinarith [sq_norm_penaltyLight hb (-y)]
  · simp only [blockPenaltyCoeffs, Bool.false_eq_true, ite_false, Complex.re_ofReal_mul]
    exact mul_nonneg ha (hL _)
  · simp only [blockPenaltyCoeffs, ite_true, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (div_add_le_re_penaltySum hb hc _) ha

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The blocked chamber operator** (FBM1 (intro-penalized-operator), (blocked-zero-operator)):
the chamber Dirac matrix plus the averaging penalty `∑_{σ, c} c_{σ c} Q_{σ c}` on the eigenspaces
`E_σ` of the spin involution `S`, `Q_{σ, fine} = E_σ (Π₁ - Π_L)`, `Q_{σ, coarse} = E_σ Π_L`
(`penaltyPiece`). FBM1's `α_y Π₁ + β_y Π_L` has `c_{σ, fine} = v₁(σ y)`,
`c_{σ, coarse} = v₂(σ y)` (`penaltyLight`, `penaltySum`). -/
def blockedChamberDirac {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDirac p γ w ρ M u + ∑ a, c a • penaltyPiece S P₁ P_L a

omit [Fintype s] in
theorem chamberDirac_add_smul_one {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (M M' : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    chamberDirac p γ w ρ (M + M') u = chamberDirac p γ w ρ M u + (M' : ℂ) • 1 := by
  simp only [chamberDirac, Complex.ofReal_add, add_smul]
  abel

theorem constantLink_zero {X : Type*} :
    constantLink (X := X) (n := n) 0 = fun _ ↦ 1 := by
  funext b
  simp [constantLink]

/-- **The chamber Poincaré constant** `C_P = 1/(8 c_*) + 1/λ_int`,
`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))` (FBM1 (chamber-poincare)). -/
def chamberPoincareConst (w : Fin (n + 2) → ℝ) : ℝ :=
  1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) + (internalGap w)⁻¹

omit [DecidableEq s] [Fintype s] in
theorem chamberPoincareConst_nonneg (hw0 : ∀ i, 0 < w i) : 0 ≤ chamberPoincareConst w := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have : 0 < min (w (Fin.last (n + 1))) (internalGap w) := lt_min (hw0 _) hlam
  unfold chamberPoincareConst
  positivity

/-- **The constant of the blocked inverse bound**, `A + √B` with
`A = κ⁻¹ + 2 C_P ℓ² (√m + √b)² / c_b` and `B = 2 C_P ℓ² / c_b` (FBM1's `L C_I` in lattice
units). -/
def blockedInverseConst (w : Fin (n + 2) → ℝ) (ℓ m b κ cb : ℝ) : ℝ :=
  κ⁻¹ + 2 * (chamberPoincareConst w * ℓ ^ 2) * (√m + √b) ^ 2 / cb +
    √(2 * (chamberPoincareConst w * ℓ ^ 2) / cb)

/-- **FBM1 Proposition 3.1, the `L²` bound** (`prop:zero-blocked-inverse`): on the torus
`X = (ℤ/N)^(n+1)` at zero connection, with lattice mass `m ≥ 0`, `L`-blocks the embedded cubes
of side `ℓ` of a partition `β` (`Π_L` their mean), a fine mean `Π₁ ≥ Π_L`, a spin involution `Γ`
(`S = 1 ⊗ Γ`) and penalty coefficients with `|c_a|² ≤ b Re c_a`, `Re c_{σ,fine} ≥ 0`,
`Re c_{σ,coarse} ≥ κ > 0`, the blocked operator is invertible and
`‖F⁻¹‖ ≤ A + √B`, `A = κ⁻¹ + 2 C_P ℓ² (√m + √b)² / c_b`, `B = 2 C_P ℓ² / c_b`, with
`C_P = 1/(8 c_*) + 1/λ_int` and `c_b > 0` the free coercivity constant, independent of `N`,
the block index type, the blocks, `m` and the penalty. -/
theorem exists_isUnit_and_l2_opNorm_inv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ cb > 0, ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ],
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ P₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      P₁.IsHermitian → P₁ * P₁ = P₁ →
      blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 * P₁ =
        blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 →
      (1 ⊗ₖ Γ) * P₁ = P₁ * (1 ⊗ₖ Γ) →
      ∀ (c : Bool × Bool → ℂ) (b κ : ℝ), 0 ≤ b → 0 < κ → (∀ a, ‖c a‖ ^ 2 ≤ b * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      (∀ f, √(∑ a, ‖f a‖ ^ 2) ≤ blockedInverseConst w ℓ m b κ cb *
        √(∑ a, ‖(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ) P₁
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) c
            *ᵥ f) a‖ ^ 2)) ∧
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ) P₁
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) c) ∧
        ‖(blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ) P₁
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) c)⁻¹‖
          ≤ blockedInverseConst w ℓ m b κ cb := by
  obtain ⟨cb, hcb, hcoer⟩ :=
    exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq hγ hγγ hw hρ hw0
  refine ⟨cb, hcb, fun {B} _ N _ p hp β ℓ _ hβ Γ hΓ hΓΓ P₁ hP₁ hP₁₁ hL₁ hS₁ c b κ hb hκ hdisk hfine
    hcoarse m hm ↦ ?_⟩
  set PL := blockMean (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
    β v.1) 1
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ
  set CP := chamberPoincareConst w
  have hCP : 0 ≤ CP := chamberPoincareConst_nonneg w hw0
  set D₀ := chamberDirac p γ w ρ (0 + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
  set Pen := ∑ a, c a • penaltyPiece S P₁ PL a
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) S P₁ PL c
  have hF : F = D₀ + (m : ℂ) • 1 + Pen := by
    simp only [F, blockedChamberDirac, D₀, Pen, ← chamberDirac_add_smul_one]
    congr 2
    ring
  -- the structure of the means
  have hS : S.IsHermitian := by
    simp only [S, IsHermitian, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
  have hSS : S * S = 1 := by
    simp only [S, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  have hL : PL.IsHermitian := isHermitian_blockMean _ _
  have hLL : PL * PL = PL := blockMean_mul_self _ _
  have hSL : S * PL = PL * S := kronecker_one_mul_blockMean _ _ Γ
  -- the bound on vectors
  set N2 : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) → ℝ :=
    fun v ↦ ∑ a, ‖v a‖ ^ 2
  have hN2 : ∀ v, 0 ≤ N2 v := fun v ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hN2re : ∀ v, N2 v = (star v ⬝ᵥ v).re := fun v ↦
    (re_star_dotProduct_self v).symm.trans RCLike.re_to_complex
  have hN2re' : ∀ v, N2 v = RCLike.re (star v ⬝ᵥ v) := fun v ↦
    (re_star_dotProduct_self v).symm
  set A := κ⁻¹ + 2 * (CP * ℓ ^ 2) * (√m + √b) ^ 2 / cb
  set Bc := 2 * (CP * ℓ ^ 2) / cb
  have hK : blockedInverseConst w ℓ m b κ cb = A + √Bc := rfl
  have hCPl : 0 ≤ CP * ℓ ^ 2 := mul_nonneg hCP (sq_nonneg _)
  have hA0 : 0 ≤ A := add_nonneg (inv_nonneg.2 hκ.le)
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hCPl) (sq_nonneg _)) hcb.le)
  have hB0 : 0 ≤ Bc := div_nonneg (mul_nonneg zero_le_two hCPl) hcb.le
  have hbound : ∀ f, √(N2 f) ≤ (A + √Bc) * √(N2 (F *ᵥ f)) := by
    intro f
    set Ff := F *ᵥ f
    set Xr := (star f ⬝ᵥ Ff).re
    set E := chamberEnergy p (fun _ ↦ 1) w f
    set Rp := (star f ⬝ᵥ (Pen *ᵥ f)).re
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw0 i])
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    obtain ⟨hpen1, hpen2⟩ := penalty_estimates hS hSS hP₁ hP₁₁ hL hLL hL₁ hS₁ hSL c hdisk hfine
      hcoarse f
    replace hpen1 : N2 (Pen *ᵥ f) ≤ b * Rp := hpen1
    replace hpen2 : κ * N2 (PL *ᵥ f) ≤ Rp := hpen2
    have hRp : 0 ≤ Rp := (mul_nonneg hκ.le (hN2 (PL *ᵥ f))).trans hpen2
    have hFf : Ff = D₀ *ᵥ f + (m : ℂ) • f + Pen *ᵥ f := by
      simp only [Ff, hF, add_mulVec, smul_mulVec, one_mulVec]
    have hD₀re : (star f ⬝ᵥ (D₀ *ᵥ f)).re = ρ / 2 * E := by
      rw [re_star_dotProduct_chamberDirac_mulVec p (fun _ ↦ 1) hγ w ρ]
      ring
    have hmre : (star f ⬝ᵥ ((m : ℂ) • f)).re = m * N2 f := by
      rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hN2re]
    have hXr : Xr = ρ / 2 * E + m * N2 f + Rp := by
      simp only [Xr, hFf, dotProduct_add, Complex.add_re, hD₀re, hmre, Rp]
    -- Cauchy–Schwarz
    have hCS : Xr ≤ √(N2 f) * √(N2 Ff) := by
      rw [hN2re', hN2re']
      exact (Complex.re_le_norm _).trans (norm_star_dotProduct_le f Ff)
    -- Pythagoras for `Π_L`
    have hpyth : N2 f = N2 (PL *ᵥ f) + ∑ a, ‖f a - (PL *ᵥ f) a‖ ^ 2 := by
      set Q : Bool → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
        fun b ↦ if b then PL else 1 - PL
      have hQ : ∀ a, (Q a).IsHermitian := fun a ↦ by
        cases a
        · exact isHermitian_one.sub hL
        · exact hL
      have hQQ : ∀ a b, Q a * Q b = if a = b then Q a else 0 := fun a b ↦ by
        cases a <;> cases b <;> simp [Q, Matrix.sub_mul, Matrix.mul_sub, hLL]
      have h := sum_norm_sum_smul_mulVec_sq hQ hQQ (fun _ ↦ (1 : ℂ)) f
      have h1 : ∑ a, (1 : ℂ) • Q a = 1 := by
        simp [Q]
      rw [h1, one_mulVec] at h
      simp only [norm_one, one_pow, one_mul, Fintype.sum_bool] at h
      simp only [N2]
      rw [h]
      simp only [Q, ite_true, Bool.false_eq_true, ite_false, sub_mulVec, one_mulVec,
        Pi.sub_apply]
    have hpoin : ∑ a, ‖f a - (PL *ᵥ f) a‖ ^ 2 ≤ CP * ℓ ^ 2 * E :=
      sum_norm_sub_blockMean_mulVec_sq_le p hw0 β hβ f
    have hcoer' := hcoer 0 le_rfl N p hp 0 f
    rw [constantLink_zero] at hcoer'
    replace hcoer' : cb * E ≤ N2 (D₀ *ᵥ f) := hcoer'
    -- the triangle inequality for `D₀ f = F f - m f - Pen f`
    set K := √m + √b
    have hD₀ : √(N2 (D₀ *ᵥ f)) ≤ √(N2 Ff) + K * √Xr := by
      have hsplit : D₀ *ᵥ f = Ff + (-((m : ℂ) • f) + -(Pen *ᵥ f)) := by
        rw [hFf]
        abel
      have hneg : ∀ v : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ),
          N2 (-v) = N2 v := fun v ↦ by simp [N2]
      have hm : √(N2 ((m : ℂ) • f)) ≤ √m * √Xr := by
        rw [← Real.sqrt_mul hm]
        refine Real.sqrt_le_sqrt ?_
        have : N2 ((m : ℂ) • f) = m ^ 2 * N2 f := by
          simp only [N2, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hm, mul_pow, ← Finset.mul_sum]
        rw [this]
        nlinarith [hN2 f, mul_nonneg (by positivity : 0 ≤ ρ / 2) hE0]
      have hp : √(N2 (Pen *ᵥ f)) ≤ √b * √Xr := by
        rw [← Real.sqrt_mul hb]
        refine Real.sqrt_le_sqrt (hpen1.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hb
        rw [hXr]
        nlinarith [hN2 f, mul_nonneg (by positivity : 0 ≤ ρ / 2) hE0]
      have t1 := sqrt_re_star_dotProduct_add_le Ff (-((m : ℂ) • f) + -(Pen *ᵥ f))
      have t2 := sqrt_re_star_dotProduct_add_le (-((m : ℂ) • f)) (-(Pen *ᵥ f))
      rw [← hN2re', ← hN2re', ← hN2re', ← hsplit] at t1
      rw [← hN2re', ← hN2re', ← hN2re', hneg, hneg] at t2
      calc √(N2 (D₀ *ᵥ f)) ≤ √(N2 Ff) + √(N2 (-((m : ℂ) • f) + -(Pen *ᵥ f))) := t1
        _ ≤ √(N2 Ff) + (√m * √Xr + √b * √Xr) := by linarith
        _ = √(N2 Ff) + K * √Xr := by ring
    -- assemble
    have hXr0 : 0 ≤ Xr := by
      rw [hXr]
      nlinarith [hN2 f, mul_nonneg (by positivity : 0 ≤ ρ / 2) hE0]
    have hy := Real.sqrt_nonneg (N2 Ff)
    have hd2 : N2 (D₀ *ᵥ f) ≤ 2 * N2 Ff + 2 * K ^ 2 * Xr := by
      have h0 := Real.sqrt_nonneg (N2 (D₀ *ᵥ f))
      have hsq := pow_le_pow_left₀ h0 hD₀ 2
      rw [Real.sq_sqrt (hN2 _)] at hsq
      nlinarith [Real.sq_sqrt (hN2 Ff), Real.sq_sqrt hXr0,
        sq_nonneg (√(N2 Ff) - K * √Xr)]
    have hEle : E ≤ (2 * N2 Ff + 2 * K ^ 2 * Xr) / cb := by
      rw [le_div_iff₀ hcb]
      linarith
    have hmain : N2 f ≤ A * √(N2 f) * √(N2 Ff) + Bc * √(N2 Ff) ^ 2 := by
      rw [Real.sq_sqrt (hN2 _)]
      have hPL : N2 (PL *ᵥ f) ≤ κ⁻¹ * Xr := by
        rw [le_inv_mul_iff₀ hκ]
        linarith [hXr, mul_nonneg (div_nonneg hρ.le zero_le_two) hE0, mul_nonneg hm (hN2 f)]
      have hA : A * Xr ≤ A * (√(N2 f) * √(N2 Ff)) := mul_le_mul_of_nonneg_left hCS hA0
      have hCE : CP * ℓ ^ 2 * E ≤ CP * ℓ ^ 2 * ((2 * N2 Ff + 2 * K ^ 2 * Xr) / cb) :=
        mul_le_mul_of_nonneg_left hEle hCPl
      have hexp : CP * ℓ ^ 2 * ((2 * N2 Ff + 2 * K ^ 2 * Xr) / cb) + κ⁻¹ * Xr =
          A * Xr + Bc * N2 Ff := by
        simp only [A, Bc]
        field_simp
        ring
      calc N2 f = N2 (PL *ᵥ f) + ∑ a, ‖f a - (PL *ᵥ f) a‖ ^ 2 := hpyth
        _ ≤ κ⁻¹ * Xr + CP * ℓ ^ 2 * E := add_le_add hPL hpoin
        _ ≤ A * Xr + Bc * N2 Ff := by linarith
        _ ≤ A * √(N2 f) * √(N2 Ff) + Bc * N2 Ff := by rw [mul_assoc]; linarith
    exact le_add_sqrt_mul_of_sq_le (x := √(N2 f)) (y := √(N2 Ff)) hy hA0 hB0 (by
      rw [Real.sq_sqrt (hN2 _)]
      exact hmain)
  have hinj : Function.Injective (F *ᵥ ·) := by
    intro f g hfg
    have h0 : F *ᵥ (f - g) = 0 := by
      simp only at hfg
      rw [mulVec_sub, hfg, sub_self]
    have h := hbound (f - g)
    rw [h0] at h
    simp only [N2, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at h
    have h' : N2 (f - g) = 0 := by
      have := Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
      exact le_antisymm this (hN2 _)
    have : ∀ a, (f - g) a = 0 := fun a ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by positivity).1 h' a (mem_univ a)
      simpa using this
    funext a
    exact sub_eq_zero.1 (this a)
  have hunit : IsUnit F := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨fun f ↦ hK ▸ hbound f, hunit, hK ▸ l2_opNorm_le_of_sum_norm_mulVec_sq_le
    (add_nonneg hA0 (Real.sqrt_nonneg _)) fun v ↦ ?_⟩
  have hFv : F *ᵥ (F⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv F ((isUnit_iff_isUnit_det F).1 hunit), one_mulVec]
  have h := hbound (F⁻¹ *ᵥ v)
  rw [hFv] at h
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (hN2 _), mul_pow, Real.sq_sqrt (hN2 _)] at h2

end AffineSignedPerm
