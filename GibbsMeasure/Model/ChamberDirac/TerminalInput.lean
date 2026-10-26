/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedParametrix
public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion

/-!
# The terminal inputs from the blocked chamber inverse

[TP1] (interacting-terminal-input) for the terminal maps of the chamber Dirac matrix: with one
penalty coefficient `b` the blocked chamber operator of FBM1 is the terminal fine operator
`F = R + b Q♯ Q` of the chamber Dirac matrix `R`, the block average `Q` (`blockAverage`) and its
reverse `Q♯` (`blockLift`) (`blockedChamberDirac_const_eq_terminalFineMaps`: the four spin and
level pieces of the penalty add up to the unit-block mean, `sum_smul_penaltyPiece_const`). The
walk expansion of FBM1 Proposition 3.3 (`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac`)
then gives the exponential block decay of the terminal propagator `S = F⁻¹` and of the blocked
field `H = b S Q♯` (`exists_blockMajorant_terminalPropagatorMaps_le`):

  `|S|(y, y') ≤ C' e^{-ϑ d_Y(y, y')}`,  `|H|(y, y') ≤ b C' e^{-ϑ d_Y(y, y')}`,

for every distance `d_Y` of the unit blocks with `ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D` (for the
blocks of side `ℓ₁` of a torus, `D = d (ℓ₁ - 1)`: `LatticeGauge.mul_torusDist_torusBlockIndex_le`),
`C' = 2^(n+3) C ℓ₁ e^{ϑ D / ℓ₁}`, uniformly in the torus, the mesh `1/ℓ₁`, the mass and the link
fields that are locally within `δ` of a pure gauge. In lattice units `S` carries the factor `ℓ₁`
of the mesh and `b = b_phys / ℓ₁`, so `H` is the physical blocked field. The block maps have
majorants `|Q|, |Q♯| ≤ 1` on the diagonal (`blockMajorant_blockAverage_le`,
`blockMajorant_blockLift_le`), and a block mean has majorant the uniform average over its block
(`blockMajorant_blockMean_le`), with row and column sums one (`sum_ite_card_inv_eq_one`,
`sum_ite_card_inv_eq_one'`).

FBM1 Proposition 4.3 (`prop:coarse-local-family-bounds`) at real connections rests on two
compressions: `|Q O Q♯| ≤ |O|` blockwise (`blockMajorant_blockAverage_mul_mul_blockLift_le`,
FBM1 (block-compression-bound)), which with the polymer propagators
(`AffineSignedPerm.exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`) and
`Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le` bounds the coarse polymers
`M(X) = b² Q S(X) Q♯`, and `∑_e |(O Q♯)(a, e)| ≤ ∑_{a'} |O(a, a')|`
(`sum_norm_mul_blockLift_apply_le`), which bounds `H(s) = b S(s) Q♯` in the `ℓ^∞` operator norm.
The coarse covariance `Γ(s)` and the Hölder bound of `H(s)` are in
`Model/ChamberDirac/CoarseFamilies`.

The bounds on the derivatives of `R`, `Q`, `Q♯` in a complex direction, the other inputs of
`ChamberDirac.blockMajorant_deriv_terminalCoarseMaps_le`, are in
`Model/ChamberDirac/TerminalLocal`; the Hölder part of (interacting-terminal-input) away from
zero field is not proved here.

## References

* [TP1] *Terminal measure and pressure*, §6, (interacting-terminal-input).
* FBM1: *Chamber fermion locality and local integration*, Proposition 3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm
open scoped Kronecker NNReal

namespace ChamberDirac

/-! ### The penalty with one coefficient -/

section Penalty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One penalty coefficient**: `∑_{σ, c} b Q_{σ c} = b P₁`. -/
theorem sum_smul_penaltyPiece_const (S P₁ P_L : Matrix ι ι ℂ) (c : ℂ) :
    ∑ a, c • penaltyPiece S P₁ P_L a = c • P₁ := by
  simp only [penaltyPiece, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul]
  module

end Penalty

/-! ### The block maps -/

section BlockMaps

variable {V B s : Type*} [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq s] [Fintype s]
  (β : V → B) (φ : V → Circle)

/-- **The reverse average has block majorant at most one on the diagonal.** -/
theorem blockMajorant_blockLift_le (y y' : B) :
    blockMajorant (fun a : V × s ↦ β a.1) Prod.fst (blockLift (s := s) β φ) y y' ≤
      if y = y' then 1 else 0 := by
  refine blockMajorant_le (by split_ifs <;> norm_num) fun a ha ↦ ?_
  have h : ∀ b : B × s, ‖blockLift (s := s) β φ a b‖ = if b = (β a.1, a.2) then 1 else 0 :=
    fun b ↦ by
      rw [blockLift_apply]
      by_cases hb : b = (β a.1, a.2)
      · subst hb
        simp
      · rw [ite_eq_right hb, ite_eq_right (fun h ↦ hb (Prod.ext h.1.symm h.2.symm)), norm_zero]
  simp only [h]
  rw [sum_ite_eq']
  split_ifs with h1 h2 h2 <;> simp_all

/-- **The block average has block majorant at most one on the diagonal.** -/
theorem blockMajorant_blockAverage_le (y y' : B) :
    blockMajorant Prod.fst (fun b : V × s ↦ β b.1) (blockAverage (s := s) β φ) y y' ≤
      if y = y' then 1 else 0 := by
  refine blockMajorant_le (by split_ifs <;> norm_num) fun a ha ↦ ?_
  have h : ∀ b : V × s, ‖blockAverage (s := s) β φ a b‖ =
      if β b.1 = a.1 ∧ b.2 = a.2 then ((#{v | β v = a.1} : ℕ) : ℝ)⁻¹ else 0 := fun b ↦ by
    rw [blockAverage_apply]
    split_ifs
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_inv, Complex.norm_natCast]
    · exact norm_zero
  simp only [h]
  by_cases hy : y = y'
  · subst hy
    rw [ite_eq_left rfl, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      filter_filter]
    have hc : #{b : V × s | β b.1 = y ∧ β b.1 = a.1 ∧ b.2 = a.2} = #{v | β v = a.1} := by
      rw [← card_filter_fst β a.1 a.2]
      congr 1
      ext b
      simp only [mem_filter, mem_univ, true_and, ← ha]
      tauto
    rw [hc]
    rcases Nat.eq_zero_or_pos #{v | β v = a.1} with h0 | h0
    · simp [h0]
    · rw [mul_inv_cancel₀ (by exact_mod_cast h0.ne')]
  · rw [ite_eq_right hy]
    refine le_of_eq (sum_eq_zero fun b hb ↦ ite_eq_right fun h' ↦ hy ?_)
    rw [← ha, ← h'.1, (mem_filter.1 hb).2]


/-- **Block compression** (FBM1 (block-compression-bound) at real connections): the compression
`Q O Q♯` of a fine operator to the unit blocks has block majorant at most that of `O`. -/
theorem blockMajorant_blockAverage_mul_mul_blockLift_le (O : Matrix (V × s) (V × s) ℂ) (z z' : B) :
    blockMajorant Prod.fst Prod.fst (blockAverage (s := s) β φ * O * blockLift β φ) z z' ≤
      blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O z z' := by
  calc blockMajorant Prod.fst Prod.fst (blockAverage (s := s) β φ * O * blockLift β φ) z z'
      ≤ ∑ y', blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverage (s := s) β φ * O) z y' *
          blockMajorant (fun a : V × s ↦ β a.1) Prod.fst (blockLift (s := s) β φ) y' z' :=
        blockMajorant_mul_le _ _ _ _ _ z z'
    _ ≤ ∑ y', blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverage (s := s) β φ * O) z y' *
          (if y' = z' then 1 else 0) :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (blockMajorant_blockLift_le β φ y' z')
          (blockMajorant_nonneg _ _ _ _ _)
    _ = blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverage (s := s) β φ * O) z z' := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ ≤ ∑ y, blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverage (s := s) β φ) z y *
          blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O y z' :=
        blockMajorant_mul_le _ _ _ _ _ z z'
    _ ≤ ∑ y, (if z = y then 1 else 0) *
          blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O y z' :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (blockMajorant_blockAverage_le β φ z y)
          (blockMajorant_nonneg _ _ _ _ _)
    _ = _ := by simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- **The rows of `O Q♯` are summed by the rows of `O`**: `∑_e ‖(O Q♯)(a, e)‖ ≤ ∑_{a'} ‖O(a, a')‖`
(the reverse average extends a coarse spinor constantly on the blocks, with unimodular phases); so
`‖b S Q♯‖_{∞ → ∞} ≤ b ‖S‖_{∞ → ∞}` (FBM1 (weakened-H-bound) at real connections). -/
theorem sum_norm_mul_blockLift_apply_le {m : Type*} (O : Matrix m (V × s) ℂ) (a : m) :
    ∑ e, ‖(O * blockLift (s := s) β φ) a e‖ ≤ ∑ a', ‖O a a'‖ := by
  calc ∑ e, ‖(O * blockLift (s := s) β φ) a e‖
      ≤ ∑ e, ∑ a', ‖O a a'‖ * ‖blockLift (s := s) β φ a' e‖ :=
        sum_le_sum fun e _ ↦ by
          rw [mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun a' _ ↦ norm_mul_le _ _)
    _ = ∑ a', ‖O a a'‖ * ∑ e, ‖blockLift (s := s) β φ a' e‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun a' _ ↦ by rw [mul_sum]
    _ ≤ ∑ a', ‖O a a'‖ * 1 := sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (by
        have h := sum_norm_le_blockMajorant (fun c : V × s ↦ β c.1) (Prod.fst : B × s → B)
          (blockLift (s := s) β φ) (a := a') rfl (β a'.1)
        have h2 := blockMajorant_blockLift_le (s := s) β φ (β a'.1) (β a'.1)
        rw [ite_eq_left rfl] at h2
        calc ∑ e, ‖blockLift (s := s) β φ a' e‖
            = ∑ e ∈ univ.filter (fun e : B × s ↦ e.1 = β a'.1), ‖blockLift (s := s) β φ a' e‖ := by
              refine (sum_subset (filter_subset _ _) fun e _ he ↦ ?_).symm
              rw [blockLift_apply, ite_eq_right fun h ↦ he (mem_filter.2 ⟨mem_univ _, h.1.symm⟩),
                norm_zero]
          _ ≤ 1 := h.trans h2) (norm_nonneg _)
    _ = ∑ a', ‖O a a'‖ := by simp

omit [Fintype B] in
/-- **The block mean has block majorant the uniform average over the block**:
`|Π|(y, y') ≤ |E|⁻¹ 1[β y = β y']`, `E = β⁻¹(β y)`. -/
theorem blockMajorant_blockMean_le [DecidableEq V] (y y' : V) :
    blockMajorant Prod.fst Prod.fst (blockMean (s := s) β φ) y y' ≤
      if β y = β y' then ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ else 0 := by
  refine blockMajorant_le (by split_ifs <;> positivity) fun a ha ↦ ?_
  have h : ∀ b : V × s, ‖blockMean (s := s) β φ a b‖ =
      if β a.1 = β b.1 ∧ a.2 = b.2 then ((#{v | β v = β a.1} : ℕ) : ℝ)⁻¹ else 0 := fun b ↦ by
    rw [blockMean_apply]
    split_ifs
    · rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul,
        one_mul, norm_inv, Complex.norm_natCast]
    · exact norm_zero
  simp only [h]
  rw [Finset.sum_eq_single (y', a.2) (fun b hb hne ↦ ite_eq_right fun h' ↦ hne (Prod.ext
    (mem_filter.1 hb).2 h'.2.symm)) (fun h' ↦ by simp at h'), ha]
  simp only [and_true]
  rfl

omit [Fintype B] [DecidableEq s] [Fintype s] in
/-- The uniform averages over the blocks have row sums one. -/
theorem sum_ite_card_inv_eq_one (y : V) :
    ∑ y', (if β y = β y' then ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e : #{y' | β y = β y'} = #{v | β v = β y} := by
    congr 1
    ext v
    simp [eq_comm]
  rw [e, mul_inv_cancel₀ (by exact_mod_cast (card_filter_pos β y).ne')]

omit [Fintype B] [DecidableEq s] [Fintype s] in
/-- The uniform averages over the blocks have column sums one. -/
theorem sum_ite_card_inv_eq_one' (y' : V) :
    ∑ y, (if β y = β y' then ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun y hy ↦ by rw [(mem_filter.1 hy).2],
    Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast (card_filter_pos β y').ne')]

end BlockMaps

/-! ### The blocked chamber operator as a terminal fine operator -/

section Blocked

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **With one penalty coefficient the blocked chamber operator is a terminal fine operator**:
`F(u, Π₁, Π_L; b) = D + b Q♯ Q`, `Q` the block average of the unit blocks and `Q♯` its reverse. -/
theorem blockedChamberDirac_const_eq_terminalFineMaps {X B₁ : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] [DecidableEq B₁] [Fintype B₁] (p : (Fin (n + 1) → ℤ) →+ X)
    (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (S P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (β₁ : X → B₁) (φ : X × SignedPerm (Fin (n + 1)) → Circle) (b : ℝ) :
    blockedChamberDirac γ w ρ p M u S (blockMean (fun v ↦ β₁ v.1) φ) P_L (fun _ ↦ (b : ℂ)) =
      terminalFineMaps (chamberDirac p γ w ρ M u) (blockAverage (s := s) (fun v ↦ β₁ v.1) φ)
        (blockLift (fun v ↦ β₁ v.1) φ) b := by
  rw [blockedChamberDirac, sum_smul_penaltyPiece_const, terminalFineMaps,
    blockLift_mul_blockAverage]

/-- **[TP1] (interacting-terminal-input), the decay part**: in the setting of the walk expansion
`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac` with one penalty coefficient
`κ/ℓ₁ ≤ b' ≤ b/ℓ₁`, the terminal fine operator `F = D + b' Q♯ Q` of the chamber Dirac matrix and
the unit-block maps is invertible, and for every distance `d_Y` of the unit blocks with
`ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D'` the propagator and the blocked field decay:
`|S|(y, y') ≤ 2^(n+3) C ℓ₁ e^{ϑ D'/ℓ₁} e^{-ϑ d_Y(y, y')}` and
`|H|(y, y') ≤ b' 2^(n+3) C ℓ₁ e^{ϑ D'/ℓ₁} e^{-ϑ d_Y(y, y')}`.
All constants are chosen before the block index types, uniformly over the torus sizes. -/
theorem exists_blockMajorant_terminalPropagatorMaps_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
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
      ∀ b' : ℝ, κ / ℓ₁ ≤ b' → b' ≤ b / ℓ₁ →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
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
      ∀ (dY : B₁ → B₁ → ℝ) (D' : ℝ), (∀ x x', ℓ₁ * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D') →
      IsUnit (terminalFineMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
          (blockAverage (s := s) (fun v ↦ β₁ v.1) φ₁') (blockLift (fun v ↦ β₁ v.1) φ₁') b').det ∧
      (∀ y y', blockMajorant (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          β₁ a.1.1) (fun a ↦ β₁ a.1.1)
          (terminalPropagatorMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
            (blockAverage (s := s) (fun v ↦ β₁ v.1) φ₁') (blockLift (fun v ↦ β₁ v.1) φ₁') b')
          y y' ≤
        2 ^ (n + 3) * (C * ℓ₁) * Real.exp (ϑ / ℓ₁ * D') * Real.exp (-(ϑ * dY y y'))) ∧
      (∀ y y', blockMajorant (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          β₁ a.1.1) Prod.fst
          (terminalFieldMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
            (blockAverage (s := s) (fun v ↦ β₁ v.1) φ₁') (blockLift (fun v ↦ β₁ v.1) φ₁') b')
          y y' ≤
        b' * (2 ^ (n + 3) * (C * ℓ₁) * Real.exp (ϑ / ℓ₁ * D')) * Real.exp (-(ϑ * dY y y'))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hwalk⟩ :=
    exists_isUnit_and_hasSum_walkProd_blockedChamberDirac γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ b' hb'κ hb'b m hm0 hm1 sc K _ hNK hK hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall dY D' hd ↦
    ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hb'0 : 0 ≤ b' := (div_nonneg hκ.le hℓ₁0.le).trans hb'κ
  have hc : ∀ a : Bool × Bool, ‖(b' : ℂ)‖ ^ 2 ≤ b / ℓ₁ * ((b' : ℂ)).re := fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re, sq]
    exact mul_le_mul_of_nonneg_right hb'b hb'0
  obtain ⟨hunit, -, hnorm⟩ := hwalk N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ
    (fun _ ↦ (b' : ℂ)) hc (fun _ ↦ by simpa using hb'0) (fun _ ↦ by simpa using hb'κ) m hm0 hm1
    sc K hNK hK hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  rw [blockedChamberDirac_const_eq_terminalFineMaps] at hunit hnorm
  set F := terminalFineMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
    (blockAverage (s := s) (fun v ↦ β₁ v.1) φ₁') (blockLift (fun v ↦ β₁ v.1) φ₁') b' with hF
  have hS : terminalPropagatorMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
      (blockAverage (s := s) (fun v ↦ β₁ v.1) φ₁') (blockLift (fun v ↦ β₁ v.1) φ₁') b' =
        Ring.inverse F := by
    rw [terminalPropagatorMaps, ← hF, Matrix.nonsing_inv_eq_ringInverse]
  have hαℓ : ϑ / ℓ₁ * ℓ₁ = ϑ := by field_simp
  have hSdecay : ∀ y y', blockMajorant
      (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a ↦ β₁ a.1.1) (Ring.inverse F) y y' ≤
        2 ^ (n + 3) * (C * ℓ₁) * Real.exp (ϑ / ℓ₁ * D') * Real.exp (-(ϑ * dY y y')) :=
    fun y y' ↦ by
      have h := blockMajorant_le_of_weightedRowNorm_expWeight_le
        (p := fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
        (q := fun a ↦ β₁ a.1.1) (div_nonneg hϑ.le hℓ₁0.le) (ℓ := (ℓ₁ : ℝ)) (D := D')
        (dY := dY) (fun a b ↦ hd a.1.1 b.1.1) hnorm y y'
      rwa [hαℓ] at h
  refine ⟨(Matrix.isUnit_iff_isUnit_det F).1 hunit, fun y y' ↦ by rw [hS]; exact hSdecay y y',
    fun y y' ↦ ?_⟩
  rw [terminalFieldMaps, hS]
  calc blockMajorant _ Prod.fst ((b' : ℂ) • (Ring.inverse F * blockLift (fun v ↦ β₁ v.1) φ₁'))
        y y'
      ≤ ‖(b' : ℂ)‖ * ∑ y'', blockMajorant
          (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
          (fun a ↦ β₁ a.1.1) (Ring.inverse F) y y'' *
          blockMajorant (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            β₁ a.1.1) Prod.fst (blockLift (s := s) (fun v ↦ β₁ v.1) φ₁') y'' y' :=
        (blockMajorant_smul_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
          (blockMajorant_mul_le _ _ _ _ _ _ _) (norm_nonneg _))
    _ ≤ b' * ∑ y'', blockMajorant
          (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
          (fun a ↦ β₁ a.1.1) (Ring.inverse F) y y'' * (if y'' = y' then 1 else 0) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb'0]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun y'' _ ↦ mul_le_mul_of_nonneg_left
          (blockMajorant_blockLift_le (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) φ₁' y'' y') (blockMajorant_nonneg _ _ _ _ _)) hb'0
    _ = b' * blockMajorant
          (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
          (fun a ↦ β₁ a.1.1) (Ring.inverse F) y y' := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hSdecay y y') hb'0

end Blocked

end ChamberDirac
