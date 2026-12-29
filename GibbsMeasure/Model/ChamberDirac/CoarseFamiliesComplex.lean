/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbationLeft
public import GibbsMeasure.Model.ChamberDirac.CoarseFamilies
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.ChamberDirac.TerminalLocal

/-!
# The localized coarse families at complex connections

FBM1 Proposition 4.3 (`prop:coarse-local-family-bounds`) off the real connections. At a complex
connection the averaging phases `φ_A(z, c)` of the block maps `𝒬_k(A)`, `𝒬♯_k(A)` and of the
`L`-block mean `P_L(A)` are complex, with moduli `|φ_A^{±1}| ≤ e^{3 𝔦(A)/2}` (FBM1
eq:coarse-phase-bounds; `AffineSignedPerm.norm_expPhaseC_nestedPhaseMap_le` for the nested
phases), and the polymer propagators are those of the blocked operator at the complex link field,
built by the walk expansions of a perturbation `F'` of the real blocked operator
(`perturbedPolymerKernel`, `perturbedPolymerKernelLeft`, `perturbedPolymerKernelSym`).

## Main results

* Complex block maps (with `blockMajorant_blockLiftUnits_le` and
  `blockMajorant_blockAverageUnits_le` of `Model/ChamberDirac/TerminalLocal`:
  `blockMajorant_blockAverageUnits_mul_mul_blockLiftUnits_le`,
  `sum_norm_mul_blockLiftUnits_apply_le`, `blockMajorant_blockMeanUnits_le`): with
  `|ψ| ≤ c₀`, `|ψ⁻¹| ≤ c₁` the compression `Q O Q♯` has block majorant at most `c₀ c₁` times
  that of `O` (FBM1 eq:block-compression-bound, `c₀ c₁ = e^{3 𝔦(A)} ≤ e`), and the rows of
  `O Q♯` at most `c₁` times those of `O`.
* `blockMajorant_coarsePenaltyInverse_zero_units_le`: `𝓑_{k,0}` of a complex block mean is local
  to the blocks, with row and column majorant sums at most `(1 + c₀ c₁)/b`.
* `exists_coarseFamiliesC_le` (FBM1 Proposition 4.3 at complex connections): for a perturbation
  `F'` of the blocked operator within `v` (sup range `L ℓ₁`, FBM1's margin `4 L ℓ₁ < s`),
  parameters `|t_□| ≤ r` and complex phases:
  - the weakened field `H(t) = b S'(t) 𝒬♯` has `‖H(t)‖_{∞→∞} ≤ |b| c₁ 2^(n+4) r^{K_c} C ℓ₁`
    (weakened-H-bound);
  - the weakened coarse covariance `Γ(t) = 𝓑 + a b² 𝓑 𝒬 S'^{sy}(t) 𝒬♯ 𝓑` decays,
    `|Γ(t)|(z, z') ≤ ((1 + cL)/b e^{ϑ R} + |a| (1 + cL)² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁ e^{ϑ D/ℓ₁}
    e^{2ϑ R}) e^{-ϑ d_Y(z, z')}` (weakened-Gamma-bound), `cL` the phase product of `P_L`;
  - the coarse polymers `M(X) = b² 𝒬 S'^{sy}(X) 𝒬♯` decay,
    `|M(X)|(z, z') ≤ b² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁} e^{-ϑ d_Y(z, z')}`.
  At `t = 1` the weakened families are the exact operators: `∑_X S'(X) = ∑_X S'^{sy}(X) = F'⁻¹`
  (`exists_perturbedPolymerKernelSym_spec`). The local units and the piece and defect majorants
  of that theorem are exported with the same constants.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3, Proposition 4.3 and
  eq:coarse-phase-bounds, eq:block-compression-bound.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Block maps with complex phases -/

section BlockMaps

variable {V B s : Type*} [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq s] [Fintype s]
  (β : V → B) (ψ : V → ℂˣ)

/-- **Block compression at complex phases** (FBM1 eq:block-compression-bound): with `|ψ| ≤ c₀`,
`|ψ⁻¹| ≤ c₁`, `|Q O Q♯|(z, z') ≤ c₀ c₁ |O|(z, z')`. -/
theorem blockMajorant_blockAverageUnits_mul_mul_blockLiftUnits_le {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hψ₀ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) (hψ₁ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (O : Matrix (V × s) (V × s) ℂ) (z z' : B) :
    blockMajorant Prod.fst Prod.fst (blockAverageUnits (s := s) β ψ * O * blockLiftUnits β ψ) z
        z' ≤ c₀ * c₁ * blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O z z' := by
  calc blockMajorant Prod.fst Prod.fst (blockAverageUnits (s := s) β ψ * O * blockLiftUnits β ψ)
        z z'
      ≤ ∑ y', blockMajorant Prod.fst (fun a : V × s ↦ β a.1)
          (blockAverageUnits (s := s) β ψ * O) z y' *
          blockMajorant (fun a : V × s ↦ β a.1) Prod.fst (blockLiftUnits (s := s) β ψ) y' z' :=
        blockMajorant_mul_le _ _ _ _ _ z z'
    _ ≤ ∑ y', blockMajorant Prod.fst (fun a : V × s ↦ β a.1)
          (blockAverageUnits (s := s) β ψ * O) z y' * (if y' = z' then c₁ else 0) :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
          ((blockMajorant_blockLiftUnits_le β ψ hc₁ hψ₁ y' z').trans_eq (by
            rw [mul_ite, mul_one, mul_zero])) (blockMajorant_nonneg _ _ _ _ _)
    _ = blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverageUnits (s := s) β ψ * O) z z' *
          c₁ := by
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ ≤ (∑ y, blockMajorant Prod.fst (fun a : V × s ↦ β a.1) (blockAverageUnits (s := s) β ψ) z y *
          blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O y z') * c₁ :=
        mul_le_mul_of_nonneg_right (blockMajorant_mul_le _ _ _ _ _ z z') hc₁
    _ ≤ (∑ y, (if z = y then c₀ else 0) *
          blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O y z') * c₁ :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
          ((blockMajorant_blockAverageUnits_le β ψ hc₀ hψ₀ z y).trans_eq (by
            rw [mul_ite, mul_one, mul_zero]))
          (blockMajorant_nonneg _ _ _ _ _)) hc₁
    _ = c₀ * c₁ * blockMajorant (fun a : V × s ↦ β a.1) (fun a ↦ β a.1) O z z' := by
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        ring

/-- **The rows of `O Q♯` at complex phases**: `∑_e ‖(O Q♯)(a, e)‖ ≤ c₁ ∑_{a'} ‖O(a, a')‖`,
`|ψ⁻¹| ≤ c₁` (FBM1 eq:coarse-phase-bounds for `𝒬♯`). -/
theorem sum_norm_mul_blockLiftUnits_apply_le {m : Type*} {c₁ : ℝ}
    (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) (O : Matrix m (V × s) ℂ) (a : m) :
    ∑ e, ‖(O * blockLiftUnits (s := s) β ψ) a e‖ ≤ c₁ * ∑ a', ‖O a a'‖ := by
  calc ∑ e, ‖(O * blockLiftUnits (s := s) β ψ) a e‖
      ≤ ∑ e, ∑ a', ‖O a a'‖ * ‖blockLiftUnits (s := s) β ψ a' e‖ :=
        sum_le_sum fun e _ ↦ by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun a' _ ↦ norm_mul_le _ _)
    _ = ∑ a', ‖O a a'‖ * ∑ e, ‖blockLiftUnits (s := s) β ψ a' e‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun a' _ ↦ by rw [mul_sum]
    _ ≤ ∑ a', ‖O a a'‖ * c₁ := sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (by
        rw [Finset.sum_eq_single (β a'.1, a'.2) (fun e _ he ↦ by
          rw [blockLiftUnits_apply, ite_eq_right fun h ↦ he (Prod.ext h.1.symm h.2.symm),
            norm_zero]) (by simp), blockLiftUnits_apply, ite_eq_left ⟨rfl, rfl⟩]
        exact hψ a'.1) (norm_nonneg _)
    _ = c₁ * ∑ a', ‖O a a'‖ := by rw [← sum_mul, mul_comm]

omit [Fintype B] in
/-- **The block mean with complex phases** has block majorant at most `c₀ c₁` times the uniform
average over the block. -/
theorem blockMajorant_blockMeanUnits_le [DecidableEq V] {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hψ₀ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) (hψ₁ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (y y' : V) :
    blockMajorant Prod.fst Prod.fst (blockMeanUnits (s := s) β ψ) y y' ≤
      c₀ * c₁ * if β y = β y' then ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ else 0 := by
  refine blockMajorant_le (by split_ifs <;> positivity) fun a ha ↦ ?_
  rw [Finset.sum_eq_single (y', a.2) (fun b hb hne ↦ by
      rw [blockMeanUnits_apply, ite_eq_right fun h' ↦ hne (Prod.ext (mem_filter.1 hb).2 h'.2.symm),
        norm_zero]) (fun h' ↦ by simp at h'), blockMeanUnits_apply, ha]
  simp only [and_true]
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    calc ‖(((ψ y)⁻¹ : ℂˣ) : ℂ)‖ * ‖(ψ y' : ℂ)‖ * ((#{v | β v = β y} : ℕ) : ℝ)⁻¹
        ≤ c₁ * c₀ * ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hψ₁ _) (hψ₀ _) (norm_nonneg _) hc₁)
            (by positivity)
      _ = c₀ * c₁ * ((#{v | β v = β y} : ℕ) : ℝ)⁻¹ := by ring
  · simp

omit [Fintype B] in
/-- **`𝓑_{k,0}` of a complex block mean**: `|𝓑|(z, z') ≤ b⁻¹ 1[z = z'] + b⁻¹ c₀ c₁ |E|⁻¹
1[π z = π z']`; it is local to the blocks and its row and column majorant sums are at most
`(1 + c₀ c₁)/b`. -/
theorem blockMajorant_coarsePenaltyInverse_zero_units_le [DecidableEq V] {b c c₀ c₁ : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hψ₀ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀)
    (hψ₁ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) (S : Matrix (V × s) (V × s) ℂ) :
    (∀ z z', blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0) z z' ≤
      b⁻¹ * (if z = z' then 1 else 0) +
        b⁻¹ * (c₀ * c₁ * if β z = β z' then ((#{v | β v = β z} : ℕ) : ℝ)⁻¹ else 0)) ∧
    (∀ z z', β z ≠ β z' → blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0) z z' = 0) ∧
    (∀ z, ∑ z', blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0) z z' ≤ (1 + c₀ * c₁) / b) ∧
    (∀ z', ∑ z, blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0) z z' ≤
          (1 + c₀ * c₁) / b) := by
  have e : coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0 =
      ((b⁻¹ : ℝ) : ℂ) • (1 : Matrix (V × s) (V × s) ℂ) -
        ((b⁻¹ - (b + c)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s) β ψ := by
    rw [coarsePenaltyInverse_zero]
    push_cast
    module
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
  have hκ0 : 0 ≤ b⁻¹ - (b + c)⁻¹ := sub_nonneg.2 (inv_anti₀ hb (by linarith))
  have hκ : b⁻¹ - (b + c)⁻¹ ≤ b⁻¹ := sub_le_self _ (inv_nonneg.2 (by linarith))
  have hpt : ∀ z z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse S (blockMeanUnits (s := s) β ψ) b c 0) z z' ≤
      b⁻¹ * (if z = z' then 1 else 0) +
        b⁻¹ * (c₀ * c₁ * if β z = β z' then ((#{v | β v = β z} : ℕ) : ℝ)⁻¹ else 0) :=
    fun z z' ↦ by
    rw [e]
    refine (blockMajorant_sub_le _ _ _ _ z z').trans (add_le_add ?_ ?_)
    · refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hb0]
      exact mul_le_mul_of_nonneg_left (blockMajorant_one_le _ z z') hb0
    · refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hκ0]
      exact mul_le_mul hκ (blockMajorant_blockMeanUnits_le β ψ hc₀ hc₁ hψ₀ hψ₁ z z')
        (blockMajorant_nonneg _ _ _ _ _) hb0
  refine ⟨hpt, fun z z' h ↦ ?_, fun z ↦ ?_, fun z' ↦ ?_⟩
  · have hzz : z ≠ z' := fun h' ↦ h (h' ▸ rfl)
    refine le_antisymm ((hpt z z').trans (le_of_eq ?_)) (blockMajorant_nonneg _ _ _ _ _)
    rw [ite_eq_right hzz, ite_eq_right h]
    ring
  · refine (sum_le_sum fun z' _ ↦ hpt z z').trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq univ z, ite_eq_left (mem_univ _),
      ← mul_sum, sum_ite_card_inv_eq_one]
    ring
  · refine (sum_le_sum fun z _ ↦ hpt z z').trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' univ z', ite_eq_left (mem_univ _),
      ← mul_sum, sum_ite_card_inv_eq_one']
    ring

end BlockMaps

/-! ### FBM1 Proposition 4.3 at complex connections -/

section General

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.3 at complex connections from local data** (constant-explicit form of
`exists_coarseFamiliesC_le`): its conclusions hold at any constants `(ϑ, C, C_C)` at which the
pure-gauge local operators are invertible with `‖F_k⁻¹‖ ≤ 2 C ℓ₁` and `‖⁅h_k, F⁆‖ ≤ C_C / s`
(`perturbedPolymerKernelSym_spec_of_local`). -/
theorem coarseFamiliesC_le_of_local (L : ℕ) [NeZero L] {ϑ C CC : ℝ} (hϑ : 0 < ϑ)
    (hC : 0 ≤ C) (hCC : 0 ≤ CC) {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁]
    [DecidableEq Bc] {N : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ℓ₁ : ℕ} [NeZero ℓ₁]
    {β : (Fin (n + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁) (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) (m : ℝ) {J sc K : ℕ} [NeZero K] (hNK : sc * K = N) (hK : 2 ≤ K)
    (hsc : 4 * (L * ℓ₁) < sc) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') {Kc : ℕ} (hX' : ∀ k, #(X' k) ≤ Kc) {r : ℝ}
    (hr : 1 ≤ r) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hloc : ∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u
            Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcomm : ∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {v : ℝ}
    (hV : (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v)
    (Rk : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hRk : (∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
      s ↦ torusDist x.1.1 x'.1.1))
    (Rk k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) :
      ℝ) ≤ v))
    (hsupp : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hvG : 2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hψ₀ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) (hψ₁ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (dY : B₁ → B₁ → ℝ) {D : ℝ} (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) (π : B₁ → Bc) (ψL : B₁ → ℂˣ) {cL₀ cL₁ : ℝ}
    (hcL₀ : 0 ≤ cL₀) (hcL₁ : 0 ≤ cL₁) (hψL₀ : ∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀)
    (hψL₁ : ∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) {R : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ R)
    (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a : ℝ) {b' c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c') :
      let Ssy := perturbedPolymerKernelSym L ℓ₁ J sc Rk F' X'
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let 𝓑 := coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ x, ∑ e, ‖(weakenedSum
          (perturbedPolymerKernel L ℓ₁ J sc Rk F' X') t * Q') x e‖ ≤
            c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) ∧
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ z z', blockMajorant Prod.fst Prod.fst
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑) z z' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY z z'))) ∧
      (∀ Z z z', blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')) z z' ≤
        b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) ∧
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc Rk F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc Rk F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      ∑ Z, Ssy Z = Ring.inverse F' ∧
      ∑ Z, perturbedPolymerKernel L ℓ₁ J sc Rk F' X' Z =
        Ring.inverse F' := by
  dsimp only
  obtain ⟨hU, hl, hlL, hP, hT, hPL, hTL, hpoly, hsumR, hsumL, hweak⟩ :=
    perturbedPolymerKernelSym_spec_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ c m hNK hK hsc hE
      hwin X' hX' hr u φ₁' φL hloc hcomm F' hV Rk hRk hsupp hvG hrq
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hα : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  have hr0 : 0 ≤ r := by linarith
  have hK₀0 : 0 ≤ (2 : ℝ) ^ (n + 4) * r ^ Kc * (C * ℓ₁) := by positivity
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hw1 : ∀ i j, 1 ≤ ω i j := fun i j ↦
    one_le_expWeight hα (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  -- the symmetrized polymer bound
  have hpolySym : ∀ Z, (weightedRowNorm ω (perturbedPolymerKernelSym L ℓ₁ J sc Rk F' X' Z) : ℝ) ≤
      2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := fun Z ↦ by
    obtain ⟨h1, h2⟩ := hpoly Z
    refine (NNReal.coe_le_coe.2 ((weightedRowNorm_smul_le _ _ _).trans
      (mul_le_mul_of_nonneg_left weightedRowNorm_add_le zero_le))).trans ?_
    push_cast
    have h2' : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2']
    linarith
  -- the compressed fine kernels decay
  have hdecay : ∀ (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (x : ℝ),
      (weightedRowNorm ω A : ℝ) ≤ x →
      ∀ z z', blockMajorant Prod.fst Prod.fst (blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * A *
          blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
          z z' ≤
        c₀ * c₁ * x * Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z')) := fun A x hA z z' ↦ by
    have hcmp := blockMajorant_blockAverageUnits_mul_mul_blockLiftUnits_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ hc₀ hc₁ hψ₀ hψ₁ A
      z z'
    refine hcmp.trans ?_
    have hK := blockMajorant_le_of_weightedRowNorm_expWeight_le (p := fun a ↦ β₁ a.1.1)
      (q := fun a ↦ β₁ a.1.1) hα (ℓ := ℓ₁) (dY := dY) (fun a b ↦ hd a.1.1 b.1.1) hA z z'
    rw [div_mul_cancel₀ ϑ hℓ₁0.ne'] at hK
    calc c₀ * c₁ * blockMajorant (fun a ↦ β₁ a.1.1) (fun a ↦ β₁ a.1.1) A z z'
        ≤ c₀ * c₁ * (x * Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hc₀ hc₁)
      _ = _ := by ring
  -- the coarse penalty inverse
  obtain ⟨-, hzero, hrow, hcol⟩ := blockMajorant_coarsePenaltyInverse_zero_units_le (s := s) π ψL
    hb' hc' hcL₀ hcL₁ hψL₀ hψL₁ Su
  have hloc : ∀ z z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0) z z' ≠ 0 →
        dY z z' ≤ R := fun z z' h ↦ hπ z z' (by
      by_contra hne
      exact h (hzero z z' hne))
  have hpt : ∀ z z', blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0) z z' ≤
        (1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := fun z z' ↦ by
    by_cases h0 : blockMajorant Prod.fst Prod.fst
        (coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0) z z' = 0
    · rw [h0]
      positivity
    have h1' := (single_le_sum (f := fun z' ↦ blockMajorant Prod.fst Prod.fst
      (coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0) z z')
        (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) (mem_univ z')).trans (hrow z)
    have h2 : 1 ≤ Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left (hloc z z' h0) hϑ.le
      linarith only [this]
    calc _ ≤ (1 + cL₀ * cL₁) / b' * 1 := by rw [mul_one]; exact h1'
      _ ≤ (1 + cL₀ * cL₁) / b' * (Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z'))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) * Real.exp (-(ϑ * dY z z')) := by ring
  refine ⟨fun t ht x ↦ ?_, fun t ht z z' ↦ ?_, fun Z z z' ↦ ?_, hU, hl, hlL, hP, hT, hPL, hTL,
    ?_, hsumR⟩
  rotate_right
  · -- the exact sum of the symmetrized propagators
    simp only [perturbedPolymerKernelSym, ← Finset.smul_sum, Finset.sum_add_distrib, hsumR, hsumL]
    rw [← two_smul ℂ (Ring.inverse F'), smul_smul]
    norm_num
  · -- the weakened field
    refine (sum_norm_mul_blockLiftUnits_apply_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ hψ₁ _ x).trans
      (mul_le_mul_of_nonneg_left ?_ hc₁)
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := weakenedSum
      (perturbedPolymerKernel L ℓ₁ J sc Rk F' X') t)
      hw1 x)
    push_cast at h
    exact h.trans (hweak t ht).1
  · -- the weakened coarse covariance
    have hS := (hweak t ht).2.2
    have hsand := blockMajorant_mul_mul_le_of_local Prod.fst Prod.fst Prod.fst Prod.fst htri
      hϑ.le (by positivity : 0 ≤ c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁)) *
        Real.exp (ϑ / ℓ₁ * D)) hloc hloc hrow hcol (fun y y' ↦ hdecay _ _ hS y y') z z'
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    refine (blockMajorant_add_le _ _ _ _ z z').trans ((add_le_add (hpt z z')
      ((blockMajorant_smul_le _ _ _ _ z z').trans
        (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hsand) (norm_nonneg _)))).trans
        (le_of_eq ?_))
    · simp only [Matrix.mul_assoc]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg b')]
      have hb2 : b' ^ 2 * ((1 + cL₀ * cL₁) / b' * ((1 + cL₀ * cL₁) / b')) =
          (1 + cL₀ * cL₁) ^ 2 := by
        field_simp
      linear_combination (|a| * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁)) *
        Real.exp (ϑ / ℓ₁ * D)) * Real.exp (ϑ * (R + R)) * Real.exp (-(ϑ * dY z z'))) * hb2
  · -- the coarse polymers
    refine (blockMajorant_smul_le _ _ _ _ z z').trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg b')]
    calc _ ≤ b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) *
            Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) :=
        mul_le_mul_of_nonneg_left (hdecay _ _ (hpolySym Z) z z') (sq_nonneg _)
      _ = _ := by ring

/-- **FBM1 Proposition 4.3 at complex connections.** In the setting of
`exists_perturbedPolymerKernelSym_spec` (a perturbation `F'` of the blocked operator within `v`,
FBM1's margin `4 L ℓ₁ < s`, parameters `|t_□| ≤ r`), with block maps `𝒬 = Q(ψ)`, `𝒬♯ = Q♯(ψ)`
of complex phases `|ψ| ≤ c₀`, `|ψ⁻¹| ≤ c₁`, a distance `d_Y` of the unit blocks with
`ℓ₁ d_Y(β₁ x, β₁ x') ≤ d(x, x') + D` and the triangle inequality, and the coarse penalty inverse
`𝓑 = 𝓑_{k,0}` of the block mean `P_L(ψ_L)` of blocks `π` of `d_Y`-diameter at most `R`, complex
phases `|ψ_L| ≤ c_{L,0}`, `|ψ_L⁻¹| ≤ c_{L,1}`, `c_L = c_{L,0} c_{L,1}`:

* the weakened field `S'(t) 𝒬♯` has rows at most `c₁ 2^(n+4) r^{K_c} C ℓ₁` (weakened-H-bound,
  `H(t) = b S'(t) 𝒬♯`);
* the weakened coarse covariance `Γ(t) = 𝓑 + a b² 𝓑 𝒬 S'^{sy}(t) 𝒬♯ 𝓑` has
  `|Γ(t)|(z, z') ≤ ((1 + c_L)/b e^{ϑ R} + |a| (1 + c_L)² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁ e^{ϑ D/ℓ₁}
  e^{2 ϑ R}) e^{-ϑ d_Y(z, z')}` (weakened-Gamma-bound);
* the coarse polymers `M(X) = b² 𝒬 S'^{sy}(X) 𝒬♯` have
  `|M(X)|(z, z') ≤ b² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁} e^{-ϑ d_Y(z, z')}`.

With the same constants, `F'` and its right and left local operators are invertible, and the right
and left parametrix pieces and defects have the majorants `2^(n+3) C ℓ₁` and
`2^(n+3) (C_C / s + v) C ℓ₁` of `exists_perturbedPolymerKernelSym_spec` (the inputs of the
holomorphy theorems `differentiableOn_perturbedPolymerKernel_apply` and
`differentiableOn_weakenedDiracPrimitive_apply`). -/
theorem exists_coarseFamiliesC_le (hn : 1 ≤ n)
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
      ∀ (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      ∀ (Rk : (Fin (n + 1) → ZMod K) →
        Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin (n + 1))) × s) ℂ),
      (∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Rk k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
              (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) :
            ℝ) ≤ v) →
      (∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let Ssy := perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' X'
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let 𝓑 := coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ x, ∑ e, ‖(weakenedSum
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' X') t * Q') x e‖ ≤
            c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) ∧
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ z z', blockMajorant Prod.fst Prod.fst
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑) z z' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY z z'))) ∧
      (∀ Z z z', blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')) z z' ≤
        b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) ∧
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      ∑ Z, Ssy Z = Ring.inverse F' ∧
      ∑ Z, perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' X' Z =
        Ring.inverse F' := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC,
    fun {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ
      hδ hu
    hφ₁ hφL hsmall F' v hV Rk hRk hsupp hvG hrq ψ c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri π ψL cL₀ cL₁
    hcL₀ hcL₁ hψL₀ hψL₁ R hπ Su a b' c' hb' hc' ↦ ?_⟩
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  obtain ⟨hloc, hcomm, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  exact coarseFamiliesC_le_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ c m hNK hK hsc
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (window_of_four_mul_lt hdvd hodd hsc) X' hX' hr u
    φ₁' φL (fun k ↦ ⟨(hloc k).1, (hloc k).2.1⟩) hcomm F' hV Rk hRk hsupp hvG hrq ψ hc₀ hc₁ hψ₀ hψ₁
    dY hd htri π ψL hcL₀ hcL₁ hψL₀ hψL₁ hπ Su a hb' hc'

/-- **FBM1 Proposition 4.3 on the blocked chamber operator from local data** (constant-explicit
form of `exists_coarseFamiliesC_le_blockedChamberDiracC`, from `coarseFamiliesC_le_of_local`). -/
theorem coarseFamiliesC_le_blockedChamberDiracC_of_local (L : ℕ) [NeZero L] {ϑ C CC : ℝ}
    (hϑ : 0 < ϑ) (hC : 0 ≤ C) (hCC : 0 ≤ CC) {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁]
    [Fintype B₁] [DecidableEq Bc] {N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ℓ₁ : ℕ} [NeZero ℓ₁]
    {β : (Fin (n + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁) (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) (m : ℝ) {J sc K : ℕ} [NeZero K] (hNK : sc * K = N) (hK : 2 ≤ K)
    (hsc : 4 * (L * ℓ₁) < sc) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') {Kc : ℕ} (hX' : ∀ k, #(X' k) ≤ Kc) {r : ℝ}
    (hr : 1 ≤ r) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hloc : ∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u
            Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcomm : ∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc) :
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (P : Matrix (B₁ × s) (B₁ × s) ℂ) (e ε₁ h v₁ v₂ : ℝ), 0 ≤ ε₁ → 0 ≤ h →
      (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ a, ‖c a‖ ≤ e) →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F' := blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c
      let Rk := fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k z Γ
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c
      let Ssy := perturbedPolymerKernelSym L ℓ₁ J sc Rk F' X'
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let 𝓑 := coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ x, ∑ e, ‖(weakenedSum
          (perturbedPolymerKernel L ℓ₁ J sc Rk
            (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c)
            X') t * Q') x e‖ ≤ c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) ∧
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ z z', blockMajorant Prod.fst Prod.fst
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑) z z' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY z z'))) ∧
      (∀ Z z z', blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')) z z' ≤
        b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) ∧
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc Rk F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc Rk F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc Rk F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      ∑ Z, Ssy Z = Ring.inverse F' ∧
      ∑ Z, perturbedPolymerKernel L ℓ₁ J sc Rk F' X' Z =
        Ring.inverse F' := by
  intro z ψ P e ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hce hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D
    hd htri π ψL cL₀ cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ Su a b' c' hb' hc'
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le (Nat.cast_nonneg _)
  have hv₁0 : 0 ≤ v₁ := le_trans (by positivity) hv₁
  have hV₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z -
        chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁ := by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le hv₁0 fun a ↦ (IsEmpty.false a.2).elim
    rw [← chamberDiracC_coe]
    exact (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ _ hp hϑℓ hε₁
      (fun x ↦ norm_bondPhaseC_sub_le p hε₁ hzu x _) hhop).trans hv₁
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  exact coarseFamiliesC_le_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ c m hNK hK hsc hE hwin X'
    hX' hr
    u φ₁' φL hloc hcomm _ (weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ p _ z u hV₁ hV₂ hce)
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k z Γ _ _ c)
    (fun k ↦ (weightedRowNorm_chartBlockedChamberDiracC_sub_le γ w ρ hβt hβ₁t hE _ hϑℓ hε₁
      hh hzu hhop Γ φ₁' φL hV₂ hce).trans (by linarith))
    (fun x e' h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ _ hp hLℓ hPs h) hvG
    hrq ψ hc₀ hc₁ hψ₀ hψ₁ dY hd htri π ψL hcL₀ hcL₁ hψL₀ hψL₁ hπ Su a hb' hc'

/-- **FBM1 Proposition 4.3 on the blocked chamber operator at a complex connection**: the bounds
of `exists_coarseFamiliesC_le` for `F' = F_∞(z, ψ)`, the blocked operator of the complex link field
`z` with the block means `Q♯(ψ) Q(ψ)`, `Q♯(ψ) P_L Q(ψ)` of the complex phases `ψ`
(`blockedChamberDiracC`), with the local operators `F_y(A^W)` of the same complex data on the
auxiliary tori (`chartBlockedChamberDiracC`), when the link field and its inverse are within `ε₁`
of the real ones link by link (`v₁ ≥ e^{ϑ/ℓ₁} ε₁ h`, `h` the row sums of the last hops), its
penalty pieces are within `v₂` of the real data, its coefficients are at most `e`, its penalty
pieces have sup range `L ℓ₁` and `4 v C ℓ₁ ≤ 1/2` (`v = v₁ + 4 e v₂`,
`weightedRowNorm_blockedChamberDiracC_sub_le`, `weightedRowNorm_chartBlockedChamberDiracC_sub_le`),
together with the local units and the piece and defect majorants at the same constants. -/
theorem exists_coarseFamiliesC_le_blockedChamberDiracC (hn : 1 ≤ n)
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
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (P : Matrix (B₁ × s) (B₁ × s) ℂ) (e ε₁ h v₁ v₂ : ℝ), 0 ≤ ε₁ → 0 ≤ h →
      (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ a, ‖c a‖ ≤ e) →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ (Su : Matrix (B₁ × s) (B₁ × s) ℂ) (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F' := blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c
      let Rk := fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc k z Γ
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c
      let Ssy := perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' X'
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let 𝓑 := coarsePenaltyInverse Su (blockMeanUnits (s := s) π ψL) b' c' 0
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ x, ∑ e, ‖(weakenedSum
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk
            (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
            P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
              β₁ v.1) ψ) c)
            X') t * Q') x e‖ ≤ c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) ∧
      (∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ z z', blockMajorant Prod.fst Prod.fst
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑) z z' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY z z'))) ∧
      (∀ Z z z', blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')) z z' ≤
        b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY z z'))) ∧
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      ∑ Z, Ssy Z = Ring.inverse F' ∧
      ∑ Z, perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F' X' Z =
        Ring.inverse F' := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC,
    fun {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ
      hδ hu
    hφ₁ hφL hsmall ↦ ?_⟩
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  obtain ⟨hloc, hcomm, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  exact coarseFamiliesC_le_blockedChamberDiracC_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ c m
    hNK hK hsc ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (window_of_four_mul_lt hdvd hodd hsc) X' hX' hr
        u φ₁' φL (fun k ↦ ⟨(hloc k).1, (hloc k).2.1⟩) hcomm

end General

end AffineSignedPerm
