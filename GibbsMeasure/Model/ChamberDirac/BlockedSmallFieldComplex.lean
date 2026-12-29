/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex

/-!
# The blocked chamber operator at small complex connections

FBM1 Proposition 3.2 (QED3.tex 31a47c5 `prop:small-connection-inverse`, l.7164–7203) is stated for
a complex connection `B`; `Model/ChamberDirac/BlockedSmallField` proves its first bound at `U(1)`
link fields and phases. This file treats the blocked chamber operator `blockedChamberDiracC`
(`Model/ChamberDirac/CoarseResolvent`) at complex link fields `z` and at the block means
`blockMeanUnits` of complex phases, which read the phases only through the block ratios
`ψ(v)⁻¹ ψ(v')`.

## Main results

* `coe_weightedRowNorm_blockedChamberDiracC_blockMeanUnits_sub_le`: the change of the blocked
  operator with its complex data. If two complex link fields differ by at most `ε` link by link,
  together with their inverses, and the block ratios of the phases of the two means differ by at
  most `ε'` within each block, the blocked operators differ by at most
  `e^α ε |s| (|w_{n+1}|/2)(|ρ| + 1) + 4 e ((1 + |s|)/2) (2 K ε')` in the row norm of weight
  `e^{α d}`, for penalty coefficients at most `e` and a weight at most `K` on the blocks (the
  print's `N_γ(V) ≤ C_V δ`, l.7176–7186, with complex data on both sides).
* `exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small`: FBM1 Proposition 3.2, the first
  bound, at complex links and phases for `k ≥ 1` (the Neumann series from the zero field,
  l.7188–7193), with the constants of the `U(1)` statement
  `exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`, which is its case `z = u`,
  `ψ = Circle.toUnits ∘ φ`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.2, Proposition 3.2 and its proof.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal

namespace AffineSignedPerm

section Perturbation

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

open scoped Matrix.Norms.L2Operator in
/-- **The change of the blocked chamber operator with its complex data** (FBM1, proof of
Proposition 3.2: the bound `N_γ(V) ≤ C_V δ` of QED3.tex 31a47c5 l.7176–7186, with complex data on
both sides). If the link fields `z`, `z'` differ by at most `ε` link by link and so do their
inverses, the block ratios `ψ(v)⁻¹ ψ(v')` of the phases of the unit means differ by at most `ε'`
within each block of `β₁`, those of the `L`-block means within each block of `β`, the penalty
coefficients are at most `e`, and the weight `e^{α d}` is at most `K` on the blocks of `β` (which
contain those of `β₁`), then the blocked operators differ by at most
`e^α ε |s| (|w_{n+1}|/2)(|ρ| + 1) + 4 e ((1 + |s|)/2) (2 K ε')` in the weighted row norm. -/
theorem coe_weightedRowNorm_blockedChamberDiracC_blockMeanUnits_sub_le
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {α : ℝ} (hα : 0 ≤ α)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') {K : ℝ}
    (hK0 : 0 ≤ K)
    (hK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c : Bool × Bool → ℂ} {e : ℝ}
    (hc : ∀ a, ‖c a‖ ≤ e) {z z' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₁' ψL ψL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hz : ∀ l, ‖z l - z' l‖ ≤ ε ∧ ‖(z l)⁻¹ - (z' l)⁻¹‖ ≤ ε)
    (hψ₁ : ∀ v v', β₁ v.1 = β₁ v'.1 →
      ‖(ψ₁ v : ℂ)⁻¹ * ψ₁ v' - (ψ₁' v : ℂ)⁻¹ * ψ₁' v'‖ ≤ ε')
    (hψL : ∀ v v', β v.1 = β v'.1 →
      ‖(ψL v : ℂ)⁻¹ * ψL v' - (ψL' v : ℂ)⁻¹ * ψL' v'‖ ≤ ε') :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁)
            (blockMeanUnits (fun v ↦ β v.1) ψL) c -
          blockedChamberDiracC γ w ρ p M z' (1 ⊗ₖ Γ) (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁')
            (blockMeanUnits (fun v ↦ β v.1) ψL') c) : ℝ) ≤
      Real.exp α * ε * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        4 * e * ((1 + Fintype.card s) / 2 * (2 * K * ε')) := by
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hα fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  have hcw : 0 ≤ cw := by positivity
  have he : 0 ≤ e := (norm_nonneg _).trans (hc (true, true))
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ with hSdef
  set P₁ := blockMeanUnits (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ with hP₁def
  set P₁' := blockMeanUnits (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁' with hP₁'def
  set PL := blockMeanUnits (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) ψL with hPLdef
  set PL' := blockMeanUnits (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) ψL' with hPL'def
  have hdecomp : blockedChamberDiracC γ w ρ p M z S P₁ PL c -
      blockedChamberDiracC γ w ρ p M z' S P₁' PL' c =
      (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') +
        ∑ a, c a • (penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a) := by
    simp only [blockedChamberDiracC, smul_sub, sum_sub_distrib]
    abel
  -- the external hop
  have hD : (weightedRowNorm ω (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') : ℝ) ≤
      Real.exp α * ε * (Fintype.card s * cw) := by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le (by positivity) fun a ↦ (IsEmpty.false a.2).elim
    have hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ Fintype.card s * cw := fun r σ ↦ by
      calc ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖
          ≤ ∑ _τ : s, ‖bondHopping γ w ρ r (Fin.last (n + 1))‖ :=
            sum_le_sum fun τ _ ↦ norm_apply_le_l2_opNorm _ _ _
        _ = Fintype.card s * ‖bondHopping γ w ρ r (Fin.last (n + 1))‖ := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ Fintype.card s * cw :=
            mul_le_mul_of_nonneg_left (l2_opNorm_bondHopping_le hγ hγγ w ρ r _)
              (Nat.cast_nonneg _)
    have h := coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ M hp hα hε
      (fun x ↦ norm_bondPhaseC_sub_le p hε hz x _) hhop
    calc (weightedRowNorm ω (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') : ℝ)
        ≤ Real.exp α * (ε * (Fintype.card s * cw)) := h
      _ = Real.exp α * ε * (Fintype.card s * cw) := by ring
  -- the block means
  have hKP₁ : (weightedRowNorm ω (P₁ - P₁') : ℝ) ≤ K * ε' :=
    coe_weightedRowNorm_blockMeanUnits_sub_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁' ψ₁ hε'
      (fun v v' h ↦ by simpa only [Units.val_inv_eq_inv_val] using hψ₁ v v' h) ω hK0
      fun a a' h ↦ hK a a' (hnest a.1.1 a'.1.1 h)
  have hKPL : (weightedRowNorm ω (PL - PL') : ℝ) ≤ K * ε' :=
    coe_weightedRowNorm_blockMeanUnits_sub_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) ψL' ψL hε'
      (fun v v' h ↦ by simpa only [Units.val_inv_eq_inv_val] using hψL v v' h) ω hK0
      fun a a' h ↦ hK a a' h
  -- the penalty pieces
  have hpiece : ∀ a : Bool × Bool,
      (weightedRowNorm ω (penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a) : ℝ) ≤
        (1 + Fintype.card s) / 2 * (2 * K * ε') := by
    intro a
    have e1 : penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a =
        ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL else P₁ - PL) - (if a.2 then PL' else P₁' - PL')) := by
      simp only [penaltyPiece, Matrix.mul_sub]
    rw [e1]
    have hY : (weightedRowNorm ω ((if a.2 then PL else P₁ - PL) -
        (if a.2 then PL' else P₁' - PL')) : ℝ) ≤ 2 * K * ε' := by
      split_ifs
      · exact hKPL.trans (by nlinarith [mul_nonneg hK0 hε'])
      · have e2 : P₁ - PL - (P₁' - PL') = (P₁ - P₁') - (PL - PL') := by abel
        rw [e2]
        calc (weightedRowNorm ω ((P₁ - P₁') - (PL - PL')) : ℝ) ≤
              weightedRowNorm ω (P₁ - P₁') + weightedRowNorm ω (PL - PL') := by
              exact_mod_cast weightedRowNorm_sub_le
          _ ≤ K * ε' + K * ε' := add_le_add hKP₁ hKPL
          _ = 2 * K * ε' := by ring
    have hσ : ‖(if a.1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
    calc (weightedRowNorm ω (((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL else P₁ - PL) - (if a.2 then PL' else P₁' - PL'))) : ℝ)
        ≤ weightedRowNorm ω ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          weightedRowNorm ω ((if a.2 then PL else P₁ - PL) -
            (if a.2 then PL' else P₁' - PL')) := by
          exact_mod_cast weightedRowNorm_mul_le hωm _ _
      _ ≤ (1 + Fintype.card s) / 2 * (2 * K * ε') :=
          mul_le_mul (coe_weightedRowNorm_spinProjection_le hΓ hΓΓ _ hσ) hY
            (NNReal.coe_nonneg _) (by positivity)
  -- the sum
  rw [hdecomp]
  have hsum := coe_weightedRowNorm_sum_smul_le ω c
    (fun a ↦ penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a)
  calc (weightedRowNorm ω ((chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') +
        ∑ a, c a • (penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a)) : ℝ)
      ≤ weightedRowNorm ω (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') +
        weightedRowNorm ω (∑ a, c a • (penaltyPiece S P₁ PL a - penaltyPiece S P₁' PL' a)) := by
        exact_mod_cast weightedRowNorm_add_le
    _ ≤ Real.exp α * ε * (Fintype.card s * cw) +
        ∑ _a : Bool × Bool, e * ((1 + Fintype.card s) / 2 * (2 * K * ε')) := by
        refine add_le_add hD (hsum.trans (sum_le_sum fun a _ ↦ ?_))
        exact mul_le_mul (hc a) (hpiece a) (NNReal.coe_nonneg _) he
    _ = Real.exp α * ε * (Fintype.card s * cw) +
        4 * e * ((1 + Fintype.card s) / 2 * (2 * K * ε')) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool]
        simp only [nsmul_eq_mul]
        push_cast
        ring

end Perturbation

/-! ### Proposition 3.2 at complex connections -/

section SmallField

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 3.2, the first bound, at complex links and phases, `k ≥ 1`** (QED3.tex
31a47c5 `prop:small-connection-inverse` l.7164–7173 and its proof l.7175–7194). NOT the source
statement, first: the depths `k ≥ 1` only (the case `k = 0` and its `N_γ^ker` sentence are not
stated); abstract block data; the complex link field `z` (and `z⁻¹`) within `δ` of one in place of
`e_k ‖B‖_∞ ≤ δ` with `3 L δ ≤ 1`; the complex phases of the means enter only through their block
ratios `ψ(v)⁻¹ ψ(v')`, within `2 ℓ₁ δ` of the zero-field ones, in place of the covariant phases of
`B`; a carrier constant `C_V` and `C_V δ C ℓ₁ ≤ 1/2` in place of `C_V = 2e(42 + 6b)` and
`2 C_V a' δ ≤ 1`; the carrier's `ℓ¹`-weighted row norm in place of `N_γ`. In the setting of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`, with the same constants `ϑ`, `C`,
`C_V`: the blocked operator `F'` at the complex data is invertible, `N(F'⁻¹) ≤ 2 C ℓ₁` (FBM1's
`N_γ(F_y(B)⁻¹) ≤ 2 a' w_k(y)` in lattice units at mesh `1/ℓ₁`), and `N(F' - F₀) ≤ C_V δ`, `F₀`
the zero-field operator (the Neumann series from `F_y(0)`, l.7188–7193). At `U(1)` data
(`z = u`, `ψ = Circle.toUnits ∘ φ`: `blockedChamberDiracC_coe`, `blockMean` is `blockMeanUnits` of
the units) the hypotheses are those of the `U(1)` statement. -/
theorem exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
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
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ₁' ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖z e - 1‖ ≤ δ ∧ ‖(z e)⁻¹ - 1‖ ≤ δ) →
      (∀ v v', β₁ v.1 = β₁ v'.1 →
        ‖(ψ₁' v : ℂ)⁻¹ * ψ₁' v' - (φ₁ v : ℂ)⁻¹ * φ₁ v'‖ ≤ 2 * (ℓ₁ * δ)) →
      (∀ v v', β v.1 = β v'.1 → ‖(ψL v : ℂ)⁻¹ * ψL v' - 1‖ ≤ 2 * (ℓ₁ * δ)) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁') (blockMeanUnits (fun v ↦ β v.1) ψL) c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
            (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁') (blockMeanUnits (fun v ↦ β v.1) ψL) c)⁻¹ :
            ℝ) ≤ 2 * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
            (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁') (blockMeanUnits (fun v ↦ β v.1) ψL) c -
          blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c) : ℝ) ≤ CV * δ := by
  obtain ⟨ϑ, hϑ, C, hC, hrow⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ hn hγ
    hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  set CV := Real.exp ϑ * (Fintype.card s * cw) +
    4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L)) with hCVdef
  refine ⟨ϑ, hϑ, C, hC, CV, by positivity, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 z ψ₁' ψL δ hδ hz hψ₁ hψL hsmall ↦ ?_⟩
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁0 : (ℓ₁ : ℝ) ≠ 0 := by positivity
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
    (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁') (blockMeanUnits (fun v ↦ β v.1) ψL) c with hF'def
  obtain ⟨-, hU₀, -⟩ := hL2 N p hp β (L * ℓ₁) hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) (by positivity) (by positivity) hdisk hfine hcoarse m hm0
  have hrow₀ : (weightedRowNorm ω (Ring.inverse F₀) : ℝ) ≤ C * ℓ₁ := by
    rw [← nonsing_inv_eq_ringInverse]
    exact hrow N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
  set K := Real.exp (ϑ * (n + 1) * L) with hKdef
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K := by
    intro a a' h
    obtain ⟨k₀, -, hk⟩ := hβ a.1.1
    have h1 : a.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp
    have h2 : a'.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp [h]
    have hd := torusDist_le_of_mem_photonCube hp h1 h2
    rw [hωdef, coe_expWeight, hKdef, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hc : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have h := hdisk a
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  -- the perturbation
  set V := F' - F₀ with hVdef
  have hz1 : ∀ l, ‖z l - ((1 : Circle) : ℂ)‖ ≤ δ ∧ ‖(z l)⁻¹ - (((1 : Circle) : ℂ))⁻¹‖ ≤ δ :=
    fun l ↦ by simpa only [Circle.coe_one, inv_one] using hz l
  have hψ₁1 : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β₁ v.1 = β₁ v'.1 →
      ‖(ψ₁' v : ℂ)⁻¹ * ψ₁' v' - ((Circle.toUnits (φ₁ v) : ℂˣ) : ℂ)⁻¹ *
        (Circle.toUnits (φ₁ v') : ℂˣ)‖ ≤ 2 * (ℓ₁ * δ) :=
    fun v v' h ↦ by simpa only [coe_toUnits] using hψ₁ v v' h
  have hψL1 : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(ψL v : ℂ)⁻¹ * ψL v' -
        ((Circle.toUnits ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v) :
          ℂˣ) : ℂ)⁻¹ *
        (Circle.toUnits ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v') :
          ℂˣ)‖ ≤ 2 * (ℓ₁ * δ) :=
    fun v v' h ↦ by
      simpa only [Pi.one_apply, coe_toUnits, Circle.coe_one, inv_one, mul_one] using hψL v v' h
  have hF₀C : blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ ((1 : Circle) : ℂ))
      (1 ⊗ₖ Γ) (blockMeanUnits (fun v ↦ β₁ v.1) fun v ↦ Circle.toUnits (φ₁ v))
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦
        Circle.toUnits ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v)) c =
      F₀ := by
    rw [hF₀def]
    exact blockedChamberDiracC_coe γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ) _ _ c
  have h1 := coe_weightedRowNorm_blockedChamberDiracC_blockMeanUnits_sub_le γ w ρ
    (m + ρ / 2 * ∑ i, w i) hp hγ hγγ hϑℓ β β₁ hnest hK0 hK hΓ hΓΓ hc (z := z)
    (z' := fun _ ↦ ((1 : Circle) : ℂ)) (ψ₁ := ψ₁') (ψ₁' := fun v ↦ Circle.toUnits (φ₁ v))
    (ψL := ψL)
    (ψL' := fun v ↦
      Circle.toUnits ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v))
    hδ (by positivity) hz1 hψ₁1 hψL1
  rw [hF₀C] at h1
  have hbℓ : b / ℓ₁ * ℓ₁ = b := by field_simp
  have hV : (weightedRowNorm ω V : ℝ) ≤ CV * δ := by
    calc (weightedRowNorm ω V : ℝ)
        ≤ Real.exp (ϑ / ℓ₁) * δ * (Fintype.card s * cw) +
          4 * (b / ℓ₁) * ((1 + Fintype.card s) / 2 * (2 * K * (2 * (ℓ₁ * δ)))) := h1
      _ ≤ Real.exp ϑ * δ * (Fintype.card s * cw) +
          4 * (b / ℓ₁) * ((1 + Fintype.card s) / 2 * (2 * K * (2 * (ℓ₁ * δ)))) := by
          gcongr
          exact div_le_self hϑ.le hℓ₁1
      _ = CV * δ := by
          rw [hCVdef, hKdef]
          linear_combination
            (16 * ((1 + Fintype.card s) / 2) * Real.exp (ϑ * (n + 1) * L) * δ) * hbℓ
  -- the Neumann series
  have hF'eq : F' = F₀ + V := by rw [hVdef]; abel
  have hC' : 0 ≤ C * ℓ₁ := by positivity
  have hη : 0 ≤ CV * δ := by positivity
  obtain ⟨hU', hN'⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hU₀
    (C := (C * ℓ₁).toNNReal) (η := (CV * δ).toNNReal)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC']; exact hrow₀)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hη]; exact hV)
    (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC',
        Real.coe_toNNReal _ hη]
      push_cast
      linarith)
  rw [← hF'eq] at hU' hN'
  refine ⟨hU', ?_, hV⟩
  rw [nonsing_inv_eq_ringInverse]
  calc (weightedRowNorm ω (Ring.inverse F') : ℝ) ≤ ((2 * (C * ℓ₁).toNNReal : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 hN'
    _ = 2 * (C * ℓ₁) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hC']
        norm_num

end SmallField

end AffineSignedPerm
