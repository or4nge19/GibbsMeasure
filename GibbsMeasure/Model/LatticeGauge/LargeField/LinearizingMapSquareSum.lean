/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverse
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC

/-!
# The linearizing map in the weighted sum norm

The bound (K1) `N₁(D y) ≤ C₁ n₂(y)` of the linearizing map `D` of the retained chart, at one
geometry: `N₁(X) = ∑_p s_p^{d-4} ‖X_p‖` over the retained rows `p = (j, c)`, `s_p = L^{K-j}`, and
`n₂(y) = ∑_l ℓ(l)⁻² ‖y_l‖²`.

* `sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds`: the rows at a site, summed with `s_p⁻²`;
* `sum_zpow_mul_norm_le_of_le_blockPairSum_sq`: `l²` row bounds give `N₁(X) ≤ C_q c_d n₂(χ)`;
* `norm_apply_le_blockPairSum_sq_of_fixedPoint`: the rows of a fixed point `D` obey them;
* `Multiscale.sum_zpow_mul_norm_le_of_fixedPoint`: (K1) at one geometry;
* `rates_of_two_add_mul_log_div_le`: the rates of the kernel sum at large separation.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The retained rows at a site, summed with `s⁻²`**: for `2 ≤ L` and a domain sequence, the
retained rows `p = (j, c)` such that the block of side `L^{K-j}` of `x` is one of the two blocks
of `c` satisfy `∑_p (L^{K-j})⁻² ≤ 2d / (1 - L⁻²) · ℓ(x)⁻²`: `retainedLevelBond` maps them
injectively to bonds of the levels with that property (`sum_inv_pow_sq_le_of_blockCorner`). -/
theorem sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (x : ι → ZMod (towerSize L N K)) :
    ∑ p ∈ (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)).filter
        (fun p ↦ towerIndex L N K p.1 x ∈
          ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)),
      (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 ≤
      2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L K Ω x)⁻¹) ^ 2 := by
  classical
  have hsum := sum_inv_pow_sq_le_of_blockCorner hL x
    (((univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)).filter
        (fun p ↦ towerIndex L N K p.1 x ∈
          ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _))).map
      ⟨fun p ↦ retainedLevelBond hΩ p.1 p.2, retainedLevelBond_injective hΩ⟩) ?_
  · rw [Finset.sum_map] at hsum
    exact hsum
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hc
    have hpi : (p.1 : ℕ) ≤ K := Nat.le_of_lt_succ p.1.2
    have hlb := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hbc := blockCorner_eq_towerCorner_towerIndex (L := L) (N := N) hpi x
    rcases Finset.mem_insert.1 (Finset.mem_filter.1 hp).2 with h | h
    · have e : blockCorner L (K - (p.1 : ℕ)) x = towerCorner L N K p.1 p.2.1.site := by
        rw [hbc, h]
      exact ⟨hlb.2.1 x e, Or.inl e⟩
    · have e : blockCorner L (K - (p.1 : ℕ)) x = towerCorner L N K p.1 p.2.1.site +
          (L ^ (K - (p.1 : ℕ))) • (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)) := by
        have t := towerCorner_add_nsmul_single (L := L) (N := N) hpi p.2.1.site p.2.1.dir 1
        rw [one_smul, one_mul] at t
        rw [hbc, Finset.mem_singleton.1 h]
        exact t
      exact ⟨hlb.2.2.1 x e, Or.inr e⟩

/-- **A retained row reads its two blocks at scale `L ‖Z‖`**: if `ℓ(l) ≤ S.weight l` on every link
and `L ≤ ϱ`, then for a retained row `c` of level `j` the restriction of `Z` to the links of the two
blocks of `c` satisfies `L^{K-j} ‖Z|_c‖ ≤ L ‖Z‖`: a site of those blocks has layer at least
`K - j - 1` (`sub_le_layer_add_one_of_towerIndex_mem_retainedBonds`). -/
theorem pow_mul_norm_blockRestrict_le_of_mem_retainedBonds {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (hS : ∀ l, layerScale L K Ω l.site ≤ S.weight l) {j : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hc : c ∈ retainedBonds L N K Ω j)
    (Z : ScaledSup S) :
    (L : ℝ) ^ (K - (j : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
        then ScaledSup.toFun Z l else 0‖ ≤ L * ‖Z‖ := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - (j : ℕ)) := pow_pos hLr _
  rw [mul_comm ((L : ℝ) ^ (K - (j : ℕ))), ← le_div_iff₀ hs0]
  refine (pi_norm_le_iff_of_nonneg
    (div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le)).2 fun l ↦ ?_
  split_ifs with hl
  · have hsite : towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hl.1
    have hlay := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc hsite
    have hsl : (L : ℝ) ^ (K - (j : ℕ)) ≤ L * S.weight l := by
      calc (L : ℝ) ^ (K - (j : ℕ)) ≤ (L : ℝ) ^ (layer K Ω l.site + 1) :=
            pow_le_pow_right₀ hL1 hlay
        _ = L * layerScale L K Ω l.site := by
            rw [layerScale, pow_succ, mul_comm]
        _ ≤ L * S.weight l := mul_le_mul_of_nonneg_left (hS l) hLr.le
    rw [le_div_iff₀ hs0]
    calc ‖ScaledSup.toFun Z l‖ * (L : ℝ) ^ (K - (j : ℕ)) ≤
          ‖ScaledSup.toFun Z l‖ * (L * S.weight l) :=
          mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
      _ = L * (S.weight l * ‖ScaledSup.toFun Z l‖) := by ring
      _ ≤ L * ‖Z‖ := mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le Z l) hLr.le
  · rw [norm_zero]
    exact div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le

/-- **The weighted sum of the rows from their `l²` bound on two blocks**: if every retained row
`p = (j, c)`, `s_p = L^{K-j}`, satisfies `‖X_p‖ ≤ C_q s_p^{2-d} ∑_{b ⊂ blocks(c)} ‖χ_b‖²`, then
`∑_p s_p^{d-4} ‖X_p‖ ≤ C_q · 2d / (1 - L⁻²) · ∑_l ℓ(l)⁻² ‖χ_l‖²`: exchange the sums and bound the
rows read by a link with `sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds`. -/
theorem sum_zpow_mul_norm_le_of_le_blockPairSum_sq {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {χ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hX : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖X p.1 p.2‖ ≤
      Cq * ((((L : ℝ) ^ Fintype.card ι) ^ (K - (p.1 : ℕ)))⁻¹ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 2) *
        blockPairSum (towerIndex L N K p.1) (fun b ↦ ‖χ b‖ ^ 2) p.2.1) :
    ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ≤
      Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) *
        ∑ l, (layerScale L K Ω l.site ^ 2)⁻¹ * ‖χ l‖ ^ 2 := by
  classical
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hpow : ∀ m : ℕ, ((L : ℝ) ^ m) ^ ((Fintype.card ι : ℤ) - 4) *
      ((((L : ℝ) ^ Fintype.card ι) ^ m)⁻¹ * ((L : ℝ) ^ m) ^ 2) = (((L : ℝ) ^ m)⁻¹) ^ 2 := by
    intro m
    have hs : (0 : ℝ) < (L : ℝ) ^ m := pow_pos hLr m
    rw [← pow_mul, mul_comm (Fintype.card ι) m, pow_mul, zpow_sub₀ hs.ne', zpow_natCast]
    field_simp
  have h1 : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ≤
        Cq * ∑ b ∈ univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          towerIndex L N K p.1 b.site ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
            towerIndex L N K p.1 (b.site + Pi.single b.dir 1) ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)),
          (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 * ‖χ b‖ ^ 2 := by
    intro p
    have hs := zpow_pos (pow_pos hLr (K - (p.1 : ℕ))) ((Fintype.card ι : ℤ) - 4)
    refine (mul_le_mul_of_nonneg_left (hX p) hs.le).trans (le_of_eq ?_)
    rw [blockPairSum_apply, ← Finset.mul_sum, ← hpow (K - (p.1 : ℕ))]
    generalize ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) = z
    ring
  have hF : ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ p ∈ (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)).filter (fun p ↦
          towerIndex L N K p.1 b.site ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
            towerIndex L N K p.1 (b.site + Pi.single b.dir 1) ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)),
        (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 ≤
      2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L K Ω b.site)⁻¹) ^ 2 :=
    fun b ↦ (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩)
      fun _ _ _ ↦ sq_nonneg _).trans
      (sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds hL hΩ b.site)
  have hswap := Finset.sum_comm' (s := (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)))
    (t' := (univ : Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι)))
    (t := fun p ↦ univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          towerIndex L N K p.1 b.site ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
            towerIndex L N K p.1 (b.site + Pi.single b.dir 1) ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)))
    (s' := fun b ↦ (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)).filter (fun p ↦
          towerIndex L N K p.1 b.site ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
            towerIndex L N K p.1 (b.site + Pi.single b.dir 1) ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)))
    (fun p b ↦ by simp only [Finset.mem_univ, Finset.mem_filter, true_and, and_true])
    (f := fun p b ↦ (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 * ‖χ b‖ ^ 2)
  have hstep : ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ p ∈ (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j)).filter (fun p ↦
          towerIndex L N K p.1 b.site ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
            towerIndex L N K p.1 (b.site + Pi.single b.dir 1) ∈
              ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)),
        (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 * ‖χ b‖ ^ 2 ≤
      2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L K Ω b.site)⁻¹) ^ 2 *
        ‖χ b‖ ^ 2 :=
    fun b ↦ (Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hF b) (sq_nonneg _))
  have hfin : Cq * ∑ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L K Ω b.site)⁻¹) ^ 2 *
        ‖χ b‖ ^ 2 = Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) *
          ∑ l, (layerScale L K Ω l.site ^ 2)⁻¹ * ‖χ l‖ ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inv_pow]
    ring
  refine (Finset.sum_le_sum fun p _ ↦ h1 p).trans ?_
  rw [← Finset.mul_sum, hswap, ← hfin]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hstep b) hCq

/-- **The absorption step of the weighted sum bound**: let `X(y)` be quadratically small,
`‖X(y)‖ ≤ 4 C₂ ‖y‖²`, with rows bounded as in `sum_zpow_mul_norm_le_of_le_blockPairSum_sq` at
`χ = y - H X(y)`, where `∑_l ℓ(l)⁻² ‖(H X)_l‖² ≤ C_H ∑_p s_p^{d-4} ‖X_p‖²`. If
`16 Q C_H C₂ r₁² ≤ 1`, `Q = C_q · 2d / (1 - L⁻²)`, then
`∑_p s_p^{d-4} ‖X(y)_p‖ ≤ 4 Q ∑_l ℓ(l)⁻² ‖y_l‖²` for `‖y‖ < r₁`. -/
theorem sum_zpow_mul_norm_le_of_blockPairSum_sq_of_kernel {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (Dl : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {Cq CH C₂ r₁ : ℝ} (hCq : 0 ≤ Cq) (hCH : 0 ≤ CH) (hC₂ : 0 ≤ C₂)
    (hH : ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
        CH * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2)
    (h55 : ∀ y : ScaledSup S, ‖y‖ < r₁ → ‖Dl y‖ ≤ 4 * C₂ * ‖y‖ ^ 2)
    (hrow : ∀ y : ScaledSup S, ‖y‖ < r₁ → ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖Dl y p.1 p.2‖ ≤ Cq * ((((L : ℝ) ^ Fintype.card ι) ^ (K - (p.1 : ℕ)))⁻¹ *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 2) * blockPairSum (towerIndex L N K p.1)
          (fun b ↦ ‖ScaledSup.toFun (y - H (Dl y)) b‖ ^ 2) p.2.1)
    (hr : 16 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))) * CH * C₂ * r₁ ^ 2 ≤ 1)
    (y : ScaledSup S) (hy : ‖y‖ < r₁) :
    ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ ≤
      4 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))) *
        ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2 := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLi : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < L by omega))
  have hLi0 : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hLr.le
  have hden : 0 < 1 - ((L : ℝ)⁻¹) ^ 2 := by nlinarith
  have hQ0 : 0 ≤ Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) :=
    mul_nonneg hCq (div_nonneg (by positivity) hden.le)
  have hN1 := sum_zpow_mul_norm_le_of_le_blockPairSum_sq hL hΩ hCq (hrow y hy)
  have hX : ‖Dl y‖ ≤ 4 * C₂ * r₁ ^ 2 := (h55 y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le 2) (by positivity))
  have hHX := hH (Dl y)
  have hN2 : ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ ^ 2 ≤
      ‖Dl y‖ * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hs := zpow_pos (pow_pos hLr (K - (p.1 : ℕ))) ((Fintype.card ι : ℤ) - 4)
    have hp : ‖Dl y p.1 p.2‖ ≤ ‖Dl y‖ :=
      (norm_le_pi_norm (Dl y p.1) p.2).trans (norm_le_pi_norm (Dl y) p.1)
    have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hs.le (norm_nonneg (Dl y p.1 p.2)))
    calc _ = ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ *
          ‖Dl y p.1 p.2‖ := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hχ : ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (y - H (Dl y)) l‖ ^ 2 ≤
      2 * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2 +
        2 * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H (Dl y)) l‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hw : 0 ≤ (layerScale L K Ω l.site ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    have ht := norm_sub_le (ScaledSup.toFun y l) (ScaledSup.toFun (H (Dl y)) l)
    have h0 := norm_nonneg (ScaledSup.toFun y l - ScaledSup.toFun (H (Dl y)) l)
    have h2 : ‖ScaledSup.toFun (y - H (Dl y)) l‖ ^ 2 ≤
        2 * ‖ScaledSup.toFun y l‖ ^ 2 + 2 * ‖ScaledSup.toFun (H (Dl y)) l‖ ^ 2 := by
      rw [ScaledSup.toFun_sub, Pi.sub_apply]
      nlinarith [sq_nonneg (‖ScaledSup.toFun y l‖ - ‖ScaledSup.toFun (H (Dl y)) l‖)]
    calc _ ≤ (layerScale L K Ω l.site ^ 2)⁻¹ * (2 * ‖ScaledSup.toFun y l‖ ^ 2 +
          2 * ‖ScaledSup.toFun (H (Dl y)) l‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hw
      _ = _ := by ring
  have hN1nn : 0 ≤ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (zpow_pos (pow_pos hLr (K - (p.1 : ℕ))) ((Fintype.card ι : ℤ) - 4)).le (norm_nonneg _)
  generalize ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ = N1
    at hN1 hN2 hN1nn ⊢
  generalize ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (y - H (Dl y)) l‖ ^ 2 = Nχ at hN1 hχ
  generalize ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H (Dl y)) l‖ ^ 2 = NH at hχ hHX
  generalize Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) = Q at hQ0 hr hN1 ⊢
  have k1 : NH ≤ CH * (4 * C₂ * r₁ ^ 2 * N1) := hHX.trans (mul_le_mul_of_nonneg_left
    (hN2.trans (mul_le_mul_of_nonneg_right hX hN1nn)) hCH)
  have k3 : N1 ≤ Q * (2 * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2 + 2 * NH) :=
    hN1.trans (mul_le_mul_of_nonneg_left hχ hQ0)
  have k4 : Q * NH ≤ Q * (CH * (4 * C₂ * r₁ ^ 2 * N1)) := mul_le_mul_of_nonneg_left k1 hQ0
  have k5 : (8 * Q * CH * C₂ * r₁ ^ 2) * N1 ≤ (1 / 2) * N1 :=
    mul_le_mul_of_nonneg_right (by linarith) hN1nn
  have e : Q * (CH * (4 * C₂ * r₁ ^ 2 * N1)) = (4 * Q * CH * C₂ * r₁ ^ 2) * N1 := by ring
  linarith

/-- **The derivative of the retained chart, row by row**: if the chart
`Φ Z = structureNewCoordC contourFamily W (retainedBonds …) Z` on `ScaledSup S` is differentiable
at `0`, then `Φ′(0) χ` at the row `(j, b)` is the derivative at `0` of that row applied to `χ`. -/
theorem fderiv_structureNewCoordC_toFun_apply [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (hd : DifferentiableAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
    (χ : ScaledSup S) (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) :
    fderiv ℂ (fun Z : ScaledSup S ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 χ j b =
      fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b) 0 (ScaledSup.toFun χ) := by
  let π : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] A :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) b).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun j : Fin (K + 1) ↦ retainedBonds L N K Ω j → A) j)
  have h1 : HasFDerivAt (fun Z : ScaledSup S ↦ π (structureNewCoordC contourFamily W
      (retainedBonds L N K Ω) (ScaledSup.toFun Z))) (π.comp (fderiv ℂ (fun Z : ScaledSup S ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)) 0 :=
    π.hasFDerivAt.comp 0 hd.hasFDerivAt
  have hg : DifferentiableAt ℂ (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
      towerNewCoordC contourFamily W j x b) ((ScaledSup.equiv S) 0) := by
    have h1' : DifferentiableAt ℂ (fun Z : ScaledSup S ↦ π (structureNewCoordC contourFamily W
        (retainedBonds L N K Ω) (ScaledSup.toFun Z))) ((ScaledSup.equiv S).symm
          ((ScaledSup.equiv S) 0)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact h1.differentiableAt
    exact h1'.comp _ (ScaledSup.equiv S).symm.differentiableAt
  have h2 := hg.hasFDerivAt.comp (0 : ScaledSup S) (ScaledSup.equiv S).hasFDerivAt
  have h4 := congrArg (fun T ↦ T χ) (h1.unique h2)
  have h5 : (ScaledSup.equiv S) (0 : ScaledSup S) = 0 := map_zero _
  rw [h5] at h4
  exact h4

/-- **The bound of a bond of the levels, read at a row of level `i`**: the conclusion `hN3` of
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond` at the bond of the
levels `(K - i, towerCorner c, μ)` of a link `c` of level `i ≤ K` is the bound at `c` itself
(`towerIndex_towerCorner`, along `K - (K - i) = i`). -/
theorem norm_towerNewCoordC_sub_sub_fderiv_le_of_isLevelBond_towerCorner {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {Cq ρ₂ : ℝ}
    (hN3 : ∀ {j : ℕ}, j ≤ K → ∀ {y : ι → ZMod (towerSize L N K)} {μ : ι},
      IsLevelBond Finset.univ L K Ω j y μ → ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K (K - j) l.site ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) ∧
            towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) then Z l else 0‖ < ρ₂ * ((L : ℝ) ^ j)⁻¹ →
      ‖towerNewCoordC contourFamily W (K - j) Z ⟨towerIndex L N K (K - j) y, μ⟩ -
          towerNewCoordC contourFamily W (K - j) 0 ⟨towerIndex L N K (K - j) y, μ⟩ -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W (K - j) x
            ⟨towerIndex L N K (K - j) y, μ⟩) 0 Z‖ ≤
        Cq * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
          blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖Z b‖ ^ 2)
            ⟨towerIndex L N K (K - j) y, μ⟩)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc : IsLevelBond Finset.univ L K Ω (K - i) (towerCorner L N K i c.site) c.dir)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hZ : ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      then Z l else 0‖ < ρ₂ * ((L : ℝ) ^ (K - i))⁻¹) :
    ‖towerNewCoordC contourFamily W i Z c - towerNewCoordC contourFamily W i 0 c -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z‖ ≤
      Cq * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i)) ^ 2) *
        blockPairSum (towerIndex L N K i) (fun b ↦ ‖Z b‖ ^ 2) c := by
  have key := hN3 (Nat.sub_le K i) hc Z
  generalize hm : K - (K - i) = m at key
  obtain rfl : m = i := by omega
  rw [towerIndex_towerCorner hi] at key
  exact key hZ

/-- **A fixed point of the retained chart, row by row**: if the chart `Φ` is differentiable at `0`
and `D(y) = Φ(y - H D(y)) - Φ′(0)(y - H D(y))`, `‖D(y)‖ ≤ 4 C₂ ‖y‖²` for `‖y‖ < r₁`, `0 < r₁`,
then every row of `D(y)` is the nonlinear part `Q_p(χ) - Q_p(0) - Q_p′(0) χ` of the row at
`χ = y - H D(y)` (`Φ(0) = 0` follows at `y = 0`). -/
theorem apply_eq_towerNewCoordC_sub_sub_fderiv_of_fixedPoint [FiniteDimensional ℂ A]
    {N K : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (Dl : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) {C₂ r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hd : DifferentiableAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
    (h55 : ∀ y : ScaledSup S, ‖y‖ < r₁ → ‖Dl y‖ ≤ 4 * C₂ * ‖y‖ ^ 2)
    (hfix : ∀ y : ScaledSup S, ‖y‖ < r₁ → Dl y =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (ScaledSup.toFun (y - H (Dl y))) -
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
            (y - H (Dl y)))
    (y : ScaledSup S) (hy : ‖y‖ < r₁) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) :
    Dl y p.1 p.2 =
      towerNewCoordC contourFamily W p.1 (ScaledSup.toFun (y - H (Dl y))) p.2.1 -
        towerNewCoordC contourFamily W p.1 0 p.2.1 -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W p.1 x p.2.1) 0
          (ScaledSup.toFun (y - H (Dl y))) := by
  have hD0 : Dl 0 = 0 := by
    have h := h55 0 (by rw [norm_zero]; exact hr₁)
    have h' : 4 * C₂ * ‖(0 : ScaledSup S)‖ ^ 2 = 0 := by rw [norm_zero]; ring
    exact norm_le_zero_iff.1 (h.trans h'.le)
  have hΦ0 : structureNewCoordC contourFamily W (retainedBonds L N K Ω) 0 = 0 := by
    have h := hfix 0 (by rw [norm_zero]; exact hr₁)
    simp only [hD0, map_zero, sub_zero, ScaledSup.toFun_zero] at h
    exact h.symm
  have h0 : towerNewCoordC contourFamily W p.1 0 p.2.1 = 0 :=
    congrFun (congrFun hΦ0 p.1) p.2
  rw [congrFun (congrFun (hfix y hy) p.1) p.2, Pi.sub_apply, Pi.sub_apply,
    fderiv_structureNewCoordC_toFun_apply W hd _ p.1 p.2, h0, sub_zero]
  rfl

/-- **The rows of a fixed point of the retained chart in the `l²` form**: let `Φ` be the chart
of the retained rows on `ScaledSup S` (`ℓ(l) ≤ S.weight l`, `L ≤ ϱ`), differentiable at `0`, whose
rows at the bonds of the levels obey the bound `hN3` (the conclusion of
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond`), and let
`D(y) = Φ(y - H D(y)) - Φ′(0)(y - H D(y))` with `‖D(y)‖ ≤ 4 C₂ ‖y‖²` for `‖y‖ < r₁`, `‖H‖ ≤ η`,
`L (r₁ + 4 η C₂ r₁²) ≤ ρ₂`. Then every retained row `p` satisfies
`‖D(y)_p‖ ≤ C_q s_p^{2-d} ∑_{b ⊂ blocks(p)} ‖(y - H D(y))_b‖²`, `s_p = L^{K-j(p)}`. -/
theorem norm_apply_le_blockPairSum_sq_of_fixedPoint [FiniteDimensional ℂ A] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (hS : ∀ l, layerScale L K Ω l.site ≤ S.weight l)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (Dl : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {Cq ρ₂ C₂ η r₁ : ℝ} (hC₂ : 0 ≤ C₂) (hr₁ : 0 < r₁) (hη : ‖H‖ ≤ η)
    (hrL : (L : ℝ) * (r₁ + η * (4 * C₂ * r₁ ^ 2)) ≤ ρ₂)
    (hN3 : ∀ {j : ℕ}, j ≤ K → ∀ {y : ι → ZMod (towerSize L N K)} {μ : ι},
      IsLevelBond Finset.univ L K Ω j y μ → ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K (K - j) l.site ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) ∧
            towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) then Z l else 0‖ < ρ₂ * ((L : ℝ) ^ j)⁻¹ →
      ‖towerNewCoordC contourFamily W (K - j) Z ⟨towerIndex L N K (K - j) y, μ⟩ -
          towerNewCoordC contourFamily W (K - j) 0 ⟨towerIndex L N K (K - j) y, μ⟩ -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W (K - j) x
            ⟨towerIndex L N K (K - j) y, μ⟩) 0 Z‖ ≤
        Cq * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
          blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖Z b‖ ^ 2)
            ⟨towerIndex L N K (K - j) y, μ⟩)
    (hd : DifferentiableAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
    (h55 : ∀ y : ScaledSup S, ‖y‖ < r₁ → ‖Dl y‖ ≤ 4 * C₂ * ‖y‖ ^ 2)
    (hfix : ∀ y : ScaledSup S, ‖y‖ < r₁ → Dl y =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (ScaledSup.toFun (y - H (Dl y))) -
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
            (y - H (Dl y)))
    (y : ScaledSup S) (hy : ‖y‖ < r₁) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) :
    ‖Dl y p.1 p.2‖ ≤ Cq * ((((L : ℝ) ^ Fintype.card ι) ^ (K - (p.1 : ℕ)))⁻¹ *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 2) * blockPairSum (towerIndex L N K p.1)
          (fun b ↦ ‖ScaledSup.toFun (y - H (Dl y)) b‖ ^ 2) p.2.1 := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hHD : ‖H (Dl y)‖ ≤ η * (4 * C₂ * r₁ ^ 2) :=
    (H.le_opNorm _).trans (mul_le_mul hη ((h55 y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) (by positivity))) (norm_nonneg _)
      ((norm_nonneg H).trans hη))
  have hχn : ‖y - H (Dl y)‖ < r₁ + η * (4 * C₂ * r₁ ^ 2) :=
    (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hy hHD)
  have hsmall : (L : ℝ) * ‖y - H (Dl y)‖ < ρ₂ := (mul_lt_mul_of_pos_left hχn hLr).trans_le hrL
  have hcyl := pow_mul_norm_blockRestrict_le_of_mem_retainedBonds hΩ hϱ hS p.2.2 (y - H (Dl y))
  have hs := pow_pos hLr (K - (p.1 : ℕ))
  have hrestr : ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      if towerIndex L N K p.1 l.site ∈
          ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _) ∧
        towerIndex L N K p.1 (l.site + Pi.single l.dir 1) ∈
          ({p.2.1.site, p.2.1.site + Pi.single p.2.1.dir 1} : Finset _)
      then ScaledSup.toFun (y - H (Dl y)) l else 0‖ < ρ₂ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hs]
    linarith
  rw [apply_eq_towerNewCoordC_sub_sub_fderiv_of_fixedPoint W H Dl hr₁ hd h55 hfix y hy p]
  exact norm_towerNewCoordC_sub_sub_fderiv_le_of_isLevelBond_towerCorner W hN3
    (Nat.le_of_lt_succ p.1.2) p.2.1 (isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2) _ hrestr

/-- **(K1): the weighted sum norm of the linearizing map by the `l²` norm of the field**, at one
geometry, from the conclusions of
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond` (`hN3`), of
`sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay` (`hH`), of (55) (`h55`) and of the
fixed-point equation (49) of `D` (`hfix`, e.g. `D = linearizingMap (Φ - Φ′(0)) H`,
`linearizingMap_spec`): if `L (r₁ + 4 η C₂ r₁²) ≤ ρ₂` and `16 Q C_H C₂ r₁² ≤ 1`,
`Q = C_q · 2d / (1 - L⁻²)`, then for `‖y‖ < r₁`,
`∑_p s_p^{d-4} ‖D(y)_p‖ ≤ 4 Q ∑_l ℓ(l)⁻² ‖y_l‖²`, `s_p = L^{K-j(p)}`. -/
theorem Multiscale.sum_zpow_mul_norm_le_of_fixedPoint [FiniteDimensional ℂ A] (hL : 2 ≤ L)
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (hS : ∀ l, layerScale L K Ω l.site ≤ S.weight l)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (Dl : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {Cq CH ρ₂ C₂ η r₁ : ℝ} (hCq : 0 ≤ Cq) (hCH : 0 ≤ CH) (hC₂ : 0 ≤ C₂) (hr₁ : 0 < r₁)
    (hη : ‖H‖ ≤ η) (hrL : (L : ℝ) * (r₁ + η * (4 * C₂ * r₁ ^ 2)) ≤ ρ₂)
    (hr : 16 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))) * CH * C₂ * r₁ ^ 2 ≤ 1)
    (hN3 : ∀ {j : ℕ}, j ≤ K → ∀ {y : ι → ZMod (towerSize L N K)} {μ : ι},
      IsLevelBond Finset.univ L K Ω j y μ → ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K (K - j) l.site ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) ∧
            towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) then Z l else 0‖ < ρ₂ * ((L : ℝ) ^ j)⁻¹ →
      ‖towerNewCoordC contourFamily W (K - j) Z ⟨towerIndex L N K (K - j) y, μ⟩ -
          towerNewCoordC contourFamily W (K - j) 0 ⟨towerIndex L N K (K - j) y, μ⟩ -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W (K - j) x
            ⟨towerIndex L N K (K - j) y, μ⟩) 0 Z‖ ≤
        Cq * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
          blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖Z b‖ ^ 2)
            ⟨towerIndex L N K (K - j) y, μ⟩)
    (hH : ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
        CH * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2)
    (hd : DifferentiableAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
    (h55 : ∀ y : ScaledSup S, ‖y‖ < r₁ → ‖Dl y‖ ≤ 4 * C₂ * ‖y‖ ^ 2)
    (hfix : ∀ y : ScaledSup S, ‖y‖ < r₁ → Dl y =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (ScaledSup.toFun (y - H (Dl y))) -
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
            (y - H (Dl y)))
    (y : ScaledSup S) (hy : ‖y‖ < r₁) :
    ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ ≤
      4 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))) *
        ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2 :=
  sum_zpow_mul_norm_le_of_blockPairSum_sq_of_kernel hL hΩ H Dl hCq hCH hC₂ hH h55
    (fun y' hy' p ↦ norm_apply_le_blockPairSum_sq_of_fixedPoint hΩ hϱ W hS H Dl hC₂ hr₁ hη hrL
      hN3 hd h55 hfix y' hy' p) hr y hy

/-- **The rates of the kernel sum at large separation** (a regime implication for
`sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay`): for a kernel rate `δ₀ > 0`, the rates
`ν = δ₀ / 2` and `b = δ₀` satisfy all its rate conditions once `ϱ ≥ 2 + 64 (d + 2) log L / δ₀`. -/
theorem rates_of_two_add_mul_log_div_le (d : ℕ) {L : ℕ} (hL : 1 ≤ L) {δ₀ ϱ : ℝ} (hδ₀ : 0 < δ₀)
    (hϱ : 2 + 64 * ((d : ℝ) + 2) * Real.log L / δ₀ ≤ ϱ) :
    1 < ϱ ∧ 0 < δ₀ / 2 ∧ δ₀ / 2 + ((d : ℝ) + 2) * (Real.log L / (ϱ - 1)) ≤ δ₀ ∧
      2 * d * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) ∧ 0 < δ₀ ∧ Real.log L / (ϱ - 1) ≤ δ₀ / 2 ∧
      2 * d * Real.log L ≤ δ₀ / 2 / 4 / 2 * (ϱ - 1) ∧ δ₀ ≤ δ₀ := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM : 0 ≤ 64 * ((d : ℝ) + 2) * Real.log L / δ₀ := by positivity
  have ht : 1 ≤ ϱ - 1 := by linarith
  have ht0 : 0 < ϱ - 1 := by linarith
  have hkey : 64 * ((d : ℝ) + 2) * Real.log L ≤ δ₀ * (ϱ - 1) := by
    have h1 : 64 * ((d : ℝ) + 2) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₀] at h1
    linarith
  have hdl : 0 ≤ (d : ℝ) * Real.log L := mul_nonneg hd hlog
  have hq : ((d : ℝ) + 2) * (Real.log L / (ϱ - 1)) ≤ δ₀ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht0]
    nlinarith
  have hθ : Real.log L / (ϱ - 1) ≤ δ₀ / 2 := by
    rw [div_le_iff₀ ht0]
    nlinarith
  refine ⟨by linarith, by positivity, by linarith, by nlinarith, hδ₀, hθ, by nlinarith, le_rfl⟩

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_pow_sq_le_of_towerIndex_mem_retainedBonds

/-- info: 'LatticeGauge.pow_mul_norm_blockRestrict_le_of_mem_retainedBonds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pow_mul_norm_blockRestrict_le_of_mem_retainedBonds

/-- info: 'LatticeGauge.sum_zpow_mul_norm_le_of_le_blockPairSum_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_zpow_mul_norm_le_of_le_blockPairSum_sq

/-- info: 'LatticeGauge.sum_zpow_mul_norm_le_of_blockPairSum_sq_of_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_zpow_mul_norm_le_of_blockPairSum_sq_of_kernel

/-- info: 'LatticeGauge.fderiv_structureNewCoordC_toFun_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_structureNewCoordC_toFun_apply

/-- info: 'LatticeGauge.norm_apply_le_blockPairSum_sq_of_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_apply_le_blockPairSum_sq_of_fixedPoint

/-- info: 'LatticeGauge.Multiscale.sum_zpow_mul_norm_le_of_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Multiscale.sum_zpow_mul_norm_le_of_fixedPoint

/-- info: 'LatticeGauge.norm_towerNewCoordC_sub_sub_fderiv_le_of_isLevelBond_towerCorner' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_towerNewCoordC_sub_sub_fderiv_le_of_isLevelBond_towerCorner

/-- info: 'LatticeGauge.apply_eq_towerNewCoordC_sub_sub_fderiv_of_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms apply_eq_towerNewCoordC_sub_sub_fderiv_of_fixedPoint

/-- info: 'LatticeGauge.rates_of_two_add_mul_log_div_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rates_of_two_add_mul_log_div_le

end LatticeGauge
