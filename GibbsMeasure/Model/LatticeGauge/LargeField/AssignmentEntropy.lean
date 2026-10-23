/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The assignment entropy of the old-term transitions

The localisations of the large-field operation of T. Bałaban, CMP 122 (1989) 355, (1.61)–(1.69),
attach to a stored term with anchor `A` finite families `y` of localisation **atoms** (cut cells
and corridors, each with an attachment cell, a mass `n(α) ≥ 1` and an envelope), file the
outcome under a new label `L(A, y)`, and pay `e^{-λ q(y)}`, `q(y) = ∑_{α ∈ y} n(α)`. Summing over
the assignments needs a count of the atoms; CMP 122b gives none. This file proves the sum under
explicit counting hypotheses (research note RS8 Theorem 6.3; [CA] I
`4.21:lem-source-anchored-sums`).

**Theorem** (`sum_assignment_le`, RS8 (6.15)). Suppose the filed label lies in
`A ∪ ⋃_{α ∈ y} E_α` and `d(L(A, y)) ≤ d(A) + c_ℓ q(y)`, the anchors have `|A| ≤ c_d (d(A) + 1)`
and `d(A) ≥ 0`, and, with `μ = λ - r c_ℓ` and `w(α) = e^{-μ n(α)}`, the atoms attached at one
cell have total weight at most `u` and the atoms whose envelope contains a given cell `Q` have
total weight at most `V`. If `c_d u ≤ s` and `∑_{A ∋ c} a_A e^{(r + s) d(A)} ≤ N_a` at every
cell `c`, then for every output cell `Q`
`∑_A ∑_{y : Q ∈ L(A, y)} a_A e^{-λ q(y)} e^{r d(L(A, y))} ≤ e^{c_d u} (1 + V) N_a`.

The counts: `sum_weight_attached_le` derives `u = z/(1 - z)`, `z = B e^{-μ} < 1`, from at most
`B^n` atoms of mass `n` at one cell (RS8 (6.11), (6.17)). The product bound
`∑_{y ⊆ S} ∏_{α ∈ y} w(α) ≤ e^{∑_S w}` is `sum_powerset_prod_le_exp` (RS8 (6.18)).

**Owed for the physical transitions** (register row W118-9): that the actual (T), preparation
and (R) readers satisfy the complete-atom count and the envelope and label hypotheses (RS8 §6.5,
leaves `L-old`, `L-(δ)`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-! ### Sums over subfamilies -/

section Powerset

variable {Atom : Type*} [DecidableEq Atom]

omit [DecidableEq Atom] in
/-- **Sums over subfamilies of products of weights** (RS8 (6.18)):
`∑_{y ⊆ S} ∏_{α ∈ y} w(α) = ∏_{α ∈ S} (1 + w(α)) ≤ exp (∑_{α ∈ S} w(α))` for `w ≥ 0`. -/
theorem sum_powerset_prod_le_exp (S : Finset Atom) {w : Atom → ℝ} (hw : ∀ α ∈ S, 0 ≤ w α) :
    ∑ y ∈ S.powerset, ∏ α ∈ y, w α ≤ Real.exp (∑ α ∈ S, w α) := by
  rw [← prod_one_add, Real.exp_sum]
  refine prod_le_prod₀ (fun α hα ↦ by linarith [hw α hα]) fun α _ ↦ ?_
  linarith [Real.add_one_le_exp (w α)]

/-- **Subfamilies containing a given atom**:
`∑_{y ⊆ S, α ∈ y} ∏_{β ∈ y} w(β) ≤ w(α) exp (∑_{β ∈ S} w(β))` for `w ≥ 0` and `α ∈ S`. -/
theorem sum_powerset_filter_mem_prod_le (S : Finset Atom) {w : Atom → ℝ}
    (hw : ∀ α ∈ S, 0 ≤ w α) {α : Atom} (hα : α ∈ S) :
    ∑ y ∈ S.powerset.filter (α ∈ ·), ∏ β ∈ y, w β ≤ w α * Real.exp (∑ β ∈ S, w β) := by
  have hS : S = insert α (S.erase α) := (insert_erase hα).symm
  have hα' : α ∉ S.erase α := notMem_erase α S
  have hw' : ∀ β ∈ S.erase α, 0 ≤ w β := fun β hβ ↦ hw β (mem_of_mem_erase hβ)
  rw [sum_filter, hS, sum_powerset_insert hα']
  have h1 : ∑ t ∈ (S.erase α).powerset, (if α ∈ t then ∏ β ∈ t, w β else 0) = 0 :=
    sum_eq_zero fun t ht ↦ by
      rw [ite_eq_right fun h ↦ hα' (mem_powerset.1 ht h)]
  have h2 : ∑ t ∈ (S.erase α).powerset,
      (if α ∈ insert α t then ∏ β ∈ insert α t, w β else 0) =
        w α * ∑ t ∈ (S.erase α).powerset, ∏ β ∈ t, w β := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [ite_eq_left (mem_insert_self α t), prod_insert fun h ↦ hα' (mem_powerset.1 ht h)]
  rw [h1, h2, zero_add]
  refine mul_le_mul_of_nonneg_left ((sum_powerset_prod_le_exp _ hw').trans ?_) (hw α hα)
  refine Real.exp_le_exp.2 ?_
  rw [← hS]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset α S) fun β hβ _ ↦ hw β hβ

end Powerset

/-! ### The count of the atoms at one cell -/

/-- **The weight of the atoms at one cell** (RS8 (6.11), (6.17)): if there are at most `B^n`
atoms of mass `n ≥ 1` in a finite family, and `z = B e^{-μ} < 1`, then
`∑_α e^{-μ n(α)} ≤ z / (1 - z)`. -/
theorem sum_weight_attached_le {Atom : Type*} (T : Finset Atom) (mass : Atom → ℕ)
    (hmass : ∀ α ∈ T, 1 ≤ mass α) {B μ : ℝ} (hB : 0 ≤ B)
    (hcount : ∀ m, ((T.filter (mass · = m)).card : ℝ) ≤ B ^ m)
    (hz : B * Real.exp (-μ) < 1) :
    ∑ α ∈ T, Real.exp (-μ * mass α) ≤ B * Real.exp (-μ) / (1 - B * Real.exp (-μ)) := by
  classical
  set z := B * Real.exp (-μ) with hzdef
  have hz0 : 0 ≤ z := mul_nonneg hB (Real.exp_pos _).le
  set M := T.sup mass
  -- group the atoms by mass
  have hgroup : ∑ α ∈ T, Real.exp (-μ * mass α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ α ∈ T.filter (mass · = m), Real.exp (-μ * mass α) := by
    rw [sum_fiberwise_of_maps_to]
    intro α hα
    exact mem_Icc.2 ⟨hmass α hα, le_sup hα⟩
  have hm : ∀ m ∈ Finset.Icc 1 M, ∑ α ∈ T.filter (mass · = m), Real.exp (-μ * mass α) ≤ z ^ m := by
    intro m _
    have hconst : ∑ α ∈ T.filter (mass · = m), Real.exp (-μ * mass α) =
        ((T.filter (mass · = m)).card : ℝ) * Real.exp (-μ * m) := by
      rw [sum_congr rfl fun α hα ↦ by rw [(mem_filter.1 hα).2], sum_const, nsmul_eq_mul]
    rw [hconst, hzdef, mul_pow, ← Real.exp_nat_mul]
    have : Real.exp (-μ * m) = Real.exp (m * -μ) := by ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (hcount m) (Real.exp_pos _).le
  rw [hgroup]
  refine (sum_le_sum hm).trans ?_
  -- a geometric series starting at `1`, reindexed by `m ↦ m - 1`
  have hinj : Set.InjOn (fun m : ℕ ↦ m - 1) (Finset.Icc 1 M : Set ℕ) := by
    intro m hm m' hm' h
    have := (mem_Icc.1 hm).1
    have := (mem_Icc.1 hm').1
    simp only at h
    omega
  have hre : ∑ m ∈ Finset.Icc 1 M, z ^ m = z * ∑ k ∈ (Finset.Icc 1 M).image (· - 1), z ^ k := by
    rw [sum_image hinj, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have := (mem_Icc.1 hm).1
    rw [← pow_succ']
    congr 1
    omega
  have hsum : Summable fun k : ℕ ↦ z ^ k := summable_geometric_of_lt_one hz0 hz
  have hle : ∑ k ∈ (Finset.Icc 1 M).image (· - 1), z ^ k ≤ (1 - z)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hz0 hz]
    exact hsum.sum_le_tsum _ fun k _ ↦ pow_nonneg hz0 _
  rw [hre, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hle hz0

/-! ### The assignment sum -/

section Assignment

variable {Cell Atom : Type*} [DecidableEq Cell] [Fintype Atom] [DecidableEq Atom]

/-- **The atoms attached at the cells of `A`.** -/
def attachedAtoms (attach : Atom → Cell) (A : Finset Cell) : Finset Atom :=
  univ.filter fun α ↦ attach α ∈ A

omit [DecidableEq Atom] in
/-- **The cube-anchored assignment sum** (RS8 Theorem 6.3, (6.15)): see the module
documentation. The sum is over the source labels `A ∈ src` and the assignments `y` of atoms
attached in `A` whose filed label `L(A, y)` contains the output cell `Q`. -/
theorem sum_assignment_le (src : Finset (Finset Cell)) (a d : Finset Cell → ℝ)
    (attach : Atom → Cell) (mass : Atom → ℕ) (env : Atom → Finset Cell)
    (Lab : Finset Cell → Finset Atom → Finset Cell) {lam r s cℓ cd u V Na : ℝ}
    (ha : ∀ A ∈ src, 0 ≤ a A) (hd : ∀ A ∈ src, 0 ≤ d A) (hr : 0 ≤ r)
    (hL : ∀ A ∈ src, ∀ y ⊆ attachedAtoms attach A, Lab A y ⊆ A ∪ y.biUnion env)
    (hdL : ∀ A ∈ src, ∀ y ⊆ attachedAtoms attach A,
      d (Lab A y) ≤ d A + cℓ * ∑ α ∈ y, (mass α : ℝ))
    (hcard : ∀ A ∈ src, (A.card : ℝ) ≤ cd * (d A + 1))
    (hu : ∀ c, ∑ α ∈ univ.filter (attach · = c), Real.exp (-(lam - r * cℓ) * mass α) ≤ u)
    (hV : ∀ Q, ∑ α ∈ univ.filter (fun α ↦ Q ∈ env α), Real.exp (-(lam - r * cℓ) * mass α) ≤ V)
    (hs : cd * u ≤ s) (hu0 : 0 ≤ u)
    (hnorm : ∀ c, ∑ A ∈ src.filter (c ∈ ·), a A * Real.exp ((r + s) * d A) ≤ Na) (Q : Cell) :
    ∑ A ∈ src, ∑ y ∈ (attachedAtoms attach A).powerset.filter (fun y ↦ Q ∈ Lab A y),
      a A * Real.exp (-lam * ∑ α ∈ y, (mass α : ℝ)) * Real.exp (r * d (Lab A y)) ≤
        Real.exp (cd * u) * (1 + V) * Na := by
  classical
  set μ := lam - r * cℓ
  set w : Atom → ℝ := fun α ↦ Real.exp (-μ * mass α)
  have hw : ∀ α, 0 ≤ w α := fun α ↦ (Real.exp_pos _).le
  -- the weight of one assignment
  have hterm : ∀ A ∈ src, ∀ y ⊆ attachedAtoms attach A,
      a A * Real.exp (-lam * ∑ α ∈ y, (mass α : ℝ)) * Real.exp (r * d (Lab A y)) ≤
        a A * Real.exp (r * d A) * ∏ α ∈ y, w α := by
    intro A hA y hy
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (ha A hA)
    have hprod : ∏ α ∈ y, w α = Real.exp (-μ * ∑ α ∈ y, (mass α : ℝ)) := by
      rw [mul_sum, Real.exp_sum]
    rw [hprod, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hdL A hA y hy) hr
    simp only [μ]
    nlinarith
  -- the total weight of the atoms attached in an anchor
  have hW : ∀ A ∈ src, Real.exp (∑ α ∈ attachedAtoms attach A, w α) ≤
      Real.exp (cd * u) * Real.exp (s * d A) := by
    intro A hA
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hgroup : ∑ α ∈ attachedAtoms attach A, w α =
        ∑ c ∈ A, ∑ α ∈ (attachedAtoms attach A).filter (attach · = c), w α := by
      rw [sum_fiberwise_of_maps_to]
      intro α hα
      exact (mem_filter.1 hα).2
    have hcell : ∀ c ∈ A, ∑ α ∈ (attachedAtoms attach A).filter (attach · = c), w α ≤ u := by
      intro c _
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun α _ _ ↦ hw α) (hu c)
      intro α hα
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα).2⟩
    have h1 : ∑ α ∈ attachedAtoms attach A, w α ≤ A.card * u := by
      rw [hgroup]
      refine (sum_le_sum hcell).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    have h2 : (A.card : ℝ) * u ≤ cd * (d A + 1) * u := mul_le_mul_of_nonneg_right (hcard A hA) hu0
    have h3 : cd * u * d A ≤ s * d A := mul_le_mul_of_nonneg_right hs (hd A hA)
    nlinarith
  have hNa0 : 0 ≤ Na := le_trans (sum_nonneg fun A hA ↦ mul_nonneg (ha A (mem_filter.1 hA).1)
    (Real.exp_pos _).le) (hnorm Q)
  have hE : 0 ≤ Real.exp (cd * u) := (Real.exp_pos _).le
  -- the atoms of an anchor whose envelope contains `Q`
  set G : Finset Cell → Finset Atom := fun A ↦ (attachedAtoms attach A).filter (Q ∈ env ·)
  -- one anchor: the bound on all its assignments
  have hall : ∀ A ∈ src, ∑ y ∈ (attachedAtoms attach A).powerset.filter (fun y ↦ Q ∈ Lab A y),
      a A * Real.exp (-lam * ∑ α ∈ y, (mass α : ℝ)) * Real.exp (r * d (Lab A y)) ≤
        a A * Real.exp (r * d A) * ∑ y ∈ (attachedAtoms attach A).powerset.filter
          (fun y ↦ Q ∈ Lab A y), ∏ α ∈ y, w α := by
    intro A hA
    rw [mul_sum]
    exact sum_le_sum fun y hy ↦ hterm A hA y (mem_powerset.1 (mem_filter.1 hy).1)
  have hcoef : ∀ A ∈ src, a A * Real.exp (r * d A) *
      Real.exp (∑ α ∈ attachedAtoms attach A, w α) ≤
        Real.exp (cd * u) * (a A * Real.exp ((r + s) * d A)) := by
    intro A hA
    have h := mul_le_mul_of_nonneg_left (hW A hA)
      (mul_nonneg (ha A hA) (Real.exp_pos (r * d A)).le)
    refine h.trans_eq ?_
    rw [add_mul, Real.exp_add]
    ring
  -- anchors containing `Q`
  have hin : ∀ A ∈ src.filter (Q ∈ ·),
      ∑ y ∈ (attachedAtoms attach A).powerset.filter (fun y ↦ Q ∈ Lab A y),
        a A * Real.exp (-lam * ∑ α ∈ y, (mass α : ℝ)) * Real.exp (r * d (Lab A y)) ≤
          Real.exp (cd * u) * (a A * Real.exp ((r + s) * d A)) := by
    intro A hA'
    have hA := (mem_filter.1 hA').1
    refine (hall A hA).trans (le_trans ?_ (hcoef A hA))
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha A hA) (Real.exp_pos _).le)
    refine le_trans ?_ (sum_powerset_prod_le_exp _ fun α _ ↦ hw α)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦
      prod_nonneg fun α _ ↦ hw α
  -- anchors not containing `Q`: some atom of the assignment has `Q` in its envelope
  have hout : ∀ A ∈ src.filter (Q ∉ ·),
      ∑ y ∈ (attachedAtoms attach A).powerset.filter (fun y ↦ Q ∈ Lab A y),
        a A * Real.exp (-lam * ∑ α ∈ y, (mass α : ℝ)) * Real.exp (r * d (Lab A y)) ≤
          Real.exp (cd * u) * (a A * Real.exp ((r + s) * d A)) * ∑ α ∈ G A, w α := by
    intro A hA'
    obtain ⟨hA, hQA⟩ := mem_filter.1 hA'
    refine (hall A hA).trans ?_
    have hcov : ∑ y ∈ (attachedAtoms attach A).powerset.filter (fun y ↦ Q ∈ Lab A y),
        ∏ α ∈ y, w α ≤ ∑ α ∈ G A, ∑ y ∈ (attachedAtoms attach A).powerset.filter (α ∈ ·),
          ∏ β ∈ y, w β := by
      rw [sum_comm' (t' := (attachedAtoms attach A).powerset)
        (s' := fun y ↦ (G A).filter (· ∈ y)) (t := fun α ↦ (attachedAtoms attach A).powerset.filter
          (α ∈ ·)) (fun α y ↦ by simp only [mem_filter]; tauto)]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun y ↦ Q ∈ Lab A y) _) fun y _ _ ↦
          sum_nonneg fun α _ ↦ prod_nonneg fun β _ ↦ hw β)
      refine sum_le_sum fun y hy ↦ ?_
      obtain ⟨hy₁, hQy⟩ := mem_filter.1 hy
      have hyA := mem_powerset.1 hy₁
      obtain ⟨α, hαy, hQα⟩ : ∃ α ∈ y, Q ∈ env α := by
        rcases mem_union.1 (hL A hA y hyA hQy) with h | h
        · exact absurd h hQA
        · obtain ⟨α, hα, hQ⟩ := mem_biUnion.1 h
          exact ⟨α, hα, hQ⟩
      have hαG : α ∈ (G A).filter (· ∈ y) := mem_filter.2 ⟨mem_filter.2 ⟨hyA hαy, hQα⟩, hαy⟩
      exact single_le_sum (f := fun _ ↦ ∏ β ∈ y, w β) (fun _ _ ↦ prod_nonneg fun β _ ↦ hw β) hαG
    have hmem : ∑ α ∈ G A, ∑ y ∈ (attachedAtoms attach A).powerset.filter (α ∈ ·),
        ∏ β ∈ y, w β ≤ (∑ α ∈ G A, w α) * Real.exp (∑ α ∈ attachedAtoms attach A, w α) := by
      rw [sum_mul]
      exact sum_le_sum fun α hα ↦ sum_powerset_filter_mem_prod_le _ (fun β _ ↦ hw β)
        (mem_filter.1 hα).1
    calc a A * Real.exp (r * d A) * ∑ y ∈ (attachedAtoms attach A).powerset.filter
          (fun y ↦ Q ∈ Lab A y), ∏ α ∈ y, w α
        ≤ a A * Real.exp (r * d A) * ((∑ α ∈ G A, w α) *
            Real.exp (∑ α ∈ attachedAtoms attach A, w α)) :=
          mul_le_mul_of_nonneg_left (hcov.trans hmem)
            (mul_nonneg (ha A hA) (Real.exp_pos _).le)
      _ = a A * Real.exp (r * d A) * Real.exp (∑ α ∈ attachedAtoms attach A, w α) *
            ∑ α ∈ G A, w α := by ring
      _ ≤ Real.exp (cd * u) * (a A * Real.exp ((r + s) * d A)) * ∑ α ∈ G A, w α :=
          mul_le_mul_of_nonneg_right (hcoef A hA) (sum_nonneg fun α _ ↦ hw α)
  -- the envelope sum, regrouped by atoms
  have hswap : ∑ A ∈ src, a A * Real.exp ((r + s) * d A) * ∑ α ∈ G A, w α ≤ V * Na := by
    have heq : ∑ A ∈ src, a A * Real.exp ((r + s) * d A) * ∑ α ∈ G A, w α =
        ∑ α ∈ univ.filter (fun α ↦ Q ∈ env α), w α *
          ∑ A ∈ src.filter (attach α ∈ ·), a A * Real.exp ((r + s) * d A) := by
      simp_rw [mul_sum]
      rw [sum_comm' (t' := univ.filter (fun α ↦ Q ∈ env α))
        (s' := fun α ↦ src.filter (attach α ∈ ·))]
      · exact sum_congr rfl fun α _ ↦ sum_congr rfl fun A _ ↦ by ring
      · intro A α
        simp only [G, attachedAtoms, mem_filter, mem_univ, true_and]
        tauto
    rw [heq]
    calc ∑ α ∈ univ.filter (fun α ↦ Q ∈ env α), w α *
          ∑ A ∈ src.filter (attach α ∈ ·), a A * Real.exp ((r + s) * d A)
        ≤ ∑ α ∈ univ.filter (fun α ↦ Q ∈ env α), w α * Na :=
          sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hnorm (attach α)) (hw α)
      _ = (∑ α ∈ univ.filter (fun α ↦ Q ∈ env α), w α) * Na := (sum_mul _ _ _).symm
      _ ≤ V * Na := mul_le_mul_of_nonneg_right (hV Q) hNa0
  -- assemble
  rw [← sum_filter_add_sum_filter_not src (Q ∈ ·)]
  have h1 := sum_le_sum hin
  have h2 := sum_le_sum hout
  rw [← mul_sum] at h1
  have h1' : ∑ A ∈ src.filter (Q ∈ ·), a A * Real.exp ((r + s) * d A) ≤ Na := hnorm Q
  have h2' : ∑ A ∈ src.filter (Q ∉ ·), Real.exp (cd * u) * (a A * Real.exp ((r + s) * d A)) *
      ∑ α ∈ G A, w α ≤ Real.exp (cd * u) * (V * Na) := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hswap) hE
    simp_rw [← mul_assoc]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A hA _ ↦
      mul_nonneg (mul_nonneg (ha A hA) (Real.exp_pos _).le) (sum_nonneg fun α _ ↦ hw α)
  calc _ ≤ Real.exp (cd * u) * ∑ A ∈ src.filter (Q ∈ ·), a A * Real.exp ((r + s) * d A) +
        Real.exp (cd * u) * (V * Na) := add_le_add h1 (h2.trans h2')
    _ ≤ Real.exp (cd * u) * Na + Real.exp (cd * u) * (V * Na) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' hE) le_rfl
    _ = Real.exp (cd * u) * (1 + V) * Na := by ring

end Assignment

end LatticeGauge.LargeField
