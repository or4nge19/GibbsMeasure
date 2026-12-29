/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Norm bounds for cubical cochains

The differential in degree `k` has norm at most `2(k + 1)`: each cell has `k + 1`
directions, each contributing a signed difference of two face values.
The codifferential at a `k`-cell has `d - k` backward differences, one in each direction
outside that cell. A site cutoff commutes with either operator up to first differences of
the cutoff times values of the input, with the same direction count. The degree-zero
codifferential commutator also retains those cutoff differences inside its `L²` energy.
-/

@[expose] public section

open Finset

namespace CubicalCochain

variable {X ι M : Type*} [Fintype X] [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup M]

omit [LinearOrder ι] in
theorem norm_extend_le {k : ℕ} (u : CubicalCell X ι k → M) (x : X) (I : Finset ι) :
    ‖extend k u x I‖ ≤ ‖u‖ := by
  by_cases h : #I = k
  · rw [extend_apply_of_card_eq u x h]
    exact norm_le_pi_norm u _
  · rw [extend_apply_of_card_ne u x h, norm_zero]
    exact norm_nonneg u

/-- The cubical differential has at most two face values per direction. -/
theorem norm_coboundary_le [AddCommGroup X] (e : ι → X) (k : ℕ)
    (u : CubicalCell X ι k → M) :
    ‖coboundary e k u‖ ≤ (2 * (k + 1) : ℕ) * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  rw [coboundary_apply_zsmul]
  have hsign (n : ℕ) (v : M) : ‖(-1 : ℤ) ^ n • v‖ = ‖v‖ := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]
  calc
    _ ≤ ∑ j ∈ (c.dirs : Finset ι),
        ‖(-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
          (extend k u (c.site + e j) ((c.dirs : Finset ι).erase j) -
            extend k u c.site ((c.dirs : Finset ι).erase j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ (c.dirs : Finset ι), (2 : ℝ) * ‖u‖ := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [hsign]
      have h₁ := norm_extend_le u (c.site + e j) ((c.dirs : Finset ι).erase j)
      have h₂ := norm_extend_le u c.site ((c.dirs : Finset ι).erase j)
      exact (norm_sub_le _ _).trans (by linarith)
    _ = _ := by
      rw [sum_const, Set.powersetCard.card_eq, nsmul_eq_mul]
      push_cast
      ring

end CubicalCochain

namespace CubicalCochain

open CubicalCell

variable {X ι E : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  [SeminormedAddCommGroup E] {e : ι → X} {k : ℕ}

/-- The codifferential at a `k`-cell has one backward difference in each of the `d - k`
directions outside the cell. -/
theorem norm_codiff_apply_le_mul_card_sub (v : CubicalCell X ι (k + 1) → E) {δ : ℝ}
    (hv : ∀ (x : X) (J : Set.powersetCard ι (k + 1)) (j : ι), j ∈ (J : Finset ι) →
      ‖v ⟨x - e j, J⟩ - v ⟨x, J⟩‖ ≤ δ) (c : CubicalCell X ι k) :
    ‖codiff e k v c‖ ≤ (Fintype.card ι - k : ℕ) * δ := by
  have h : codiff e k v c = totalCodiff e (extend (k + 1) v) c.site c.dirs := rfl
  have hI : univ.filter (fun j ↦ j ∉ (c.dirs : Finset ι)) = (c.dirs : Finset ι)ᶜ := by
    ext j
    simp
  rw [h, totalCodiff_apply_zsmul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ δ) fun j hj ↦ ?_).trans_eq ?_)
  · have hj' : j ∉ (c.dirs : Finset ι) := (mem_filter.1 hj).2
    have hcard : #(insert j (c.dirs : Finset ι)) = k + 1 := by
      rw [card_insert_of_notMem hj', Set.powersetCard.card_eq]
    rw [extend_apply_of_card_eq _ _ hcard, extend_apply_of_card_eq _ _ hcard]
    have hv' := hv c.site (Set.powersetCard.ofCard hcard) j (mem_insert_self _ _)
    rcases neg_one_pow_eq_or ℤ #{i ∈ (c.dirs : Finset ι) | i < j} with h1 | h1 <;> rw [h1]
    · rwa [one_zsmul]
    · rwa [neg_one_zsmul, norm_neg]
  · rw [sum_const, nsmul_eq_mul, hI, card_compl, Set.powersetCard.card_eq]

/-- If every backward difference in an active direction has norm at most `δ ≥ 0`, then
the codifferential has norm at most `d δ`. -/
theorem norm_codiff_apply_le (v : CubicalCell X ι (k + 1) → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ (x : X) (J : Set.powersetCard ι (k + 1)) (j : ι), j ∈ (J : Finset ι) →
      ‖v ⟨x - e j, J⟩ - v ⟨x, J⟩‖ ≤ δ) (c : CubicalCell X ι k) :
    ‖codiff e k v c‖ ≤ Fintype.card ι * δ :=
  (norm_codiff_apply_le_mul_card_sub v hv c).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card ι) k) hδ)

end CubicalCochain

namespace CubicalCochain

variable {X ι E : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype X] [Fintype ι] in
/-- The differential cutoff commutator retains the cutoff differences and the face values
at one cell. Thus local bounds suffice, even when the field is large outside the cutoff. -/
theorem norm_coboundary_smul_site_sub_apply_le (e : ι → X) (k : ℕ) (χ : X → ℝ)
    (u : CubicalCell X ι k → E) (c : CubicalCell X ι (k + 1)) :
    ‖coboundary e k (fun c ↦ χ c.site • u c) c - χ c.site • coboundary e k u c‖ ≤
      ∑ j ∈ (c.dirs : Finset ι), |χ (c.site + e j) - χ c.site| *
        ‖extend k u (c.site + e j) ((c.dirs : Finset ι).erase j)‖ := by
  have hext (x : X) (I : Finset ι) :
      extend k (fun c ↦ χ c.site • u c) x I = χ x • extend k u x I := by
    by_cases hI : #I = k
    · rw [extend_apply_of_card_eq _ _ hI, extend_apply_of_card_eq _ _ hI]
    · rw [extend_apply_of_card_ne _ x hI, extend_apply_of_card_ne _ x hI, smul_zero]
  simp only [coboundary_apply_zsmul, hext, smul_sum, ← sum_sub_distrib]
  have heq (j : ι) :
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        (χ (c.site + e j) • extend k u (c.site + e j) ((c.dirs : Finset ι).erase j) -
          χ c.site • extend k u c.site ((c.dirs : Finset ι).erase j)) -
        χ c.site • ((-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
          (extend k u (c.site + e j) ((c.dirs : Finset ι).erase j) -
            extend k u c.site ((c.dirs : Finset ι).erase j))) =
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        ((χ (c.site + e j) - χ c.site) •
          extend k u (c.site + e j) ((c.dirs : Finset ι).erase j)) := by
    rw [smul_comm (χ c.site), ← smul_sub]
    congr 1
    simp only [smul_sub, sub_smul]
    abel
  simp_rw [heq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rcases neg_one_pow_eq_or ℤ #{i ∈ (c.dirs : Finset ι) | i < j} with hs | hs <;>
    simp only [hs, one_zsmul, neg_one_zsmul, norm_neg, norm_smul, Real.norm_eq_abs, le_refl]

/-- Multiplying a cochain by a site cutoff commutes with its differential up to one
first difference of the cutoff per active direction. No difference of the input is needed. -/
theorem norm_coboundary_smul_site_sub_le (e : ι → X) (k : ℕ) (χ : X → ℝ) (u : CubicalCell X ι k → E)
    {a : ℝ} (ha : 0 ≤ a) (hχ : ∀ x μ, |χ (x + e μ) - χ x| ≤ a) :
    ‖coboundary e k (fun c ↦ χ c.site • u c) -
      (fun c ↦ χ c.site • coboundary e k u c)‖ ≤ (k + 1 : ℕ) * a * ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro c
  refine (norm_coboundary_smul_site_sub_apply_le e k χ u c).trans ?_
  calc
    _ ≤ ∑ _j ∈ (c.dirs : Finset ι), a * ‖u‖ := sum_le_sum fun j _ ↦
      mul_le_mul (hχ c.site j) (norm_extend_le u _ _) (norm_nonneg _) ha
    _ = _ := by rw [sum_const, Set.powersetCard.card_eq, nsmul_eq_mul]; ring

/-- The cutoff commutator of the codifferential has one first difference in each
direction outside the cell. This bound does not involve the divergence of the input. -/
theorem norm_codiff_smul_site_sub_le (e : ι → X) (k : ℕ) (χ : X → ℝ)
    (u : CubicalCell X ι (k + 1) → E)
    {a : ℝ} (ha : 0 ≤ a) (hχ : ∀ x μ, |χ (x - e μ) - χ x| ≤ a) :
    ‖codiff e k (fun c ↦ χ c.site • u c) -
      (fun c ↦ χ c.site • codiff e k u c)‖ ≤
        (Fintype.card ι - k : ℕ) * a * ‖u‖ := by
  have hext (x : X) (I : Finset ι) :
      extend (k + 1) (fun c ↦ χ c.site • u c) x I = χ x • extend (k + 1) u x I := by
    by_cases hI : #I = k + 1
    · rw [extend_apply_of_card_eq _ _ hI, extend_apply_of_card_eq _ _ hI]
    · rw [extend_apply_of_card_ne _ x hI, extend_apply_of_card_ne _ x hI, smul_zero]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro c
  change ‖totalCodiff e (extend (k + 1) (fun c ↦ χ c.site • u c)) c.site c.dirs -
    χ c.site • totalCodiff e (extend (k + 1) u) c.site c.dirs‖ ≤ _
  simp only [totalCodiff_apply_zsmul, hext, smul_sum, ← sum_sub_distrib]
  have heq (j : ι) :
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        (χ (c.site - e j) • extend (k + 1) u (c.site - e j) (insert j c.dirs) -
          χ c.site • extend (k + 1) u c.site (insert j c.dirs)) -
        χ c.site • ((-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
          (extend (k + 1) u (c.site - e j) (insert j c.dirs) -
            extend (k + 1) u c.site (insert j c.dirs))) =
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        ((χ (c.site - e j) - χ c.site) •
          extend (k + 1) u (c.site - e j) (insert j c.dirs)) := by
    rw [smul_comm (χ c.site), ← smul_sub]
    congr 1
    simp only [smul_sub, sub_smul]
    abel
  simp_rw [heq]
  calc
    _ ≤ ∑ j ∈ univ.filter (fun j ↦ j ∉ (c.dirs : Finset ι)), a * ‖u‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rcases neg_one_pow_eq_or ℤ #{i ∈ (c.dirs : Finset ι) | i < j} with hs | hs <;>
        simp only [hs, one_zsmul, neg_one_zsmul, norm_neg]
      all_goals
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hχ c.site j) (norm_extend_le u _ _) (norm_nonneg _) ha
    _ = _ := by
      have hI : univ.filter (fun j ↦ j ∉ (c.dirs : Finset ι)) =
          (c.dirs : Finset ι)ᶜ := by ext j; simp
      rw [sum_const, nsmul_eq_mul, hI, card_compl, Set.powersetCard.card_eq]
      ring

/-- The `L²` source cutoff commutator retains the first differences of the cutoff inside
its energy. No difference of the one-form is taken; the incoming cutoff support stays explicit. -/
theorem sqrt_sum_norm_sq_codiff_smul_site_sub_le
    {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → X) (χ : X → ℝ) (h : CubicalCell X ι 1 → E) :
    let v := fun c : CubicalCell X ι 1 ↦ χ c.site • h c
    Real.sqrt (∑ x, ‖χ x • codiff e 0 h (CubicalCell.vertexEquiv x) -
        codiff e 0 v (CubicalCell.vertexEquiv x)‖ ^ 2) ≤
      ∑ μ, Real.sqrt (∑ x, (|χ x - χ (x - e μ)| *
        ‖h (CubicalCell.linkEquiv (x - e μ, μ))‖) ^ 2) := by
  dsimp only
  let B (μ : ι) : PiLp 2 (fun _ : X ↦ E) := WithLp.toLp 2 fun x ↦
    (χ x - χ (x - e μ)) • h (CubicalCell.linkEquiv (x - e μ, μ))
  have heq : (WithLp.toLp 2 (fun x ↦ χ x • codiff e 0 h (CubicalCell.vertexEquiv x) -
      codiff e 0 (fun c ↦ χ c.site • h c) (CubicalCell.vertexEquiv x)) :
        PiLp 2 (fun _ : X ↦ E)) = ∑ μ, B μ := by
    apply WithLp.ofLp_injective 2
    funext x
    simp only [WithLp.ofLp_sum, Finset.sum_apply, B, codiff_zero_apply,
      CubicalCell.linkEquiv_apply, smul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro μ _
    simp only [smul_sub, sub_smul]
    module
  have ht := norm_sum_le (univ : Finset ι) B
  rw [← heq] at ht
  simpa only [PiLp.norm_eq_of_L2, PiLp.toLp_apply, B, norm_smul, Real.norm_eq_abs] using ht

/-- A source cutoff commutator uses only the energy on the incoming support of its first
 differences. The estimate is valid for every finite abelian group and normed coefficient space. -/
theorem sqrt_sum_norm_sq_codiff_smul_site_sub_le_of_support
    {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → X) (χ : X → ℝ) (h : CubicalCell X ι 1 → E)
    (P : Finset X) {a : ℝ} (ha : 0 ≤ a)
    (hχ : ∀ x μ, |χ x - χ (x - e μ)| ≤ a)
    (hsupp : ∀ x μ, χ x ≠ χ (x - e μ) → x - e μ ∈ P) :
    let v := fun c : CubicalCell X ι 1 ↦ χ c.site • h c
    Real.sqrt (∑ x, ‖χ x • codiff e 0 h (CubicalCell.vertexEquiv x) -
        codiff e 0 v (CubicalCell.vertexEquiv x)‖ ^ 2) ≤
      a * ∑ μ, Real.sqrt (∑ x ∈ P, ‖h (CubicalCell.linkEquiv (x, μ))‖ ^ 2) := by
  classical
  refine (sqrt_sum_norm_sq_codiff_smul_site_sub_le e χ h).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro μ _
  calc
    _ ≤ Real.sqrt (a ^ 2 * ∑ x ∈ P, ‖h (CubicalCell.linkEquiv (x, μ))‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ x, a ^ 2 * (if x - e μ ∈ P then
            ‖h (CubicalCell.linkEquiv (x - e μ, μ))‖ ^ 2 else 0) := by
          apply sum_le_sum
          intro x _
          by_cases hx : x - e μ ∈ P
          · simp only [hx, ↓reduceIte, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hχ x μ) 2)
              (sq_nonneg _)
          · have heq : χ x = χ (x - e μ) := by
              by_contra hn
              exact hx (hsupp x μ hn)
            simp [hx, heq]
        _ = _ := by
          rw [← mul_sum]
          congr 1
          calc
            _ = ∑ x, if x ∈ P then ‖h (CubicalCell.linkEquiv (x, μ))‖ ^ 2 else 0 :=
              Equiv.sum_comp (Equiv.subRight (e μ)) _
            _ = _ := by simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

end CubicalCochain
