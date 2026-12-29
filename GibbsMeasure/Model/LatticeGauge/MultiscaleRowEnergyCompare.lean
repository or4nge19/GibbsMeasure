/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowFrameCompare

/-!
# The energies of the print's line sums and of the covariant ones at one level

NO PRINTED COUNTERPART for the comparison. The print's line sums are the carrier's block-sum
averages `Q^B_i(U)` (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389, (3.15)), the
covariant line sums `levelLineSum` at `R ∘ U` are ANOTHER OBJECT; the averaging energy of CMP 99
(3.16) is a weighted sum of the squared rows over the bonds of the levels. At a row of a layer the
two rows differ, after ONE unitary of the row, by the bound of
`exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_of_layer`; the unitary drops out
of the norms of the rows, so the energies of the rows are compared up to that bound.

* `norm_toLp_ofReal_sq`: the norm of the complexified coordinates;
* `card_filter_blockPair_le`, `sum_blockPairSum_le_two_mul_sum`: every fine link joins the two
  blocks of at most `2 d` coarse links (CMP 98 (1985), 17, (141));
* `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum`: the bound of
  one row by the support sum of the two blocks of its link, with constants uniform in the row;
* `sum_norm_sq_le_two_mul_sum_add_of_unitary`: the energies of two families of rows that agree up
  to one unitary per row;
* `exists_sum_norm_sq_levelLineSum_le_of_rows`: at one level, for every set of rows of a layer,
  `∑_c ‖Q_j(R ∘ U) v (c)‖² ≤ 2 ∑_c ‖L^{dj} Q^B_i(U) Y (c)‖² + 4 d C L^{(d+2) j} ∑_b |Y b|²`, the
  last sum over the fine links joining the two blocks of some row, `C` of order `Θ + ε₀²`.
* `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff`: the
  coefficient form of that bound, at every `L ≥ 2`, with `e₀ = 2 χ (1 + ρ E) ∑_a ‖b_a‖` under
  `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L`; the statement at `L ≥ 3` is its instance `ρ = 3`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [DecidableEq κ] in
/-- The squared norm of complexified real coordinates is the sum of their squares. -/
theorem norm_toLp_ofReal_sq (x : κ → ℝ) :
    ‖(WithLp.toLp 2 (fun a ↦ (x a : ℂ)) : 𝔼)‖ ^ 2 = ∑ a, x a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: counting on the tower (no printed counterpart; CMP 98 (1985), 17, (141) uses it).

**Every fine link joins the two blocks of at most `2 d` coarse links** of a level. -/
theorem card_filter_blockPair_le {L N K i : ℕ} [NeZero L] [NeZero N]
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦
      towerIndex L N K i b.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
      towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))).card ≤
      2 * Fintype.card ι := by
  have hsub : univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦
      towerIndex L N K i b.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
      towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))) ⊆
      (univ : Finset (ι × Bool)).image (fun p ↦ (⟨towerIndex L N K i b.site -
        (if p.2 then Pi.single p.1 1 else 0), p.1⟩ : LatticeLink _ ι)) := by
    intro c hc
    obtain ⟨cs, cd⟩ := c
    rw [mem_filter] at hc
    rw [mem_image]
    rcases mem_insert.1 hc.2.1 with h | h
    · exact ⟨(cd, false), mem_univ _, by simp [h]⟩
    · rw [mem_singleton] at h
      exact ⟨(cd, true), mem_univ _, by simp [h]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: counting on the tower (no printed counterpart).

**A sum of support sums over a set of coarse links**: for `f ≥ 0` and every set `R` of coarse
links of a level, `∑_{c ∈ R} blockPairSum f c ≤ 2 d ∑_b f b`, the last sum over the fine links
joining the two blocks of some `c ∈ R`. -/
theorem sum_blockPairSum_le_two_mul_sum {L N K i : ℕ} [NeZero L] [NeZero N]
    (R : Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι))
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ c ∈ R, blockPairSum (towerIndex L N K i) f c ≤
      2 * Fintype.card ι * ∑ b ∈ univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∃ c ∈ R, towerIndex L N K i b.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
          towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))), f b := by
  classical
  have h1 : ∀ c, blockPairSum (towerIndex L N K i) f c = ∑ b,
      if towerIndex L N K i b.site ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
        towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))
      then f b else 0 := fun c ↦ by
    rw [blockPairSum_apply, sum_filter]
  simp only [h1]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  by_cases hb : ∃ c ∈ R, towerIndex L N K i b.site ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
    towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))
  · rw [ite_eq_left hb, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf b)
    have h2 := (card_le_card (filter_subset_filter _ (subset_univ R))).trans
      (card_filter_blockPair_le (L := L) (N := N) (K := K) (i := i) b)
    exact_mod_cast h2
  · rw [ite_eq_right hb, mul_zero]
    refine le_of_eq (sum_eq_zero fun c hc ↦ ?_)
    exact ite_eq_right fun h ↦ hb ⟨c, hc, h⟩

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Said first: linear algebra (no printed counterpart).

**The energies of two families of rows that agree up to one unitary per row**: if
`‖p c - W_c q c‖² ≤ B c` for `c ∈ R`, then `∑ ‖q c‖² ≤ 2 ∑ ‖p c‖² + 2 ∑ B c` and
`∑ ‖p c‖² ≤ 2 ∑ ‖q c‖² + 2 ∑ B c`. -/
theorem sum_norm_sq_le_two_mul_sum_add_of_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {α : Type*} (R : Finset α) (p q : α → E)
    (W : α → unitary (E →L[ℂ] E)) (B : α → ℝ)
    (h : ∀ c ∈ R, ‖p c - (W c : E →L[ℂ] E) (q c)‖ ^ 2 ≤ B c) :
    ∑ c ∈ R, ‖q c‖ ^ 2 ≤ 2 * ∑ c ∈ R, ‖p c‖ ^ 2 + 2 * ∑ c ∈ R, B c ∧
      ∑ c ∈ R, ‖p c‖ ^ 2 ≤ 2 * ∑ c ∈ R, ‖q c‖ ^ 2 + 2 * ∑ c ∈ R, B c := by
  have hq : ∀ c ∈ R, ‖q c‖ ^ 2 ≤ 2 * ‖p c‖ ^ 2 + 2 * B c := fun c hc ↦ by
    have e : ‖q c‖ = ‖(W c : E →L[ℂ] E) (q c)‖ := (Unitary.norm_map _ _).symm
    have h0 : ‖q c‖ ≤ ‖p c‖ + ‖p c - (W c : E →L[ℂ] E) (q c)‖ := by
      rw [e]
      calc ‖(W c : E →L[ℂ] E) (q c)‖ = ‖p c - (p c - (W c : E →L[ℂ] E) (q c))‖ := by
            rw [sub_sub_cancel]
        _ ≤ ‖p c‖ + ‖p c - (W c : E →L[ℂ] E) (q c)‖ := norm_sub_le _ _
    have h0' := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖p c‖ - ‖p c - (W c : E →L[ℂ] E) (q c)‖), h c hc]
  have hp : ∀ c ∈ R, ‖p c‖ ^ 2 ≤ 2 * ‖q c‖ ^ 2 + 2 * B c := fun c hc ↦ by
    have e : ‖q c‖ = ‖(W c : E →L[ℂ] E) (q c)‖ := (Unitary.norm_map _ _).symm
    have h0 : ‖p c‖ ≤ ‖q c‖ + ‖p c - (W c : E →L[ℂ] E) (q c)‖ := by
      rw [e]
      calc ‖p c‖ = ‖(W c : E →L[ℂ] E) (q c) + (p c - (W c : E →L[ℂ] E) (q c))‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖(W c : E →L[ℂ] E) (q c)‖ + ‖p c - (W c : E →L[ℂ] E) (q c)‖ := norm_add_le _ _
    have h0' := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖q c‖ - ‖p c - (W c : E →L[ℂ] E) (q c)‖), h c hc]
  refine ⟨(sum_le_sum hq).trans_eq ?_, (sum_le_sum hp).trans_eq ?_⟩ <;>
    rw [sum_add_distrib, mul_sum, mul_sum]

/-- **One row against one unitary times the covariant row, by the support sum of its two blocks,
every `L ≥ 2`, with a coefficient `ρ`**: as
`exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum`, with `2 ≤ L` in
the place of `3 ≤ L`, `e₀ = 2 χ (1 + ρ E) ∑_a ‖b_a‖` in the place of `2 χ (1 + 3 E) ∑_a ‖b_a‖`,
and the hypotheses `0 ≤ ρ` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the place of `d E ≤ 1`.
The constant is uniform in the row, the volume, the depth and the field. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (K - i)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site)
            c.dir)‖ ^ 2 ≤
          2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + ρ * E) * ∑ a', ‖b a'‖) *
              (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
              blockPairSum (towerIndex L N K i)
                (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c) +
          2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
            ((L : ℝ) ^ (K - i) * blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c) := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  refine ⟨χ, hχ, r, hr,
    fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hi c hji hU o ho ho' ↦ ?_⟩
  obtain ⟨W, hW⟩ := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hρ0 hcoef hi c hji hU ho ho'
  refine ⟨W, fun Y ↦ (hW Y).trans ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hlay : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω (towerCorner L N K i c.site) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hℓ : 0 < layerScale L k Ω (towerCorner L N K i c.site) := (pow_pos hL0 _).trans_le hlay
  have hjℓ : (L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site) ≤ 1 :=
    (div_le_one hℓ).2 hlay
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hcs0 : 0 ≤ (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ :=
    mul_nonneg (by positivity) hε₀
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hΘ : 0 ≤ blockSumCompareConst ι A L ε₀
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    unfold blockSumCompareConst
    have hL' : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg (ι := ι) (A := A) L)
      (add_nonneg (add_nonneg (by linarith) hcs0)
        (div_nonneg (mul_nonneg (by positivity) hε₀) hL'))) hL'
  -- the support sums
  have hf0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      0 ≤ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2 := fun l ↦ sq_nonneg _
  have hpair : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      towerIndex L N K i l.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
      ∑ a, b.repr (Y l) a ^ 2 = blockPairSum (towerIndex L N K i)
      (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c := by
    rw [blockPairSum_apply]
    exact sum_congr rfl fun l _ ↦ (norm_toLp_ofReal_sq _).symm
  have hline : ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
      ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
        (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
          𝔼)‖ ^ 2 ≤ (L : ℝ) ^ (K - i) * blockPairSum (towerIndex L N K i)
          (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c := by
    have h := towerLineMajorant_le_towerPairMajorant (L := L) (N := N) (K := K) hi hf0 c
    have hP0 : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * (K - i)) := pow_pos hL0 _
    have hP1 : (L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)) =
        (L : ℝ) ^ (Fintype.card ι * (K - i)) * (L : ℝ) ^ (K - i) := by
      rw [add_mul, one_mul, pow_add]
    have key : ∀ {X Z P₀ Q : ℝ}, 0 < P₀ → 0 < Q → (P₀ * Q)⁻¹ * X ≤ P₀⁻¹ * Z → X ≤ Q * Z := by
      intro X Z P₀ Q hP₀ hQ h'
      rw [mul_inv, mul_assoc, inv_mul_le_iff₀ hP₀, ← mul_assoc, mul_inv_cancel₀ hP₀.ne', one_mul,
        inv_mul_le_iff₀ hQ] at h'
      exact h'
    rw [hP1] at h
    exact key hP0 (pow_pos hL0 _) h
  rw [hpair]
  have hBPS : 0 ≤ blockPairSum (towerIndex L N K i)
      (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c :=
    blockPairSum_nonneg _ hf0 c
  -- the uniform constants
  have hR : (L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hL0 i)]
    exact pow_le_pow_right₀ hL1 hji
  have he : 1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ≤
      1 + ρ * E := by
    have := mul_le_mul_of_nonneg_left hjℓ (mul_nonneg hρ0 hE0)
    linarith
  have hεT : (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
        layerScale L k Ω (towerCorner L N K i c.site)) ≤
      (Fintype.card ι + 1) *
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    have hc1 : (L : ℝ) ^ (K - i) *
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
          layerScale L k Ω (towerCorner L N K i c.site)) ≤
        (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ := by
      rw [mul_div_assoc', div_le_iff₀ hℓ]
      exact (mul_le_mul_of_nonneg_right hlay hcs0).trans_eq (mul_comm _ _)
    calc (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site))
        = (Fintype.card ι + 1) * ((L : ℝ) ^ (K - i) *
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc1 (by positivity)
  have hCR : 0 ≤ 4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖ :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
  have hεT0 : 0 ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
        layerScale L k Ω (towerCorner L N K i c.site)) :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hε₀) hℓ.le)
  have hb0 : 0 ≤ ∑ a', ‖b a'‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  -- the first term
  have hX : χ * (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
      ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
      Real.exp (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) *
        ∑ a', ‖b a'‖ ≤
      χ * (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
      Real.exp (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) *
        ∑ a', ‖b a'‖ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hχ.le) hb0
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hR hΘ).trans_eq (mul_one _)
  have hY : 2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
      layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖ ≤
      2 * χ * (1 + ρ * E) * ∑ a', ‖b a'‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hb0
  have hY0 : 0 ≤ 2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
      layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖ :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg
      (mul_nonneg hρ0 hE0) (div_nonneg (pow_pos hL0 (K - i)).le hℓ.le)))) hb0
  have hX0 : 0 ≤ (Fintype.card κ : ℝ) * (χ * (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
      Real.exp (blockSumCompareConst ι A L ε₀
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) *
        ∑ a', ‖b a'‖) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hχ.le (mul_nonneg hΘ
      (Real.exp_pos _).le)) hb0)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity :
    (0 : ℝ) ≤ Fintype.card κ)) hY hY0 hX0
  -- the second term
  have h2 : ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
      ((Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
        ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
          layerScale L k Ω (towerCorner L N K i c.site)))) ^ 2 ≤
      ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
        ((Fintype.card ι + 1) *
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCR hεT0) (mul_le_mul_of_nonneg_left hεT hCR) 2
  have hLj : 0 ≤ ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) := by positivity
  have hSl : 0 ≤ ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
      ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
        (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
          𝔼)‖ ^ 2 := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (pow_pos hL0 _).le) hBPS) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hLj)
      hline hSl (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hLj))

/-- Said first: about the carrier's block-sum averages over the block average (0.4) of CMP 109 (a
READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)) against the covariant model of the
line sums (ANOTHER OBJECT); NO PRINTED COUNTERPART for the comparison; ONE row `c` of a layer;
`L ≥ 3`; the hypothesis is the fine plaquette bound on the ball of the corner, in the place of
CMP 99 (3.35); `χ` depends on `b`, `r` on the colour algebra and `L`. The constant is uniform in
the row, the volume, the depth and the field, of order `Θ + ε₀²`.

**One row against one unitary times the covariant row, by the support sum of its two blocks**:
under the hypotheses of `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_of_layer`
there is ONE unitary `W` with, for every field `Y` and `j = K - i`,
`‖L^{dj} Q^B_i(U) Y (c) - W (Q_j(R ∘ U) v)(y, μ)‖² ≤ 2 |κ| R₀ e₀ L^{(d+2) j} S +
2 (C_R (d + 1) c_s ε₀)² L^{(d+1) j} L^j S`, `S = ∑_{pair} ‖Y b‖²` the support sum of the two
blocks of `c`, `R₀ = χ Θ e^Θ ∑_a ‖b_a‖`, `e₀ = 2 χ (1 + 3 E) ∑_a ‖b_a‖`,
`c_s = 2 d (s + 1) + 8 π (d + 1)²`. -/
theorem exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (K - i)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site)
            c.dir)‖ ^ 2 ≤
          2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) *
              (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
              blockPairSum (towerIndex L N K i)
                (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c) +
          2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
            ((L : ℝ) ^ (K - i) * blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c) := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff
      (ι := ι) (A := A) (κ := κ) (by omega : 2 ≤ L) b hτ hb
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hi c hji hU o ho
    ho' ↦ H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hi c hji hU ho
      ho'⟩

/-- Said first: about the carrier's block-sum averages over the block average (0.4) of CMP 109 (a
READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)) against the covariant model of the
line sums (ANOTHER OBJECT); NO PRINTED COUNTERPART for the comparison; ONE level `i` and a set `R`
of its rows, each with its corner of layer at least `j = K - i` and small plaquettes on its ball
(the rows of the bonds of the levels whose corner lies in a block of the layer `j - 1` are not
covered); `L ≥ 3`; without the weights of the averaging energy CMP 99 (3.16) (constant on a level).

**The energies of the two line sums at one level**: there are `χ > 0` and `r > 0` such that, under
the hypotheses of `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum`
at every row of `R`, for every field `Y` (coordinates `v`),
`∑_{c ∈ R} ‖(Q_j(R ∘ U) v)(y_c, μ_c)‖² ≤ 2 ∑_{c ∈ R} ‖L^{dj} Q^B_i(U) Y (c)‖² +
2 (2 |κ| R₀ e₀ L^{(d+2) j} + 2 (C_R (d + 1) c_s ε₀)² L^{(d+2) j}) 2 d ∑_b ‖Y b‖²`, the last sum
over the fine links joining the two blocks of some row of `R`; `R₀`, `e₀`, `c_s` as in that
statement. -/
theorem exists_sum_norm_sq_levelLineSum_le_of_rows {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ R : Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι),
    (∀ c ∈ R, K - layer k Ω (towerCorner L N K i c.site) ≤ i) →
    (∀ c ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∑ c ∈ R, ‖levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site) c.dir‖ ^ 2 ≤
        2 * ∑ c ∈ R, ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ))‖ ^ 2 +
        2 * ((2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) *
              (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i))) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i)) *
          (2 * Fintype.card ι *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              ∃ c ∈ R, towerIndex L N K i l.site ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
              ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)) := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  refine ⟨χ, hχ, r, hr,
    fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hi R hR hRU o ho ho' Y ↦ ?_⟩
  have hrows : ∀ c ∈ R, ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (K - i)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site)
            c.dir)‖ ^ 2 ≤
          (2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) *
              (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i))) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i)) *
            blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c := by
    intro c hc
    obtain ⟨W, hW⟩ := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE hi c (hR c hc) (hRU c hc) ho
      ho'
    exact ⟨W, fun Y ↦ (hW Y).trans_eq (by ring)⟩
  choose! W hW using hrows
  have hsum := (sum_norm_sq_le_two_mul_sum_add_of_unitary R
    (fun c ↦ ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
      (towerBlockSumAverage contourFamily U i Y c) a : ℂ)))
    (fun c ↦ levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
      (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site) c.dir)
    W _ fun c hc ↦ hW c hc Y).1
  refine hsum.trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_sum]
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hΘ : 0 ≤ blockSumCompareConst ι A L ε₀
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    unfold blockSumCompareConst
    have hL' : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg (ι := ι) (A := A) L)
      (add_nonneg (add_nonneg (by linarith) (mul_nonneg (by positivity) hε₀))
        (div_nonneg (mul_nonneg (by positivity) hε₀) hL'))) hL'
  have hK0 : 0 ≤ 2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) *
              (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i))) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) := by
    have hb0 : 0 ≤ ∑ a', ‖b a'‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ 1 + 3 * E := by linarith
    refine add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hχ.le (mul_nonneg hΘ (Real.exp_pos _).le))
        hb0)) (mul_nonneg (mul_nonneg (by positivity) h3) hb0)) (pow_pos hL0 _).le)) ?_
    positivity
  exact mul_le_mul_of_nonneg_left
    (sum_blockPairSum_le_two_mul_sum R fun l ↦ sq_nonneg _) hK0

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff
