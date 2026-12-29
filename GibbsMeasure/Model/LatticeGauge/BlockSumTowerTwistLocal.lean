/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistBound

/-!
# CMP 99b (3.81) as a REDUCTION with LOCAL premises: (b) at the link, (a′), (c) on its cone

Said first: the objects are the carrier's averages — the one-step block-sum average
`Q^B(V) = stepBlockSumAverage contourFamily V` and the normalised tower
`P_i(U) = towerBlockSumAverageNormalized contourFamily U i` over the block average (0.4) of
T. Bałaban, CMP 109 (1987), with the contour family — a READING of the print's `Q(V)` and
`Q_j(U)` of CMP 99b (1985) (extract B.md:315–341, PDF p. 406, over CMP 98 (42)), on HERMITIAN
fields. Every input is a PREMISE; the constant depends on `d`, `L`, the colour algebra and `K₀`.

The reductions of `BlockSumTowerTwistBound` ask their premises at every link of each level; their
proofs read (b) at the link `c` only and (a′), (c) only on the CONE of `c`. Here the premises are
asked there only. The cone of a link `c` of level `i` at the level `n` is the set of the links `c'`
of level `n` with both ends in the blocks `towerIndex L N n i` of the two ends of `c` (the support
of `blockPairSum (towerIndex L N n i)`); at the level `n + 1` it is the set of the links `l` with
both ends in the blocks `torusBlockIndex L (towerSize L N n)` of the two ends of such a `c'` (the
support of `blockPairSum (torusBlockIndex L (towerSize L N n))`). The print states (3.81) "on
`Λ_j`" (B.md:339) and uses (143) of CMP 98 at the averaged backgrounds (B.md:335) without saying
where.

* `le_mul_blockPairSum_blockPairSum_of_le_on`: two support sums in a row, the bounds asked on the
  supports only;
* `norm_towerBlockSumAverage_stepBlockSumAverage_sub_le_local`: REDUCTION, one level of (3.81);
* `norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps_local`: REDUCTION, any weights;
* `exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local`: REDUCTION, (3.81) from the
  hypotheses of (3.79) on the cone of `c` at the averaged backgrounds, (b) at `c`, (c) on the cone.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Local

/-- Said first: about the carrier's support sums `blockPairSum` (a READING of the supports
`B(c-) ∪ B(c+)` of CMP 98 (140)–(141)) on real functions; no printed counterpart (algebra).

**Two support sums in a row, the bounds on the supports only**: if `x ≤ a₁ ∑_{R₁(c)} f₁`,
`f₁ ≤ b ∑_{R₂(·)} f₂` on `R₁(c)` and `f₂ ≤ a₂ g` on `R₂(c')` for `c'` in `R₁(c)`, with
`a₁, b ≥ 0`, then `x ≤ a₁ b a₂ ∑_{R₁(c)} ∑_{R₂(·)} g`. -/
theorem le_mul_blockPairSum_blockPairSum_of_le_on {m₁ n₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (π₁ : (ι → ZMod m₁) → ι → ZMod n₁) (π₂ : (ι → ZMod m₂) → ι → ZMod m₁) {x a₁ b a₂ : ℝ}
    {f₁ : LatticeLink (ι → ZMod m₁) ι → ℝ} {f₂ g : LatticeLink (ι → ZMod m₂) ι → ℝ}
    (c : LatticeLink (ι → ZMod n₁) ι) (ha₁ : 0 ≤ a₁) (hb : 0 ≤ b)
    (hx : x ≤ a₁ * blockPairSum π₁ f₁ c)
    (hf₁ : ∀ c' : LatticeLink (ι → ZMod m₁) ι,
      π₁ c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      π₁ (c'.site + Pi.single c'.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      f₁ c' ≤ b * blockPairSum π₂ f₂ c')
    (hf₂ : ∀ c' : LatticeLink (ι → ZMod m₁) ι,
      π₁ c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      π₁ (c'.site + Pi.single c'.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod m₂) ι,
      π₂ l.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      π₂ (l.site + Pi.single l.dir 1) ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      f₂ l ≤ a₂ * g l) :
    x ≤ a₁ * b * a₂ * blockPairSum π₁ (fun c' ↦ blockPairSum π₂ g c') c := by
  have hle : blockPairSum π₁ f₁ c ≤
      blockPairSum π₁ (fun c' ↦ b * a₂ * blockPairSum π₂ g c') c := by
    rw [blockPairSum_apply, blockPairSum_apply]
    refine Finset.sum_le_sum fun c' hc' ↦ ?_
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hc').2
    refine (hf₁ c' h₁ h₂).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    rw [blockPairSum_apply, blockPairSum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl ↦
      hf₂ c' h₁ h₂ l (Finset.mem_filter.1 hl).2.1 (Finset.mem_filter.1 hl).2.2
  calc x ≤ a₁ * blockPairSum π₁ f₁ c := hx
    _ ≤ a₁ * blockPairSum π₁ (fun c' ↦ b * a₂ * blockPairSum π₂ g c') c :=
        mul_le_mul_of_nonneg_left hle ha₁
    _ = a₁ * b * a₂ * blockPairSum π₁ (fun c' ↦ blockPairSum π₂ g c') c := by
        rw [blockPairSum_apply, blockPairSum_apply, ← Finset.mul_sum]
        ring

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- Said first: about the carrier's tower and one-step block-sum averages (a READING of the
print's `Q_j(U)` and `Q(V)` over the block average (0.4) of CMP 109), on HERMITIAN fields; every
input is a PREMISE; one level of the first line of (3.81) (CMP 99b extract B.md:339).

REDUCTION, LOCAL. Its premises, named first: the domination
`‖(Q^B(V₁) - Q^B(V₀)) W (c')‖ ≤ b ∑_{R(c')} ‖W‖` (the conclusion of (3.79)) at the links `c'` of
the cone of `c` only; (143) in majorant form for the normalised tower `P^{(n)}_i(U)` at `c` only;
the majorant bound `‖W‖ ≤ L^{K-n-1} K₀ Q_{K-n-1}''‖Y‖` on the links of level `n + 1` of the cone
of `c` only.

**One level of (3.81), local premises**: for `i ≤ n < K`,
`‖Q^{(n)}_i(U) ((Q^B(V₁) - Q^B(V₀)) W) (c)‖ ≤ L^{K-i} (2 d)² K₀² L^{d-1} b Q_{K-i}''‖Y‖(c)`. -/
theorem norm_towerBlockSumAverage_stepBlockSumAverage_sub_le_local {K i n : ℕ} (hin : i ≤ n)
    (hnK : n < K) (U : LatticeLink (ι → ZMod (towerSize L N n)) ι → unitary A)
    (V₀ V₁ : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)
    (W : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
    (Y : FineField ι A L N K) {K₀ b : ℝ} (hK₀ : 0 ≤ K₀) (hb : 0 ≤ b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hstep : ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖(stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) c'‖ ≤
        b * blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖W l‖) c')
    (houter : ∀ Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A,
        ‖(towerBlockSumAverageNormalized contourFamily U i Z c : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c))
    (hW : ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod (L * towerSize L N n)) ι,
      torusBlockIndex L (towerSize L N n) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      ‖W l‖ ≤ (L : ℝ) ^ (K - (n + 1)) * K₀ *
        (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
          blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) :
    ‖(towerBlockSumAverage contourFamily U i
        (stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) c : A)‖ ≤
      (L : ℝ) ^ (K - i) * ((2 * Fintype.card ι) ^ 2 * K₀ ^ 2 *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * b *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have ho : ‖towerBlockSumAverage contourFamily U i
      (stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) c‖ ≤
      (L : ℝ) ^ (n - i) * K₀ * ((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
        blockPairSum (towerIndex L N n i) (fun l ↦
          ‖(stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) l‖)
          c :=
    (norm_towerBlockSumAverage_apply_le contourFamily U i
      (stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) c
      (houter _)).trans_eq (by ring)
  have hch := le_mul_blockPairSum_blockPairSum_of_le_on (towerIndex L N n i)
    (torusBlockIndex L (towerSize L N n)) c
    (mul_nonneg (mul_nonneg (by positivity) hK₀) (by positivity)) hb ho hstep hW
  have hLd : blockPairSum (towerIndex L N n i) (fun c' ↦ blockPairSum
      (torusBlockIndex L (towerSize L N n)) (fun l ↦
        ((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
          blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l) c') c =
      (L : ℝ) ^ Fintype.card ι * blockPairSum (towerIndex L N n i) (fun c' ↦
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L (towerSize L N n))
          (fun l ↦ ((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l) c') c := by
    rw [blockPairSum_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hLd] at hch
  have hcount := blockPairSum_blockPairSum_towerPairMajorant_le (L := L) (N := N) hin hnK
    (f := fun l ↦ ‖Y l‖) (fun l ↦ norm_nonneg _) c
  have hpow : (L : ℝ) ^ (n - i) * (L : ℝ) ^ (K - (n + 1)) = (L : ℝ) ^ (K - i) * (L : ℝ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hL0.ne', ← pow_add, ← pow_succ]
    congr 1
    omega
  have hfac : 0 ≤ (L : ℝ) ^ (n - i) * (L : ℝ) ^ (K - (n + 1)) *
      (K₀ ^ 2 * b * (L : ℝ) ^ Fintype.card ι) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hb) (by positivity))
  have key : ∀ {X' P' : ℝ}, X' * P' ≤ (2 * Fintype.card ι) ^ 2 *
      (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) →
      (L : ℝ) ^ (n - i) * K₀ * X' * b * ((L : ℝ) ^ (K - (n + 1)) * K₀) *
        ((L : ℝ) ^ Fintype.card ι * P') ≤
      (L : ℝ) ^ (K - i) * ((2 * Fintype.card ι) ^ 2 * K₀ ^ 2 *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * b *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) := by
    intro X' P' h
    calc (L : ℝ) ^ (n - i) * K₀ * X' * b * ((L : ℝ) ^ (K - (n + 1)) * K₀) *
          ((L : ℝ) ^ Fintype.card ι * P')
        = (L : ℝ) ^ (n - i) * (L : ℝ) ^ (K - (n + 1)) *
            (K₀ ^ 2 * b * (L : ℝ) ^ Fintype.card ι) * (X' * P') := by ring
      _ ≤ (L : ℝ) ^ (n - i) * (L : ℝ) ^ (K - (n + 1)) *
            (K₀ ^ 2 * b * (L : ℝ) ^ Fintype.card ι) * ((2 * Fintype.card ι) ^ 2 *
              (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
                blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) :=
          mul_le_mul_of_nonneg_left h hfac
      _ = _ := by rw [hpow]; ring
  exact hch.trans (key hcount)

/-- Said first: about the carrier's normalised tower `P_i(U)` (a READING of the print's `Q_j(U)`
over the block average (0.4) of CMP 109), on HERMITIAN fields, at any weights `β_n ≥ 0` of the
levels; every input is a PREMISE.

REDUCTION, LOCAL. Its premises, named first: (a) the CONCLUSION of (3.79) between `Ū₀^{n+1}` and
`Ū₁^{n+1}` with the weight `β_n` at the links `c'` of level `n` of the cone of `c` only; (b) (143)
in majorant form (the second inequality of CMP 98 (146), extract D.md:311) for the outer towers
`P^{(n)}_i(Ū₀ⁿ)` at `c` only; (c) the same for the inner averages `P_{n+1}(U₁)` at the links of
level `n + 1` of the cone of `c` only. Route: the identity (3.80) (extract B.md:333) at `c` and
`norm_towerBlockSumAverage_stepBlockSumAverage_sub_le_local` at every level.

**The first line of (3.81), any weights, local premises**:
`‖P_i(U₁) Y (c) - P_i(U₀) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} (∑_{i ≤ n < K} β_n) Q_{K-i}''‖Y‖(c)`. -/
theorem norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps_local {K i : ℕ} (hiK : i ≤ K)
    (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {C K₀ : ℝ} {β : ℕ → ℝ} (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (hβ : ∀ n ∈ Finset.Ico i K, 0 ≤ β n)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hstep : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι),
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖(stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₁ (n + 1)) Z -
            stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₀ (n + 1)) Z) c'‖ ≤
          C * β n * blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖Z l‖) c')
    (houter : ∀ n ∈ Finset.Ico i K,
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A,
        ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U₀ n) i Z c : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c))
    (hinner : ∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      torusBlockIndex L (towerSize L N n) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        ‖(towerBlockSumAverageNormalized contourFamily U₁ (n + 1) Y l : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) :
    ‖(towerBlockSumAverageNormalized contourFamily U₁ i Y c : A) -
        towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
      (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
        (∑ n ∈ Finset.Ico i K, β n) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hid := towerBlockSumAverage_sub_apply_eq_sum contourFamily U₀ U₁ hiK Y
  have hdiff : (towerBlockSumAverage contourFamily U₁ i Y c : A) -
      towerBlockSumAverage contourFamily U₀ i Y c =
      ∑ n ∈ Finset.Ico i K, (towerBlockSumAverage contourFamily (levelFieldN A L N K U₀ n) i
        (stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
            (levelFieldN A L N K U₁ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y) -
          stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
            (levelFieldN A L N K U₀ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y))
        c : A) := by
    have h := congrArg
      (fun Z : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A ↦ (Z c : A)) hid
    simpa only [Pi.sub_apply, Finset.sum_apply, AddSubgroupClass.coe_sub,
      AddSubmonoidClass.coe_finsetSum] using h
  have hsum : ∑ n ∈ Finset.Ico i K, ‖(towerBlockSumAverage contourFamily
        (levelFieldN A L N K U₀ n) i
        (stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
            (levelFieldN A L N K U₁ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y) -
          stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
            (levelFieldN A L N K U₀ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y))
        c : A)‖ ≤ ∑ n ∈ Finset.Ico i K, (L : ℝ) ^ (K - i) * ((2 * Fintype.card ι) ^ 2 * K₀ ^ 2 *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * (C * β n) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) :=
    Finset.sum_le_sum fun n hn ↦
      norm_towerBlockSumAverage_stepBlockSumAverage_sub_le_local (Finset.mem_Ico.1 hn).1
        (Finset.mem_Ico.1 hn).2 (levelFieldN A L N K U₀ n) (levelFieldN A L N K U₀ (n + 1))
        (levelFieldN A L N K U₁ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y) Y hK₀
        (mul_nonneg hC (hβ n hn)) c (hstep n hn _) (houter n hn)
        (fun c' h₁ h₂ l h₃ h₄ ↦ (norm_towerBlockSumAverage_apply_le contourFamily U₁ (n + 1) Y l
          (hinner n hn c' h₁ h₂ l h₃ h₄)).trans_eq (mul_assoc _ _ _).symm)
  rw [coe_towerBlockSumAverageNormalized_apply, coe_towerBlockSumAverageNormalized_apply,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), hdiff]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (inv_pos.2 hp).le).trans
    (le_of_eq ?_)
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

end Local

section LocalUniform

/-- Said first: about the carrier's normalised tower `P_i(U)` and one-step block-sum averages
(a READING of the print's `Q_j(U)` and `Q(V)` over the block average (0.4) of CMP 109), on
HERMITIAN fields; WEAKER than (3.81) (CMP 99b extract B.md:339, PDF p. 406): the constant depends
on `d`, `L`, the colour algebra and `K₀` (the print: on `d` and `L` only, B.md:341); the
hypotheses at the averaged backgrounds are PREMISES; the loops near `1` stand in the place of the
domain (3.37) (extract A.md:303, PDF p. 396).

REDUCTION, LOCAL. Its premises, named first, all at the coarse link `c` or on its cone: (a′) THE
HYPOTHESES OF (3.79) at the averaged backgrounds on the cone of `c`: for every level `i ≤ n < K`,
the loops of the double-contour average of every link `c'` of level `n` of the cone of `c` at
`Ū₀^{n+1}` within `r` of `1`, and `‖Ū₁^{n+1} l - Ū₀^{n+1} l‖ ≤ α L^{K-n-1} L^{-(K-i)}` (the
print's `|B_n| < O(1) α₁ Lⁿ ξ`, B.md:317) on the links `l` of level `n + 1` of the cone of `c`,
with `α ≤ r`; (b) (143) in majorant form for the outer towers `P^{(n)}_i(Ū₀ⁿ)` at `c`; (c) the
same for the inner averages `P_{n+1}(U₁)` on the links of level `n + 1` of the cone of `c`.

**CMP 99b (3.81) from the hypotheses of (3.79) on the cone of `c`**: for `L ≥ 2` there are `r > 0`
and `C ≥ 0`, chosen BEFORE the volume `N`, the depth `K`, the fields `U₀`, `U₁`, the level `i`,
`Y`, `K₀`, `α` and `c`, such that under (a′), (b), (c)
`‖P_i(U₁) Y (c) - P_i(U₀) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} α Q_{K-i}''‖Y‖(c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local (L : ℕ) [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}, i ≤ K →
      ∀ (Y : FineField ι A L N K) {K₀ α : ℝ}, 0 ≤ K₀ → 0 ≤ α → α ≤ r →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ r) →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        ‖((levelFieldN A L N K U₁ (n + 1) l : unitary A) : A) -
            levelFieldN A L N K U₀ (n + 1) l‖ ≤
          α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) →
      (∀ n ∈ Finset.Ico i K,
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A,
          ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U₀ n) i Z c :
              A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
              blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c)) →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
          ‖(towerBlockSumAverageNormalized contourFamily U₁ (n + 1) Y l : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) →
        ‖(towerBlockSumAverageNormalized contourFamily U₁ i Y c : A) -
            towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * α *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_stepBlockSumAverage_sub_le_sum (ι := ι) (A := A) L
  refine ⟨r, C, hr, hC,
    fun N _ K U₀ U₁ i hiK Y K₀ α hK₀ hα hαr c hloop hmove houter hinner ↦ ?_⟩
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hstep : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι),
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖(stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₁ (n + 1)) Z -
            stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₀ (n + 1)) Z) c'‖ ≤
          C * (α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) *
            blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖Z l‖) c' := by
    intro n hn Z c' h₁ h₂
    have hin := (Finset.mem_Ico.1 hn).1
    have hβ0 : 0 ≤ α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ :=
      mul_nonneg (mul_nonneg hα (by positivity)) (inv_pos.2 hp).le
    have hβr : α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ ≤ r := by
      have hle : (L : ℝ) ^ (K - (n + 1)) ≤ (L : ℝ) ^ (K - i) :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by omega)
      calc α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹
          ≤ α * (L : ℝ) ^ (K - i) * ((L : ℝ) ^ (K - i))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hα) (inv_pos.2 hp).le
        _ = α := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
        _ ≤ r := hαr
    have h := H (towerSize L N n) (levelFieldN A L N K U₀ (n + 1))
      (levelFieldN A L N K U₁ (n + 1)) c' hβ0 hβr (hloop n hn c' h₁ h₂)
      (fun l h₃ h₄ ↦ hmove n hn c' h₁ h₂ l h₃ h₄) Z
    rw [blockPairSum_apply]
    exact h
  have h := norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps_local hiK U₀ U₁ Y
    (β := fun n ↦ α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) hC hK₀
    (fun n _ ↦ mul_nonneg (mul_nonneg hα (by positivity)) (inv_pos.2 hp).le) c hstep houter
    hinner
  have hsum : ∑ n ∈ Finset.Ico i K, α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ ≤ α := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hg := sum_Ico_pow_sub_succ_le hL hiK
    calc α * (∑ n ∈ Finset.Ico i K, (L : ℝ) ^ (K - (n + 1))) * ((L : ℝ) ^ (K - i))⁻¹
        ≤ α * (L : ℝ) ^ (K - i) * ((L : ℝ) ^ (K - i))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα)
            (inv_pos.2 hp).le
      _ = α := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  have hKc : 0 ≤ (2 * Fintype.card ι : ℝ) ^ 2 * K₀ ^ 2 * C *
      ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) :=
    mul_nonneg (mul_nonneg (by positivity) hC) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hKc)
    (mul_nonneg (by positivity) (blockPairSum_nonneg _ (fun l ↦ norm_nonneg _) c)))

end LocalUniform

end LatticeGauge
