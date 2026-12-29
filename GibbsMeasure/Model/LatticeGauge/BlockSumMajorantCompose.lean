/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# The composition counts of the support majorants across the levels of the tower

Said first: about the carrier's support majorants `Q_k'' = L^{-d k} blockPairSum (towerIndex …)`
(a READING of `Q_k''` of T. Bałaban, CMP 98 (1985), 17, (141), extract D.md:275: the links whose
two end points lie in the blocks of the two ends of `c` read `B^k(c-) ∪ B^k(c+)`), on functions
`f ≥ 0`; the constants are `2 d` and `(2 d)²`. The print states the count (142) for one step,
`Q'' Q_j'' ≤ 2 d Q_{j+1}''` (extract D.md:281; on the carrier
`blockPairSum_towerPairMajorant_le`), and uses `Q_m'' Q'' Q_n'' ≤ O(1) Q_{m+n+1}''` in the bound
(3.81) of T. Bałaban, CMP 99 (1985), 389 (extract B.md:339) without a proof; the count across any
two levels has no printed counterpart as stated.

* `towerIndex_mem_pair_of_le`: the supports are nested across the levels;
* `blockPairSum_towerPairMajorant_le_of_le`: `Q_m'' Q_n'' ≤ 2 d Q_{m+n}''`, any two levels;
* `blockPairSum_blockPairSum_towerPairMajorant_le`: the count of (3.81),
  `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

section Tower

/-- Said first: about the carrier's tower indices (no printed counterpart as stated; the nesting
of the blocks `B^k` of CMP 98 (141)).

**The supports are nested across the levels**: for `i ≤ t ≤ K`, if the sites of level `i` of
`s` and of `s + e_μ` are ends of the link `c` of level `i`, then every fine site whose site of
level `t` is `s` or `s + e_μ` has its site of level `i` at an end of `c`. -/
theorem towerIndex_mem_pair_of_le {i t : ℕ} (hit : i ≤ t) (htK : t ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {s : ι → ZMod (towerSize L N t)} {μ : ι}
    (hs : towerIndex L N t i s ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))
    (hs' : towerIndex L N t i (s + Pi.single μ 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))
    {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K t y ∈
      ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N t)))) :
    towerIndex L N K i y ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) := by
  rw [← LargeField.towerIndex_towerIndex hit htK y]
  rcases mem_insert.1 hy with h | h
  · rw [h]
    exact hs
  · rw [mem_singleton.1 h]
    exact hs'

/-- Said first: about the carrier's support majorants (a READING of `Q_k''` of CMP 98 (141)), on
`f ≥ 0`; the constant `2 d`; no printed counterpart as stated (the print's (142), extract
D.md:281, is the case `t = i + 1`, `blockPairSum_towerPairMajorant_le`).

**`Q_m'' Q_n'' ≤ 2 d Q_{m+n}''` across any two levels**: for `i ≤ t ≤ K`, `m = t - i`,
`n = K - t`, every fine link lies in the supports of at most `2 d` links of level `t`, and the
supports of the links of level `t` in the support of `c` lie in the support of `c`. -/
theorem blockPairSum_towerPairMajorant_le_of_le {i t : ℕ} (hit : i ≤ t) (htK : t ≤ K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (t - i)))⁻¹ * blockPairSum (towerIndex L N t i)
        (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦
          ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ * blockPairSum (towerIndex L N K t) f c') c ≤
      2 * Fintype.card ι * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) f c) := by
  have hK : Fintype.card ι * (K - i) = Fintype.card ι * (t - i) + Fintype.card ι * (K - t) := by
    rw [← mul_add]
    congr 1
    omega
  rw [blockPairSum_apply (towerIndex L N t i)]
  calc _ ≤ ((L : ℝ) ^ (Fintype.card ι * (t - i)))⁻¹ *
        (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          (((2 * Fintype.card ι : ℕ) : ℝ) * blockPairSum (towerIndex L N K i) f c)) := by
        refine mul_le_mul_of_nonneg_left ((mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
        refine sum_blockPairSum_le_mul_blockPairSum _ (towerIndex L N K t)
          (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦ c') hf
          (fun c' hc' b h3 h4 ↦ ?_) fun b ↦ ?_
        · obtain ⟨-, h1, h2⟩ := mem_filter.1 hc'
          exact ⟨towerIndex_mem_pair_of_le hit htK h1 h2 h3,
            towerIndex_mem_pair_of_le hit htK h1 h2 h4⟩
        · refine (card_le_card_of_injOn
            (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦
              (c'.dir, decide (c'.site = towerIndex L N K t b.site)))
            (t := (univ : Finset (ι × Bool))) (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_).trans ?_
          · rintro ⟨xs, xd⟩ hx ⟨ys, yd⟩ hy hxy
            have hzx := (mem_filter.1 (mem_coe.1 hx)).2.1
            have hzy := (mem_filter.1 (mem_coe.1 hy)).2.1
            have hd : xd = yd := (Prod.mk.inj hxy).1
            subst hd
            have hiff := decide_eq_decide.1 (Prod.mk.inj hxy).2
            refine LatticeLink.ext ?_ rfl
            by_cases hxz : xs = towerIndex L N K t b.site
            · exact hxz.trans (hiff.1 hxz).symm
            · have hyz : ¬ ys = towerIndex L N K t b.site := fun h ↦ hxz (hiff.2 h)
              have h1 := mem_singleton.1 ((mem_insert.1 hzx).resolve_left fun h ↦ hxz h.symm)
              have h2 := mem_singleton.1 ((mem_insert.1 hzy).resolve_left fun h ↦ hyz h.symm)
              exact add_right_cancel (h1.symm.trans h2)
          · rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    _ = _ := by
        rw [hK, pow_add, mul_inv]
        push_cast
        ring

/-- Said first: about the carrier's support majorants (a READING of `Q''` of CMP 98 (140) and of
`Q_k''` of (141)), on `f ≥ 0`; the constant is `(2 d)²` (the print's `O(1)`, of `d` only).

**The count of CMP 99 (3.81), `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`** (extract B.md:339): for
`i ≤ t < K`, `m = t - i`, `n = K - t - 1`, the support majorant from level `t` to `i` of the
one-step support majorant `Q''` at level `t` of `Q_n'' f` is at most `(2 d)² Q_{K-i}'' f`: the
one-step count (142) (`blockPairSum_towerPairMajorant_le`) and the count across the levels
(`blockPairSum_towerPairMajorant_le_of_le`). -/
theorem blockPairSum_blockPairSum_towerPairMajorant_le {i t : ℕ} (hit : i ≤ t) (htK : t < K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (t - i)))⁻¹ * blockPairSum (towerIndex L N t i)
        (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L (towerSize L N t))
            (fun c'' : LatticeLink (ι → ZMod (L * towerSize L N t)) ι ↦
              ((L : ℝ) ^ (Fintype.card ι * (K - (t + 1))))⁻¹ *
                blockPairSum (towerIndex L N K (t + 1)) f c'') c') c ≤
      (2 * Fintype.card ι) ^ 2 * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) f c) := by
  have hd : (0 : ℝ) ≤ 2 * Fintype.card ι := by positivity
  calc _ ≤ ((L : ℝ) ^ (Fintype.card ι * (t - i)))⁻¹ * blockPairSum (towerIndex L N t i)
        (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦
          2 * Fintype.card ι * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
            blockPairSum (towerIndex L N K t) f c')) c :=
        mul_le_mul_of_nonneg_left (blockPairSum_mono _
          (fun c' ↦ blockPairSum_towerPairMajorant_le htK hf c') c) (by positivity)
    _ = 2 * Fintype.card ι * (((L : ℝ) ^ (Fintype.card ι * (t - i)))⁻¹ *
          blockPairSum (towerIndex L N t i)
            (fun c' : LatticeLink (ι → ZMod (towerSize L N t)) ι ↦
              ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
                blockPairSum (towerIndex L N K t) f c') c) := by
        simp only [blockPairSum_apply (towerIndex L N t i), mul_sum]
        refine sum_congr rfl fun c' _ ↦ ?_
        ring
    _ ≤ 2 * Fintype.card ι * (2 * Fintype.card ι * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) f c)) :=
        mul_le_mul_of_nonneg_left (blockPairSum_towerPairMajorant_le_of_le hit htK.le hf c) hd
    _ = _ := by ring

end Tower

end LatticeGauge
