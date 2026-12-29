/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverageBlocks

/-!
# Bałaban's induction (143)–(145) on the cone of one row

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on
HERMITIAN fields (`FineField`, values in `selfAdjoint A`); no complex form is stated. The
majorants are those of `BlockSumMajorantTower`: the flat average `Q_j` (CMP 95 (1.11) iterated)
and the support majorant `Q_j''` of (141) with the weight `L^{-d j}`.

`norm_towerBlockSumAverageNormalized_le_of_step` (`BlockSumBound`) is the induction (143)–(145)
(extract D.md:287–299) under the one-step bound at EVERY link of EVERY level. Here the one-step
bound is read only on the CONE of one row `c₀` of level `i₀`: the links of the levels `t ≥ i₀`
whose two ends have their sites of level `i₀` at the ends of `c₀`. The coefficient of the
one-step bound is an arbitrary sequence `e` in the place of the print's `2 C₁' α₀ (L^j η)²`, and
the coefficient step of (145) is the hypothesis `2 R (t + 1) + e t + 2 d e t R (t + 1) ≤ R t`.

* `blockPairSum_le_of_le_of_mem_pair` (and `Abelian.torusLineAverage_le_of_le_of_mem_pair`, in
  `Abelian/LineAverageBlocks.lean`): the one-step majorants `Q''`, `Q` of a link read only the
  links of its two blocks;
* `towerIndex_mem_pair_of_cone`: the cones are nested;
* `norm_towerBlockSumAverageNormalized_le_of_step_of_cone`: the induction on the cone (a
  REDUCTION to the one-step bound (139) on the cone);
* `norm_towerBlockSumAverageNormalized_one_le`: the flat domination `|Q_j(1) Y| ≤ Q_j |Y|`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Pair

variable {m n : ℕ} [NeZero m]

/-- Said first: about the carrier's support sum (CMP 98 (140)–(141) before the weight); no printed
counterpart as stated.

**The support sum of a link reads only the links of its two blocks**: if `f ≤ g` on the links
whose two ends lie in the blocks of the ends of `c`, then `blockPairSum π f c ≤ blockPairSum π g c`.
-/
theorem blockPairSum_le_of_le_of_mem_pair (π : (ι → ZMod m) → ι → ZMod n)
    {f g : LatticeLink (ι → ZMod m) ι → ℝ} (c : LatticeLink (ι → ZMod n) ι)
    (hfg : ∀ b : LatticeLink (ι → ZMod m) ι,
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        f b ≤ g b) :
    blockPairSum π f c ≤ blockPairSum π g c := by
  rw [blockPairSum_apply, blockPairSum_apply]
  exact sum_le_sum fun b hb ↦ hfg b (mem_filter.1 hb).2.1 (mem_filter.1 hb).2.2

end Pair

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The cones are nested**: if both ends of the link `c` of level `t ≥ i₀` have their sites of level
`i₀` at the ends of the link `c₀` of level `i₀`, so does every site of level `t + 1` whose block is
an end of `c`. -/
theorem towerIndex_mem_pair_of_cone {i₀ t : ℕ} (hit : i₀ ≤ t)
    {c₀ : LatticeLink (ι → ZMod (towerSize L N i₀)) ι}
    {c : LatticeLink (ι → ZMod (towerSize L N t)) ι}
    (hc : towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _))
    (hc' : towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
      ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _))
    {x : ι → ZMod (towerSize L N (t + 1))}
    (hx : torusBlockIndex L (towerSize L N t) x ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N t)))) :
    towerIndex L N (t + 1) i₀ x ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) := by
  rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit x]
  rcases mem_insert.1 hx with h | h
  · rw [h]
    exact hc
  · rw [mem_singleton.1 h]
    exact hc'

/-- Said first: REDUCTION — the premise `hstep` is the one-step bound (139) in the form of
`norm_inv_smul_stepBlockSumAverage_le` (the one-step operator `L⁻¹ Q^B` of the level dominated by
`Q |B| + e_t Q'' |B|`), assumed ONLY at the links of the cone of `c₀`, with coefficient `e t`; the
coefficient step is the hypothesis `hrec`. About the carrier's normalised block-sum averages (a
READING of `Q_j(U₀)` of CMP 98 (42)), on Hermitian fields; `R` and `e` are arbitrary sequences
(the print's `2 C₁' α₀ (L^j η)²` and the step (145) are one instance, not stated here).

**Bałaban's induction (143)–(145) on the cone of one row** (T. Bałaban, CMP 98 (1985), 17,
extract D.md:287–299, with (142) and the two inequalities after (144), `BlockSumMajorantTower`):
let `c₀` be a link of level `i₀`; if for every level `t`, `i₀ ≤ t < K`, every link `c` of level
`t` both of whose ends have their sites of level `i₀` at the ends of `c₀`, and every `B`,
`‖L⁻¹ Q^B(Ū^{t+1}) B (c)‖ ≤ L⁻¹ torusLineAverage ‖B‖ (c) + e t · L^{-d} blockPairSum ‖B‖ (c)`,
and `0 ≤ e`, `0 ≤ R`, `2 R (t + 1) + e t + 2 d e t R (t + 1) ≤ R t` for `i₀ ≤ t < K`, then at every
such link `c` of every level `t`, `i₀ ≤ t ≤ K`, and for every `Y`,
`|Q_{K-t}(U) Y (c)| ≤ Q_{K-t} |Y| (c) + R t · Q''_{K-t} |Y| (c)`. -/
theorem norm_towerBlockSumAverageNormalized_le_of_step_of_cone
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {i₀ : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N i₀)) ι) {e R : ℕ → ℝ} (he : ∀ t, 0 ≤ e t)
    (hR : ∀ t, 0 ≤ R t)
    (hstep : ∀ t, i₀ ≤ t → t < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      ∀ B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A,
      ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
          (levelFieldN A L N K U (t + 1)) B c : A)‖ ≤
        (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N t) (fun l ↦ ‖B l‖) c +
          e t * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            blockPairSum (torusBlockIndex L (towerSize L N t)) (fun l ↦ ‖B l‖) c))
    (hrec : ∀ t, i₀ ≤ t → t < K →
      2 * R (t + 1) + e t + 2 * Fintype.card ι * e t * R (t + 1) ≤ R t)
    (Y : FineField ι A L N K) {t : ℕ} (htK : t ≤ K) (hit : i₀ ≤ t)
    (c : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (hc : towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _))
    (hc' : towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
      ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) :
    ‖(towerBlockSumAverageNormalized contourFamily U t Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - t)))⁻¹ *
          Multiscale.blockLineSum L (K - t) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
            (towerCorner L N K t c.site) +
        R t * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          blockPairSum (towerIndex L N K t) (fun l ↦ ‖Y l‖) c) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hYn : ∀ l, 0 ≤ ‖Y l‖ := fun l ↦ norm_nonneg _
  induction htK using Nat.decreasingInduction with
  | self =>
    rw [towerLineMajorant_self (fun l ↦ ‖Y l‖) c, towerBlockSumAverageNormalized_eq_smul,
      towerBlockSumAverage_self, Nat.sub_self, pow_zero, inv_one, one_smul, LinearMap.id_apply]
    exact le_add_of_nonneg_right (mul_nonneg (hR K) (mul_nonneg (by positivity)
      (blockPairSum_nonneg _ hYn c)))
  | of_succ t ht ih =>
    set d := Fintype.card ι
    set B := towerBlockSumAverageNormalized contourFamily U (t + 1) Y with hBdef
    have hK1 : K - t = K - (t + 1) + 1 := by omega
    set Z := towerBlockSumAverage contourFamily U (t + 1) Y with hZ
    have hBZ : stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
        (levelFieldN A L N K U (t + 1)) B = ((L : ℝ) ^ (K - (t + 1)))⁻¹ •
          stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
            (levelFieldN A L N K U (t + 1)) Z := by
      rw [hBdef, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply]
      exact map_smul _ _ _
    have hQ : (towerBlockSumAverageNormalized contourFamily U t Y c : A) =
        (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
          (levelFieldN A L N K U (t + 1)) B c : A) := by
      rw [hBZ, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply,
        towerBlockSumAverage_apply_of_lt _ _ ht, Pi.smul_apply, Pi.smul_apply,
        selfAdjoint.val_smul, selfAdjoint.val_smul, smul_smul, hK1, pow_succ, mul_inv, mul_comm]
    set Fl : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ ((d + 1) * (K - (t + 1))))⁻¹ *
        Multiscale.blockLineSum L (K - (t + 1)) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) l.dir
          (towerCorner L N K (t + 1) l.site) with hFl
    set Pl : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ (d * (K - (t + 1))))⁻¹ *
        blockPairSum (towerIndex L N K (t + 1)) (fun l ↦ ‖Y l‖) l with hPl
    -- the induction hypothesis on the links of the two blocks of `c`
    have hB : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusBlockIndex L (towerSize L N t) l.site ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖B l‖ ≤ Fl l + R (t + 1) * Pl l := fun l h1 h2 ↦
      ih (by omega) l (towerIndex_mem_pair_of_cone hit hc hc' h1)
        (towerIndex_mem_pair_of_cone hit hc hc' h2)
    -- the one-step majorants of `c`, read on its two blocks
    have hT : Abelian.torusLineAverage L (towerSize L N t) (fun l ↦ ‖B l‖) c ≤
        Abelian.torusLineAverage L (towerSize L N t) Fl c +
          R (t + 1) * Abelian.torusLineAverage L (towerSize L N t) Pl c := by
      refine (Abelian.torusLineAverage_le_of_le_of_mem_pair c
        (g := Fl + R (t + 1) • Pl) fun l h1 h2 ↦ hB l h1 h2).trans (le_of_eq ?_)
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hD : blockPairSum (torusBlockIndex L (towerSize L N t)) (fun l ↦ ‖B l‖) c ≤
        blockPairSum (torusBlockIndex L (towerSize L N t)) Fl c +
          R (t + 1) * blockPairSum (torusBlockIndex L (towerSize L N t)) Pl c := by
      refine (blockPairSum_le_of_le_of_mem_pair _ c
        (g := Fl + R (t + 1) • Pl) fun l h1 h2 ↦ hB l h1 h2).trans (le_of_eq ?_)
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    -- Bałaban's inequalities (142) and the flat composition
    have hd := torusLineAverage_towerLineMajorant ht (fun l ↦ ‖Y l‖) c
    have hb := torusLineAverage_towerPairMajorant_le ht hYn c
    have hc2 := blockPairSum_towerLineMajorant_le ht hYn c
    have ha := blockPairSum_towerPairMajorant_le ht hYn c
    set F := ((L : ℝ) ^ ((d + 1) * (K - t)))⁻¹ *
      Multiscale.blockLineSum L (K - t) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir (towerCorner L N K t c.site)
    set P := ((L : ℝ) ^ (d * (K - t)))⁻¹ * blockPairSum (towerIndex L N K t) (fun l ↦ ‖Y l‖) c
    have hP0 : 0 ≤ P := mul_nonneg (by positivity) (blockPairSum_nonneg _ hYn c)
    have hR1 := hR (t + 1)
    have het := he t
    have hLd : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
    have hLi : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
    rw [hQ]
    refine (hstep t hit ht c hc hc' B).trans ?_
    have e1 := mul_le_mul_of_nonneg_left hT hLi
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hLd) het
    nlinarith [mul_le_mul_of_nonneg_left hb hR1, mul_le_mul_of_nonneg_left hc2 het,
      mul_le_mul_of_nonneg_left ha (mul_nonneg het hR1),
      mul_le_mul_of_nonneg_right (hrec t hit ht) hP0]

/-- Said first: about the carrier's normalised block-sum average at the trivial field (CMP 95
(1.11) iterated, CMP 99 (3.15) at `U = 1`), on Hermitian fields; the main term of CMP 98 (143)
(extract D.md:287) without remainder.

**The flat domination**: for every level `i ≤ K`, field `Y` and link `c`,
`‖Q_{K-i}(1) Y (c)‖ ≤ Q_{K-i} |Y| (c)`, the flat average of the norms. The instance of
`norm_towerBlockSumAverageNormalized_le_of_step_of_cone` at `U = 1`, `e = R = 0`, its premise by
`norm_stepBlockSumAverage_one_le`. -/
theorem norm_towerBlockSumAverageNormalized_one_le {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
        Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
          (towerCorner L N K i c.site) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLi : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have h := norm_towerBlockSumAverageNormalized_le_of_step_of_cone
    (U := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)) c (e := fun _ ↦ 0)
    (R := fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun t _ _ c' _ _ B ↦ by
      rw [levelFieldN_one, norm_smul, Real.norm_of_nonneg hLi, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (norm_stepBlockSumAverage_one_le B c') hLi)
    (fun t _ _ ↦ by simp) Y hi le_rfl c
    (by rw [towerIndex_self]; exact mem_insert_self _ _)
    (by rw [towerIndex_self]; exact mem_insert_of_mem (mem_singleton_self _))
  simpa using h

end Tower

end LatticeGauge
