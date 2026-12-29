/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistBound
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound

/-!
# The averaged perturbation of CMP 99b (3.79)–(3.81): `Ū'ⁿ Ūⁿ = exp (i B_n) Ūⁿ` at the carrier

Said first: the objects are the carrier's averaged fields `levelFieldN` (the block average (0.4) of
T. Bałaban, CMP 109 (1987), iterated, a READING of the print's `Ūⁿ` over CMP 98 (42)) and the
carrier's `levelCoord U n Y = arg (Ūⁿ(exp (i Y) U) Ūⁿ(U)⁻¹)`, which at HERMITIAN `Y` is the print's
`B_n` of "Denoting `Ū'ⁿ = exp i B_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`, `ξ = L^{-j}`" (CMP 99b
(1985), extract B.md:317; the print's `Ū'ⁿ Ūⁿ` is the average of `U' U`, CMP 98 E.md:13–15, (159)).

* `levelFieldN_twistField_apply_eq_and_norm_sub_le`: `Ūⁿ(exp (i Y) U) = exp (i B_n) Ūⁿ(U)` on a
  link where the ratio is within `2` of `1`, and the move of the averaged link is at most `‖B_n‖`;
* `exists_norm_levelFieldN_sub_le_pow`: the move of the averaged links in the plain supremum form,
  `C₁^{K-m} β` — WEAKER than the print's `Lⁿ` (a constant `C₁` per level);
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_levelCoord`: REDUCTION, CMP 99b
  (3.81) at `U₁ = exp (i Y) U` from a bound on the print's `B_n` itself.

The print obtains `|B_n| < O(1) α₁ Lⁿ ξ` from Proposition 6 of CMP 98 "on configurations satisfying
the first inequality in (3.37), i.e. `|A| < α₁ (L^j η)^{-1}` on `B^j(Λ_j)`" (B.md:317), the
domain (3.37) being `|A'| < α₁ (L^j η)^{-1}`, `|∇_U^η A'| < α₁ (L^j η)^{-2}` on `Ω_j` (extract
A.md:303). On the carrier a bound of that strength is compiled only for the complexified coarse-log
tower on the curl-aware ball (`exists_relativeIterCoarseLogC_region`, with a curl bound of the
fine field as well); its identification with `levelFieldN` is
`exists_levelLogC_mulChart_curlBall` (TowerLineJet). Not here: the bound on `B_n` at
`levelFieldN` with the print's `Lⁿ`.

the ratio within `2` of `1` is part of the print's own assertion (CMP 99b p. 406: "Denoting `Ũ′ⁿ =
exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`"): a small `B_n` with `Ũ′ⁿ = exp (i B_n)` has the ratio
within `2` of `1`. It is a premise here because `levelCoord` is the principal argument, and because
the print's bound (CMP 98 Proposition 6) is compiled at `levelFieldN` only with `C₁^{K-m}`. As in
the tower reduction, every premise is asked at every link of each level.
On the curl-aware ball the bound on `B_n` at `levelFieldN` is compiled, with `C s L^{K-m} η`,
in `exists_levelCoord_eq_relativeLevelLogC_and_norm_le` (BlockSumLevelLogTwist), under both
inequalities of (3.37) (A.md:303).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Level

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- Said first: about the carrier's averaged fields `levelFieldN` (a READING of the print's `Ūⁿ`)
and `levelCoord` (the print's `B_n` at HERMITIAN fields, CMP 99b extract B.md:317); exact, with the
proviso that the ratio `Ūⁿ(exp (i Y) U)(c) Ūⁿ(U)(c)⁻¹` is within `2` of `1` (the principal
argument): the ratio within `2` of `1` is part of the print's own assertion (CMP 99b p. 406:
"Denoting `Ũ′ⁿ = exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`"): a small `B_n` with `Ũ′ⁿ = exp (i B_n)`
has the ratio within `2` of `1`. It is a premise here because `levelCoord` is the principal
argument, and because the print's bound (CMP 98 Proposition 6) is compiled at `levelFieldN` only
with `C₁^{K-m}`. As in the tower reduction, every premise is asked at every link of each level.
On the curl-aware ball the bound on `B_n` at `levelFieldN` is compiled, with `C s L^{K-m} η`,
in `exists_levelCoord_eq_relativeLevelLogC_and_norm_le` (BlockSumLevelLogTwist), under both
inequalities of (3.37) (A.md:303).

**The averaged twist is a twist, and bounds the move of the averaged link**: if
`‖Ūⁿ(exp (i Y) U)(c) Ūⁿ(U)(c)⁻¹ - 1‖ < 2`, then `Ūⁿ(exp (i Y) U)(c) = exp (i B_n(c)) Ūⁿ(U)(c)`
with `B_n = levelCoord U n Y`, and `‖Ūⁿ(exp (i Y) U)(c) - Ūⁿ(U)(c)‖ ≤ ‖B_n(c)‖`. -/
theorem levelFieldN_twistField_apply_eq_and_norm_sub_le {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (n : ℕ)
    (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N n)) ι)
    (h2 : ‖((levelFieldN A L N K (twistField U Y) n c * (levelFieldN A L N K U n c)⁻¹ :
      unitary A) : A) - 1‖ < 2) :
    levelFieldN A L N K (twistField U Y) n c =
        twistField (levelFieldN A L N K U n) (levelCoord U n Y) c ∧
      ‖((levelFieldN A L N K (twistField U Y) n c : unitary A) : A) -
          levelFieldN A L N K U n c‖ ≤ ‖levelCoord U n Y c‖ := by
  have e : levelFieldN A L N K (twistField U Y) n c =
      twistField (levelFieldN A L N K U n) (levelCoord U n Y) c := by
    change _ = selfAdjoint.expUnitary (Unitary.argSelfAdjoint
      (levelFieldN A L N K (twistField U Y) n c * (levelFieldN A L N K U n c)⁻¹)) * _
    rw [expUnitary_argSelfAdjoint h2, inv_mul_cancel_right]
  refine ⟨e, ?_⟩
  rw [e]
  exact norm_coe_twistField_sub_le _ _ c

end Level

/-- Said first: about the carrier's averaged fields `levelFieldN` (the block average (0.4) of CMP
109 iterated, a READING of the print's `Ūⁿ`), on HERMITIAN fields; WEAKER than CMP 99b extract
B.md:317 (`|B_n| < O(1) α₁ Lⁿ ξ`) and CMP 98 Proposition 6 (extract E.md:41–45, `(164)`): the
factor per level is a constant `C₁` of `d`, `L` and the colour algebra, not `L`, so that the
bound grows like `C₁^{K-m}`; the hypotheses are on the loops of every level at the averaged fields
of BOTH fine fields, in the place of the domain (3.37); plain supremum form (no curl bound).

**The averaged links move by at most `C₁^{K-m} β`**: there are `r > 0` and `C₁ ≥ 0`, chosen
before the volume, the depth and the fields, such that on every tower, if the fine links move by
at most `β` and the loops of the double-contour average of every link of every level `m < K` are
within `r` of `1` at the averaged fields of level `m + 1` of both fine fields, then the averaged
links of every level `m ≤ K` move by at most `C₁^{K-m} β`. -/
theorem exists_norm_levelFieldN_sub_le_pow (L : ℕ) [NeZero L] :
    ∃ r C₁ : ℝ, 0 < r ∧ 0 ≤ C₁ ∧ ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {β : ℝ}, 0 ≤ β →
      (∀ l, ‖((U₁ l : unitary A) : A) - U₀ l‖ ≤ β) →
      (∀ m < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ r) →
      (∀ m < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₁ (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ r) →
      ∀ m ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖((levelFieldN A L N K U₁ m l : unitary A) : A) - levelFieldN A L N K U₀ m l‖ ≤
          C₁ ^ (K - m) * β := by
  obtain ⟨r, C₁, hr, hC₁, H⟩ := exists_norm_torusBlockAverageMap_sub_le (ι := ι) (A := A) L
  refine ⟨r, C₁, hr, hC₁, fun N _ K U₀ U₁ β hβ hU h₀ h₁ m hm ↦ ?_⟩
  induction hm using Nat.decreasingInduction with
  | self =>
    intro l
    rw [levelFieldN_self, levelFieldN_self, Nat.sub_self, pow_zero, one_mul]
    exact hU l
  | of_succ m hm ih =>
    intro l
    rw [levelFieldN_succ U₁ hm, levelFieldN_succ U₀ hm,
      show K - m = K - (m + 1) + 1 by omega, pow_succ']
    exact (H (towerSize L N m) (levelFieldN A L N K U₀ (m + 1))
      (levelFieldN A L N K U₁ (m + 1)) l (β := C₁ ^ (K - (m + 1)) * β)
      (mul_nonneg (pow_nonneg hC₁ _) hβ) (h₀ m hm l) (h₁ m hm l)
      (fun l' _ _ ↦ ih l')).trans_eq (mul_assoc _ _ _).symm

/-- Said first: about the carrier's normalised tower `P_i(U)` and averaged fields (a READING of
the print's `Q_j(U)`, `Ūⁿ` over the block average (0.4) of CMP 109), on HERMITIAN fields. The
print asks of `U' = exp (i η A')` only the FIRST inequality of (3.37) for its bound on `B_n`
(B.md:317, "on configurations satisfying the first inequality in (3.37)"); here the bound on the
print's `B_n` (`levelCoord`) is itself a PREMISE, and the only bound of that strength compiled on
the carrier (`exists_relativeIterCoarseLogC_region`) is on the complexified coarse-log tower and
uses a curl bound of the fine field as well. WEAKER than (3.81) (extract B.md:339) as
`exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops`: the constant depends on the colour
algebra and on `K₀`; the ratio of the averaged fields within `2` of `1` (the principal argument)
is a premise: the ratio within `2` of `1` is part of the print's own assertion (CMP 99b p. 406:
"Denoting `Ũ′ⁿ = exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`"): a small `B_n` with `Ũ′ⁿ = exp (i B_n)`
has the ratio within `2` of `1`. It is a premise here because `levelCoord` is the principal
argument, and because the print's bound (CMP 98 Proposition 6) is compiled at `levelFieldN` only
with `C₁^{K-m}`. As in the tower reduction, every premise is asked at every link of each level.
On the curl-aware ball the bound on `B_n` at `levelFieldN` is compiled, with `C s L^{K-m} η`,
in `exists_levelCoord_eq_relativeLevelLogC_and_norm_le` (BlockSumLevelLogTwist), under both
inequalities of (3.37) (A.md:303).

REDUCTION. Its premises, named first: (a′) the loops of every link of level `n` at `Ūⁿ⁺¹(U)`
within `r` (a hypothesis of (3.79)); the ratio `Ūⁿ⁺¹(exp (i Y') U) Ūⁿ⁺¹(U)⁻¹` within `2` of `1`;
THE BOUND ON THE PRINT'S `B_n`, `‖levelCoord U (n + 1) Y'‖ ≤ α L^{K-n-1} L^{-(K-i)}` (the print's
`|B_n| < O(1) α₁ Lⁿ ξ`, B.md:317, at the carrier's indices), `α ≤ r`; (b), (c) (143) in majorant
form at `U` and at `exp (i Y') U`.

**CMP 99b (3.81) at `U' U = exp (i Y') U` from the bound on `B_n`**: for `L ≥ 2` there are `r > 0`
and `C ≥ 0`, chosen before the volume, the depth, the fields, `i`, `Y`, `K₀` and `α`, such that
`‖P_i(exp (i Y') U) Y (c) - P_i(U) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} α Q_{K-i}''‖Y‖(c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_levelCoord (L : ℕ)
    [NeZero L] (hL : 2 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
      {i : ℕ}, i ≤ K → ∀ (Y : FineField ι A L N K) {K₀ α : ℝ}, 0 ≤ K₀ → 0 ≤ α → α ≤ r →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ r) →
      (∀ n ∈ Finset.Ico i K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        ‖((levelFieldN A L N K (twistField U Y') (n + 1) l *
          (levelFieldN A L N K U (n + 1) l)⁻¹ : unitary A) : A) - 1‖ < 2) →
      (∀ n ∈ Finset.Ico i K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        ‖levelCoord U (n + 1) Y' l‖ ≤ α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) →
      (∀ n ∈ Finset.Ico i K,
        ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
          (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
          ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U n) i Z c' :
              A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
              blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c')) →
      (∀ n ∈ Finset.Ico i K,
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
          ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y') (n + 1) Y l : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily U i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * α *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, C, hr, hC, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops (ι := ι) (A := A) L hL
  exact ⟨r, C, hr, hC, fun N _ K U Y' i hiK Y K₀ α hK₀ hα hαr hloop h2 hB houter hinner c ↦
    H N K U (twistField U Y') hiK Y hK₀ hα hαr hloop
      (fun n hn l ↦ ((levelFieldN_twistField_apply_eq_and_norm_sub_le U (n + 1) Y' l
        (h2 n hn l)).2.trans (hB n hn l))) houter hinner c⟩

end LatticeGauge
