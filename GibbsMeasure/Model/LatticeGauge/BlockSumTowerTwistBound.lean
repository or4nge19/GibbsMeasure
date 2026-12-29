/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistBound
public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTelescope
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantCompose

/-!
# CMP 99b (3.81): the tower of block-sum averages at two fine fields, as a REDUCTION

Said first: the objects are the carrier's averages — the one-step block-sum average
`Q^B(V) = stepBlockSumAverage contourFamily V` and the normalised tower
`P_i(U) = towerBlockSumAverageNormalized contourFamily U i` over the block average (0.4) of
T. Bałaban, CMP 109 (1987), with the contour family — a READING of the print's `Q(V)` and
`Q_j(U)` of CMP 99b (1985) (extract B.md:315–341, over CMP 98 (42)), on HERMITIAN fields; the
support majorants are the carrier's `Q_k'' = L^{-d k} blockPairSum (towerIndex …)` (a READING of
CMP 98 (140)–(141)). Indices are the carrier's: level `i` counts from the coarsest torus, `K - i`
blockings; the carrier's level `n + 1` is the print's `K - n - 1`.

The print (extract B.md:333–341): "(3.80) `Q_j(U'U) = Q_j(U) + ∑_{n=0}^{j-1} Q_{j-1-n}(Ū^{n+1})
F₂(B_n) Q_{n-1}(U'U) = Q_j(U) + F_{2,j}(A)`"; "The inequality (143) [5] implies the following
bound (3.81) `|F_{2,j}(A)A'| ≤ ∑_{n=0}^{j-1} O(1) Q''_{j-1-n} α₁ Lⁿ ξ Q'' Q''_{n-1}|A'|
≤ O(1) α₁ Q''_j|A'|` on `Λ_j`, for `Mα₀`, `α₁` sufficiently small and with a constant `O(1)`
depending on `d` and `L` only"; `|B_n| < O(1) α₁ Lⁿ ξ`, `ξ = L^{-j}` (B.md:317).

REDUCTION; not counted as CMP 99b (3.81). Premises, named first: (a′) the hypotheses of (3.79) at
the averaged backgrounds — the loops at `Ū₀^{n+1}` within `r` of `1`, and the move of the averaged
links at most `α L^{K-n-1} L^{-(K-i)}` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, extract B.md:317, which
the print derives from Proposition 6 of CMP 98), with `α ≤ r`; (b), (c) the second inequality of CMP
98 (146) (extract D.md:311) with a constant `K₀`, for the outer towers at `Ū₀ⁿ` and for the inner
tower at `U₁` (the print: "The inequality (143) [5] implies", B.md:335). THE PREMISES ARE ASKED AT
EVERY LINK OF EACH LEVEL; the proof reads (b) at `c` and (a′), (c) on the cone of `c` only. The
carrier's (146) at a row of a layer has the form of (b), (c) only at a link whose corner lies in a
layer of at least as many scales as the blockings, so as stated the premises can be supplied from it
only when the whole torus is one such layer; no statement on the carrier supplies them. GIVEN THE
PREMISES: the print's weights (the carrier's level `n + 1` is the print's `K - n - 1`, `j = K - i`,
`ξ = L^{-(K-i)}`), the count `∑ Lⁿ ξ ≤ 1` and `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`; the constant
`(2 d)² K₀² C L^{d-1}` does not grow with the depth and depends on `d`, `L`, the colour algebra and
`K₀` (the print: on `d` and `L` only, B.md:341). On HERMITIAN fields and unitary backgrounds (the
print: `A` in the complexified algebra), at every link `c` of level `i` (the print: on `Λ_j`).

* `exists_norm_stepBlockSumAverage_sub_le_sum`: (3.79) at ANY two backgrounds `V₀`, `V₁` in the
  domination form, the loops of `c` near `1` at `V₀` and the links of the two blocks of `c` moving
  by `β ≤ r` (a GENERALISATION of `exists_norm_stepBlockSumAverage_twistField_sub_le`, which is the
  case `V₁ = exp (i B) V₀`);
* `norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps`: REDUCTION, the bound of (3.81) with
  any weights `β_n` of the levels, from the conclusion of (3.79) at every level and (143) in
  majorant form at the outer and the inner towers;
* `norm_towerBlockSumAverageNormalized_sub_le_of_steps`: REDUCTION, (3.81) with the print's weights
  `β_n = α Lⁿ ξ` (the carrier's `α L^{K-n-1} L^{-(K-i)}`), `∑ β_n ≤ α`;
* `exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops`: REDUCTION, (3.81) from the
  HYPOTHESES of (3.79) at the averaged backgrounds (the loops at `Ū₀^{n+1}` and the move of the
  averaged links), with (143) in majorant form; the radius and the constant before the volume, the
  depth, the fields.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V)`
over the block average (0.4) of CMP 109), on HERMITIAN `B'`; the constants depend on `d`, `L` and
the colour algebra (a READING of "depends only on `d` and `L`", CMP 99b extract B.md:329) and are
chosen BEFORE the torus, the backgrounds, `c`, `β` and `B'`; the support sum runs over `R(c)`, the
links with both ends in the two blocks of `c` (the carrier's reading of `B(c-) ∪ B(c+)`,
`∑_{R(c)} = L^d Q''`); the hypothesis is on the loops of `c` at `V₀` (in the place of the domain
(3.37)); the move `β` is the supremum over `R(c)` of `‖V₁ - V₀‖`, which for `V₁ = exp (i B) V₀`
is at most `sup_{R(c)} ‖B‖`. ALTERNATIVE PROOF (not analyticity in complex `B`, B.md:317).
GENERALISATION of (3.79) (extract B.md:319–327): the second background is any field.

**CMP 99b (3.79) at any two backgrounds**: there are `r > 0` and `C ≥ 0` such that on every torus
`(ℤ/LM)^ι`, if the loops of the double-contour average of `c` at `V₀` are within `r` of `1` and
`‖V₁ l - V₀ l‖ ≤ β ≤ r` on the links with both ends in the two blocks of `c`, then for every `B'`,
`‖Q^B(V₁) B' (c) - Q^B(V₀) B' (c)‖ ≤ C β ∑_{l ∈ R(c)} ‖B' l‖`. -/
theorem exists_norm_stepBlockSumAverage_sub_le_sum (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {β : ℝ}, 0 ≤ β → β ≤ r →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) →
      ∀ B' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A,
        ‖(stepBlockSumAverage contourFamily V₁ B' c : A) -
            stepBlockSumAverage contourFamily V₀ B' c‖ ≤
          C * β * ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
            torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖B' l‖ := by
  obtain ⟨r₀, C, hr₀, hC, H⟩ := exists_norm_stepBlockSumAverage_sub_le (ι := ι) (A := A) L
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hm1 : 0 < m + 1 := by linarith
  refine ⟨r₀ / (m + 1), C, div_pos hr₀ hm1, hC, fun M _ V₀ V₁ c β hβ hβr h₀ hR B' ↦ ?_⟩
  have hr' : r₀ / (m + 1) ≤ r₀ := div_le_self hr₀.le (by linarith)
  have hmr : (m + 1) * (r₀ / (m + 1)) = r₀ := by field_simp
  -- the loops of the second background
  have h₁ : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        r₀ := fun t ht ↦ by
    have hd := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) (V₀ := V₀)
      (V₁ := V₁) (β := β) (x := torusBlockCenter L M c.site)
      (w := blockLoopWord L c.dir t.2.1 t.2.2) fun l hl ↦
        hR l (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
          (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁' := length_le_of_mem_contourFamily hn hΓ
    have h₂' := length_le_of_mem_contourFamily hn hΓ'
    have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ m := by
      rw [length_blockLoopWord, hm]
      exact_mod_cast (by nlinarith :
        t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
    calc ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖
        ≤ ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) -
            pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
              (blockLoopWord L c.dir t.2.1 t.2.2)‖ +
          ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length * β + r₀ / (m + 1) := add_le_add hd (h₀ t ht)
      _ ≤ m * (r₀ / (m + 1)) + r₀ / (m + 1) :=
          add_le_add (mul_le_mul hlen hβr hβ hm0) le_rfl
      _ = (m + 1) * (r₀ / (m + 1)) := by ring
      _ = r₀ := hmr
  -- the domination over `R(c)`
  set R := univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
    torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
    torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _)) with hRdef
  set Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A :=
    ∑ l ∈ R, Pi.single l (B' l) with hY'
  have hYY : ∀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      stepBlockSumAverage contourFamily W B' c = stepBlockSumAverage contourFamily W Y' c :=
    fun W ↦ stepBlockSumAverage_congr isContourChoice_contourFamily fun l h1 h2 ↦ by
      rw [hY', Finset.sum_apply, Finset.sum_pi_single,
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)]
  set D : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →ₗ[ℝ] selfAdjoint A :=
    LinearMap.proj c ∘ₗ (stepBlockSumAverage contourFamily V₁ -
      stepBlockSumAverage contourFamily V₀) with hD
  have hDa : ∀ Z, ‖D Z‖ = ‖(stepBlockSumAverage contourFamily V₁ Z c : A) -
      (stepBlockSumAverage contourFamily V₀ Z c : A)‖ := fun Z ↦ rfl
  rw [hYY V₁, hYY V₀, ← hDa, hY', map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [hDa]
  have hsingle : ∀ l', ‖(Pi.single l (B' l) : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      l'‖ ≤ ‖B' l‖ := fun l' ↦ by
    by_cases h : l' = l
    · subst h
      simp
    · simp [h]
  exact H M V₀ V₁ c (Pi.single l (B' l)) hβ (norm_nonneg _) hsingle
    (fun t ht ↦ (h₀ t ht).trans hr') h₁ hR

end Step

section Majorant

/-- Said first: about the carrier's support sums `blockPairSum` (a READING of the supports
`B(c-) ∪ B(c+)` of CMP 98 (140)–(141)) on real functions; no printed counterpart (linearity).

**A constant factor leaves the support sum**: `∑_{R(c)} a h = a ∑_{R(c)} h`. -/
theorem blockPairSum_const_mul {m n : ℕ} [NeZero m] (π : (ι → ZMod m) → ι → ZMod n) (a : ℝ)
    (h : LatticeLink (ι → ZMod m) ι → ℝ) (c : LatticeLink (ι → ZMod n) ι) :
    blockPairSum π (fun x ↦ a * h x) c = a * blockPairSum π h c := by
  rw [blockPairSum_apply, blockPairSum_apply, Finset.mul_sum]

/-- Said first: about the carrier's support sums `blockPairSum` (a READING of the supports
`B(c-) ∪ B(c+)` of CMP 98 (140)–(141)) on real functions; no printed counterpart (algebra).

**Two support sums in a row**: if `x ≤ a₁ ∑_{R₁(c)} f₁`, `f₁ ≤ b ∑_{R₂(·)} f₂` and `f₂ ≤ a₂ g`
with `a₁, b ≥ 0`, then `x ≤ a₁ b a₂ ∑_{R₁(c)} ∑_{R₂(·)} g`. -/
theorem le_mul_blockPairSum_blockPairSum_of_le {m₁ n₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (π₁ : (ι → ZMod m₁) → ι → ZMod n₁) (π₂ : (ι → ZMod m₂) → ι → ZMod m₁) {x a₁ b a₂ : ℝ}
    {f₁ : LatticeLink (ι → ZMod m₁) ι → ℝ} {f₂ g : LatticeLink (ι → ZMod m₂) ι → ℝ}
    (c : LatticeLink (ι → ZMod n₁) ι) (ha₁ : 0 ≤ a₁) (hb : 0 ≤ b)
    (hx : x ≤ a₁ * blockPairSum π₁ f₁ c) (hf₁ : ∀ c', f₁ c' ≤ b * blockPairSum π₂ f₂ c')
    (hf₂ : ∀ l, f₂ l ≤ a₂ * g l) :
    x ≤ a₁ * b * a₂ * blockPairSum π₁ (fun c' ↦ blockPairSum π₂ g c') c := by
  have h2 : ∀ c', f₁ c' ≤ b * a₂ * blockPairSum π₂ g c' := fun c' ↦ by
    refine (hf₁ c').trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    rw [blockPairSum_apply, blockPairSum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ hf₂ l
  calc x ≤ a₁ * blockPairSum π₁ f₁ c := hx
    _ ≤ a₁ * blockPairSum π₁ (fun c' ↦ b * a₂ * blockPairSum π₂ g c') c :=
        mul_le_mul_of_nonneg_left (blockPairSum_mono π₁ h2 c) ha₁
    _ = a₁ * b * a₂ * blockPairSum π₁ (fun c' ↦ blockPairSum π₂ g c') c := by
        rw [blockPairSum_apply, blockPairSum_apply, ← Finset.mul_sum]
        ring

/-- Said first: a fact of the real numbers (the geometric sum of the print's weights `Lⁿ ξ`, CMP
99b extract B.md:339, at the carrier's indices); no printed counterpart as stated.

**The weights of (3.81) sum to at most one**: for `L ≥ 2` and `i ≤ K`,
`∑_{i ≤ n < K} L^{K-n-1} ≤ L^{K-i} - 1`. -/
theorem sum_Ico_pow_sub_succ_le {L : ℕ} (hL : 2 ≤ L) {i K : ℕ} (hiK : i ≤ K) :
    ∑ n ∈ Finset.Ico i K, (L : ℝ) ^ (K - (n + 1)) ≤ (L : ℝ) ^ (K - i) - 1 := by
  induction K, hiK using Nat.le_induction with
  | base => simp
  | succ K hiK ih =>
    rw [Finset.sum_Ico_succ_top hiK]
    have e : ∀ n ∈ Finset.Ico i K,
        (L : ℝ) ^ (K + 1 - (n + 1)) = L * (L : ℝ) ^ (K - (n + 1)) := by
      intro n hn
      have hn' := (Finset.mem_Ico.1 hn).2
      rw [← pow_succ']
      congr 1
      omega
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show K + 1 - (K + 1) = 0 by omega, pow_zero,
      show K + 1 - i = K - i + 1 by omega, pow_succ']
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ L)]

end Majorant

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- Said first: about the carrier's normalised tower (a READING of the print's `Q_j(U)`, CMP 99
(1985), 389, (3.13)–(3.15)); exact, by the definition of the normalisation.

**The normalised tower at a link**: `P_i(U) Y (c) = L^{-(K-i)} Q^B_i(U) Y (c)` in the algebra. -/
theorem coe_towerBlockSumAverageNormalized_apply {K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverageNormalized F U i Y c : A) =
      ((L : ℝ) ^ (K - i))⁻¹ • (towerBlockSumAverage F U i Y c : A) := by
  rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
    selfAdjoint.val_smul]

omit [NeZero N] in
/-- Said first: about the carrier's normalised tower (a READING of the print's `Q_j(U)`); exact
algebra, no printed counterpart.

**A bound on `P_j(U) Y (l)` is a bound on `Q^B_j(U) Y (l)` times `L^{K-j}`**. -/
theorem norm_towerBlockSumAverage_apply_le {K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
    (Y : FineField ι A L N K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) {a : ℝ}
    (h : ‖(towerBlockSumAverageNormalized F U j Y l : A)‖ ≤ a) :
    ‖towerBlockSumAverage F U j Y l‖ ≤ (L : ℝ) ^ (K - j) * a := by
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - j) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  rw [coe_towerBlockSumAverageNormalized_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hp)] at h
  exact (inv_mul_le_iff₀ hp).1 h

/-- Said first: about the carrier's tower and one-step block-sum averages (a READING of the
print's `Q_j(U)` and `Q(V)` over the block average (0.4) of CMP 109), on HERMITIAN fields; WEAKER
than any printed line in that every input is a PREMISE; one level of the first line of (3.81)
(CMP 99b extract B.md:339).

REDUCTION. Its premises, named first: the domination
`‖(Q^B(V₁) - Q^B(V₀)) W (c')‖ ≤ b ∑_{R(c')} ‖W‖` (the conclusion of (3.79) at two backgrounds,
`exists_norm_stepBlockSumAverage_sub_le_sum`); (143) in majorant form for the normalised tower
`P^{(n)}_i(U)` of depth `n`, `‖P^{(n)}_i(U) Z (c')‖ ≤ K₀ Q_{n-i}''‖Z‖(c')`; the majorant bound
`‖W‖ ≤ L^{K-n-1} K₀ Q_{K-n-1}''‖Y‖` of the field `W` of level `n + 1`. Route: the two support sums
in a row and the count `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`
(`blockPairSum_blockPairSum_towerPairMajorant_le`).

**One level of (3.81)**: for `i ≤ n < K`,
`‖Q^{(n)}_i(U) ((Q^B(V₁) - Q^B(V₀)) W) (c)‖ ≤ L^{K-i} (2 d)² K₀² L^{d-1} b Q_{K-i}''‖Y‖(c)`. -/
theorem norm_towerBlockSumAverage_stepBlockSumAverage_sub_le {K i n : ℕ} (hin : i ≤ n)
    (hnK : n < K) (U : LatticeLink (ι → ZMod (towerSize L N n)) ι → unitary A)
    (V₀ V₁ : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)
    (W : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
    (Y : FineField ι A L N K) {K₀ b : ℝ} (hK₀ : 0 ≤ K₀) (hb : 0 ≤ b)
    (hstep : ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      ‖(stepBlockSumAverage contourFamily V₁ W - stepBlockSumAverage contourFamily V₀ W) c'‖ ≤
        b * blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖W l‖) c')
    (houter : ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        ‖(towerBlockSumAverageNormalized contourFamily U i Z c' : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c'))
    (hW : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N n)) ι,
      ‖W l‖ ≤ (L : ℝ) ^ (K - (n + 1)) * K₀ *
        (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
          blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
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
      (houter _ c)).trans_eq (by ring)
  have hch := le_mul_blockPairSum_blockPairSum_of_le (towerIndex L N n i)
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
levels; WEAKER than (3.81) (CMP 99b extract B.md:339) in that every input is a PREMISE.

REDUCTION; not counted as CMP 99b (3.81). Premises, named first: (a′) the hypotheses of (3.79) at
the averaged backgrounds — the loops at `Ū₀^{n+1}` within `r` of `1`, and the move of the averaged
links at most `α L^{K-n-1} L^{-(K-i)}` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, extract B.md:317, which
the print derives from Proposition 6 of CMP 98), with `α ≤ r`; (b), (c) the second inequality of CMP
98 (146) (extract D.md:311) with a constant `K₀`, for the outer towers at `Ū₀ⁿ` and for the inner
tower at `U₁` (the print: "The inequality (143) [5] implies", B.md:335). THE PREMISES ARE ASKED AT
EVERY LINK OF EACH LEVEL; the proof reads (b) at `c` and (a′), (c) on the cone of `c` only. The
carrier's (146) at a row of a layer has the form of (b), (c) only at a link whose corner lies in a
layer of at least as many scales as the blockings, so as stated the premises can be supplied from it
only when the whole torus is one such layer; no statement on the carrier supplies them. GIVEN THE
PREMISES: the print's weights (the carrier's level `n + 1` is the print's `K - n - 1`, `j = K - i`,
`ξ = L^{-(K-i)}`), the count `∑ Lⁿ ξ ≤ 1` and `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`; the constant
`(2 d)² K₀² C L^{d-1}` does not grow with the depth and depends on `d`, `L`, the colour algebra and
`K₀` (the print: on `d` and `L` only, B.md:341). On HERMITIAN fields and unitary backgrounds (the
print: `A` in the complexified algebra), at every link `c` of level `i` (the print: on `Λ_j`).

REDUCTION. Its premises, named first: (a) the CONCLUSION of (3.79) at every level `i ≤ n < K`
between the averaged backgrounds `Ū₀^{n+1}` and `Ū₁^{n+1}`, with the weight `β_n`, in the
domination form `‖(Q^B(Ū₁^{n+1}) - Q^B(Ū₀^{n+1})) Z (c')‖ ≤ C β_n ∑_{R(c')} ‖Z‖`
(`exists_norm_stepBlockSumAverage_sub_le_sum` gives it from the hypotheses of (3.79)); (b) (143)
in majorant form (the second inequality of (146), CMP 98 extract D.md:311) for the outer towers,
`‖P^{(n)}_i(Ū₀ⁿ) Z (c)‖ ≤ K₀ Q_{n-i}''‖Z‖(c)`; (c) the same for the inner averages,
`‖P_{n+1}(U₁) Y (l)‖ ≤ K₀ Q_{K-n-1}''‖Y‖(l)`. Route: the identity (3.80) at two fine fields
(`towerBlockSumAverage_sub_apply_eq_sum`, extract B.md:333), the normalisation
`L^{-(K-i)} = L^{-(n-i)} L^{-1} L^{-(K-n-1)}` and the count `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`
(`blockPairSum_blockPairSum_towerPairMajorant_le`), which the print uses in (3.81) without a proof.

**The first line of (3.81), any weights**:
`‖P_i(U₁) Y (c) - P_i(U₀) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} (∑_{i ≤ n < K} β_n) Q_{K-i}''‖Y‖(c)`. -/
theorem norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps {K i : ℕ} (hiK : i ≤ K)
    (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {C K₀ : ℝ} {β : ℕ → ℝ} (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (hβ : ∀ n ∈ Finset.Ico i K, 0 ≤ β n)
    (hstep : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι),
        ‖(stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₁ (n + 1)) Z -
            stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₀ (n + 1)) Z) c'‖ ≤
          C * β n * blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖Z l‖) c')
    (houter : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U₀ n) i Z c' : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c'))
    (hinner : ∀ n ∈ Finset.Ico i K,
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        ‖(towerBlockSumAverageNormalized contourFamily U₁ (n + 1) Y l : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U₁ i Y c : A) -
        towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
      (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
        (∑ n ∈ Finset.Ico i K, β n) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  -- the identity (3.80) at the link `c`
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
  -- every level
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
      norm_towerBlockSumAverage_stepBlockSumAverage_sub_le (Finset.mem_Ico.1 hn).1
        (Finset.mem_Ico.1 hn).2 (levelFieldN A L N K U₀ n) (levelFieldN A L N K U₀ (n + 1))
        (levelFieldN A L N K U₁ (n + 1)) (towerBlockSumAverage contourFamily U₁ (n + 1) Y) Y hK₀
        (mul_nonneg hC (hβ n hn)) (hstep n hn _) (houter n hn)
        (fun l ↦ (norm_towerBlockSumAverage_apply_le contourFamily U₁ (n + 1) Y l
          (hinner n hn l)).trans_eq (mul_assoc _ _ _).symm) c
  rw [coe_towerBlockSumAverageNormalized_apply, coe_towerBlockSumAverageNormalized_apply,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), hdiff]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (inv_pos.2 hp).le).trans
    (le_of_eq ?_)
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Said first: about the carrier's normalised tower `P_i(U)` (a READING of the print's `Q_j(U)`
over the block average (0.4) of CMP 109), on HERMITIAN fields; WEAKER than (3.81) (CMP 99b
extract B.md:339) in that every input is a PREMISE, and the constant depends on the colour
algebra (through `C`) and on the constant `K₀` of the premises (b), (c).

REDUCTION; not counted as CMP 99b (3.81). Premises, named first: (a′) the hypotheses of (3.79) at
the averaged backgrounds — the loops at `Ū₀^{n+1}` within `r` of `1`, and the move of the averaged
links at most `α L^{K-n-1} L^{-(K-i)}` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, extract B.md:317, which
the print derives from Proposition 6 of CMP 98), with `α ≤ r`; (b), (c) the second inequality of CMP
98 (146) (extract D.md:311) with a constant `K₀`, for the outer towers at `Ū₀ⁿ` and for the inner
tower at `U₁` (the print: "The inequality (143) [5] implies", B.md:335). THE PREMISES ARE ASKED AT
EVERY LINK OF EACH LEVEL; the proof reads (b) at `c` and (a′), (c) on the cone of `c` only. The
carrier's (146) at a row of a layer has the form of (b), (c) only at a link whose corner lies in a
layer of at least as many scales as the blockings, so as stated the premises can be supplied from it
only when the whole torus is one such layer; no statement on the carrier supplies them. GIVEN THE
PREMISES: the print's weights (the carrier's level `n + 1` is the print's `K - n - 1`, `j = K - i`,
`ξ = L^{-(K-i)}`), the count `∑ Lⁿ ξ ≤ 1` and `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`; the constant
`(2 d)² K₀² C L^{d-1}` does not grow with the depth and depends on `d`, `L`, the colour algebra and
`K₀` (the print: on `d` and `L` only, B.md:341). On HERMITIAN fields and unitary backgrounds (the
print: `A` in the complexified algebra), at every link `c` of level `i` (the print: on `Λ_j`).

REDUCTION. Its premises, named first: (a) the CONCLUSION of (3.79) at every level `i ≤ n < K`
between `Ū₀^{n+1}` and `Ū₁^{n+1}` with the print's weight `α Lⁿ ξ`, `ξ = L^{-j}` (B.md:317; at
the carrier's indices `α L^{K-n-1} L^{-(K-i)}`); (b), (c) (143) in majorant form for the outer and
the inner towers, as in `norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps`.

**CMP 99b (3.81)** (extract B.md:339, `|F_{2,j}(A)A'| ≤ O(1) α₁ Q_j''|A'|`): for `L ≥ 2`,
`‖P_i(U₁) Y (c) - P_i(U₀) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} α Q_{K-i}''‖Y‖(c)`; the sum over the
levels of the weights is at most `α` (`sum_Ico_pow_sub_succ_le`). -/
theorem norm_towerBlockSumAverageNormalized_sub_le_of_steps (hL : 2 ≤ L) {K i : ℕ} (hiK : i ≤ K)
    (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {C K₀ α : ℝ} (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (hα : 0 ≤ α)
    (hstep : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι),
        ‖(stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₁ (n + 1)) Z -
            stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
              (levelFieldN A L N K U₀ (n + 1)) Z) c'‖ ≤
          C * (α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) *
            blockPairSum (torusBlockIndex L (towerSize L N n)) (fun l ↦ ‖Z l‖) c')
    (houter : ∀ n ∈ Finset.Ico i K,
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
        (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U₀ n) i Z c' : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c'))
    (hinner : ∀ n ∈ Finset.Ico i K,
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        ‖(towerBlockSumAverageNormalized contourFamily U₁ (n + 1) Y l : A)‖ ≤
          K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U₁ i Y c : A) -
        towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
      (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * α *
        (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have h := norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps hiK U₀ U₁ Y
    (β := fun n ↦ α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) hC hK₀
    (fun n _ ↦ mul_nonneg (mul_nonneg hα (by positivity)) (inv_pos.2 hp).le) hstep houter
    hinner c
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

end Tower

section Uniform

/-- Said first: about the carrier's normalised tower `P_i(U)` and one-step block-sum averages
(a READING of the print's `Q_j(U)` and `Q(V)` over the block average (0.4) of CMP 109), on
HERMITIAN fields; WEAKER than (3.81) (CMP 99b extract B.md:339): the constant depends on `d`, `L`,
the colour algebra and the constant `K₀` of (143) (the print: "depending on `d` and `L` only",
B.md:341); the hypotheses at the averaged backgrounds are PREMISES; the loops near `1` stand in
the place of the domain (3.37); the move of the averaged links is taken on every link.

REDUCTION; not counted as CMP 99b (3.81). Premises, named first: (a′) the hypotheses of (3.79) at
the averaged backgrounds — the loops at `Ū₀^{n+1}` within `r` of `1`, and the move of the averaged
links at most `α L^{K-n-1} L^{-(K-i)}` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, extract B.md:317, which
the print derives from Proposition 6 of CMP 98), with `α ≤ r`; (b), (c) the second inequality of CMP
98 (146) (extract D.md:311) with a constant `K₀`, for the outer towers at `Ū₀ⁿ` and for the inner
tower at `U₁` (the print: "The inequality (143) [5] implies", B.md:335). THE PREMISES ARE ASKED AT
EVERY LINK OF EACH LEVEL; the proof reads (b) at `c` and (a′), (c) on the cone of `c` only. The
carrier's (146) at a row of a layer has the form of (b), (c) only at a link whose corner lies in a
layer of at least as many scales as the blockings, so as stated the premises can be supplied from it
only when the whole torus is one such layer; no statement on the carrier supplies them. GIVEN THE
PREMISES: the print's weights (the carrier's level `n + 1` is the print's `K - n - 1`, `j = K - i`,
`ξ = L^{-(K-i)}`), the count `∑ Lⁿ ξ ≤ 1` and `Q_m'' Q'' Q_n'' ≤ (2 d)² Q_{m+n+1}''`; the constant
`(2 d)² K₀² C L^{d-1}` does not grow with the depth and depends on `d`, `L`, the colour algebra and
`K₀` (the print: on `d` and `L` only, B.md:341). On HERMITIAN fields and unitary backgrounds (the
print: `A` in the complexified algebra), at every link `c` of level `i` (the print: on `Λ_j`).

REDUCTION. Its premises, named first: (a′) THE HYPOTHESES OF (3.79) at the averaged backgrounds,
for every level `i ≤ n < K`: the loops of the double-contour average of every link of level `n`
at `Ū₀^{n+1}` within `r` of `1`, and the size of the twist between `Ū₁^{n+1}` and `Ū₀^{n+1}`,
`‖Ū₁^{n+1} - Ū₀^{n+1}‖ ≤ α L^{K-n-1} L^{-(K-i)}` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, B.md:317),
with `α ≤ r`; (b), (c) (143) in majorant form for the outer and the inner towers, as in
`norm_towerBlockSumAverageNormalized_sub_le_sum_of_steps`.

**CMP 99b (3.81) from the hypotheses of (3.79) at the averaged backgrounds**: for `L ≥ 2` there
are `r > 0` and `C ≥ 0`, chosen BEFORE the volume `N`, the depth `K`, the fields `U₀`, `U₁`, the
level `i`, `Y`, `K₀` and `α`, such that under (a′), (b), (c)
`‖P_i(U₁) Y (c) - P_i(U₀) Y (c)‖ ≤ (2 d)² K₀² C L^{d-1} α Q_{K-i}''‖Y‖(c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops (L : ℕ) [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (U₀ U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}, i ≤ K →
      ∀ (Y : FineField ι A L N K) {K₀ α : ℝ}, 0 ≤ K₀ → 0 ≤ α → α ≤ r →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ ≤ r) →
      (∀ n ∈ Finset.Ico i K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        ‖((levelFieldN A L N K U₁ (n + 1) l : unitary A) : A) -
            levelFieldN A L N K U₀ (n + 1) l‖ ≤
          α * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹) →
      (∀ n ∈ Finset.Ico i K,
        ∀ (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A)
          (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
          ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U₀ n) i Z c' :
              A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
              blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c')) →
      (∀ n ∈ Finset.Ico i K,
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
          ‖(towerBlockSumAverageNormalized contourFamily U₁ (n + 1) Y l : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Y l‖) l)) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖(towerBlockSumAverageNormalized contourFamily U₁ i Y c : A) -
            towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * α *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_stepBlockSumAverage_sub_le_sum (ι := ι) (A := A) L
  refine ⟨r, C, hr, hC,
    fun N _ K U₀ U₁ i hiK Y K₀ α hK₀ hα hαr hloop hmove houter hinner c ↦ ?_⟩
  refine norm_towerBlockSumAverageNormalized_sub_le_of_steps hL hiK U₀ U₁ Y hC hK₀ hα
    (fun n hn Z c' ↦ ?_) houter hinner c
  have hin := (Finset.mem_Ico.1 hn).1
  have hp : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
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
    (levelFieldN A L N K U₁ (n + 1)) c' hβ0 hβr (hloop n hn c') (fun l _ _ ↦ hmove n hn l) Z
  rw [blockPairSum_apply]
  exact h

end Uniform

end LatticeGauge
