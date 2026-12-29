/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedLink

/-!
# The rows of the weakened fluctuation field in the parameters

NLM1 prop:rgnl-finite-locality, eq:rgnl-restricted-photon (QED3.tex 31a47c5 l.11620–11633): "the
reconstruction row is zero unless `b` lies in one link-component; its columns lie in that
component. The coordinate map has columns supported in the `L`-blocks of the ends of `b'`, and
each block lies in the `M`-cube of the corresponding end. The square-root row then has columns in
its own link-component." This file assembles the factor congruences of `LineWeakenedLink` into
the row congruence of `𝒵(s₀, s) = H(s₀) C C^{1/2}(s)` in the parameters.

* `torusBlockIndex_torusBlockCenter_add_eq_or`: a site at offset `m` from the centre of the block
  `z`, inside the block box off the direction `μ` and in `[-⌊L/2⌋, 2L - ⌊L/2⌋)` along `μ`, lies in
  the block `z` or `z + e_μ`.
* `torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero`: MBM1
  (photon-coordinate-support) in the block form printed at l.11628–11629 — a point of a basis
  vector `Υ` in the support of the row `l` of the coordinate map `C E` lies in the `L`-block of an
  end of `l` (`torusSupDist_le_of_sliceCoordinate_mul_sliceBasis_ne_zero` gives the distance
  `≤ L` only, which does not keep the point in the `M`-cube of an end).
* `weakenedFluctuation_apply_congr_of_params`: the row `l` of `𝒵(s₀, s)` is that of `𝒵(s₀', s')`
  when the minimiser parameters agree on a set `Y₀` closed under linked active cubes and containing
  the active corners of `l`, the root parameters agree on a closed set `Y`, and every active root
  cube through the `L`-block of a path end of a cube of `Y₀` lies in `Y` (the bridge through the
  `M`-cubes of the localization).

## References

* MBM1 (*Maxwell block analysis*), §5, the component restriction of the weakened families.
* NLM1 (*The nonlinear renormalization step*), §5.2, prop:rgnl-finite-locality.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Blocks

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The two blocks of a site past the centre**: a site at offset `m` from the centre of the
block `z` with `m ν` in the block box for `ν ≠ μ` and `-⌊L/2⌋ ≤ m μ < 2L - ⌊L/2⌋` lies in the
block `z` or in the block `z + e_μ`. -/
theorem torusBlockIndex_torusBlockCenter_add_eq_or (z : ι → ZMod N) (μ : ι) {m : ι → ℤ}
    (hm : ∀ ν, ν ≠ μ → -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ))
    (h0 : -((L / 2 : ℕ) : ℤ) ≤ m μ) (h1 : m μ < 2 * L - (L / 2 : ℕ)) :
    torusBlockIndex L N (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) = z ∨
      torusBlockIndex L N (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) =
        z + Pi.single μ 1 := by
  by_cases hδ : m μ < (L : ℤ) - (L / 2 : ℕ)
  · left
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      exact ⟨h0, hδ⟩
    · exact hm ν hν
  · right
    have hw : (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) =
        torusBlockCenter L N (z + Pi.single μ 1) + fun ν ↦
          ((m ν - (Pi.single μ (L : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
      rw [torusBlockCenter_add_single]
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul]
        push_cast
        simp only [Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, mul_one]
        ring
      · simp [Pi.single_eq_of_ne hν]
    rw [hw]
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hν, sub_zero]
      exact hm ν hν

/-- **The points of a basis vector read by a row of the coordinate map lie in the `L`-blocks of
the ends of that row** (MBM1 (photon-coordinate-support) in the form of NLM1
eq:rgnl-restricted-photon, QED3.tex 31a47c5 l.11628–11629: "The coordinate map has columns
supported in the `L`-blocks of the ends of `b'`"): if `(C E)(l, Υ) ≠ 0` and `x` is a point of
`Υ`, the block of `x` is the block of `l.site` or of `l.site + e_{l.dir}`. Off the central links
`C` is the identity; the central link of a coarse link `(z, μ)` runs from the block `z` to the
block `z + e_μ` and reads the straight lines between their centres. -/
theorem torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero {κ : Type*} [Fintype κ]
    (hL : Odd L) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {l : LatticeLink (ι → ZMod (L * N)) ι} {Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h : (sliceCoordinate ι L N * sliceBasis N b) l Υ ≠ 0) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisPoints L N Υ) :
    torusBlockIndex L N x = torusBlockIndex L N l.site ∨
      torusBlockIndex L N x = torusBlockIndex L N (l.site + Pi.single l.dir 1) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨l'', -, hl''⟩ := exists_ne_zero_of_sum_ne_zero h
  have hE := right_ne_zero_of_mul hl''
  by_cases hll : l = l''
  · subst hll
    rcases Υ with y | f
    · have hy := site_mem_sliceBasisSites_of_ne_zero b hE
      simp only [sliceBasisSites, sliceBasisPoints, mem_filter, mem_univ, true_and,
        mem_singleton] at hy hx
      left
      rw [hx, torusBlockIndex_torusBlockCenter, hy]
    · rw [sliceBasis_apply_inr] at hE
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hE
      simp only [sliceBasisPoints, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · left
        rw [hE]
      · right
        rw [hE]
  have hC := left_ne_zero_of_mul hl''
  rw [sliceCoordinate_eq hL, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hll, zero_sub,
    neg_ne_zero, smul_eq_mul] at hC
  have h1 := right_ne_zero_of_mul hC
  rw [Matrix.mul_apply] at h1
  by_cases hl : l ∈ centralLinks ι L N
  swap
  · simp [centralLift_apply_of_notMem hl] at h1
  obtain ⟨c0, -, rfl⟩ := mem_image.1 hl
  simp only [centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte] at h1
  obtain ⟨n, hn, i, hi, rfl⟩ := exists_eq_of_toMatrix'_torusLineAverage_apply_ne_zero h1
  rw [mem_blockOffsets] at hn
  have hL2 : L % 2 = 1 := Nat.odd_iff.mp hL
  have h2 : 2 * (L / 2) + 1 = L := by omega
  have hLc : ((2 * (L / 2) + 1 : ℕ) : ZMod (L * N)) = (L : ZMod (L * N)) := congrArg _ h2
  push_cast at hLc
  -- the blocks of the two ends of the central link
  have hb0 : torusBlockIndex L N (centralLink L N c0).site = c0.site :=
    (torusBlockIndex_torusBlockOffset_torusBlockCenter_add c0.site
      (m := Pi.single c0.dir ((L / 2 : ℕ) : ℤ)) fun ν ↦ by
        by_cases hν : ν = c0.dir
        · rw [hν, Pi.single_eq_same]
          omega
        · rw [Pi.single_eq_of_ne hν]
          omega).1
  have e1 : (centralLink L N c0).site + Pi.single (centralLink L N c0).dir 1 =
      torusBlockCenter L N (c0.site + Pi.single c0.dir 1) + fun ν ↦
        ((Pi.single c0.dir (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ν : ZMod (L * N)) := by
    rw [torusBlockCenter_add_single]
    funext ν
    by_cases hν : ν = c0.dir
    · subst hν
      simp only [centralLink, Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul]
      simp only [Int.cast_neg, Int.cast_natCast, Pi.mul_apply, Pi.natCast_apply,
        Pi.single_eq_same, mul_one]
      linear_combination hLc
    · simp [centralLink, Pi.single_eq_of_ne hν]
  have hb1 : torusBlockIndex L N ((centralLink L N c0).site +
      Pi.single (centralLink L N c0).dir 1) = c0.site + Pi.single c0.dir 1 := by
    rw [e1]
    exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
      (m := Pi.single c0.dir (-((L / 2 : ℕ) : ℤ))) fun ν ↦ by
        by_cases hν : ν = c0.dir
        · rw [hν, Pi.single_eq_same]
          omega
        · rw [Pi.single_eq_of_ne hν]
          omega).1
  rw [hb0, hb1]
  -- the sites of the straight lines of `c0` lie in its two blocks
  have hline : ∀ j : ℕ, j ≤ L →
      torusBlockIndex L N (torusBlockCenter L N c0.site + (fun ν ↦ (n ν : ZMod (L * N))) +
        j • Pi.single c0.dir 1) = c0.site ∨
      torusBlockIndex L N (torusBlockCenter L N c0.site + (fun ν ↦ (n ν : ZMod (L * N))) +
        j • Pi.single c0.dir 1) = c0.site + Pi.single c0.dir 1 := by
    intro j hj
    have hw : torusBlockCenter L N c0.site + (fun ν ↦ (n ν : ZMod (L * N))) +
        j • Pi.single c0.dir 1 = torusBlockCenter L N c0.site + fun ν ↦
          ((n ν + (Pi.single c0.dir (j : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
      funext ν
      by_cases hν : ν = c0.dir
      · subst hν
        simp [add_assoc]
      · simp [Pi.single_eq_of_ne hν]
    rw [hw]
    refine torusBlockIndex_torusBlockCenter_add_eq_or c0.site c0.dir (fun ν hν ↦ ?_) ?_ ?_
    · rw [Pi.single_eq_of_ne hν, add_zero]
      exact hn ν
    · have := hn c0.dir
      rw [Pi.single_eq_same]
      omega
    · have := hn c0.dir
      rw [Pi.single_eq_same]
      omega
  rcases Υ with y | f
  · have hy := site_mem_sliceBasisSites_of_ne_zero b hE
    simp only [sliceBasisSites, sliceBasisPoints, mem_filter, mem_univ, true_and,
      mem_singleton] at hy hx
    rw [hx, torusBlockIndex_torusBlockCenter, ← hy]
    exact hline i hi.le
  · rw [sliceBasis_apply_inr] at hE
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hE
    simp only [sliceBasisPoints, mem_insert, mem_singleton] at hx
    rw [hE] at hx
    rcases hx with rfl | rfl
    · exact hline i hi.le
    · dsimp only
      rw [add_assoc, ← succ_nsmul]
      exact hline (i + 1) hi

end Blocks

section Rows

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **The rows of the weakened fluctuation field only read the parameters of their components**
(NLM1 eq:rgnl-restricted-photon, QED3.tex 31a47c5 l.11620–11633, at a level `n ≠ 1`): let the
minimiser parameters `s₀`, `s₀'` agree on a set `Y₀` of cubes that contains every cube linked to
it and active under `s₀` or `s₀'`, and every active corner `c` with `χ_c(l) ≠ 0`; let the root
parameters `s`, `s'` agree on a set `Y` closed in the same way; and let every root cube that is
active and contains a point in the `L`-block of a unit site `y`, whose fine block centre lies in
the parameter cube of a cube of `Y₀`, belong to `Y`. Then the row `l` of `𝒵(s₀, s)` is the row
`l` of `𝒵(s₀', s')`: the minimiser row is congruent (`weakenedLineMinimizer_apply_congr`), its
nonzero columns `b'` have their path parameters in `Y₀`
(`exists_subset_of_weakenedLineMinimizer_apply_ne_zero`), the coordinate map puts the points of
`Υ` in the blocks of the ends of `b'`
(`torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero`), and the root rows there are
congruent (`weakenedSliceCovarianceRoot_apply_congr`). -/
theorem weakenedFluctuation_apply_congr_of_params [Nonempty ι] (hL : Odd L)
    (hMK : M * K = L * N) (hM : 0 < M) (hN : M' * K' = N) (hM' : 0 < M') (hn1 : n ≠ 1) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {s₀ s₀' : (ι → ZMod K) → ℂ}
    {s s' : (ι → ZMod K') → ℂ} {Y₀ : Finset (ι → ZMod K)} {Y : Finset (ι → ZMod K')}
    (hY₀ : ∀ c ∈ Y₀, ∀ c', (paramLinkGraph ι (n * (L * N)) (n * M) K).Adj c c' →
      s₀ c' ≠ 0 ∨ s₀' c' ≠ 0 → c' ∈ Y₀) (hs₀ : ∀ c ∈ Y₀, s₀ c = s₀' c)
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * N) (L * M') K').Adj c c' →
      s c' ≠ 0 ∨ s' c' ≠ 0 → c' ∈ Y) (hs : ∀ c ∈ Y, s c = s' c)
    (hbr : ∀ c₀ ∈ Y₀, ∀ y : ι → ZMod (L * N),
      InParamCube (n * M) c₀ (torusBlockCenter n (L * N) y) → ∀ x : ι → ZMod (L * N),
        torusBlockIndex L N x = torusBlockIndex L N y → ∀ c, InParamCube (L * M') c x →
          s c ≠ 0 ∨ s' c ≠ 0 → c ∈ Y)
    (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hl : ∀ c, linkCutoff n M c l ≠ 0 → s₀ c ≠ 0 ∨ s₀' c ≠ 0 → c ∈ Y₀)
    (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedFluctuation n L M K M' K' k b s₀ s l Υ' =
      weakenedFluctuation n L M K M' K' k b s₀' s' l Υ' := by
  have hrow : ∀ b', weakenedLineMinimizer n M K s₀ l b' = weakenedLineMinimizer n M K s₀' l b' :=
    weakenedLineMinimizer_apply_congr hMK hM hY₀ hs₀ l hl
  have hend : ∀ t p : ι → ZMod (n * (L * N)),
      (p + fun ν ↦ (((t ν - p ν).valMinAbs : ℤ) : ZMod (n * (L * N)))) = t :=
    fun t p ↦ funext fun ν ↦ by simp [ZMod.coe_valMinAbs]
  have hcube : ∀ y : ι → ZMod (n * (L * N)), ∃ c₀ : ι → ZMod K, InParamCube (n * M) c₀ y :=
    fun y ↦ (exists_inParamCube_add_single (K := K) (by rw [mul_assoc, hMK])
      (Nat.mul_pos (NeZero.pos n) hM) y (Classical.arbitrary ι)).imp fun _ h ↦ h.1
  have hroot : ∀ b' Υ, weakenedLineMinimizer n M K s₀ l b' ≠ 0 →
      (sliceCoordinate ι L N * sliceBasis N b) b' Υ ≠ 0 → ∀ Υ'',
        weakenedSliceCovarianceRoot L M' K' k b s Υ Υ'' =
          weakenedSliceCovarianceRoot L M' K' k b s' Υ Υ'' := by
    intro b' Υ hH hC Υ''
    obtain ⟨c, -, hc⟩ := exists_subset_of_weakenedLineMinimizer_apply_ne_zero hMK hM
      (fun c hc c' hadj hne ↦ hY₀ c hc c' hadj (Or.inl hne))
      (fun c hc hne ↦ hl c hc (Or.inl hne)) hH
    refine weakenedSliceCovarianceRoot_apply_congr hL hN hM' k b hY hs
      (fun c' x hx hcx hact ↦ ?_) Υ''
    rcases torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b hC hx with
      he | he
    · obtain ⟨c₀, hc₀⟩ := hcube (torusBlockCenter n (L * N) b'.site)
      have hp := add_mem_rectilinearPath (fineCenter (N := L * N) n M c)
        (fun ν ↦ (torusBlockCenter n (L * N) b'.site ν -
          fineCenter (N := L * N) n M c ν).valMinAbs)
      rw [hend] at hp
      have hmem : c₀ ∈ minimizerParams n M K c b' := by
        rw [minimizerParams, mem_paramCubesMeeting]
        exact ⟨_, mem_union_left _ hp, hc₀⟩
      exact hbr c₀ (hc hmem) b'.site hc₀ x he c' hcx hact
    · obtain ⟨c₀, hc₀⟩ := hcube (torusBlockCenter n (L * N) (b'.site + Pi.single b'.dir 1))
      have hp := add_mem_rectilinearPath (fineCenter (N := L * N) n M c)
        (fun ν ↦ (torusBlockCenter n (L * N) (b'.site + Pi.single b'.dir 1) ν -
          fineCenter (N := L * N) n M c ν).valMinAbs)
      rw [hend] at hp
      have hmem : c₀ ∈ minimizerParams n M K c b' := by
        rw [minimizerParams, mem_paramCubesMeeting]
        exact ⟨_, mem_union_right _ hp, hc₀⟩
      exact hbr c₀ (hc hmem) _ hc₀ x he c' hcx hact
  simp only [weakenedFluctuation, hn1, ↓reduceIte]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun Υ _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hrow]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0 ↦ ?_)
  obtain ⟨b', -, hb'⟩ := exists_ne_zero_of_sum_ne_zero h0
  exact hroot b' Υ (by rw [hrow b']; exact left_ne_zero_of_mul hb')
    (fun hC ↦ right_ne_zero_of_mul hb' (by rw [Matrix.map_apply, hC, Complex.ofReal_zero])) Υ'

end Rows

end LatticeGauge.Abelian
