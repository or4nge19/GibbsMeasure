/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.ParameterCubeCells
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedNeighbourhood
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The component restriction of the weakened photon kernels

MBM1 §5, the component restriction of the weakened families (used in NLM1
prop:rgnl-finite-locality, eq:rgnl-restricted-photon): with the parameters zero off a set of
cubes, a row of the weakened minimiser or of the weakened covariance root only reads the
parameters of the linked component (`LatticeGauge.paramLinkGraph`: cubes sharing a site) of the
cubes of its row.

* `minimizerParams_preconnected`, `self_mem_minimizerParams`: the parameters `P'(c, b')` of a
  column are linked-connected and contain the corner `c` (the two rectilinear paths start at the
  corner).
* `minimizerWeight_congr`, `weakenedLineMinimizer_apply_congr`: if `Y` contains every cube linked
  to it with a nonzero parameter under `s` or `s'`, `s = s'` on `Y`, and every active corner with a
  nonzero cutoff at the fine link `b` lies in `Y`, the row `b` of `H(s)` is that of `H(s')`.
* `exists_subset_of_weakenedLineMinimizer_apply_ne_zero`: a nonzero entry `(b, b')` of `H(s)` has
  a corner `c` with a nonzero cutoff at `b` and `P'(c, b') ⊆ Y`.
* `preconnected_induce_filter_torusBlockIndex_eq`, `preconnected_induce_sliceBasisSites`: an
  odd block, and the sites `St(Υ)` of a basis vector, are connected for the face graph.
* `rootParams_preconnected`, `weakenedSliceCovarianceRoot_apply_congr`,
  `rootParams_subset_of_weakenedSliceCovarianceRoot_ne_zero`: the same for the weakened root
  `C^{1/2}(s)(Υ, Υ')` in the coordinates of the basis, whose parameters `P''(Υ, Υ')` are
  linked-connected (odd side) and contain a cube containing a point of `Υ`.
* `torusSupDist_le_of_sliceCoordinate_mul_sliceBasis_ne_zero`: MBM1 (photon-coordinate-support),
  `d(x, x') ≤ L` in the periodic sup distance for `x ∈ supp CΥ`, `x' ∈ supp Υ`
  (`exists_eq_of_toMatrix'_torusLineAverage_apply_ne_zero`: the straight lines of the average).
* `exists_mem_rootParams_inParamCube_cubeIndex`,
  `cubeIndex_mem_of_weakenedSliceCovarianceRoot_ne_zero`,
  `cubeIndex_mem_of_weakenedFluctuation_ne_zero`: the bridge to the `M`-cubes `(ℤ/n)^ι`,
  `M n = L N`, of the localization (NLM1 §5.1). The `M`-cube of a site of `St(Υ)` or `St(Υ')` lies
  in the cells `{y | InParamCube L c y}` of a root parameter `c ∈ P''(Υ, Υ')` (the `π_{LM}` cells
  `AbelianGauge.Polymer.weakeningCells`). Hence if the active root parameters have their cells in
  `Y`, a nonzero root entry has `Υ, Υ' ⊂ Y` and a nonzero column `Υ'` of `𝒵(s, s')` has `Υ' ⊂ Y`.

## References

* MBM1 (*Maxwell block analysis*), §5 (photon-weakened-definitions) and the component restriction.
* NLM1 (*The nonlinear renormalization step*), §5.2, eq:rgnl-restricted-photon.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Minimizer

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

omit [Fintype ι] [LinearOrder ι] [NeZero n] [NeZero N] [NeZero K] in
/-- The centre `c` lies in its parameter cube. -/
theorem inParamCube_fineCenter (c : ι → ZMod K) :
    InParamCube (n * M) c (fineCenter (N := N) n M c) := fun ν ↦ by
  simp [fineCenter, circleDist]

omit [NeZero n] [NeZero N] in
/-- **The column parameters contain the centre**: `c ∈ P'(c, b')` (the paths start at the
centre). -/
theorem self_mem_minimizerParams [Nonempty ι] (c : ι → ZMod K) (b' : LatticeLink (ι → ZMod N) ι) :
    c ∈ minimizerParams n M K c b' :=
  mem_paramCubesMeeting.2 ⟨fineCenter (N := N) n M c,
    mem_union_left _ (mem_rectilinearPath_self _ _), inParamCube_fineCenter c⟩

/-- **The column parameters are linked-connected** (MBM1 §5): `P'(c, b')` is the set of cubes met
by two rectilinear paths from the centre `c`. -/
theorem minimizerParams_preconnected (hN : M * K = N) (hM : 0 < M) (c : ι → ZMod K)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((paramLinkGraph ι (n * N) (n * M) K).induce
      (minimizerParams n M K c b' : Set (ι → ZMod K))).Preconnected := by
  have hn : n * M * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  refine preconnected_induce_paramCubesMeeting hn hs ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro u v
    rw [Subsingleton.elim u v]
  rw [coe_union]
  exact (SimpleGraph.induce_union_connected (preconnected_induce_rectilinearPath _ _)
    (preconnected_induce_rectilinearPath _ _)
    ⟨_, mem_rectilinearPath_self _ _, mem_rectilinearPath_self _ _⟩).preconnected

/-- **The weakening weight only reads the parameters of the component of its row** (MBM1 §5): if
`Y` contains every cube linked to it with a nonzero parameter under `s` or `s'`, `s = s'` on `Y`,
and every corner with a nonzero cutoff at `b` and a nonzero parameter under `s` or `s'` lies in
`Y`, then `w(b, b'; s) = w(b, b'; s')`. -/
theorem minimizerWeight_congr (hN : M * K = N) (hM : 0 < M) {s s' : (ι → ZMod K) → ℂ}
    {Y : Finset (ι → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (n * N) (n * M) K).Adj c c' → s c' ≠ 0 ∨ s' c' ≠ 0 →
      c' ∈ Y) (hss' : ∀ c ∈ Y, s c = s' c) (b : LatticeLink (ι → ZMod (n * N)) ι)
    (hb : ∀ c, linkCutoff n M c b ≠ 0 → s c ≠ 0 ∨ s' c ≠ 0 → c ∈ Y)
    (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K s b b' = minimizerWeight n M K s' b b' := by
  rw [minimizerWeight, minimizerWeight]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : linkCutoff n M c b = 0
  · simp [hc]
  congr 1
  refine SimpleGraph.prod_eq_prod_of_preconnected_induce (minimizerParams_preconnected hN hM c b')
    (fun hact hne ↦ ?_) hY hss'
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    obtain ⟨a, ha⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_paramCubesMeeting.1 ha
    simp [rectilinearPath] at hx
  · have hcZ := self_mem_minimizerParams (n := n) (M := M) c b'
    exact ⟨c, mem_inter.2 ⟨hcZ, hb c hc (hact.imp (fun h ↦ h c hcZ) fun h ↦ h c hcZ)⟩⟩

/-- **The rows of the weakened minimiser only read the parameters of their component** (MBM1 §5,
NLM1 eq:rgnl-restricted-photon): under the hypotheses of `minimizerWeight_congr`, the row `b` of
`H(s)` is that of `H(s')`. -/
theorem weakenedLineMinimizer_apply_congr (hN : M * K = N) (hM : 0 < M)
    {s s' : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (n * N) (n * M) K).Adj c c' → s c' ≠ 0 ∨ s' c' ≠ 0 →
      c' ∈ Y) (hss' : ∀ c ∈ Y, s c = s' c) (b : LatticeLink (ι → ZMod (n * N)) ι)
    (hb : ∀ c, linkCutoff n M c b ≠ 0 → s c ≠ 0 ∨ s' c ≠ 0 → c ∈ Y)
    (b' : LatticeLink (ι → ZMod N) ι) :
    weakenedLineMinimizer n M K s b b' = weakenedLineMinimizer n M K s' b b' := by
  rw [weakenedLineMinimizer, weakenedLineMinimizer, minimizerWeight_congr hN hM hY hss' b hb b']

/-- **A nonzero entry of the weakened minimiser has its column parameters in the component**:
if `Y` contains every cube linked to it with a nonzero parameter under `s` and the corners with a
nonzero cutoff at `b`, a nonzero entry `(b, b')` of `H(s)` has a corner `c` with a nonzero cutoff
at `b` and `P'(c, b') ⊆ Y`. -/
theorem exists_subset_of_weakenedLineMinimizer_apply_ne_zero (hN : M * K = N) (hM : 0 < M)
    {s : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (n * N) (n * M) K).Adj c c' → s c' ≠ 0 → c' ∈ Y)
    {b : LatticeLink (ι → ZMod (n * N)) ι} (hb : ∀ c, linkCutoff n M c b ≠ 0 → s c ≠ 0 → c ∈ Y)
    {b' : LatticeLink (ι → ZMod N) ι} (h : weakenedLineMinimizer n M K s b b' ≠ 0) :
    ∃ c, linkCutoff n M c b ≠ 0 ∧ minimizerParams n M K c b' ⊆ Y := by
  rw [weakenedLineMinimizer, minimizerWeight] at h
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hcut : linkCutoff n M c b ≠ 0 := fun h0 ↦ hc (by simp [h0])
  refine ⟨c, hcut, SimpleGraph.subset_of_prod_ne_zero (minimizerParams_preconnected hN hM c b')
    (fun hact hne ↦ ?_) hY (right_ne_zero_of_mul hc)⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    obtain ⟨a, ha⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_paramCubesMeeting.1 ha
    simp [rectilinearPath] at hx
  · have hcZ := self_mem_minimizerParams (n := n) (M := M) c b'
    exact ⟨c, mem_inter.2 ⟨hcZ, hb c hcut (hact c hcZ)⟩⟩

end Minimizer

section Root

variable {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K] {κ : Type*}

/-- **An odd block is connected for the face graph of the sites**: every site is joined to the
centre by the rectilinear path of its block offsets, which stays in the block. -/
theorem preconnected_induce_filter_torusBlockIndex_eq (hL : Odd L) (y : ι → ZMod N) :
    ((SimpleGraph.cubeWallGraph ι (ZMod (L * N))).induce
      ((univ.filter fun x ↦ torusBlockIndex L N x = y : Finset (ι → ZMod (L * N))) :
        Set (ι → ZMod (L * N)))).Preconnected := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro u v
    rw [Subsingleton.elim u v]
  set p := torusBlockCenter L N y
  set S : Set (ι → ZMod (L * N)) :=
    ((univ.filter fun x ↦ torusBlockIndex L N x = y : Finset (ι → ZMod (L * N))) :
      Set (ι → ZMod (L * N)))
  have hS : ∀ x, x ∈ S ↔ torusBlockIndex L N x = y := fun x ↦ by simp [S]
  have hp : p ∈ S := (hS p).2 (torusBlockIndex_torusBlockCenter y)
  have hin : ∀ x : ι → ZMod (L * N), (∀ ν, circleDist (x ν - p ν) ≤ L / 2) → x ∈ S := by
    intro x hx
    obtain ⟨k, hk⟩ := hL
    set m : ι → ℤ := fun ν ↦ (x ν - p ν).valMinAbs
    have hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ) := fun ν ↦ by
      have h := hx ν
      rw [circleDist] at h
      have h' : |m ν| ≤ ((L / 2 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
      rw [abs_le] at h'
      constructor <;> omega
    have e : torusBlockCenter L N y + (fun ν ↦ (m ν : ZMod (L * N))) = x := by
      funext ν
      simp [m, p, ZMod.coe_valMinAbs]
    rw [hS, ← e]
    exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y hm).1
  have hall : ∀ x (hx : x ∈ S),
      ((SimpleGraph.cubeWallGraph ι (ZMod (L * N))).induce S).Reachable ⟨p, hp⟩ ⟨x, hx⟩ := by
    intro x hx
    set w : ι → ℤ := torusBlockOffset L N x
    have hw : ∀ ν, |w ν| ≤ (L / 2 : ℕ) := fun ν ↦ abs_torusBlockOffset_le hL x ν
    have hsub : (rectilinearPath p w : Set (ι → ZMod (L * N))) ⊆ S := fun z hz ↦
      hin z fun ν ↦ circleDist_sub_le_of_mem_rectilinearPath hw (mem_coe.1 hz) ν
    have hpP : p ∈ (rectilinearPath p w : Set (ι → ZMod (L * N))) := mem_rectilinearPath_self p w
    have hxP : x ∈ (rectilinearPath p w : Set (ι → ZMod (L * N))) := by
      have h := add_mem_rectilinearPath p w
      have e : p + (fun ν ↦ (w ν : ZMod (L * N))) = x := by
        have := torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
        rwa [(hS x).1 hx] at this
      rwa [e] at h
    exact ((preconnected_induce_rectilinearPath p w) ⟨p, hpP⟩ ⟨x, hxP⟩).map
      (SimpleGraph.induceHomOfLE _ hsub).toHom
  exact fun u v ↦ (hall u.1 u.2).symm.trans (hall v.1 v.2)

/-- **The sites of a basis vector are connected for the face graph** (odd side): an odd block,
or the two ends of a link. -/
theorem preconnected_induce_sliceBasisSites (hL : Odd L)
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ((SimpleGraph.cubeWallGraph ι (ZMod (L * N))).induce
      (sliceBasisSites L N Υ : Set (ι → ZMod (L * N)))).Preconnected := by
  rcases Υ with c | f
  · exact preconnected_induce_filter_torusBlockIndex_eq hL c.1
  · have e : (sliceBasisSites L N (Sum.inr f : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
        Set (ι → ZMod (L * N))) =
        insert f.1.site {f.1.site + Pi.single f.1.dir 1} := by
      simp [sliceBasisSites]
    rw [e]
    refine SimpleGraph.preconnected_induce_insert (x := f.1.site + Pi.single f.1.dir 1)
      (fun u v ↦ by rw [Subsingleton.elim u v]) (Set.mem_singleton _) ?_
    by_cases h : f.1.site = f.1.site + Pi.single f.1.dir 1
    · exact Or.inl h.symm
    · exact Or.inr (SimpleGraph.cubeWallGraph_adj_iff.2 ⟨h, f.1.dir, Or.inl rfl⟩).symm

/-- **The root parameters are linked-connected** (MBM1 §5: "If `S` is connected by
nearest-neighbor steps, then `Cub_a(S)` is linked"): for odd `L`, `St(Υ)` and `St(Υ')` are
connected, and each path `Pth(p, p')` joins `p ∈ Pt(Υ) ⊆ St(Υ)` to `p' ∈ Pt(Υ') ⊆ St(Υ')`. -/
theorem rootParams_preconnected (hL : Odd L) (hN : M * K = N) (hM : 0 < M)
    (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ((paramLinkGraph ι (L * N) (L * M) K).induce
      (rootParams L M K Υ Υ' : Set (ι → ZMod K))).Preconnected := by
  have hn : L * M * K = L * N := by rw [mul_assoc, hN]
  have hs : 0 < L * M := Nat.mul_pos (NeZero.pos L) hM
  refine preconnected_induce_paramCubesMeeting hn hs ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro u v
    rw [Subsingleton.elim u v]
  set G := SimpleGraph.cubeWallGraph ι (ZMod (L * N))
  have hsnd : ∀ p : (ι → ZMod (L * N)) × (ι → ZMod (L * N)),
      p.2 ∈ rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs := fun p ↦ by
    have h := add_mem_rectilinearPath p.1 (fun ν ↦ (p.2 ν - p.1 ν).valMinAbs)
    have e : p.1 + (fun ν ↦ (((p.2 ν - p.1 ν).valMinAbs : ℤ) : ZMod (L * N))) = p.2 := by
      funext ν
      simp [ZMod.coe_valMinAbs]
    rwa [e] at h
  set T := sliceBasisPoints L N Υ ×ˢ sliceBasisPoints L N Υ'
  set pth : (ι → ZMod (L * N)) × (ι → ZMod (L * N)) → Set (ι → ZMod (L * N)) :=
    fun p ↦ (rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs : Finset _)
  set A : Set (ι → ZMod (L * N)) := ↑(sliceBasisSites L N Υ)
  set A' : Set (ι → ZMod (L * N)) := ↑(sliceBasisSites L N Υ')
  set S : Set (ι → ZMod (L * N)) := ((sliceBasisSites L N Υ ∪ sliceBasisSites L N Υ' ∪
    T.biUnion fun p ↦ rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs :
      Finset (ι → ZMod (L * N))) : Set (ι → ZMod (L * N)))
  have hAS : A ⊆ S := fun x hx ↦ mem_coe.2 (mem_union_left _ (mem_union_left _ (mem_coe.1 hx)))
  have hAS' : A' ⊆ S := fun x hx ↦
    mem_coe.2 (mem_union_left _ (mem_union_right _ (mem_coe.1 hx)))
  have hPS : ∀ p ∈ T, pth p ⊆ S := fun p hp x hx ↦
    mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_coe.1 hx⟩))
  have hA := preconnected_induce_sliceBasisSites hL Υ
  have hA' := preconnected_induce_sliceBasisSites hL Υ'
  have hpatch : ∀ p ∈ T, (G.induce (A ∪ pth p)).Connected := fun p hp ↦
    SimpleGraph.induce_union_connected hA (preconnected_induce_rectilinearPath _ _)
      ⟨p.1, sliceBasisPoints_subset_sliceBasisSites Υ (mem_product.1 hp).1,
        mem_coe.2 (mem_rectilinearPath_self _ _)⟩
  obtain ⟨p₀, hp₀⟩ := sliceBasisPoints_nonempty (L := L) Υ
  obtain ⟨p₀', hp₀'⟩ := sliceBasisPoints_nonempty (L := L) Υ'
  have hT : (p₀, p₀') ∈ T := mem_product.2 ⟨hp₀, hp₀'⟩
  have hu : p₀ ∈ A := sliceBasisPoints_subset_sliceBasisSites Υ hp₀
  refine (SimpleGraph.induce_connected_of_patches p₀ (hAS hu) fun {v} hv ↦ ?_).preconnected
  rcases mem_union.1 (mem_coe.1 hv) with h | h
  · rcases mem_union.1 h with h | h
    · exact ⟨A, hAS, hu, h, hA _ _⟩
    · have hc : (G.induce (A ∪ pth (p₀, p₀') ∪ A')).Connected :=
        SimpleGraph.induce_union_connected (hpatch _ hT).preconnected hA'
          ⟨p₀', Or.inr (mem_coe.2 (hsnd (p₀, p₀'))),
            sliceBasisPoints_subset_sliceBasisSites Υ' hp₀'⟩
      exact ⟨_, Set.union_subset (Set.union_subset hAS (hPS _ hT)) hAS', Or.inl (Or.inl hu),
        Or.inr h, hc.preconnected _ _⟩
  · obtain ⟨p, hp, hvp⟩ := mem_biUnion.1 h
    exact ⟨_, Set.union_subset hAS (hPS p hp), Or.inl hu, Or.inr (mem_coe.2 hvp),
      (hpatch p hp).preconnected _ _⟩

/-- A nonzero entry `(c, l)` of the straight-line average puts `l` on a straight line of `c`. -/
theorem exists_eq_of_toMatrix'_torusLineAverage_apply_ne_zero
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h : LinearMap.toMatrix' (torusLineAverage L N) c l ≠ 0) :
    ∃ n ∈ blockOffsets L, ∃ i < L, l = ⟨torusBlockCenter L N c.site +
      (fun ν ↦ (n ν : ZMod (L * N))) + i • Pi.single c.dir 1, c.dir⟩ := by
  rw [LinearMap.toMatrix'_apply, torusLineAverage_apply] at h
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp := right_ne_zero_of_mul hne
  have hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site +
      ∑ ν, n ν • Pi.single ν 1) (List.replicate L (c.dir, true)) := by
    by_contra hl
    refine hp ?_
    rw [pathSum_congr (B := 0) fun l' hl' ↦ ?_, pathSum_zero]
    rw [Pi.single_eq_of_ne (fun (h : l' = l) ↦ hl (h ▸ hl')), Pi.zero_apply]
  obtain ⟨i, hi, rfl⟩ := mem_pathLinks_replicate_true.1 hl
  exact ⟨n, hn, i, hi, by rw [sum_zsmul_single_one]⟩

/-- **The photon coordinate map has range `L`** (MBM1 (photon-coordinate-support),
MBM1.tex:747–750, as printed, with MBM1's periodic sup distance between the initial sites of bonds,
MBM1.tex:151–153): if `x` is in the support of the column `C Υ` of the coordinate map
(`(C E)(l, Υ) ≠ 0`) and `x'` in the support of `Υ` (`E(l', Υ) ≠ 0`), then `d(x, x') ≤ L`, i.e.
every coordinate differs by at most `L` periodically (`ZMod.torusSupDist_le_iff`). Off the central
links `C` is the identity and the support of `Υ` lies in a window of `L + 1` sites; the central link
`b_c` of a coarse link `c = (y, μ)` reads the straight lines of `c` from the block `y` to `y + e_μ`,
and the block of `Υ` is one of these two. -/
theorem torusSupDist_le_of_sliceCoordinate_mul_sliceBasis_ne_zero [Fintype κ]
    (hL : Odd L) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {l l' : LatticeLink (ι → ZMod (L * N)) ι} {Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h : (sliceCoordinate ι L N * sliceBasis N b) l Υ ≠ 0) (h' : sliceBasis N b l' Υ ≠ 0) :
    ZMod.torusSupDist l.site l'.site ≤ L := by
  have torusSupDist_add_intCast_le (P : ι → ZMod (L * N)) {a a' : ι → ℤ}
      (h : ∀ ν, (a ν - a' ν).natAbs ≤ L) :
      ZMod.torusSupDist (P + fun ν ↦ (a ν : ZMod (L * N))) (P + fun ν ↦ (a' ν : ZMod (L * N))) ≤
        L :=
    ZMod.torusSupDist_le_iff.2 fun ν ↦
      (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := a ν - a' ν) (by simp)).trans (h ν)
  rw [Matrix.mul_apply] at h
  obtain ⟨l'', -, hl''⟩ := exists_ne_zero_of_sum_ne_zero h
  have hE := right_ne_zero_of_mul hl''
  by_cases hll : l = l''
  · subst hll
    obtain ⟨x₀, hx₀⟩ := exists_window_sliceBasisSites (L := L) Υ
    refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
    obtain ⟨j, hj, hjx⟩ := hx₀ _ (site_mem_sliceBasisSites_of_ne_zero b hE) ν
    obtain ⟨j', hj', hjx'⟩ := hx₀ _ (site_mem_sliceBasisSites_of_ne_zero b h') ν
    refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := (j : ℤ) - j') ?_).trans
      (by omega)
    rw [hjx, hjx']
    push_cast
    ring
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
  set μ := c0.dir
  set P := torusBlockCenter L N c0.site
  have hsite : (centralLink L N c0).site =
      P + fun ν ↦ (((Pi.single μ ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N)) := rfl
  have hw : P + (fun ν ↦ (n ν : ZMod (L * N))) + i • Pi.single μ 1 =
      P + fun ν ↦ ((n ν + (Pi.single μ (i : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν; simp [add_assoc]
    · simp [Pi.single_eq_of_ne hν]
  rw [hw] at hE
  rw [hsite]
  rcases Υ with y | f
  · -- an interior vector: `l''` and `l'` lie in the block `y`, which is `c0` or `c0 + e_μ`
    have hy := site_mem_sliceBasisSites_of_ne_zero b hE
    have hy' := site_mem_sliceBasisSites_of_ne_zero b h'
    simp only [sliceBasisSites, mem_filter, mem_univ, true_and] at hy hy'
    have hoff := torusBlockOffset_mem_box (L := L) (N := N) l'.site
    have hdec := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) l'.site
    rw [hy'] at hdec
    by_cases hδ : n μ + i < (L : ℤ) - (L / 2 : ℕ)
    · have hz := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N) c0.site
        (m := fun ν ↦ n ν + (Pi.single μ (i : ℤ) : ι → ℤ) ν) fun ν ↦ by
          have := hn ν
          by_cases hν : ν = μ
          · rw [hν] at this ⊢; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hν, add_zero]; exact this).1
      rw [hz] at hy
      rw [← hy] at hdec
      rw [← hdec]
      refine torusSupDist_add_intCast_le P fun ν ↦ ?_
      have := hoff ν
      by_cases hν : ν = μ
      · rw [hν] at this ⊢; rw [Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hν]; omega
    · have hcz : torusBlockCenter L N (c0.site + Pi.single μ 1) =
          P + fun ν ↦ (((Pi.single μ (L : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
        rw [torusBlockCenter_add_single]
        congr 1
        funext ν
        by_cases hν : ν = μ
        · rw [hν]; simp
        · simp [Pi.single_eq_of_ne hν]
      have hz := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N)
        (c0.site + Pi.single μ 1) (m := fun ν ↦ n ν + (Pi.single μ (i : ℤ) : ι → ℤ) ν -
          (Pi.single μ (L : ℤ) : ι → ℤ) ν) fun ν ↦ by
          have := hn ν
          by_cases hν : ν = μ
          · rw [hν] at this ⊢; rw [Pi.single_eq_same, Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν]; omega).1
      have hw' : (P + fun ν ↦ ((n ν + (Pi.single μ (i : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * N))) =
          torusBlockCenter L N (c0.site + Pi.single μ 1) + fun ν ↦ ((n ν +
            (Pi.single μ (i : ℤ) : ι → ℤ) ν - (Pi.single μ (L : ℤ) : ι → ℤ) ν : ℤ) :
              ZMod (L * N)) := by
        rw [hcz]
        funext ν
        simp only [Pi.add_apply]
        push_cast
        ring
      rw [hw', hz] at hy
      rw [← hy, hcz] at hdec
      have hdec' : l'.site = P + fun ν ↦ (((Pi.single μ (L : ℤ) : ι → ℤ) ν +
          torusBlockOffset L N l'.site ν : ℤ) : ZMod (L * N)) := by
        conv_lhs => rw [← hdec]
        funext ν
        simp only [Pi.add_apply]
        push_cast
        ring
      rw [hdec']
      refine torusSupDist_add_intCast_le P fun ν ↦ ?_
      have := hoff ν
      by_cases hν : ν = μ
      · rw [hν] at this ⊢; rw [Pi.single_eq_same, Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν]; omega
  · -- a face vector: `l'' = l' = b`
    rw [sliceBasis_apply_inr] at hE h'
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hE h'
    rw [← h', hE]
    refine torusSupDist_add_intCast_le P fun ν ↦ ?_
    have := hn ν
    by_cases hν : ν = μ
    · rw [hν] at this ⊢; rw [Pi.single_eq_same, Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν]; omega

/-- A cube containing a point of `Υ` is a root parameter of `(Υ, Υ')`. -/
theorem mem_rootParams_of_inParamCube {Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisPoints L N Υ) {c : ι → ZMod K} (hc : InParamCube (L * M) c x) :
    c ∈ rootParams L M K Υ Υ' :=
  mem_paramCubesMeeting.2
    ⟨x, mem_union_left _ (mem_union_left _ (sliceBasisPoints_subset_sliceBasisSites Υ hx)), hc⟩

/-- **Some cube containing a point of `Υ` is a root parameter of `(Υ, Υ')`.** -/
theorem exists_mem_rootParams_inParamCube (hN : M * K = N) (hM : 0 < M)
    (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∃ x ∈ sliceBasisPoints L N Υ, ∃ c, InParamCube (L * M) c x ∧ c ∈ rootParams L M K Υ Υ' := by
  obtain ⟨x, hx⟩ := sliceBasisPoints_nonempty (L := L) Υ
  obtain ⟨c, hc⟩ : ∃ c : ι → ZMod K, InParamCube (L * M) c x := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ⟩⟩
    · exact ⟨0, fun μ ↦ isEmptyElim μ⟩
    · obtain ⟨c, hc, -⟩ := exists_inParamCube_add_single (K := K)
        (show L * M * K = L * N by rw [mul_assoc, hN]) (Nat.mul_pos (NeZero.pos L) hM) x μ
      exact ⟨c, hc⟩
  exact ⟨x, hx, c, hc, mem_rootParams_of_inParamCube Υ' hx hc⟩

/-- **The rows of the weakened root only read the parameters of their component** (MBM1 §5, NLM1
eq:rgnl-restricted-photon): if `Y` contains every cube linked to it with a nonzero parameter
under `s` or `s'`, `s = s'` on `Y`, and every cube containing a point of `Υ` with a nonzero
parameter under `s` or `s'` lies in `Y`, the row `Υ` of `C^{1/2}(s)` is that of `C^{1/2}(s')`. -/
theorem weakenedSliceCovarianceRoot_apply_congr [Fintype κ] (hL : Odd L) (hN : M * K = N)
    (hM : 0 < M) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {s s' : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * N) (L * M) K).Adj c c' → s c' ≠ 0 ∨ s' c' ≠ 0 →
      c' ∈ Y) (hss' : ∀ c ∈ Y, s c = s' c) {Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (hΥ : ∀ c, ∀ x ∈ sliceBasisPoints L N Υ, InParamCube (L * M) c x → s c ≠ 0 ∨ s' c ≠ 0 →
      c ∈ Y) (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedSliceCovarianceRoot L M K k b s Υ Υ' =
      weakenedSliceCovarianceRoot L M K k b s' Υ Υ' := by
  rw [weakenedSliceCovarianceRoot, weakenedSliceCovarianceRoot]
  congr 1
  obtain ⟨x, hx, c, hc, hcZ⟩ := exists_mem_rootParams_inParamCube (K := K) hN hM Υ Υ'
  exact SimpleGraph.prod_eq_prod_of_preconnected_induce (rootParams_preconnected hL hN hM Υ Υ')
    (fun hact _ ↦ ⟨c, mem_inter.2 ⟨hcZ, hΥ c x hx hc (hact.imp (fun h ↦ h c hcZ)
      fun h ↦ h c hcZ)⟩⟩) hY hss'

/-- **A nonzero entry of the weakened root has its parameters in the component**: if `Y`
contains every cube linked to it with a nonzero parameter under `s` and every cube containing a
point of `Υ` with a nonzero parameter, a nonzero entry `(Υ, Υ')` of `C^{1/2}(s)` has
`P''(Υ, Υ') ⊆ Y`. -/
theorem rootParams_subset_of_weakenedSliceCovarianceRoot_ne_zero [Fintype κ] (hL : Odd L)
    (hN : M * K = N) (hM : 0 < M) {k : ℕ} {b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)}
    {s : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * N) (L * M) K).Adj c c' → s c' ≠ 0 → c' ∈ Y)
    {Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (hΥ : ∀ c, ∀ x ∈ sliceBasisPoints L N Υ, InParamCube (L * M) c x → s c ≠ 0 → c ∈ Y)
    (h : weakenedSliceCovarianceRoot L M K k b s Υ Υ' ≠ 0) : rootParams L M K Υ Υ' ⊆ Y := by
  rw [weakenedSliceCovarianceRoot] at h
  obtain ⟨x, hx, c, hc, hcZ⟩ := exists_mem_rootParams_inParamCube (K := K) hN hM Υ Υ'
  exact SimpleGraph.subset_of_prod_ne_zero (rootParams_preconnected hL hN hM Υ Υ')
    (fun hact _ ↦ ⟨c, mem_inter.2 ⟨hcZ, hΥ c x hx hc (hact c hcZ)⟩⟩) hY (right_ne_zero_of_mul h)

end Root

/-! ### The `M`-cubes of the localization -/

section Cells

variable {L N M K n : ℕ} [NeZero L] [NeZero N] [NeZero K] [NeZero n] {κ : Type*}

/-- **The `M`-cube of a site of a root entry is a cell of a root parameter** (the bridge
`Υ ⊂ Y'` ↔ the `π_{LM}` cells of NLM1 §5.1): on the torus `(ℤ/n)^ι` of `M`-cubes, `M n = L N`, a
site of `St(Υ)` or `St(Υ')` lies in an `M`-cube within `L` of the cube `L c` of some
`c ∈ P''(Υ, Υ')`, i.e. in the cells `AbelianGauge.Polymer.weakeningCells L (.inl (.inr c))`. -/
theorem exists_mem_rootParams_inParamCube_cubeIndex (hL : Odd L) (hN : M * K = N)
    (hn : M * n = L * N) (hM : 0 < M) (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisSites L N Υ ∪ sliceBasisSites L N Υ') :
    ∃ c ∈ rootParams L M K Υ Υ', InParamCube L c (cubeIndex M n x) := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ZMod K, InParamCube (L * M) c x := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ⟩⟩
    · exact ⟨0, fun μ ↦ isEmptyElim μ⟩
    · obtain ⟨c, hc, -⟩ := exists_inParamCube_add_single (K := K)
        (show L * M * K = L * N by rw [mul_assoc, hN]) (Nat.mul_pos (NeZero.pos L) hM) x μ
      exact ⟨c, hc⟩
  exact ⟨c, mem_paramCubesMeeting.2 ⟨x, mem_union_left _ hx, hc⟩, inParamCube_cubeIndex hn hM hL hc⟩

/-- **A nonzero entry of the weakened root lies in the polymer of the active parameters** (the
step `Υ, Υ' ⊂ Y'(X, P)` of the proof of NLM1 eq:rgnl-restricted-photon): if every root
parameter `c` with `s c ≠ 0` has its cells `{y | InParamCube L c y}` in `Y` (in a term of the
localization `s` vanishes off `P₀(X) ∪ P`, whose cells make up `Y'(X, P)`), a nonzero entry
`(Υ, Υ')` of `C^{1/2}(s)` has the `M`-cubes of `St(Υ)` and `St(Υ')` in `Y`: the product
`∏_{P''(Υ, Υ')} s` is nonzero. -/
theorem cubeIndex_mem_of_weakenedSliceCovarianceRoot_ne_zero [Fintype κ] (hL : Odd L)
    (hN : M * K = N) (hn : M * n = L * N) (hM : 0 < M) {k : ℕ}
    {b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)}
    {s : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod n)}
    (hY : ∀ c, s c ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y)
    {Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h : weakenedSliceCovarianceRoot L M K k b s Υ Υ' ≠ 0) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisSites L N Υ ∪ sliceBasisSites L N Υ') : cubeIndex M n x ∈ Y := by
  obtain ⟨c, hc, hcx⟩ := exists_mem_rootParams_inParamCube_cubeIndex hL hN hn hM Υ Υ' hx
  rw [weakenedSliceCovarianceRoot] at h
  exact hY c (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) c hc) _ hcx

/-- **The coordinates read by the weakened fluctuation field** (the step `Υ' ⊂ Y'(X, P)` of the
proof of NLM1 eq:rgnl-restricted-photon): if every root parameter `c` with `s c ≠ 0` has its
cells in `Y`, a nonzero column `Υ'` of `𝒵(s₀, s) = H(s₀) C C^{1/2}(s)` has the `M`-cubes of
`St(Υ')` in `Y`, at every row. -/
theorem cubeIndex_mem_of_weakenedFluctuation_ne_zero {r M₀ K₀ : ℕ} [NeZero r] [NeZero K₀]
    [Fintype κ] (hL : Odd L) (hN : M * K = N) (hn : M * n = L * N) (hM : 0 < M) {k : ℕ}
    {b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)} {s₀ : (ι → ZMod K₀) → ℂ}
    {s : (ι → ZMod K) → ℂ} {Y : Finset (ι → ZMod n)}
    (hY : ∀ c, s c ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y)
    {l : LatticeLink (ι → ZMod (r * (L * N))) ι} {Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h : weakenedFluctuation r L M₀ K₀ M K k b s₀ s l Υ' ≠ 0) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisSites L N Υ') : cubeIndex M n x ∈ Y := by
  rw [weakenedFluctuation, Matrix.mul_apply] at h
  obtain ⟨Υ, -, hΥ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact cubeIndex_mem_of_weakenedSliceCovarianceRoot_ne_zero hL hN hn hM hY
    (right_ne_zero_of_mul hΥ) (mem_union_right _ hx)

end Cells

end LatticeGauge.Abelian

