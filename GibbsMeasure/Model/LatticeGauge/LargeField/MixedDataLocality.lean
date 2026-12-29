/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior

/-!
# The mixed data of a domain sequence read only the links meeting `Ω₀`

T. Bałaban, CMP 109 (1987) 249, condition (iv), p. 262: the configuration `𝐔` of a localisation
domain `X` "is defined at bonds of `X`" (the bonds with an end point in `X`, CMP 99 (1985) 75,
after (1.4)), and the tower condition reads its data `M′(𝐔)(b) = 𝐔̄^p(b)`, `b ∈ Λ_p`, on the
maximal domain sequence with `Ω₀ = X`. These data are well defined on the configurations of `X`:
they read the field only on the links meeting `Ω₀`.

* `towerIndex_mem_of_mem_levelReadLinks`: the read cone of `M^k` (`levelReadLinks`) over a set
  `T` of links of level `m` lies in the blocks of the end points of the links of `T` (iterating
  the one-step `torusBlockIndex_mem_of_mem_blockAverageReadLinks`).
* `towerIndex_add_single_pow`, `dist_add_single_natCast_le`: a shift by `L^{k-i}` along `μ` moves
  the site of level `i` by `e_μ`, at graph distance at most `L^{k-i}`.
* `mem_pred_of_towerIndex_eq_add_single`, `mem_zero_of_towerIndex_eq_add_single` (the geometry):
  on a domain sequence with separation `ϱ ≥ L`, the block of level `i < k` next to a block of
  `Λ_{k-i}` lies in `Ω_{k-i-1} ⊆ Ω₀`; both blocks of a bond with an end point in `Λ_{k-i}` lie
  in `Ω₀` (`mem_zero_of_towerIndex_eq_or_eq_add_single`).
* `mem_zero_of_mem_levelReadLinks`: hence above the finest level the data of a retained bond
  read only links with **both** end points in `Ω₀`; at the finest level they are the retained
  bonds themselves, which meet `Ω₀`.
* `finestAverage_apply_congr_of_meets`, `mixedData_congr_of_meets` (**DATA-X**): two finest
  fields equal on the links meeting `Ω₀` have the same mixed data; for the maximal domains of `X`
  and their truncations, `mixedData_truncatedDomains_maximalDomains_congr`.

**The separation.** `ϱ ≥ L` is CMP 99 (1.4) with `ϱ = R M₁`, `R` "a sufficiently large positive
integer (a power of `L`)": `R ≥ L` gives it. Some separation is needed: for `ϱ < 1`, `L, N ≥ 2`,
`k = 1` and `Ω₀ = Ω₁` one block, a retained bond of level `0` reads a link with both end points
in the next block, outside `Ω₀` (`exists_isDomainSequence_mem_levelReadLinks_not_meets`, through
`lastStraightLink_mem_blockAverageReadLinks`). The range `1 ≤ ϱ < L` is not decided here.
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The read cone of the iterated average -/

section Cone

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The read cone of `M^k` lies in the blocks of the end points**: every link read by the
`k`-fold average on the links `T` of level `m` has both end points in the blocks of the two end
points of one link `c ∈ T`. -/
theorem towerIndex_mem_of_mem_levelReadLinks (m : ℕ) :
    ∀ (k : ℕ) {T : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι)}
      {l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι}, l ∈ levelReadLinks L N m k T →
      ∃ c ∈ T, (towerIndex L N (m + k) m l.site = c.site ∨
          towerIndex L N (m + k) m l.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)
  | 0, _, l, hl => ⟨l, hl, Or.inl (towerIndex_self (k := m) l.site),
      Or.inr (towerIndex_self (k := m) _)⟩
  | k + 1, T, l, hl => by
    obtain ⟨c', hc', hl'⟩ := Set.mem_iUnion₂.1 hl
    obtain ⟨c, hc, h₁, h₂⟩ := towerIndex_mem_of_mem_levelReadLinks m k hc'
    obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl'
    have key (y : ι → ZMod (towerSize L N (m + (k + 1)))) : towerIndex L N (m + (k + 1)) m y =
        towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (t := m) (i := m + k) (Nat.le_add_right m k) y
    have step {y : ι → ZMod (towerSize L N (m + (k + 1)))}
        (hy : torusBlockIndex L (towerSize L N (m + k)) y = c'.site ∨
          torusBlockIndex L (towerSize L N (m + k)) y = c'.site + Pi.single c'.dir 1) :
        towerIndex L N (m + (k + 1)) m y = c.site ∨
          towerIndex L N (m + (k + 1)) m y = c.site + Pi.single c.dir 1 := by
      rw [key]
      rcases hy with hy | hy <;> rw [hy]
      exacts [h₁, h₂]
    exact ⟨c, hc, step hs, step ht⟩

end Cone

/-! ### Shifts by a block side -/

section Shift

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **A shift by a block side moves the site of the level by one step**: adding `L^{k-i}` along
`μ` to a fine site adds `e_μ` to its site of level `i`. -/
theorem towerIndex_add_single_pow [DecidableEq ι] {k i : ℕ} (hik : i ≤ k)
    (x : ι → ZMod (towerSize L N k)) (μ : ι) :
    towerIndex L N k i (x + Pi.single μ ((L ^ (k - i) : ℕ) : ZMod (towerSize L N k))) =
      towerIndex L N k i x + Pi.single μ 1 := by
  have hT : towerSize L N k = L ^ (k - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hik]
  have hP : 0 < L ^ (k - i) := pow_pos (NeZero.pos L) _
  funext ν
  simp only [towerIndex, Pi.add_apply]
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    generalize (x ν).val = a
    rw [hT, Nat.mod_mul_right_div_self, Nat.add_div_right _ hP, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_one]
  · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, add_zero, add_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- **A shift along one direction is a short walk**: `x` and `x + t e_μ` are at graph distance at
most `t`. -/
theorem dist_add_single_natCast_le [Finite ι] [DecidableEq ι] {m : ℕ} [NeZero m] (x : ι → ZMod m)
    (μ : ι) (t : ℕ) : (𝕋 m).dist x (x + Pi.single μ (t : ZMod m)) ≤ t := by
  have := Fintype.ofFinite ι
  refine (Multiscale.dist_le_torusNatDist x _).trans ?_
  unfold Multiscale.torusNatDist
  calc ∑ ν, (x ν - (x + Pi.single μ (t : ZMod m) : ι → ZMod m) ν).valMinAbs.natAbs
      ≤ ∑ ν, if ν = μ then t else 0 := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        split_ifs with hν
        · subst hν
          rw [Pi.add_apply, Pi.single_eq_same, sub_add_cancel_left]
          exact (natAbs_valMinAbs_le_of_intCast_eq (k := -(t : ℤ)) (by simp)).trans (by simp)
        · rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, sub_self, ZMod.valMinAbs_zero,
            Int.natAbs_zero]
    _ = t := by simp

end Shift

/-! ### The blocks next to `Λ_j` -/

section Domains

variable {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The block next to a block of `Λ_{K-i}` lies in `Ω_{K-i-1}`** above the finest level, for
separation `ϱ ≥ L`: a fine site whose site of level `i < K` is a neighbour along `μ` of a site of
`Λ_{K-i}` lies within `L^{K-i}` of `Ω_{K-i}`, hence in `Ω_{K-i-1}` by (1.4). -/
theorem mem_pred_of_towerIndex_eq_add_single (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i : ℕ} (hiK : i < K) {s : ι → ZMod (towerSize L N i)}
    (hs : s ∈ levelSites L N K Ω i) (μ : ι) {z : ι → ZMod (towerSize L N K)}
    (hz : towerIndex L N K i z = s + Pi.single μ 1 ∨ towerIndex L N K i z + Pi.single μ 1 = s) :
    z ∈ Ω (K - i - 1) := by
  have hshift := towerIndex_add_single_pow (ι := ι) (L := L) (N := N) hiK.le
  have hdist := dist_add_single_natCast_le (ι := ι) (m := towerSize L N K)
  -- a fine site `y` of the block `s`, within `L^{K-i}` of `z`
  obtain ⟨y, hys, hyz⟩ : ∃ y, towerIndex L N K i y = s ∧
      (𝕋 (towerSize L N K)).dist z y ≤ L ^ (K - i) := by
    rcases hz with hz | hz
    · refine ⟨z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K)), ?_, ?_⟩
      · have h := hshift (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) μ
        rw [sub_add_cancel, hz] at h
        exact (add_right_cancel h).symm
      · have h := hdist (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) μ
          (L ^ (K - i))
        rwa [sub_add_cancel, SimpleGraph.dist_comm] at h
    · exact ⟨_, by rw [hshift, hz], hdist z μ _⟩
  have hy := (mem_levelSites_towerIndex_iff hΩ hiK.le y).1 (by rw [hys]; exact hs)
  have hj : 1 ≤ K - i := by omega
  have hyj : y ∈ Ω (K - i - 1 + 1) := by
    rw [Nat.sub_add_cancel hj]
    exact (hΩ.mem_iff_le_layer (Nat.sub_le _ _) hy.1).2 hy.2.ge
  refine Classical.byContradiction fun hz' ↦ ?_
  have hsep := hΩ.separated (K - i - 1) (by omega) z hz' y hyj
  have hpow : ((L : ℝ) ^ (K - i) : ℝ) ≤ ϱ * L ^ (K - i - 1) := by
    calc ((L : ℝ) ^ (K - i) : ℝ) = L * L ^ (K - i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hj]
      _ ≤ ϱ * L ^ (K - i - 1) := by gcongr
  have hd : ((𝕋 (towerSize L N K)).dist z y : ℝ) ≤ (L : ℝ) ^ (K - i) := by exact_mod_cast hyz
  linarith

/-- **The block next to a block of `Λ_{K-i}` lies in `Ω₀`** above the finest level, for separation
`ϱ ≥ L` (`mem_pred_of_towerIndex_eq_add_single`). -/
theorem mem_zero_of_towerIndex_eq_add_single (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i : ℕ} (hiK : i < K) {s : ι → ZMod (towerSize L N i)}
    (hs : s ∈ levelSites L N K Ω i) (μ : ι) {z : ι → ZMod (towerSize L N K)}
    (hz : towerIndex L N K i z = s + Pi.single μ 1 ∨ towerIndex L N K i z + Pi.single μ 1 = s) :
    z ∈ Ω 0 :=
  hΩ.antitone_le (j := K - i - 1) (Nat.zero_le _) (by omega)
    (mem_pred_of_towerIndex_eq_add_single hΩ hϱ hiK hs μ hz)

/-- **The two blocks of a bond with an end point in `Λ_{K-i}` lie in `Ω₀`** above the finest
level, for separation `ϱ ≥ L`: a fine site whose site of level `i < K` is an end point of such a
bond is in `Ω₀` (`mem_levelSites_towerIndex_iff`, `mem_zero_of_towerIndex_eq_add_single`). -/
theorem mem_zero_of_towerIndex_eq_or_eq_add_single (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i : ℕ} (hiK : i < K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i)
    {z : ι → ZMod (towerSize L N K)}
    (hz : towerIndex L N K i z = b.site ∨ towerIndex L N K i z = b.site + Pi.single b.dir 1) :
    z ∈ Ω 0 := by
  rcases hb with hb | hb
  · rcases hz with hz | hz
    · exact ((mem_levelSites_towerIndex_iff hΩ hiK.le z).1 (by rw [hz]; exact hb)).1
    · exact mem_zero_of_towerIndex_eq_add_single hΩ hϱ hiK hb b.dir (Or.inl hz)
  · rcases hz with hz | hz
    · exact mem_zero_of_towerIndex_eq_add_single hΩ hϱ hiK hb b.dir (Or.inr (by rw [hz]; rfl))
    · exact ((mem_levelSites_towerIndex_iff hΩ hiK.le z).1 (by rw [hz]; exact hb)).1

/-- **The read cone of a bond with an end point in `Λ_{K-i}` lies on the links meeting `Ω₀`**,
for separation `ϱ ≥ L`; above the finest level both end points of the links read lie in `Ω₀`. -/
theorem mem_zero_of_mem_levelReadLinks {i k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (i + k)))}
    (hΩ : IsDomainSequence L N (i + k) M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) (hk : 0 < k)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N (i + k) Ω i ∨
      b.target (Pi.single · 1) ∈ levelSites L N (i + k) Ω i)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι}
    (hl : l ∈ levelReadLinks L N i k {b}) :
    l.site ∈ Ω 0 ∧ l.site + Pi.single l.dir 1 ∈ Ω 0 := by
  obtain ⟨c, rfl, h₁, h₂⟩ := towerIndex_mem_of_mem_levelReadLinks i k hl
  have hiK : i < i + k := by omega
  exact ⟨mem_zero_of_towerIndex_eq_or_eq_add_single hΩ hϱ hiK hb h₁,
    mem_zero_of_towerIndex_eq_or_eq_add_single hΩ hϱ hiK hb h₂⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **DATA-X for one bond**: on a domain sequence with separation `ϱ ≥ L`, the average on a bond
of level `i` with an end point in `Λ_{K-i}` reads the finest field only on the links meeting
`Ω₀`. -/
theorem finestAverage_apply_congr_of_meets (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i : ℕ} (hi : i ≤ K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i)
    {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    LargeField.finestAverage L N i U b = LargeField.finestAverage L N i U' b := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  have key : levelAverage L N i k U b = levelAverage L N i k U' b := by
    refine levelAverage_apply_congr i k (T := {b}) (fun l hl ↦ h l ?_) b (Set.mem_singleton b)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = b := hl
      have hself (x : ι → ZMod (towerSize L N (i + 0))) : towerIndex L N (i + 0) i x = x :=
        towerIndex_self (k := i) x
      rcases hb with hb | hb <;> obtain ⟨x, hx, hxb⟩ := Finset.mem_image.1 hb <;>
        rw [hself] at hxb <;> have hx0 := (Finset.mem_filter.1 hx).1 <;> rw [hxb] at hx0
      exacts [Or.inl hx0, Or.inr hx0]
    · exact Or.inl (mem_zero_of_mem_levelReadLinks hΩ hϱ hk hb hl).1
  simp only [LargeField.finestAverage, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ) (hk : i + k = i + k'),
      levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U) b =
        levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U') b := by
    intro k' hk
    obtain rfl : k = k' := Nat.add_left_cancel hk
    simpa only [cast_eq] using key
  exact gen (i + k - i) (Nat.add_sub_cancel' hi).symm

/-- **DATA-X** (CMP 109 (iv), the data `M′(𝐔)` of the configurations of `X = Ω₀`): on a domain
sequence with separation `ϱ ≥ L`, two finest fields equal on the links meeting `Ω₀` have the same
mixed data. -/
theorem mixedData_congr_of_meets (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    LargeField.mixedData Ω U = LargeField.mixedData Ω U' := by
  funext i b
  exact finestAverage_apply_congr_of_meets hΩ hϱ (Nat.le_of_lt_succ i.2)
    ((mem_retainedBonds).1 b.2).1 h

/-- **DATA-X on the maximal domains** (CMP 109 (iv)): for `X` a union of cubes of side `M` and
`ϱ ≥ L`, the mixed data of every truncation of the maximal domain sequence of `X` read the finest
field only on the links meeting `X`. -/
theorem mixedData_truncatedDomains_maximalDomains_congr (hϱ : (L : ℝ) ≤ ϱ)
    {X : Finset (ι → ZMod (towerSize L N K))}
    (hX : ∀ x y : ι → ZMod (towerSize L N K),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X)
    (j : ℕ) {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (X : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    LargeField.mixedData (LargeField.truncatedDomains (maximalDomains L N M ϱ X) j) U =
      LargeField.mixedData (LargeField.truncatedDomains (maximalDomains L N M ϱ X) j) U' := by
  have hϱ0 : 0 ≤ ϱ := le_trans (Nat.cast_nonneg L) hϱ
  have h0 : LargeField.truncatedDomains (maximalDomains L N M ϱ X) j 0 = X := by
    simp [LargeField.truncatedDomains, maximalDomains]
  refine mixedData_congr_of_meets (LargeField.isDomainSequence_truncatedDomains
    (isDomainSequence_maximalDomains hϱ0 hX) j) hϱ fun l hl ↦ h l ?_
  rwa [h0] at hl

end Domains

/-! ### The separation cannot be dropped -/

section Necessity

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The last link of the straight transport lies in the next block**: for `L ≥ 2` the block
average on `c` reads the link from `y + (L - 1) e_μ` to `y + L e_μ` (`y` the centre of the block of
`c.site`, `μ = c.dir`), both of whose end points lie in the block of `c.site + e_μ`. -/
theorem lastStraightLink_mem_blockAverageReadLinks (hL : 2 ≤ L) (c : LatticeLink (ι → ZMod N) ι) :
    (⟨torusBlockCenter L N c.site + (L - 1) • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) ∈ blockAverageReadLinks L N c ∧
    torusBlockIndex L N (torusBlockCenter L N c.site +
      (L - 1) • (Pi.single c.dir 1 : ι → ZMod (L * N))) = c.site + Pi.single c.dir 1 ∧
    torusBlockIndex L N (torusBlockCenter L N c.site +
      (L - 1) • (Pi.single c.dir 1 : ι → ZMod (L * N)) + Pi.single c.dir 1) =
        c.site + Pi.single c.dir 1 := by
  set v : ι → ZMod (L * N) := Pi.single c.dir 1 with hv
  have hLv : L • v = (L - 1) • v + v := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  have hcen := torusBlockCenter_add_single (L := L) (N := N) c.site c.dir
  refine ⟨Or.inl (mem_pathLinks_replicate_true.2 ⟨L - 1, by omega, rfl⟩), ?_, ?_⟩
  · -- the site is the centre of the next block minus `e_μ`
    have hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (-(Pi.single c.dir 1 : ι → ℤ)) ν ∧
        (-(Pi.single c.dir 1 : ι → ℤ)) ν < L - (L / 2 : ℕ) := by
      intro ν
      by_cases hν : ν = c.dir
      · subst hν
        simp only [Pi.neg_apply, Pi.single_eq_same]
        have : 1 ≤ L / 2 := by omega
        constructor <;> omega
      · simp only [Pi.neg_apply, Pi.single_eq_of_ne hν, neg_zero]
        constructor <;> omega
    have h := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add
      (c.site + Pi.single c.dir 1) hm).1
    have e : torusBlockCenter L N (c.site + Pi.single c.dir 1) +
        (fun ν ↦ (((-(Pi.single c.dir 1 : ι → ℤ)) ν : ℤ) : ZMod (L * N))) =
        torusBlockCenter L N c.site + (L - 1) • v := by
      rw [hcen, hLv]
      funext ν
      by_cases hν : ν = c.dir
      · subst hν
        simp [hv]
        ring
      · simp [hv, Pi.single_eq_of_ne hν]
    rw [← e]
    exact h
  · rw [add_assoc, ← hLv, ← hcen, torusBlockIndex_torusBlockCenter]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem torusBlockIndex_zero : torusBlockIndex L N (0 : ι → ZMod (L * N)) = 0 := by
  funext ν
  simp [torusBlockIndex]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem towerIndex_zero (k i : ℕ) :
    towerIndex L N k i (0 : ι → ZMod (towerSize L N k)) = 0 := by
  funext ν
  simp [towerIndex]

/-- **The separation `ϱ ≥ L` of DATA-X cannot be dropped**: for `ϱ < 1` and `L, N ≥ 2`, the
domains `Ω₀ = Ω₁ = ` one block (a union of cubes of side `1` and of side `L`, separated for every
`ϱ < 1`) have a retained bond of level `0` whose block average reads a link with no end point in
`Ω₀`. -/
theorem exists_isDomainSequence_mem_levelReadLinks_not_meets (hL : 2 ≤ L) (hN : 2 ≤ N)
    {ϱ : ℝ} (hϱ : ϱ < 1) (μ : ι) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)), IsDomainSequence L N 1 1 ϱ Ω ∧
      ∃ b ∈ retainedBonds L N 1 Ω 0, ∃ l ∈ levelReadLinks L N 0 1 {b},
        ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N 1))) := by
  classical
  have : Fact (1 < N) := ⟨by omega⟩
  let B : Finset (ι → ZMod (towerSize L N 1)) :=
    univ.filter fun x ↦ torusBlockIndex L N x = 0
  have hB (x : ι → ZMod (towerSize L N 1)) : x ∈ B ↔ torusBlockIndex L N x = 0 := by simp [B]
  have hne : (Pi.single μ 1 : ι → ZMod N) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod N) ≠ 0) (by simpa using congrFun h μ)
  refine ⟨fun _ ↦ B, ⟨fun _ _ ↦ le_rfl, fun j hj x y hxy hx ↦ ?_, fun j hj x hx y hy ↦ ?_⟩, ?_⟩
  · rw [hB] at hx ⊢
    rw [← hx]
    funext ν
    have h := hxy ν
    interval_cases j
    · have hval : (y ν).val = (x ν).val := by simpa using h.symm
      exact congrArg (fun k : ℕ ↦ ((k / L : ℕ) : ZMod N)) hval
    · have hval : (y ν).val / L = (x ν).val / L := by simpa using h.symm
      simp only [torusBlockIndex]
      exact congrArg (fun k : ℕ ↦ (k : ZMod N)) hval
  · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
    have hd := (Multiscale.torus_connected (ι := ι) (n := towerSize L N 1)).pos_dist_of_ne hxy
    have : (1 : ℝ) ≤ ((𝕋 (towerSize L N 1)).dist x y : ℝ) := by exact_mod_cast hd
    interval_cases j
    simp only [pow_zero, mul_one]
    linarith
  · refine ⟨⟨0, μ⟩, ?_, _, Set.mem_biUnion (Set.mem_singleton _)
      (lastStraightLink_mem_blockAverageReadLinks hL ⟨0, μ⟩).1, ?_⟩
    · rw [mem_retainedBonds]
      have h0 : (0 : ι → ZMod (towerSize L N 1)) ∈ B := (hB 0).2 torusBlockIndex_zero
      have hin : levelInnerSites L N 1 (fun _ ↦ B) ((0 : Fin 2) : ℕ) = ∅ := levelInnerSites_zero
      refine ⟨Or.inl (Finset.mem_image.2 ⟨0, Finset.mem_filter.2 ⟨h0, Nat.findGreatest_eq h0⟩,
        towerIndex_zero 1 0⟩), ?_, ?_⟩ <;> rw [hin] <;> exact Finset.notMem_empty _
    · obtain ⟨-, h₁, h₂⟩ := lastStraightLink_mem_blockAverageReadLinks (N := N) hL ⟨0, μ⟩
      simp only [zero_add] at h₁ h₂
      rintro (h | h)
      · exact hne (h₁.symm.trans ((hB _).1 h))
      · exact hne (h₂.symm.trans ((hB _).1 h))

end Necessity

end LatticeGauge
