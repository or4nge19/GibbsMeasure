/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusCover
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# The preparation of the data tower: small coarse tori

T. Bałaban, CMP 102b (1985) 255, (11), p. 259, in the corrected form of Codex rs31 §4: the data
of depth `k` are the top of a tower of data of every depth `r ≤ k`, prepared downward by the
local exact interface extension (`LargeField.exists_interfaceExtension_local`, InterfaceExtension).
That extension is a statement on coarse tori of at least two blocks per direction. This file
proves the small-torus case split of rs31 §4.5.

* `IsDomainSequence.eq_empty_or_eq_univ_of_towerSize_le`: on a coarse torus of side at most the
  big-block side `M`, the `cubes` clause of a domain sequence forces the domain to be empty or the
  whole torus (`…_of_towerSize_eq_one`: on a coarse torus of side `1`, for every `M`). An empty
  domain needs no preparation, a full domain has no interface.
* `torusSpecialUnitaryBlockAverageMap_comp_torusReduce`: the block average commutes with the
  pullback along the reduction of the tori `(ℤ/LP)^ι → (ℤ/LN)^ι`, `N ∣ P`.
* `exists_torusSpecialUnitaryBlockAverageMap_eq`: **every coarse field is the exact block average
  of a fine field whose plaquettes are `1` or coarse plaquettes**, on tori of every side. On at
  least two blocks this is `faceExtension`; on one block it is the face-constant extension on the
  cover of two blocks, which is constant on the fibres of the reduction (`faceExtension` reads a
  change of block index, so on one block it is `1`).

**The geometry of the tower** (rs31 (4.3)–(4.4)). A domain contains the blocks of the finer
levels which meet it (`IsDomainSequence.mem_of_towerIndex_eq`); a fine site whose site of level
`i` is within `R` of that of a site of `Ω_{j+1}` lies in `Ω_j` when `L^{K-i} (R + d) ≤ ϱ L^j`
(`IsDomainSequence.mem_of_torusDist_towerIndex_le`, from the separation (1.4)). The sites of
`Λ_{K-i}` and of level `i` inside `Ω_{K-i+1}` are read on the domains
(`IsDomainSequence.towerIndex_mem_levelSites_iff`, `…_levelInnerSites_iff`); for the domains
truncated after `r` steps the retained bonds of the level `K - r` are the bonds with an end point
in a block of `Ω_r` (`mem_retainedBonds_truncatedDomains_self_iff`), and those of a level
`i` with `K - i < r` do not depend on the truncation (`retainedBonds_truncatedDomains_eq`).

**The local interface extension on tori of every side**
(`exists_interfaceExtension_local_of_eq_empty_or_eq_univ_or_two_le`, rs31 §§4.3, 4.5): the local
extension `exists_interfaceExtension_local` (InterfaceExtension: `δ` read only on the plaquettes of
`U` in the outer blocks of the corners, no loss inside the domain), also on coarse tori with fewer
than two blocks in a direction, where the domain is empty or the torus. The tower step uses this
local form: at the boundary of `Ω_{r-1}` the data of `U` are not small, so the global hypotheses of
`exists_interfaceExtension_exact` do not hold there.

**One descending step** (`exists_preparedStep`, rs31 §§4.3–4.4, for `L (d + 4) ≤ ϱ`). The
coarsest mixed links of data of depth `r + 1` are the coarse field of the interface of the blocks
of `Ω_{r+1}` (`mixedLink_truncatedDomains_self_eq_interfaceCoarseField`); the data of depth `r`
take the interface field on the next level, keep every finer level, and have (7) at the same
`C ε₁`, `C = 1 + 4 (1 + π) (2 (d + 1) L)²`, with no growth of the constant; every finest field
with the new data has the old ones (`finestAverage_succ` on the read cone of the bonds touching
`Ω_{r+1}`, which lies in `Ω_r`).

**The prepared tower** (`exists_preparedTower`, rs31 §4): the descending induction of the steps.
It is the hypothesis `hT` of `exists_isMinimalConfiguration_of_step` at
`C = 1 + 4 (1 + π) (2 (d + 1) L)²`, for `L (d + 4) ≤ ϱ`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Block averages along the reduction of the tori -/

section Cover

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N P : ℕ}

/-- **The generator of the double-contour average along a morphism of lattices**: for an
additive map sending the steps to the steps, the generator of the pulled-back field is the
generator of the field at the image. -/
theorem blockAverageGenerator_comp_map {X X' A : Type*} [CStarAlgebra A] [AddGroup X]
    [AddGroup X'] {e : ι → X} {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (L : ℕ)
    (U : LatticeLink X' ι → unitary A) (y : X) (μ : ι) :
    blockAverageGenerator e L (fun l ↦ U ⟨π l.site, l.dir⟩) y μ =
      blockAverageGenerator e' L U (π y) μ := by
  simp only [blockAverageGenerator, pathHolonomy_comp_map π hπ]

/-- **The block average along the reduction of the tori**: for `N ∣ P`, the block average of
the pullback of a field along `(ℤ/LP)^ι → (ℤ/LN)^ι` is the pullback along `(ℤ/P)^ι → (ℤ/N)^ι`
of its block average. -/
theorem torusSpecialUnitaryBlockAverageMap_comp_torusReduce [NeZero P] (h : N ∣ P)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod P) ι) :
    torusSpecialUnitaryBlockAverageMap L P
        (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      torusSpecialUnitaryBlockAverageMap L N U ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
  have hπ := Abelian.torusReduce_single (ι := ι) (mul_dvd_mul_left L h)
  have hg : torusSpecialUnitaryBlockGenerator L P
      (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      torusSpecialUnitaryBlockGenerator L N U ⟨Abelian.torusReduce ι h c.site, c.dir⟩ := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator]
    refine (blockAverageGenerator_comp_map _ hπ L (toUnitaryField U) _ c.dir).trans ?_
    rw [Abelian.torusReduce_torusBlockCenter]
  simp only [torusSpecialUnitaryBlockAverageMap]
  rw [hg, pathHolonomy_comp_map _ hπ, Abelian.torusReduce_torusBlockCenter]

end Cover

/-! ### The exact lift on tori of every side -/

section Lift

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}

/-- **Every coarse field is an exact block average, on tori of every side** (CMP 102b (11) on a
full domain, rs31 §4.5): there is a fine field averaging exactly to `V` whose plaquettes are `1`
or the coarse plaquette of their block. On at least two blocks per direction it is
`faceExtension`; on one block it is the face-constant extension on the cover of two blocks, which
is constant on the fibres of the reduction `(ℤ/2L)^ι → (ℤ/L)^ι`. -/
theorem exists_torusSpecialUnitaryBlockAverageMap_eq [NeZero L] [NeZero M]
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    ∃ W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M W = V ∧
        ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          plaquetteHolonomy (Pi.single · 1) W p = 1 ∨
            plaquetteHolonomy (Pi.single · 1) W p = plaquetteHolonomy (Pi.single · 1) V
              ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  by_cases hM : 2 ≤ M
  · exact ⟨faceExtension L M V, torusSpecialUnitaryBlockAverageMap_faceExtension hM V,
      plaquetteHolonomy_faceExtension hM V⟩
  obtain rfl : M = 1 := by
    have := NeZero.pos M
    omega
  have h12 : (1 : ℕ) ∣ 2 := one_dvd 2
  have hπ := Abelian.torusReduce_single (ι := ι) (mul_dvd_mul_left L h12)
  have hπc := Abelian.torusReduce_single (ι := ι) h12
  -- a section of the reduction of the fine tori
  have hπs : ∀ y : ι → ZMod (L * 1), Abelian.torusReduce ι (mul_dvd_mul_left L h12)
      (fun μ ↦ ((y μ).val : ZMod (L * 2))) = y := fun y ↦ funext fun μ ↦ by
    rw [Abelian.torusReduce_apply, map_natCast, ZMod.natCast_zmod_val]
  -- the face-constant extension on the cover is constant on the fibres
  have hfib : ∀ l : LatticeLink (ι → ZMod (L * 2)) ι,
      faceExtension L 2 (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩)
        ⟨fun μ ↦ ((Abelian.torusReduce ι (mul_dvd_mul_left L h12) l.site μ).val :
          ZMod (L * 2)), l.dir⟩ =
      faceExtension L 2 (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩) l := by
    intro l
    rw [faceExtension_apply le_rfl, faceExtension_apply le_rfl]
    have hlt : (Abelian.torusReduce ι (mul_dvd_mul_left L h12) l.site l.dir).val < L * 2 :=
      (ZMod.val_lt _).trans_le (by omega)
    have hval : (((Abelian.torusReduce ι (mul_dvd_mul_left L h12) l.site l.dir).val :
        ZMod (L * 2))).val % L = (l.site l.dir).val % L := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Abelian.val_torusReduce, Nat.mul_one,
        Nat.mod_mod]
    simp only [hval]
    rw [Subsingleton.elim (Abelian.torusReduce ι h12 (torusBlockIndex L 2 _))
      (Abelian.torusReduce ι h12 (torusBlockIndex L 2 l.site))]
  refine ⟨fun l ↦ faceExtension L 2 (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩)
    ⟨fun μ ↦ ((l.site μ).val : ZMod (L * 2)), l.dir⟩, funext fun c ↦ ?_, fun p ↦ ?_⟩
  · have hc := (congrArg (fun G ↦ torusSpecialUnitaryBlockAverageMap L 2 G ⟨0, c.dir⟩)
      (funext hfib).symm).trans (torusSpecialUnitaryBlockAverageMap_comp_torusReduce h12
        (fun l ↦ faceExtension L 2 (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩)
          ⟨fun μ ↦ ((l.site μ).val : ZMod (L * 2)), l.dir⟩) ⟨0, c.dir⟩)
    have hsite : (⟨Abelian.torusReduce ι h12 0, c.dir⟩ : LatticeLink (ι → ZMod 1) ι) = c := by
      rw [Subsingleton.elim (Abelian.torusReduce ι h12 0) c.site]
    simp only [torusSpecialUnitaryBlockAverageMap_faceExtension le_rfl] at hc
    rw [hsite] at hc
    exact hc.symm
  · have h := (congrArg (fun G ↦ plaquetteHolonomy (Pi.single · 1) G
      ⟨fun μ ↦ ((p.site μ).val : ZMod (L * 2)), p.dir1, p.dir2, p.dir1_lt_dir2⟩)
        (funext hfib).symm).trans (plaquetteHolonomy_comp_map _ hπ
          (fun l ↦ faceExtension L 2 (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩)
            ⟨fun μ ↦ ((l.site μ).val : ZMod (L * 2)), l.dir⟩)
          ⟨fun μ ↦ ((p.site μ).val : ZMod (L * 2)), p.dir1, p.dir2, p.dir1_lt_dir2⟩)
    simp only [hπs] at h
    rcases plaquetteHolonomy_faceExtension le_rfl
      (fun c ↦ V ⟨Abelian.torusReduce ι h12 c.site, c.dir⟩)
      ⟨fun μ ↦ ((p.site μ).val : ZMod (L * 2)), p.dir1, p.dir2, p.dir1_lt_dir2⟩ with h1 | h1
    · exact Or.inl (h.symm.trans h1)
    · refine Or.inr (h.symm.trans (h1.trans ?_))
      rw [plaquetteHolonomy_comp_map _ hπc V, Subsingleton.elim
        (Abelian.torusReduce ι h12 (torusBlockIndex L 2 _)) (torusBlockIndex L 1 p.site)]

end Lift

/-! ### Domains on small coarse tori -/

section Domains

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **On a coarse torus of side at most the big-block side the domain is empty or full** (rs31
§4.5): if the torus `(ℤ/L^{k-j}N)^ι` of the domain `Ω j` has side at most `M`, every site of the
finest torus lies in the first cube of side `M L^j`, so the `cubes` clause of a domain sequence
makes `Ω j` empty or the whole torus. -/
theorem IsDomainSequence.eq_empty_or_eq_univ_of_towerSize_le
    (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ} (hj : j ≤ k) (h : towerSize L N (k - j) ≤ M) :
    Ω j = ∅ ∨ Ω j = univ := by
  rcases (Ω j).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact Or.inl he
  have hk : towerSize L N k = L ^ j * towerSize L N (k - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  have hlt : ∀ (z : ι → ZMod (towerSize L N k)) (μ : ι), (z μ).val < M * L ^ j := fun z μ ↦
    (ZMod.val_lt _).trans_le (by rw [hk, mul_comm M]; exact Nat.mul_le_mul_left _ h)
  refine Or.inr (eq_univ_of_forall fun y ↦ hΩ.cubes j hj x y (fun μ ↦ ?_) hx)
  rw [Nat.div_eq_of_lt (hlt x μ), Nat.div_eq_of_lt (hlt y μ)]

/-- **On a coarse torus of side `1` the domain is empty or full**, for every big-block side `M`
(for `M = 0` the `cubes` clause relates all sites). -/
theorem IsDomainSequence.eq_empty_or_eq_univ_of_towerSize_eq_one
    (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ} (hj : j ≤ k) (h : towerSize L N (k - j) = 1) :
    Ω j = ∅ ∨ Ω j = univ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rcases (Ω j).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inl he
    · exact Or.inr (eq_univ_of_forall fun y ↦ hΩ.cubes j hj x y (fun μ ↦ by simp) hx)
  · exact hΩ.eq_empty_or_eq_univ_of_towerSize_le hj (by rw [h]; exact hM)

end Domains

/-! ### The geometry of the tower -/

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

omit [Fintype ι] in
/-- **A domain contains the blocks of the finer levels which meet it**: if two fine sites have the
same site of a level `i` whose blocks are no larger than the cubes of `Ω j` (`K - i ≤ j`), they
are both in `Ω j` or both outside. -/
theorem IsDomainSequence.mem_of_towerIndex_eq (hΩ : IsDomainSequence L N K M ϱ Ω) {i j : ℕ}
    (hi : i ≤ K) (hj : K - i ≤ j) (hjK : j ≤ K) {x y : ι → ZMod (towerSize L N K)}
    (h : towerIndex L N K i x = towerIndex L N K i y) (hx : x ∈ Ω j) : y ∈ Ω j := by
  have hL := NeZero.pos L
  refine hΩ.mem_of_blockCorner_eq hL hjK ((Multiscale.blockCorner_eq_iff hL).2 fun μ ↦ ?_) hx
  have h' := (Multiscale.blockCorner_eq_iff hL).1 ((towerIndex_eq_iff hi).1 h) μ
  have hp : L ^ j = L ^ (K - i) * L ^ (j - (K - i)) := by rw [← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h']

/-- **Sites near a domain lie in the previous domain** (CMP 99 (1985) (1.4)): a fine site whose
site of level `i` is within `R` of that of a site of `Ω (j + 1)` lies in `Ω j` when
`L^{K-i} (R + d) ≤ ϱ L^j`. -/
theorem IsDomainSequence.mem_of_torusDist_towerIndex_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i j : ℕ} (hi : i ≤ K) (hj : j < K) {x y : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω (j + 1))
    {R : ℝ} (hR : torusDist (towerIndex L N K i y) (towerIndex L N K i x) ≤ R)
    (hϱ : (L : ℝ) ^ (K - i) * (R + Fintype.card ι) ≤ ϱ * L ^ j) : y ∈ Ω j := by
  by_contra hy
  have hsep := hΩ.separated j hj y hy x hx
  have h1 := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hi y x
  have h2 : (((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y x : ℕ) : ℝ) ≤ torusDist y x := by
    rw [Multiscale.torusDist_eq_torusNatDist]
    exact_mod_cast Multiscale.dist_le_torusNatDist y x
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hR hP
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- **The sites of `Λ_{K-i}` are the sites of `Ω_{K-i}` outside `Ω_{K-i+1}`** below the coarsest
level (at the coarsest level `i = 0`, the sites of `Ω_K`). -/
theorem IsDomainSequence.towerIndex_mem_levelSites_iff (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L N K)) :
    towerIndex L N K i x ∈ levelSites L N K Ω i ↔
      x ∈ Ω (K - i) ∧ (0 < i → x ∉ Ω (K - i + 1)) := by
  rw [mem_levelSites_towerIndex_iff hΩ hi]
  constructor
  · rintro ⟨hx0, hl⟩
    refine ⟨(hΩ.mem_iff_le_layer (Nat.sub_le _ _) hx0).2 hl.ge, fun hi0 h ↦ ?_⟩
    have := (hΩ.mem_iff_le_layer (by omega) hx0).1 h
    omega
  · rintro ⟨hx, hx'⟩
    have hx0 := hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le _ _) hx
    refine ⟨hx0, le_antisymm ?_ ((hΩ.mem_iff_le_layer (Nat.sub_le _ _) hx0).1 hx)⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using Multiscale.layer_le K Ω x
    · by_contra hlt
      exact hx' hi0 ((hΩ.mem_iff_le_layer (by omega) hx0).2 (by omega))

/-- **The sites of level `i` inside `Ω_{K-i+1}`** are those of the sites of `Ω_{K-i+1}`, below the
coarsest level. -/
theorem IsDomainSequence.towerIndex_mem_levelInnerSites_iff
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L N K)) :
    towerIndex L N K i x ∈ levelInnerSites L N K Ω i ↔ 0 < i ∧ x ∈ Ω (K - i + 1) := by
  rw [mem_levelInnerSites_towerIndex_iff hΩ hi]
  constructor
  · rintro ⟨hx0, hl⟩
    have hle := Multiscale.layer_le K Ω x
    exact ⟨by omega, (hΩ.mem_iff_le_layer (by omega) hx0).2 (by omega)⟩
  · rintro ⟨hi0, hx⟩
    have hx0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hx
    exact ⟨hx0, (hΩ.mem_iff_le_layer (by omega) hx0).1 hx⟩

/-- **`Λ_r` of the domains truncated after `r` steps is `Ω_r`**: at the level `a = K - r` the
sites of `Λ_r` are the sites of `Ω_r`. -/
theorem levelSites_truncatedDomains_self (hΩ : IsDomainSequence L N K M ϱ Ω) {a r : ℕ}
    (har : a + r = K) :
    levelSites L N K (LargeField.truncatedDomains Ω r) a = (Ω r).image (towerIndex L N K a) := by
  ext s
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (by omega : a ≤ K) s
  rw [(LargeField.isDomainSequence_truncatedDomains hΩ r).towerIndex_mem_levelSites_iff
    (by omega), show K - a = r by omega, LargeField.truncatedDomains_of_le le_rfl]
  simp only [LargeField.truncatedDomains, show ¬ r + 1 ≤ r by omega, ↓reduceIte, notMem_empty,
    not_false_eq_true, implies_true, and_true, mem_image]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hΩ.mem_of_towerIndex_eq (by omega)
    (by omega) (by omega) hyx hy⟩

/-- **No site of the level `a = K - r` lies inside `Ω_{r+1}` for the domains truncated after `r`
steps.** -/
theorem levelInnerSites_truncatedDomains_self (hΩ : IsDomainSequence L N K M ϱ Ω) {a r : ℕ}
    (har : a + r = K) : levelInnerSites L N K (LargeField.truncatedDomains Ω r) a = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs ↦ ?_
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (by omega : a ≤ K) s
  rw [(LargeField.isDomainSequence_truncatedDomains hΩ r).towerIndex_mem_levelInnerSites_iff
    (by omega), show K - a = r by omega] at hs
  simp only [LargeField.truncatedDomains, show ¬ r + 1 ≤ r by omega, ↓reduceIte,
    notMem_empty, and_false] at hs

/-- **The retained bonds of the coarsest level of the domains truncated after `r` steps** (the
level `a = K - r`) are the bonds with an end point in a block of `Ω_r`. -/
theorem mem_retainedBonds_truncatedDomains_self_iff (hΩ : IsDomainSequence L N K M ϱ Ω)
    {a r : ℕ} (har : a + r = K) {b : LatticeLink (ι → ZMod (towerSize L N a)) ι} :
    b ∈ retainedBonds L N K (LargeField.truncatedDomains Ω r) ⟨a, by omega⟩ ↔
      b.site ∈ (Ω r).image (towerIndex L N K a) ∨
        b.target (Pi.single · 1) ∈ (Ω r).image (towerIndex L N K a) := by
  rw [mem_retainedBonds]
  simp only [levelSites_truncatedDomains_self hΩ har, levelInnerSites_truncatedDomains_self hΩ har,
    notMem_empty, not_false_eq_true, and_self, and_true]

/-- **No bond of a level above the truncation is retained**: at the level `i` with `r < K - i`
the domains truncated after `r` steps retain no bond. -/
theorem notMem_retainedBonds_truncatedDomains (hΩ : IsDomainSequence L N K M ϱ Ω) {r : ℕ}
    (i : Fin (K + 1)) (h : r < K - i) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    b ∉ retainedBonds L N K (LargeField.truncatedDomains Ω r) i := by
  have hi : (i : ℕ) ≤ K := Nat.lt_succ_iff.1 i.2
  have hS : ∀ s, s ∉ levelSites L N K (LargeField.truncatedDomains Ω r) i := fun s hs ↦ by
    obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi s
    rw [(LargeField.isDomainSequence_truncatedDomains hΩ r).towerIndex_mem_levelSites_iff hi]
      at hs
    simp only [LargeField.truncatedDomains, show ¬ K - i ≤ r by omega, ↓reduceIte,
      notMem_empty, false_and] at hs
  intro hb
  rcases (mem_retainedBonds.1 hb).1 with h₁ | h₁
  exacts [hS _ h₁, hS _ h₁]

/-- **The retained bonds of a level below the truncation do not depend on it**: at the level `i`
with `K - i < r` and `K - i < r'`, the domains truncated after `r` and after `r'` steps retain the
same bonds. -/
theorem retainedBonds_truncatedDomains_eq (hΩ : IsDomainSequence L N K M ϱ Ω) {r r' : ℕ}
    (i : Fin (K + 1)) (h : K - i < r) (h' : K - i < r') :
    retainedBonds L N K (LargeField.truncatedDomains Ω r) i =
      retainedBonds L N K (LargeField.truncatedDomains Ω r') i := by
  have hi : (i : ℕ) ≤ K := Nat.lt_succ_iff.1 i.2
  have hS : levelSites L N K (LargeField.truncatedDomains Ω r) i =
      levelSites L N K (LargeField.truncatedDomains Ω r') i := by
    ext s
    obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi s
    rw [(LargeField.isDomainSequence_truncatedDomains hΩ r).towerIndex_mem_levelSites_iff hi,
      (LargeField.isDomainSequence_truncatedDomains hΩ r').towerIndex_mem_levelSites_iff hi,
      LargeField.truncatedDomains_of_le h.le, LargeField.truncatedDomains_of_le h'.le,
      LargeField.truncatedDomains_of_le h, LargeField.truncatedDomains_of_le h']
  have hI : levelInnerSites L N K (LargeField.truncatedDomains Ω r) i =
      levelInnerSites L N K (LargeField.truncatedDomains Ω r') i := by
    ext s
    obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi s
    rw [(LargeField.isDomainSequence_truncatedDomains hΩ r).towerIndex_mem_levelInnerSites_iff
      hi, (LargeField.isDomainSequence_truncatedDomains hΩ r').towerIndex_mem_levelInnerSites_iff
      hi, LargeField.truncatedDomains_of_le h, LargeField.truncatedDomains_of_le h']
  ext b
  rw [mem_retainedBonds, mem_retainedBonds, hS, hI]

omit [Fintype ι] in
/-- **The blocks of the corners of a fine plaquette are corners of the coarse plaquette of its
block.** -/
theorem torusBlockIndex_mem_corners {M' : ℕ} [NeZero M']
    (p : LatticePlaquette (ι → ZMod (L * M')) ι) {q : ι → ZMod (L * M')}
    (hq : q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M')))) :
    torusBlockIndex L M' q ∈ ({torusBlockIndex L M' p.site,
      torusBlockIndex L M' p.site + Pi.single p.dir1 1,
      torusBlockIndex L M' p.site + Pi.single p.dir2 1,
      torusBlockIndex L M' p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod M')) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [torusBlockIndex_add_single]
    split_ifs <;> simp
  · rw [torusBlockIndex_add_single]
    split_ifs <;> simp
  · rw [torusBlockIndex_add_single, torusBlockIndex_add_single]
    split_ifs <;> simp

/-- **The corners of a plaquette are within `2` of its site.** -/
theorem torusDist_le_two_of_mem_corners {M' : ℕ} [NeZero M'] (z : ι → ZMod M') (μ ν : ι)
    {c : ι → ZMod M'} (hc : c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod M'))) : torusDist c z ≤ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  have h1 : ∀ x : ι → ZMod M', ∀ κ, torusDist (x + Pi.single κ 1) x ≤ 1 := fun x κ ↦ by
    rw [torusDist_comm]
    exact torusDist_add_single_le x κ
  rcases hc with rfl | rfl | rfl | rfl
  · rw [torusDist_self]
    norm_num
  · linarith [h1 z μ]
  · linarith [h1 z ν]
  · linarith [torusDist_triangle (z + Pi.single μ 1 + Pi.single ν 1) (z + Pi.single μ 1) z,
      h1 (z + Pi.single μ 1) ν, h1 z μ]

/-- **The sites of a level in a domain whose cubes are no finer than its blocks.** -/
theorem IsDomainSequence.towerIndex_mem_image_iff (hΩ : IsDomainSequence L N K M ϱ Ω) {i j : ℕ}
    (hi : i ≤ K) (hj : K - i ≤ j) (hjK : j ≤ K) (y : ι → ZMod (towerSize L N K)) :
    towerIndex L N K i y ∈ (Ω j).image (towerIndex L N K i) ↔ y ∈ Ω j := by
  rw [mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hΩ.mem_of_towerIndex_eq hi hj hjK hxy hx, fun h ↦ ⟨y, h, rfl⟩⟩

/-- **Sites within `4` blocks of `Ω_{r+1}` lie in `Ω_r`** on the level `a = K - r - 1`, for
`L (d + 4) ≤ ϱ` (rs31 (4.3)). -/
theorem IsDomainSequence.mem_of_torusDist_towerIndex_le_four (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {a r : ℕ} (har : a + r + 1 = K)
    {x y : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω (r + 1))
    (hd : torusDist (towerIndex L N K a y) (towerIndex L N K a x) ≤ 4) : y ∈ Ω r := by
  refine hΩ.mem_of_torusDist_towerIndex_le (by omega) (by omega) hx hd ?_
  rw [show K - a = r + 1 by omega, pow_succ]
  have h0 : (0 : ℝ) ≤ (L : ℝ) ^ r := by positivity
  calc (L : ℝ) ^ r * L * (4 + Fintype.card ι) = (L : ℝ) ^ r * (L * (Fintype.card ι + 4)) := by
        ring
    _ ≤ (L : ℝ) ^ r * ϱ := mul_le_mul_of_nonneg_left hϱ h0
    _ = ϱ * (L : ℝ) ^ r := mul_comm _ _

/-- **Sites within `4` blocks of `Ω_{r+2}` lie in `Ω_{r+1}`** on the level `a = K - r - 1`, for
`L (d + 4) ≤ ϱ` (rs31 (4.4)). -/
theorem IsDomainSequence.mem_of_torusDist_towerIndex_le_four' (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {a r : ℕ} (har : a + r + 1 = K) (hr : r + 2 ≤ K)
    {x y : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω (r + 1 + 1))
    (hd : torusDist (towerIndex L N K a y) (towerIndex L N K a x) ≤ 4) : y ∈ Ω (r + 1) := by
  refine hΩ.mem_of_torusDist_towerIndex_le (by omega) (by omega) hx hd ?_
  rw [show K - a = r + 1 by omega]
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have h0 : (0 : ℝ) ≤ (L : ℝ) ^ (r + 1) := by positivity
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (L : ℝ) ^ (r + 1) * (4 + Fintype.card ι) = (4 + Fintype.card ι) * (L : ℝ) ^ (r + 1) := by
        ring
    _ ≤ (L * (Fintype.card ι + 4)) * (L : ℝ) ^ (r + 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) h0
    _ ≤ ϱ * (L : ℝ) ^ (r + 1) := mul_le_mul_of_nonneg_right hϱ h0

end Geometry

/-! ### The local interface extension on tori of every side -/

namespace LargeField

section Local

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}
  [NeZero L] [NeZero M]

/-- **The local exact interface extension on tori of every side** (rs31 §§4.3, 4.5): the
conclusion of `exists_interfaceExtension_local` holds also on a coarse torus with fewer than two
blocks in some direction when the domain is empty (the interface field is `U`) or the whole torus
(the field of `exists_torusSpecialUnitaryBlockAverageMap_eq`). On a domain sequence a coarse
torus of side `1` carries only these domains
(`IsDomainSequence.eq_empty_or_eq_univ_of_towerSize_eq_one`). -/
theorem exists_interfaceExtension_local_of_eq_empty_or_eq_univ_or_two_le {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (Ω : Finset (ι → ZMod M)) (hΩ : Ω = ∅ ∨ Ω = univ ∨ 2 ≤ M)
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    ∃ V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω U V₀) =
        interfaceCoarseField L M Ω U V ∧
      ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ δ : ℝ, 0 ≤ δ → (∀ p' : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ q ∈ ({p'.site, p'.site + Pi.single p'.dir1 1, p'.site + Pi.single p'.dir2 1,
            p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1} : Set (ι → ZMod (L * M))),
              torusBlockIndex L M q ∉ Ω ∧ torusBlockIndex L M q ∈ torusBlockIndex L M ''
                ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
                  p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
                    Set (ι → ZMod (L * M)))) →
            ‖((plaquetteHolonomy (Pi.single · 1) U p' : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ δ) →
          ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            4 * ((1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) +
            ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V)
              ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖) ∧
        ((∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
            p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
              torusBlockIndex L M q ∈ Ω) →
          ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V)
              ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖) := by
  have hK : (1 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by
    have hL := NeZero.pos L
    refine one_le_pow₀ ?_
    exact_mod_cast (by nlinarith : 1 ≤ 2 * (Fintype.card ι + 1) * L)
  have hloss : ∀ δ : ℝ, 0 ≤ δ →
      δ ≤ 4 * ((1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) := by
    intro δ hδ
    have h1 : δ ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ :=
      le_mul_of_one_le_left hδ hK
    have h2 : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ ≤
        (1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) :=
      le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_pos])
    have h3 : (0 : ℝ) ≤ (1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
      positivity
    linarith
  rcases hΩ with rfl | rfl | hM
  · have hIF : interfaceField L M ∅ U 1 = U := funext fun l ↦ by simp [interfaceField]
    refine ⟨1, ?_, fun p ↦ ⟨fun δ hδ hU ↦ ?_, fun hin ↦ ?_⟩⟩
    · rw [hIF]
      funext c
      simp [interfaceCoarseField]
    · rw [hIF]
      have h := hU p fun q hq ↦ ⟨notMem_empty _, ⟨q, hq, rfl⟩⟩
      have := hloss δ hδ
      linarith [norm_nonneg (((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M ∅ U V)
        ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)]
    · exact absurd (hin _ (Set.mem_insert _ _)) (notMem_empty _)
  · obtain ⟨W, hW, hWp⟩ := exists_torusSpecialUnitaryBlockAverageMap_eq (L := L) V
    have hIF : interfaceField L M univ U W = W := funext fun l ↦ by simp [interfaceField]
    have hY : interfaceCoarseField L M univ U V = V := funext fun c ↦ by
      simp [interfaceCoarseField]
    have hle : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ‖((plaquetteHolonomy (Pi.single · 1) V
            ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
      intro p
      rcases hWp p with h | h <;> rw [h]
      simp
    refine ⟨W, by rw [hIF, hY, hW], fun p ↦ ⟨fun δ hδ _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · rw [hIF, hY]
      have h0 : (0 : ℝ) ≤ 4 * ((1 + Real.pi) *
          (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) := by positivity
      linarith [hle p]
    · rw [hIF, hY]
      exact hle p
  · exact exists_interfaceExtension_local hM ho ho' Ω U V

end Local

/-! ### The mixed links of the truncated domains -/

section Mixed

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The mixed link reads the retained bonds, the data on the bond and the data of the next level
on its read cone.** -/
theorem mixedLink_congr {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Φ : MixedField ι n L N K Ω} {Φ' : MixedField ι n L N K Ω'} {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hR : b ∈ retainedBonds L N K Ω i ↔ b ∈ retainedBonds L N K Ω' i)
    (hE : extendRetained Ω Φ i b = extendRetained Ω' Φ' i b)
    (hF : ∀ hi : (i : ℕ) + 1 ≤ K, ∀ l ∈ blockAverageReadLinks L (towerSize L N i) b,
      extendRetained Ω Φ ⟨i + 1, by omega⟩ l = extendRetained Ω' Φ' ⟨i + 1, by omega⟩ l) :
    mixedLink Ω Φ i b = mixedLink Ω' Φ' i b := by
  unfold mixedLink
  by_cases h : b ∈ retainedBonds L N K Ω i
  · rw [dite_eq_left h, dite_eq_left (hR.1 h)]
    simpa only [extendRetained, dite_eq_left h, dite_eq_left (hR.1 h)] using hE
  · rw [dite_eq_right h, dite_eq_right fun h' ↦ h (hR.2 h')]
    split_ifs with hi
    · exact torusSpecialUnitaryBlockAverageMap_apply_congr (hF hi)
    · rfl

/-- **The coarsest mixed links of the domains truncated after `r` steps are the coarse field of
the interface** (CMP 102b (1985) (7)): on the level `a = K - r < K` they are the data on the bonds
touching `Ω_r` and the averages of the data of the next level elsewhere. -/
theorem mixedLink_truncatedDomains_self_eq_interfaceCoarseField
    (hΩ : IsDomainSequence L N K M ϱ Ω) {a r : ℕ} (har : a + r = K) (ha : a + 1 ≤ K)
    (Ψ : MixedField ι n L N K (truncatedDomains Ω r)) :
    mixedLink (truncatedDomains Ω r) Ψ ⟨a, by omega⟩ =
      interfaceCoarseField L (towerSize L N a) ((Ω r).image (towerIndex L N K a))
        (extendRetained (truncatedDomains Ω r) Ψ ⟨a + 1, by omega⟩)
        (extendRetained (truncatedDomains Ω r) Ψ ⟨a, by omega⟩) := by
  funext c
  have hmem := mem_retainedBonds_truncatedDomains_self_iff hΩ har (b := c)
  simp only [mixedLink, interfaceCoarseField]
  split_ifs with h₁ h₂ h₂
  · simp only [extendRetained, dite_eq_left h₁]
  · exact absurd (hmem.1 h₁) h₂
  · exact absurd (hmem.2 h₂) h₁
  · rfl

omit [NeZero L] [NeZero N] in
/-- **The plaquettes of `Λ_{K-i}` read the truncation only through `Ω_{K-i}`, `Ω_{K-i+1}`.** -/
theorem isMixedPlaquette_truncatedDomains_iff {r r' : ℕ} {i : Fin (K + 1)} (h : K - i + 1 ≤ r)
    (h' : K - i + 1 ≤ r') (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    IsMixedPlaquette (truncatedDomains Ω r) i p ↔ IsMixedPlaquette (truncatedDomains Ω r') i p := by
  simp only [IsMixedPlaquette, truncatedDomains_of_le (show K - i ≤ r by omega),
    truncatedDomains_of_le (show K - i ≤ r' by omega), truncatedDomains_of_le h,
    truncatedDomains_of_le h']

end Mixed

/-! ### One descending step of the prepared tower -/

section Step

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **One descending step of the prepared data tower** (Codex rs31 §§4.3–4.4, the corrected
CMP 102b (1985) (11)). Let `a + r + 1 = K`, so that the data `Ψ` of depth `r + 1` live down to the
level `a` and the data of depth `r` down to the level `a + 1`, and let `L (d + 4) ≤ ϱ`. If `Ψ`
agree with data `Φ` of depth `k ≥ r + 1` with (7) at `ε₁` on every level below `a` and on the bonds
of the level `a` retained by `Φ`, and `Ψ` have (7) at `C ε₁`, `C = 1 + 4 (1 + π) (2 (d + 1) L)²`,
then there are data `Ψ'` of depth `r` with (7) at `C ε₁` which agree with `Φ` on every level below
`a + 1` and on the bonds of the level `a + 1` retained by `Φ`, such that every finest field with
the data `Ψ'` has the data `Ψ`. On the level `a + 1` the new data are the interface field of
`exists_interfaceExtension_local_of_eq_empty_or_eq_univ_or_two_le` for the blocks of `Ω_{r+1}`.
The constant does not grow (rs31 (4.5)): a new plaquette meeting `Ω_{r+1}` is within the loss of
an original crossing coarse plaquette, or no farther from `1` than a coarse plaquette of `Ψ`. -/
theorem exists_preparedStep (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {a r k : ℕ} (har : a + r + 1 = K)
    (hrk : r + 1 ≤ k) (hk : k ≤ K) {ε₁ : ℝ} (Φ : MixedField ι n L N K (truncatedDomains Ω k))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ)
    (Ψ : MixedField ι n L N K (truncatedDomains Ω (r + 1)))
    (hΨ : MixedCurvatureSmall (truncatedDomains Ω (r + 1))
      ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) Ψ)
    (hfine : ∀ i : Fin (K + 1), a < i → extendRetained (truncatedDomains Ω (r + 1)) Ψ i =
      extendRetained (truncatedDomains Ω k) Φ i)
    (hcoarse : ∀ b : LatticeLink (ι → ZMod (towerSize L N a)) ι,
      b ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a, by omega⟩ →
      extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a, by omega⟩ b =
        extendRetained (truncatedDomains Ω k) Φ ⟨a, by omega⟩ b) :
    ∃ Ψ' : MixedField ι n L N K (truncatedDomains Ω r),
      MixedCurvatureSmall (truncatedDomains Ω r)
        ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) Ψ' ∧
      (∀ i : Fin (K + 1), a + 1 < i → extendRetained (truncatedDomains Ω r) Ψ' i =
        extendRetained (truncatedDomains Ω k) Φ i) ∧
      (∀ b : LatticeLink (ι → ZMod (towerSize L N (a + 1))) ι,
        b ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a + 1, by omega⟩ →
        extendRetained (truncatedDomains Ω r) Ψ' ⟨a + 1, by omega⟩ b =
          extendRetained (truncatedDomains Ω k) Φ ⟨a + 1, by omega⟩ b) ∧
      ∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω r) U = Ψ' →
        mixedData (truncatedDomains Ω (r + 1)) U = Ψ := by
  have ha1 : a + 1 ≤ K := by omega
  have ha0 : a < K + 1 := by omega
  have ha1' : a + 1 < K + 1 := by omega
  have hcongr : ∀ {T : ℕ} {F F' : LatticeLink (ι → ZMod T) ι → Matrix.specialUnitaryGroup n ℂ}
      {p : LatticePlaquette (ι → ZMod T) ι}, (∀ l ∈ p.links (Pi.single · 1), F l = F' l) →
      plaquetteHolonomy (Pi.single · 1) F p = plaquetteHolonomy (Pi.single · 1) F' p := by
    intro T F F' p h
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links]),
      h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links])]
  have hnear : ∀ (p : LatticePlaquette (ι → ZMod (L * towerSize L N a)) ι) (q q' : _),
      q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * towerSize L N a))) →
      q' ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * towerSize L N a))) →
      torusDist (torusBlockIndex L (towerSize L N a) q)
        (torusBlockIndex L (towerSize L N a) q') ≤ 4 := by
    intro p q q' hq hq'
    have h1 := torusDist_le_two_of_mem_corners _ _ _ (torusBlockIndex_mem_corners p hq)
    have h2 := torusDist_le_two_of_mem_corners _ _ _ (torusBlockIndex_mem_corners p hq')
    rw [torusDist_comm] at h2
    linarith [torusDist_triangle (torusBlockIndex L (towerSize L N a) q)
      (torusBlockIndex L (towerSize L N a) p.site) (torusBlockIndex L (towerSize L N a) q')]
  obtain ⟨S, hSdef⟩ : ∃ S, S = (Ω (r + 1)).image (towerIndex L N K a) := ⟨_, rfl⟩
  have hy : ∀ f : ι → ZMod (towerSize L N (a + 1)), ∃ y, towerIndex L N K (a + 1) y = f :=
    fun f ↦ exists_towerIndex_eq ha1 f
  have hS : ∀ y, torusBlockIndex L (towerSize L N a) (towerIndex L N K (a + 1) y) ∈ S ↔
      y ∈ Ω (r + 1) := fun y ↦ by
    rw [hSdef, torusBlockIndex_towerIndex_succ ha1]
    exact hΩ.towerIndex_mem_image_iff (by omega) (by omega) (by omega) y
  have hR : ∀ y, towerIndex L N K (a + 1) y ∈ (Ω r).image (towerIndex L N K (a + 1)) ↔
      y ∈ Ω r := fun y ↦ hΩ.towerIndex_mem_image_iff ha1 (by omega) (by omega) y
  have hΩk := isDomainSequence_truncatedDomains hΩ k
  have hΛ : ∀ y, towerIndex L N K (a + 1) y ∈ levelSites L N K (truncatedDomains Ω k) (a + 1) ↔
      y ∈ Ω r ∧ y ∉ Ω (r + 1) := fun y ↦ by
    rw [hΩk.towerIndex_mem_levelSites_iff ha1, show K - (a + 1) = r by omega,
      truncatedDomains_of_le (by omega), truncatedDomains_of_le hrk]
    simp
  have hI : ∀ y, towerIndex L N K (a + 1) y ∈
      levelInnerSites L N K (truncatedDomains Ω k) (a + 1) ↔ y ∈ Ω (r + 1) := fun y ↦ by
    rw [hΩk.towerIndex_mem_levelInnerSites_iff ha1, show K - (a + 1) = r by omega,
      truncatedDomains_of_le hrk]
    simp
  have hsite : ∀ (f : ι → ZMod (towerSize L N (a + 1))) (y : ι → ZMod (towerSize L N K)),
      towerIndex L N K (a + 1) y = f →
      (f ∈ levelSites L N K (truncatedDomains Ω k) (a + 1) ↔ y ∈ Ω r ∧ y ∉ Ω (r + 1)) ∧
      (f ∈ levelInnerSites L N K (truncatedDomains Ω k) (a + 1) ↔ y ∈ Ω (r + 1)) ∧
      (f ∈ (Ω r).image (towerIndex L N K (a + 1)) ↔ y ∈ Ω r) ∧
      (torusBlockIndex L (towerSize L N a) f ∈ S ↔ y ∈ Ω (r + 1)) := by
    rintro f y rfl
    exact ⟨hΛ y, hI y, hR y, hS y⟩
  -- the blocks of `Ω_{r+1}` on the level `a`: empty, full, or at least two blocks per direction
  have htri : S = ∅ ∨ S = univ ∨ 2 ≤ towerSize L N a := by
    by_cases h2 : 2 ≤ towerSize L N a
    · exact Or.inr (Or.inr h2)
    have h1 : towerSize L N (K - (r + 1)) = 1 := by
      rw [show K - (r + 1) = a by omega]
      have := NeZero.pos (towerSize L N a)
      omega
    rcases hΩ.eq_empty_or_eq_univ_of_towerSize_eq_one (by omega) h1 with h | h
    · exact Or.inl (by rw [hSdef, h, image_empty])
    · refine Or.inr (Or.inl (eq_univ_of_forall fun s ↦ ?_))
      obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (by omega : a ≤ K) s
      rw [hSdef, h]
      exact mem_image_of_mem _ (mem_univ x)
  obtain ⟨V₀, hV₀avg, hV₀⟩ := exists_interfaceExtension_local_of_eq_empty_or_eq_univ_or_two_le
    (L := L) (nodup_toList (univ : Finset ι)) (fun μ ↦ mem_toList.2 (mem_univ μ)) S htri
    (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩)
    (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩)
  obtain ⟨G, hG⟩ : ∃ G : LevelField ι n L N (a + 1), G = interfaceField L (towerSize L N a) S
      (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩) V₀ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (i : Fin (K + 1)) → LevelField ι n L N i, W = Function.update
      (extendRetained (truncatedDomains Ω (r + 1)) Ψ) ⟨a + 1, ha1'⟩ G := ⟨_, rfl⟩
  have hW1 : W ⟨a + 1, ha1'⟩ = G := by rw [hW]; exact Function.update_self _ _ _
  have hW2 : ∀ i, i ≠ ⟨a + 1, ha1'⟩ → W i = extendRetained (truncatedDomains Ω (r + 1)) Ψ i :=
    fun i h ↦ by rw [hW]; exact Function.update_of_ne h _ _
  have hE' : ∀ i l, extendRetained (truncatedDomains Ω r) (fun i b ↦ W i b.1) i l =
      if l ∈ retainedBonds L N K (truncatedDomains Ω r) i then W i l else 1 := fun i l ↦ by
    simp only [extendRetained, dite_eq_ite]
  -- the interface field off the blocks of `Ω_{r+1}` is the data `Ψ` of the level `a + 1`
  have hGU : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N a)) ι,
      torusBlockIndex L (towerSize L N a) l.site ∉ S →
      torusBlockIndex L (towerSize L N a) (l.site + Pi.single l.dir 1) ∉ S →
      G l = extendRetained (truncatedDomains Ω k) Φ ⟨a + 1, ha1'⟩ l := by
    intro l h₁ h₂
    rw [hG]
    exact (ite_eq_right (not_or.2 ⟨h₁, h₂⟩)).trans
      (congrFun (hfine ⟨a + 1, ha1'⟩ (show a < a + 1 by omega)) l)
  -- a bond of the level `a + 1` retained by `Φ` is retained after `r` steps, off `Ω_{r+1}`
  have hFL : ∀ l : LatticeLink (ι → ZMod (towerSize L N (a + 1))) ι,
      l ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ →
      l ∈ retainedBonds L N K (truncatedDomains Ω r) ⟨a + 1, ha1'⟩ ∧
      torusBlockIndex L (towerSize L N a) l.site ∉ S ∧
      torusBlockIndex L (towerSize L N a) (l.site + Pi.single l.dir 1) ∉ S := by
    intro l hl
    obtain ⟨y₁, hy₁⟩ := hy l.site
    obtain ⟨y₂, hy₂⟩ := hy (l.site + Pi.single l.dir 1)
    obtain ⟨Λ₁, I₁, R₁, S₁⟩ := hsite _ _ hy₁
    obtain ⟨Λ₂, I₂, R₂, S₂⟩ := hsite _ _ hy₂
    obtain ⟨hΛ', hI₁', hI₂'⟩ := mem_retainedBonds.1 hl
    have n₁ : y₁ ∉ Ω (r + 1) := fun h ↦ hI₁' (I₁.2 h)
    have n₂ : y₂ ∉ Ω (r + 1) := fun h ↦ hI₂' (I₂.2 h)
    refine ⟨(mem_retainedBonds_truncatedDomains_self_iff hΩ (a := a + 1) (r := r)
      (by omega)).2 ?_, fun h ↦ n₁ (S₁.1 h), fun h ↦ n₂ (S₂.1 h)⟩
    rcases hΛ' with h | h
    · exact Or.inl (R₁.2 (Λ₁.1 h).1)
    · exact Or.inr (R₂.2 (Λ₂.1 h).1)
  have hL1 : ∀ i : Fin (K + 1), a + 1 < i →
      extendRetained (truncatedDomains Ω r) (fun i b ↦ W i b.1) i =
        extendRetained (truncatedDomains Ω k) Φ i := by
    intro i hi
    have hne : i ≠ ⟨a + 1, ha1'⟩ := fun h ↦ by rw [h] at hi; exact lt_irrefl _ hi
    have hRe := retainedBonds_truncatedDomains_eq hΩ (r := r) (r' := r + 1) i (by omega)
      (by omega)
    funext l
    rw [hE', hW2 i hne, ← hfine i (by omega)]
    by_cases h : l ∈ retainedBonds L N K (truncatedDomains Ω r) i
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp only [extendRetained, dite_eq_right (show l ∉ retainedBonds L N K
        (truncatedDomains Ω (r + 1)) i by rwa [← hRe])]
  have hL2 : ∀ b : LatticeLink (ι → ZMod (towerSize L N (a + 1))) ι,
      b ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ →
      extendRetained (truncatedDomains Ω r) (fun i b ↦ W i b.1) ⟨a + 1, ha1'⟩ b =
        extendRetained (truncatedDomains Ω k) Φ ⟨a + 1, ha1'⟩ b := by
    intro b hb
    obtain ⟨h₁, h₂, h₃⟩ := hFL b hb
    rw [hE', ite_eq_left h₁, hW1, hGU b h₂ h₃]
  have hC1 : ∀ x : ℝ, 0 ≤ x → x < ε₁ →
      x < (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ := by
    intro x hx0 hx
    have h0 : 0 ≤ 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁ :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hY : interfaceCoarseField L (towerSize L N a) S
      (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩)
      (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩) =
        mixedLink (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩ := by
    rw [hSdef]
    exact (mixedLink_truncatedDomains_self_eq_interfaceCoarseField hΩ (by omega) ha1 Ψ).symm
  refine ⟨fun i b ↦ W i b.1, fun i p hp ↦ ?_, hL1, hL2, fun Uf hUf ↦ ?_⟩
  · rcases lt_trichotomy (i : ℕ) (a + 1) with hi | hi | hi
    · exfalso
      have h := hp.1
      simp only [truncatedDomains, show ¬ K - (i : ℕ) ≤ r by omega, ↓reduceIte, image_empty,
        notMem_empty, or_self] at h
    · obtain rfl : i = ⟨a + 1, ha1'⟩ := Fin.ext hi
      by_cases hcS : ∃ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
            Set (ι → ZMod (towerSize L N (a + 1)))), torusBlockIndex L (towerSize L N a) q ∈ S
      · obtain ⟨q₀, hq₀, hq₀S⟩ := hcS
        obtain ⟨x₀, hx₀, hx₀q⟩ := mem_image.1 (hSdef ▸ hq₀S)
        -- the sites whose blocks are within `4` of the block of `q₀` lie in `Ω_r`
        have hin : ∀ f : ι → ZMod (towerSize L N (a + 1)),
            torusDist (torusBlockIndex L (towerSize L N a) f)
              (torusBlockIndex L (towerSize L N a) q₀) ≤ 4 →
            f ∈ (Ω r).image (towerIndex L N K (a + 1)) := by
          intro f hf
          obtain ⟨y, rfl⟩ := hy f
          rw [hR]
          refine hΩ.mem_of_torusDist_towerIndex_le_four hϱ har hx₀ ?_
          rwa [hx₀q, ← torusBlockIndex_towerIndex_succ ha1 y]
        have hm : mixedHolonomy (truncatedDomains Ω r) (fun i b ↦ W i b.1) ⟨a + 1, ha1'⟩ p =
            plaquetteHolonomy (Pi.single · 1) G p := hcongr fun l hl ↦ by
          have hl' : l ∈ retainedBonds L N K (truncatedDomains Ω r) ⟨a + 1, ha1'⟩ :=
            (mem_retainedBonds_truncatedDomains_self_iff hΩ (by omega)).2
              (Or.inl (hin _ (hnear p _ _ (endpoints_mem_corners hl).1 hq₀)))
          simp only [mixedLink, dite_eq_left hl', hW1]
        have hq₀P := torusBlockIndex_mem_corners (M' := towerSize L N a) p hq₀
        have hcorner : ∀ X : Finset (ι → ZMod (towerSize L N a)),
            torusBlockIndex L (towerSize L N a) q₀ ∈ X →
            torusBlockIndex L (towerSize L N a) p.site ∈ X ∨
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1 ∈ X ∨
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir2 1 ∈ X ∨
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1 +
                Pi.single p.dir2 1 ∈ X := by
          intro X hX
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₀P
          rcases hq₀P with h | h | h | h <;> rw [h] at hX <;> simp [hX]
        have hPΨ : IsMixedPlaquette (truncatedDomains Ω (r + 1)) ⟨a, ha0⟩
            ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
          refine ⟨?_, Or.inr ?_⟩
          · simp only [Fin.val_mk, show K - a = r + 1 by omega,
              truncatedDomains_of_le (le_refl (r + 1)), ← hSdef]
            exact hcorner S hq₀S
          · simp only [Fin.val_mk, show K - a + 1 = r + 1 + 1 by omega, truncatedDomains,
              show ¬ r + 1 + 1 ≤ r + 1 by omega, ↓reduceIte, image_empty, notMem_empty,
              not_false_eq_true, and_self]
        have hΨP := hΨ ⟨a, ha0⟩ _ hPΨ
        have hYP : plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L (towerSize L N a) S
            (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩)
            (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩))
            ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ =
            mixedHolonomy (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩
              ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
          rw [hY]
          rfl
        by_cases hall : ∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
            p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
              Set (ι → ZMod (towerSize L N (a + 1)))), torusBlockIndex L (towerSize L N a) q ∈ S
        · have h := (hV₀ p).2 hall
          rw [← hG, hYP] at h
          rw [hm]
          exact h.trans_lt hΨP
        · push Not at hall
          obtain ⟨q₁, hq₁, hq₁S⟩ := hall
          -- the corners of the coarse plaquette have no site in `Ω_{r+2}` (rs31 (4.4))
          have hP2 : ∀ c ∈ ({torusBlockIndex L (towerSize L N a) p.site,
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1,
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir2 1,
              torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1 +
                Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N a))),
              ∀ x, towerIndex L N K a x = c → x ∉ truncatedDomains Ω k (r + 1 + 1) := by
            intro c hc x hxc hx
            have hr2 : r + 1 + 1 ≤ k := by
              by_contra h
              simp [truncatedDomains, h] at hx
            rw [truncatedDomains_of_le hr2] at hx
            obtain ⟨y₁, hy₁⟩ := hy q₁
            refine hq₁S (hy₁ ▸ (hS y₁).2
              (hΩ.mem_of_torusDist_towerIndex_le_four' hϱ har (by omega) hx ?_))
            have h1 := torusDist_le_two_of_mem_corners _ _ _
              (torusBlockIndex_mem_corners (M' := towerSize L N a) p hq₁)
            have h2 := torusDist_le_two_of_mem_corners _ _ _ hc
            rw [torusDist_comm] at h2
            rw [hxc, ← torusBlockIndex_towerIndex_succ ha1 y₁, hy₁]
            linarith [torusDist_triangle (torusBlockIndex L (towerSize L N a) q₁)
              (torusBlockIndex L (towerSize L N a) p.site) c]
          have hPk : IsMixedPlaquette (truncatedDomains Ω k) ⟨a, ha0⟩
              ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
            refine ⟨?_, Or.inr ?_⟩
            · simp only [Fin.val_mk, show K - a = r + 1 by omega, truncatedDomains_of_le hrk,
                ← hSdef]
              exact hcorner S hq₀S
            · simp only [Fin.val_mk, show K - a + 1 = r + 1 + 1 by omega]
              have hn : ∀ c ∈ ({torusBlockIndex L (towerSize L N a) p.site,
                  torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1,
                  torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir2 1,
                  torusBlockIndex L (towerSize L N a) p.site + Pi.single p.dir1 1 +
                    Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N a))),
                  c ∉ (truncatedDomains Ω k (r + 1 + 1)).image (towerIndex L N K a) :=
                fun c hc h ↦ by
                  obtain ⟨x, hx, hxc⟩ := mem_image.1 h
                  exact hP2 c hc x hxc hx
              exact ⟨hn _ (Set.mem_insert _ _),
                hn _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
                hn _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
                hn _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ rfl)))⟩
          have hSa : ∀ x, towerIndex L N K a x ∈ S ↔ x ∈ Ω (r + 1) := fun x ↦ by
            rw [hSdef]
            exact hΩ.towerIndex_mem_image_iff (by omega) (by omega) (by omega) x
          have hcsite : ∀ (c : ι → ZMod (towerSize L N a)) (x : ι → ZMod (towerSize L N K)),
              towerIndex L N K a x = c → x ∉ truncatedDomains Ω k (r + 1 + 1) →
              (c ∈ levelSites L N K (truncatedDomains Ω k) a ↔ c ∈ S) ∧
                c ∉ levelInnerSites L N K (truncatedDomains Ω k) a := by
            rintro c x rfl hx
            rw [hΩk.towerIndex_mem_levelSites_iff (by omega),
              hΩk.towerIndex_mem_levelInnerSites_iff (by omega), show K - a = r + 1 by omega,
              truncatedDomains_of_le hrk, hSa]
            exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ hx⟩⟩, fun h ↦ hx h.2⟩
          have hmP : mixedHolonomy (truncatedDomains Ω (r + 1)) Ψ ⟨a, ha0⟩
              ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ =
              mixedHolonomy (truncatedDomains Ω k) Φ ⟨a, ha0⟩
                ⟨torusBlockIndex L (towerSize L N a) p.site, p.dir1, p.dir2,
                  p.dir1_lt_dir2⟩ := hcongr fun c hc ↦ by
            obtain ⟨hs, ht⟩ := endpoints_mem_corners hc
            obtain ⟨x₁, hx₁⟩ := exists_towerIndex_eq (L := L) (N := N) (by omega : a ≤ K) c.site
            obtain ⟨x₂, hx₂⟩ := exists_towerIndex_eq (L := L) (N := N) (by omega : a ≤ K)
              (c.site + Pi.single c.dir 1)
            have hn₁ := hP2 _ hs x₁ hx₁
            have hn₂ := hP2 _ ht x₂ hx₂
            obtain ⟨Λ₁, I₁⟩ := hcsite _ x₁ hx₁ hn₁
            obtain ⟨Λ₂, I₂⟩ := hcsite _ x₂ hx₂ hn₂
            have hRc : c ∈ retainedBonds L N K (truncatedDomains Ω (r + 1)) ⟨a, ha0⟩ ↔
                c ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a, ha0⟩ := by
              refine (mem_retainedBonds_truncatedDomains_self_iff hΩ (a := a) (r := r + 1)
                (by omega)).trans (Iff.trans ?_ mem_retainedBonds.symm)
              rw [← hSdef]
              constructor
              · rintro (h | h)
                · exact ⟨Or.inl (Λ₁.2 h), I₁, I₂⟩
                · exact ⟨Or.inr (Λ₂.2 h), I₁, I₂⟩
              · rintro ⟨h | h, -, -⟩
                · exact Or.inl (Λ₁.1 h)
                · exact Or.inr (Λ₂.1 h)
            refine mixedLink_congr hRc ?_ fun hi l _ ↦
              congrFun (hfine ⟨a + 1, ha1'⟩ (show a < a + 1 by omega)) l
            by_cases h : c ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a, ha0⟩
            · exact hcoarse c h
            · simp only [extendRetained, dite_eq_right h, dite_eq_right fun h' ↦ h (hRc.1 h')]
          have hEb := hΦ ⟨a, ha0⟩ _ hPk
          rw [← hmP, ← hYP] at hEb
          have hε : 0 ≤ ε₁ := (norm_nonneg _).trans hEb.le
          -- the outer plaquettes near `p` are plaquettes of `Λ_r` for `Φ` (rs31 (4.3))
          have hU' : ∀ p' : LatticePlaquette (ι → ZMod (L * towerSize L N a)) ι,
              (∀ q ∈ ({p'.site, p'.site + Pi.single p'.dir1 1, p'.site + Pi.single p'.dir2 1,
                p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1} :
                  Set (ι → ZMod (L * towerSize L N a))),
                torusBlockIndex L (towerSize L N a) q ∉ S ∧
                  torusBlockIndex L (towerSize L N a) q ∈ torusBlockIndex L (towerSize L N a) ''
                    ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
                      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
                        Set (ι → ZMod (L * towerSize L N a)))) →
              ‖((plaquetteHolonomy (Pi.single · 1)
                (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩) p' :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₁ := by
            intro p' hp'
            have hq' : ∀ q ∈ ({p'.site, p'.site + Pi.single p'.dir1 1,
                p'.site + Pi.single p'.dir2 1,
                p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1} : Set (ι → ZMod (L * towerSize L N a))),
                ∃ y, towerIndex L N K (a + 1) y = q ∧ y ∈ Ω r ∧ y ∉ Ω (r + 1) := by
              intro q hq
              obtain ⟨q', hq'p, hqq'⟩ := (hp' q hq).2
              obtain ⟨y, rfl⟩ := hy q
              refine ⟨y, rfl, (hR y).1 (hin _ ?_), fun h ↦ (hp' _ hq).1 ((hS y).2 h)⟩
              rw [← hqq']
              exact hnear p _ _ hq'p hq₀
            have hnot : ∀ q ∈ ({p'.site, p'.site + Pi.single p'.dir1 1,
                p'.site + Pi.single p'.dir2 1,
                p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1} : Set (ι → ZMod (L * towerSize L N a))),
                q ∉ (Ω (r + 1)).image (towerIndex L N K (a + 1)) := fun q hq h ↦ by
              obtain ⟨y, hyq, -, hyr⟩ := hq' q hq
              exact hyr ((hΩ.towerIndex_mem_image_iff ha1 (by omega) (by omega) y).1 (hyq ▸ h))
            have hm' : IsMixedPlaquette (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ p' := by
              refine ⟨?_, Or.inr ?_⟩
              · simp only [Fin.val_mk, show K - (a + 1) = r by omega,
                  truncatedDomains_of_le (show r ≤ k by omega)]
                obtain ⟨y, hyq, hyr, -⟩ := hq' p'.site (Set.mem_insert _ _)
                exact Or.inl (hyq ▸ mem_image_of_mem _ hyr)
              · simp only [Fin.val_mk, show K - (a + 1) + 1 = r + 1 by omega,
                  truncatedDomains_of_le hrk]
                exact ⟨hnot _ (Set.mem_insert _ _),
                  hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
                  hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
                  hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                    (Set.mem_insert_of_mem _ rfl)))⟩
            have hl' : ∀ l ∈ p'.links (Pi.single · 1),
                mixedLink (truncatedDomains Ω k) Φ ⟨a + 1, ha1'⟩ l =
                  extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩ l := by
              intro l hl
              obtain ⟨hs, ht⟩ := endpoints_mem_corners hl
              obtain ⟨y₁, hy₁, hy₁r, hy₁s⟩ := hq' _ hs
              obtain ⟨y₂, hy₂, hy₂r, hy₂s⟩ := hq' _ ht
              have hlR : l ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ :=
                mem_retainedBonds.2 ⟨Or.inl ((hsite _ _ hy₁).1.2 ⟨hy₁r, hy₁s⟩),
                  fun h ↦ hy₁s ((hsite _ _ hy₁).2.1.1 h), fun h ↦ hy₂s ((hsite _ _ hy₂).2.1.1 h)⟩
              rw [hfine ⟨a + 1, ha1'⟩ (show a < a + 1 by omega)]
              unfold extendRetained
              exact (dite_eq_left hlR).trans (dite_eq_left (t := fun h ↦ Φ ⟨a + 1, ha1'⟩ ⟨l, h⟩)
                (e := fun _ ↦ (1 : Matrix.specialUnitaryGroup n ℂ)) hlR).symm
            have h := hΦ ⟨a + 1, ha1'⟩ p' hm'
            rw [show mixedHolonomy (truncatedDomains Ω k) Φ ⟨a + 1, ha1'⟩ p' =
              plaquetteHolonomy (Pi.single · 1)
                (extendRetained (truncatedDomains Ω (r + 1)) Ψ ⟨a + 1, ha1'⟩) p' from
              hcongr hl'] at h
            exact h.le
          have h := (hV₀ p).1 ε₁ hε hU'
          rw [← hG] at h
          rw [hm]
          have halg : (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
              ε₁ = 4 * ((1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁)) +
                ε₁ := by ring
          refine h.trans_lt ?_
          rw [halg]
          exact (add_lt_add_iff_left _).2 hEb
      · push Not at hcS
        have hm : mixedHolonomy (truncatedDomains Ω r) (fun i b ↦ W i b.1) ⟨a + 1, ha1'⟩ p =
            mixedHolonomy (truncatedDomains Ω k) Φ ⟨a + 1, ha1'⟩ p := hcongr fun l hl ↦ by
          obtain ⟨hs, ht⟩ := endpoints_mem_corners hl
          have h₁ := hcS _ hs
          have h₂ := hcS _ ht
          obtain ⟨y₁, hy₁⟩ := hy l.site
          obtain ⟨y₂, hy₂⟩ := hy (l.site + Pi.single l.dir 1)
          obtain ⟨Λ₁, I₁, R₁, S₁⟩ := hsite _ _ hy₁
          obtain ⟨Λ₂, I₂, R₂, S₂⟩ := hsite _ _ hy₂
          have n₁ : y₁ ∉ Ω (r + 1) := fun h ↦ h₁ (S₁.2 h)
          have n₂ : y₂ ∉ Ω (r + 1) := fun h ↦ h₂ (S₂.2 h)
          have hRl : l ∈ retainedBonds L N K (truncatedDomains Ω r) ⟨a + 1, ha1'⟩ ↔
              l ∈ retainedBonds L N K (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ := by
            refine (mem_retainedBonds_truncatedDomains_self_iff hΩ (a := a + 1) (r := r)
              (by omega)).trans (Iff.trans ?_ mem_retainedBonds.symm)
            constructor
            · rintro (h | h)
              · exact ⟨Or.inl (Λ₁.2 ⟨R₁.1 h, n₁⟩), fun h' ↦ n₁ (I₁.1 h'), fun h' ↦ n₂ (I₂.1 h')⟩
              · exact ⟨Or.inr (Λ₂.2 ⟨R₂.1 h, n₂⟩), fun h' ↦ n₁ (I₁.1 h'), fun h' ↦ n₂ (I₂.1 h')⟩
            · rintro ⟨h | h, -, -⟩
              · exact Or.inl (R₁.2 (Λ₁.1 h).1)
              · exact Or.inr (R₂.2 (Λ₂.1 h).1)
          refine mixedLink_congr hRl ?_ fun hi l' _ ↦
            congrFun (hL1 ⟨a + 1 + 1, Nat.lt_succ_of_le hi⟩ (show a + 1 < a + 1 + 1 by omega)) l'
          rw [hE', hW1]
          by_cases h : l ∈ retainedBonds L N K (truncatedDomains Ω r) ⟨a + 1, ha1'⟩
          · rw [ite_eq_left h, hGU l h₁ h₂]
          · rw [ite_eq_right h]
            simp only [extendRetained, dite_eq_right fun h' ↦ h (hRl.2 h')]
        have hpk : IsMixedPlaquette (truncatedDomains Ω k) ⟨a + 1, ha1'⟩ p := by
          refine ⟨?_, Or.inr ?_⟩
          · have h := hp.1
            simp only [Fin.val_mk, show K - (a + 1) = r by omega,
              truncatedDomains_of_le (le_refl r)] at h
            simpa only [Fin.val_mk, show K - (a + 1) = r by omega,
              truncatedDomains_of_le (show r ≤ k by omega)] using h
          · simp only [Fin.val_mk, show K - (a + 1) + 1 = r + 1 by omega,
              truncatedDomains_of_le hrk]
            have hnot : ∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
                p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
                  Set (ι → ZMod (towerSize L N (a + 1)))),
                q ∉ (Ω (r + 1)).image (towerIndex L N K (a + 1)) := fun q hq h ↦ by
              obtain ⟨y, rfl⟩ := hy q
              exact hcS _ hq ((hS y).2
                ((hΩ.towerIndex_mem_image_iff ha1 (by omega) (by omega) y).1 h))
            exact ⟨hnot _ (Set.mem_insert _ _),
              hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
              hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
              hnot _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                (Set.mem_insert_of_mem _ rfl)))⟩
        have h := hΦ ⟨a + 1, ha1'⟩ p hpk
        rw [← hm] at h
        exact hC1 _ (norm_nonneg _) h
    · have hm : mixedHolonomy (truncatedDomains Ω r) (fun i b ↦ W i b.1) i p =
          mixedHolonomy (truncatedDomains Ω k) Φ i p := by
        unfold mixedHolonomy
        congr 1
        funext b
        refine mixedLink_congr ?_ (congrFun (hL1 i hi) b) fun hi' l _ ↦
          congrFun (hL1 ⟨i + 1, Nat.lt_succ_of_le hi'⟩ (show a + 1 < (i : ℕ) + 1 by omega)) l
        rw [retainedBonds_truncatedDomains_eq hΩ (r := r) (r' := k) i (by omega) (by omega)]
      have h := hΦ i p ((isMixedPlaquette_truncatedDomains_iff (by omega) (by omega) p).1 hp)
      rw [← hm] at h
      exact hC1 _ (norm_nonneg _) h
  · have hfib : ∀ (j : Fin (K + 1)) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι),
        l ∈ retainedBonds L N K (truncatedDomains Ω r) j → finestAverage L N j Uf l = W j l :=
      fun j l hl ↦ congrFun (congrFun hUf j) ⟨l, hl⟩
    funext i b
    change finestAverage L N i Uf b.1 = Ψ i b
    rcases lt_trichotomy (i : ℕ) a with hi | hi | hi
    · exact absurd b.2 (notMem_retainedBonds_truncatedDomains hΩ i (by omega) b.1)
    · obtain rfl : i = ⟨a, ha0⟩ := Fin.ext hi
      have hb := (mem_retainedBonds_truncatedDomains_self_iff hΩ (a := a) (r := r + 1)
        (by omega)).1 b.2
      simp only [LatticeLink.target, ← hSdef] at hb
      -- the blocks of the end points of `b` are within `1` of a block of `Ω_{r+1}`
      have hd1 : ∀ c : ι → ZMod (towerSize L N a),
          (c = b.1.site ∨ c = b.1.site + Pi.single b.1.dir 1) →
          ∃ x ∈ Ω (r + 1), torusDist c (towerIndex L N K a x) ≤ 1 := by
        have h01 : torusDist (b.1.site : ι → ZMod (towerSize L N a))
            (b.1.site + Pi.single b.1.dir 1) ≤ 1 := torusDist_add_single_le _ _
        have h10 : torusDist ((b.1.site : ι → ZMod (towerSize L N a)) + Pi.single b.1.dir 1)
            b.1.site ≤ 1 := by
          rw [torusDist_comm]
          exact h01
        have h00 : ∀ c : ι → ZMod (towerSize L N a), torusDist c c ≤ 1 := fun c ↦ by
          rw [torusDist_self]
          norm_num
        rintro c hc
        rcases hb with h | h <;> obtain ⟨x, hx, hxc⟩ := mem_image.1 (hSdef ▸ h) <;>
          refine ⟨x, hx, ?_⟩ <;> rw [hxc] <;> rcases hc with rfl | rfl
        · exact h00 _
        · exact h10
        · exact h01
        · exact h00 _
      refine (congrFun (finestAverage_succ ha1 Uf) b.1).trans
        ((torusSpecialUnitaryBlockAverageMap_apply_congr (U' := G) fun l hl ↦ ?_).trans ?_)
      · obtain ⟨hs, -⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
        obtain ⟨x, hx, hxd⟩ := hd1 _ hs
        obtain ⟨y, hy'⟩ := hy l.site
        have hlR : l ∈ retainedBonds L N K (truncatedDomains Ω r) ⟨a + 1, ha1'⟩ := by
          refine (mem_retainedBonds_truncatedDomains_self_iff hΩ (by omega)).2 (Or.inl ?_)
          rw [← hy', hR]
          refine hΩ.mem_of_torusDist_towerIndex_le_four hϱ har hx ?_
          rw [← torusBlockIndex_towerIndex_succ ha1 y, hy']
          exact hxd.trans (by norm_num)
        rw [hfib ⟨a + 1, ha1'⟩ l hlR, hW1]
      · rw [hG, hV₀avg]
        simp only [interfaceCoarseField, ite_eq_left hb, extendRetained, dite_eq_left b.2]
    · rcases Nat.lt_or_ge (a + 1) i with hi' | hi'
      · have hne : i ≠ ⟨a + 1, ha1'⟩ := fun h ↦ by rw [h] at hi'; exact lt_irrefl _ hi'
        have hRe := retainedBonds_truncatedDomains_eq hΩ (r := r + 1) (r' := r) i (by omega)
          (by omega)
        rw [hfib i b.1 (hRe ▸ b.2), hW2 i hne]
        simp only [extendRetained, dite_eq_left b.2]
      · obtain rfl : i = ⟨a + 1, ha1'⟩ := Fin.ext (show (i : ℕ) = a + 1 by omega)
        have hRe := retainedBonds_truncatedDomains_eq hΩ (r := r + 1) (r' := k)
          ⟨a + 1, ha1'⟩ (show K - (a + 1) < r + 1 by omega)
          (show K - (a + 1) < k by omega)
        obtain ⟨h₁, h₂, h₃⟩ := hFL b.1 (hRe ▸ b.2)
        rw [hfib _ b.1 h₁, hW1, hGU b.1 h₂ h₃, ← hfine ⟨a + 1, ha1'⟩ (show a < a + 1 by omega)]
        simp only [extendRetained, dite_eq_left b.2]

/-- **The prepared data tower** (Codex rs31 §4, the corrected CMP 102b (1985) (11); the hypothesis
`hT` of `exists_isMinimalConfiguration_of_step` at `C = 1 + 4 (1 + π) (2 (d + 1) L)²`): for a
domain sequence with `L (d + 4) ≤ ϱ`, data `Φ` of depth `k ≤ K` with (7) at `ε₁` are the top of
data `Ψ r` of every depth `r ≤ k` with (7) at `C ε₁`, every finest field with the data `Ψ r` of
depth `r < k` having the data `Ψ (r + 1)`. The data are prepared downward by `exists_preparedStep`;
each step keeps the finer levels of `Φ`, so the constant is the same at every depth (rs31 (4.5)). -/
theorem exists_preparedTower (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ : ℝ} :
    ∀ k ≤ K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
      ∃ Ψ : (r : ℕ) → MixedField ι n L N K (truncatedDomains Ω r), Ψ k = Φ ∧
        (∀ r ≤ k, MixedCurvatureSmall (truncatedDomains Ω r)
          ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) (Ψ r)) ∧
        ∀ r < k, ∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω r) U = Ψ r →
          mixedData (truncatedDomains Ω (r + 1)) U = Ψ (r + 1) := by
  intro k hk Φ hΦ
  -- the tower from the depth `s` up, with the levels of `Φ` below the level `K - s`
  have key : ∀ d s : ℕ, s + d = k → ∃ Ψ : (r : ℕ) → MixedField ι n L N K (truncatedDomains Ω r),
      Ψ k = Φ ∧
      (∀ r, s ≤ r → r ≤ k → MixedCurvatureSmall (truncatedDomains Ω r)
        ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) (Ψ r)) ∧
      (∀ r, s ≤ r → r < k → ∀ U : LevelField ι n L N K,
        mixedData (truncatedDomains Ω r) U = Ψ r →
          mixedData (truncatedDomains Ω (r + 1)) U = Ψ (r + 1)) ∧
      (∀ i : Fin (K + 1), K < i + s → extendRetained (truncatedDomains Ω s) (Ψ s) i =
        extendRetained (truncatedDomains Ω k) Φ i) ∧
      ∀ i : Fin (K + 1), i + s = K → ∀ b : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        b ∈ retainedBonds L N K (truncatedDomains Ω k) i →
        extendRetained (truncatedDomains Ω s) (Ψ s) i b =
          extendRetained (truncatedDomains Ω k) Φ i b := by
    intro d
    induction d with
    | zero =>
      intro s hs
      obtain rfl : s = k := by omega
      refine ⟨Function.update (fun _ ↦ fun _ _ ↦ 1) s Φ, Function.update_self _ _ _,
        fun r h₁ h₂ ↦ ?_, fun r h₁ h₂ ↦ absurd h₂ (by omega), fun i _ ↦ ?_, fun i _ b _ ↦ ?_⟩
      · obtain rfl : r = s := by omega
        rw [Function.update_self]
        intro i p hp
        have h := hΦ i p hp
        have h0 : 0 ≤ 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁ :=
          mul_nonneg (by positivity) ((norm_nonneg _).trans h.le)
        linarith
      · rw [Function.update_self]
      · rw [Function.update_self]
    | succ d ih =>
      intro s hs
      obtain ⟨Ψ, hΨk, hΨ, hfib, hS1, hS2⟩ := ih (s + 1) (by omega)
      have hlt : K - (s + 1) + 1 < K + 1 := by omega
      obtain ⟨Ψ', hΨ', hT1, hT2, hT3⟩ := exists_preparedStep (n := n) hΩ hϱ
        (a := K - (s + 1)) (r := s) (k := k) (by omega) (by omega) hk Φ hΦ (Ψ (s + 1))
        (hΨ (s + 1) le_rfl (by omega)) (fun i hi ↦ hS1 i (by omega))
        (fun b hb ↦ hS2 ⟨K - (s + 1), by omega⟩ (by simp only; omega) b hb)
      have hne : ∀ r, s < r → Function.update Ψ s Ψ' r = Ψ r :=
        fun r hr ↦ Function.update_of_ne (by omega) _ _
      refine ⟨Function.update Ψ s Ψ', ?_, fun r h₁ h₂ ↦ ?_, fun r h₁ h₂ U hU ↦ ?_,
        fun i hi ↦ ?_, fun i hi b hb ↦ ?_⟩
      · rw [hne k (by omega)]
        exact hΨk
      · rcases h₁.lt_or_eq with h₁ | rfl
        · rw [hne r h₁]
          exact hΨ r h₁ h₂
        · rw [Function.update_self]
          exact hΨ'
      · rcases h₁.lt_or_eq with h₁ | rfl
        · rw [hne r h₁, hne (r + 1) (by omega)] at *
          exact hfib r h₁ h₂ U hU
        · rw [Function.update_self] at hU
          rw [hne (s + 1) (by omega)]
          exact hT3 U hU
      · rw [Function.update_self]
        exact hT1 i (by omega)
      · rw [Function.update_self]
        obtain rfl : i = ⟨K - (s + 1) + 1, hlt⟩ :=
          Fin.ext (show (i : ℕ) = K - (s + 1) + 1 by omega)
        exact hT2 b hb
  obtain ⟨Ψ, hΨk, hΨ, hfib, -, -⟩ := key k 0 (by omega)
  exact ⟨Ψ, hΨk, fun r hr ↦ hΨ r (Nat.zero_le r) hr, fun r hr ↦ hfib r (Nat.zero_le r) hr⟩

end Step

end LargeField

end LatticeGauge
