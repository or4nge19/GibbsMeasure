/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# The field `pattern` of `IsBlockAverage` for the Lie-mean `𝓜`

[CA]'s Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap ω L`, a reading of CMP 109 §0) on a coarse
link `c` reads the plaquettes of the double block of `c` (the small-field set `S_c(ω)`,
`doubleBlockSmallSet`), the transports of the loops on the means from the block centre (branch
(a)), the loops of (0.4) (branch (b) and its domain) and the straight transport. On tori of at
least three blocks per direction the double block does not wrap, so all of them are read through
the pull-back of the field to `ℤ^ι` from the block centre:

* `exists_plaquette_eq_of_pullback`: a plaquette with corners in the double block of `c'` is the
  image of a plaquette of `ℤ^ι` in the box of the pair, whose image at `c` has the same holonomy
  for any field with the same pull-back (`exists_lift_of_mem_doubleBlockLinks`,
  `eq_of_torusCast_eq_of_mem_integerBox`);
* `lieMeanExtendedBlockAverageMap_pattern`: **the field `pattern` of `IsBlockAverage` for `𝓜` at
  `M₀ = 3`**, at every `ω` and every rank `n` (that it fails at `M = 2`, where the double block
  wraps, is not proved).

With `lieMeanExtendedBlockAverageMap_one` (`map_one`),
`lieMeanExtendedBlockAverageMap_gaugeTransform` (`gaugeTransform`, at a threshold of the Lie-mean
predicate) and
`lieMeanExtendedBlockAverageMap_apply_congr` (`congr`) four of the five fields of the class hold for
`𝓜`. NOT proved: the field `analytic` (near the flat field `𝓜 (exp i Z) = exp (i G Z)` with `G`
analytic and linear part `linearAverageC`) — so `𝓜` is NOT shown to be a member here.
-/

@[expose] public section

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

omit [Fintype ι] in
/-- **A site of the box of the pair lies in the pair of blocks**: for `w` in the box
`[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along `μ`, the site `centre(z) + w` lies in the block
of `z` or of `z + e_μ` (`torusBlockIndex_torusBlockCenter_add_eq_ite`). -/
theorem torusBlockIndex_torusBlockCenter_add_torusCast_mem {M : ℕ} [NeZero M] (z : ι → ZMod M)
    (μ : ι) {w : ι → ℤ}
    (hw : w ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν')) :
    torusBlockIndex L M (torusBlockCenter L M z + ZMod.torusCast (L * M) w) = z ∨
      torusBlockIndex L M (torusBlockCenter L M z + ZMod.torusCast (L * M) w) =
        z + Pi.single μ 1 := by
  have h := torusBlockIndex_torusBlockCenter_add_eq_ite (L := L) (M := M) z μ (v := w)
    (fun ν' hν' ↦ by
      have := hw ν'
      simp only [Pi.single_eq_of_ne hν', add_zero] at this
      exact ⟨this.1, by linarith [this.2]⟩)
    (by
      have := hw μ
      simp only [Pi.single_eq_same] at this
      exact ⟨this.1, by linarith [this.2]⟩)
  have e : torusBlockCenter L M z + ZMod.torusCast (L * M) w =
      torusBlockCenter L M z + fun ν ↦ (w ν : ZMod (L * M)) := rfl
  rw [e, h]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype ι] [NeZero L] in
/-- The transports from `centre(z) + v` of two fields with the same pull-back from the centres of
`z` and `z'` agree (`pathHolonomy_add_map`). -/
theorem pathHolonomy_eq_of_pullback {M M' : ℕ} {G : Type*} [Group G]
    {U : LatticeLink (ι → ZMod (L * M)) ι → G} {U' : LatticeLink (ι → ZMod (L * M')) ι → G}
    {z : ι → ZMod M} {z' : ι → ZMod M'}
    (h : ∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' z' + ZMod.torusCast (L * M') l.site, l.dir⟩)
    (v : ι → ℤ) (w : List (ι × Bool)) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z + ZMod.torusCast (L * M) v) w =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L M' z' + ZMod.torusCast (L * M') v) w := by
  rw [pathHolonomy_add_map (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ)) (ZMod.torusCast (L * M))
      (fun μ ↦ ZMod.torusCast_single (L * M) μ),
    pathHolonomy_add_map (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ)) (ZMod.torusCast (L * M'))
      (fun μ ↦ ZMod.torusCast_single (L * M') μ)]
  exact congrArg (fun V ↦ pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) V v w) (funext h)

/-- **The plaquettes of a double block come from the box of the pair** (tori of at least three
blocks per direction): a plaquette `p'` with corners in the blocks of `z'` and `z' + e_μ` is the
image of a plaquette of `ℤ^ι` in the box of the pair; its image `p` at `z` has corners in the
blocks of `z` and `z + e_μ`, and the same holonomy for every field with the same pull-back. -/
theorem exists_plaquette_eq_of_pullback {M M' : ℕ} [NeZero M] [NeZero M'] (hM' : 3 ≤ M')
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ}
    {z : ι → ZMod M} {z' : ι → ZMod M'} (μ : ι)
    (h : ∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' z' + ZMod.torusCast (L * M') l.site, l.dir⟩)
    (p' : LatticePlaquette (ι → ZMod (L * M')) ι)
    (hp' : p'.corners (Pi.single · 1) ⊆
      {x | torusBlockIndex L M' x = z' ∨ torusBlockIndex L M' x = z' + Pi.single μ 1}) :
    ∃ p : LatticePlaquette (ι → ZMod (L * M)) ι, p.corners (Pi.single · 1) ⊆
        {x | torusBlockIndex L M x = z ∨ torusBlockIndex L M x = z + Pi.single μ 1} ∧
      plaquetteHolonomy (Pi.single · 1) U p = plaquetteHolonomy (Pi.single · 1) U' p' := by
  rw [corners_eq] at hp'
  have hc₀ : torusBlockIndex L M' p'.site = z' ∨
      torusBlockIndex L M' p'.site = z' + Pi.single μ 1 :=
    hp' (by simp)
  have hc₁ : torusBlockIndex L M' (p'.site + Pi.single p'.dir1 1) = z' ∨
      torusBlockIndex L M' (p'.site + Pi.single p'.dir1 1) = z' + Pi.single μ 1 :=
    hp' (by simp)
  have hc₂ : torusBlockIndex L M' (p'.site + Pi.single p'.dir2 1) = z' ∨
      torusBlockIndex L M' (p'.site + Pi.single p'.dir2 1) = z' + Pi.single μ 1 :=
    hp' (by simp)
  have hc₁₂ : torusBlockIndex L M' (p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1) = z' ∨
      torusBlockIndex L M' (p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1) =
        z' + Pi.single μ 1 :=
    hp' (by simp)
  -- the three links from the corners, in the double block of `⟨z', μ⟩`
  have hl₁ : (⟨p'.site, p'.dir1⟩ : LatticeLink _ ι) ∈ doubleBlockLinks L M' ⟨z', μ⟩ :=
    mem_doubleBlockLinks.2 ⟨hc₀, hc₁⟩
  have hl₂ : (⟨p'.site, p'.dir2⟩ : LatticeLink _ ι) ∈ doubleBlockLinks L M' ⟨z', μ⟩ :=
    mem_doubleBlockLinks.2 ⟨hc₀, hc₂⟩
  have hl₃ : (⟨p'.site + Pi.single p'.dir1 1, p'.dir2⟩ : LatticeLink _ ι) ∈
      doubleBlockLinks L M' ⟨z', μ⟩ :=
    mem_doubleBlockLinks.2 ⟨hc₁, hc₁₂⟩
  obtain ⟨m, hm, hm₁, hmc⟩ := exists_lift_of_mem_doubleBlockLinks hM' hl₁
  obtain ⟨m₂, hm₂, hm₂', hmc₂⟩ := exists_lift_of_mem_doubleBlockLinks hM' hl₂
  obtain ⟨m₃, hm₃, hm₃', hmc₃⟩ := exists_lift_of_mem_doubleBlockLinks hM' hl₃
  have e₂ : m₂ = m := eq_of_torusCast_eq_of_mem_integerBox hM' z' μ hm₂ hm (hmc₂.trans hmc.symm)
  have e₃ : m₃ = m + Pi.single p'.dir1 1 := eq_of_torusCast_eq_of_mem_integerBox hM' z' μ hm₃ hm₁
    (by rw [hmc₃, map_add, ZMod.torusCast_single, hmc])
  subst e₂ e₃
  set v := m₂ - blockCentreLift L z' with hv
  have hb : ∀ a : ι → ℤ, a ∈ integerBox (blockBoxLow L z') (blockBoxHigh L z' μ L) →
      a - blockCentreLift L z' ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) ν') :=
    fun a ha ↦ sub_blockCentreLift_mem_integerBox z' μ ha
  have hsite : p'.site = torusBlockCenter L M' z' + ZMod.torusCast (L * M') v := by
    rw [hv, map_sub, torusCast_blockCentreLift, hmc]
    abel
  refine ⟨⟨torusBlockCenter L M z + ZMod.torusCast (L * M) v, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩,
    ?_, ?_⟩
  · rw [corners_eq]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h0 := torusBlockIndex_torusBlockCenter_add_torusCast_mem (L := L) (M := M) z μ (hb _ hm₂)
    have h1 := torusBlockIndex_torusBlockCenter_add_torusCast_mem (L := L) (M := M) z μ (hb _ hm₁)
    have h2 := torusBlockIndex_torusBlockCenter_add_torusCast_mem (L := L) (M := M) z μ (hb _ hm₂')
    have h12 := torusBlockIndex_torusBlockCenter_add_torusCast_mem (L := L) (M := M) z μ
      (hb _ hm₃')
    have e1 : torusBlockCenter L M z +
        ZMod.torusCast (L * M) (m₂ + Pi.single p'.dir1 1 - blockCentreLift L z') =
        torusBlockCenter L M z + ZMod.torusCast (L * M) v + Pi.single p'.dir1 1 := by
      rw [hv]
      simp only [map_add, map_sub, ZMod.torusCast_single]
      abel
    have e2 : torusBlockCenter L M z +
        ZMod.torusCast (L * M) (m₂ + Pi.single p'.dir2 1 - blockCentreLift L z') =
        torusBlockCenter L M z + ZMod.torusCast (L * M) v + Pi.single p'.dir2 1 := by
      rw [hv]
      simp only [map_add, map_sub, ZMod.torusCast_single]
      abel
    have e12 : torusBlockCenter L M z + ZMod.torusCast (L * M)
        (m₂ + Pi.single p'.dir1 1 + Pi.single p'.dir2 1 - blockCentreLift L z') =
        torusBlockCenter L M z + ZMod.torusCast (L * M) v + Pi.single p'.dir1 1 +
          Pi.single p'.dir2 1 := by
      rw [hv]
      simp only [map_add, map_sub, ZMod.torusCast_single]
      abel
    rw [← hv] at h0
    rw [e1] at h1
    rw [e2] at h2
    rw [e12] at h12
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h12
  · rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy, hsite]
    exact pathHolonomy_eq_of_pullback h v _

/-- **The small-field set `S_c(ω)` is read through the pull-back** on tori of at least three
blocks per direction (`exists_plaquette_eq_of_pullback` both ways). -/
theorem mem_doubleBlockSmallSet_iff_of_pullback {ω : ℝ} {M M' : ℕ} [NeZero M] [NeZero M']
    (hM : 3 ≤ M) (hM' : 3 ≤ M')
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ}
    {z : ι → ZMod M} {z' : ι → ZMod M'} (μ : ι)
    (h : ∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' z' + ZMod.torusCast (L * M') l.site, l.dir⟩) :
    U ∈ doubleBlockSmallSet n L M ω ⟨z, μ⟩ ↔ U' ∈ doubleBlockSmallSet n L M' ω ⟨z', μ⟩ := by
  constructor
  · intro hU p' hp'
    obtain ⟨p, hp, hpe⟩ := exists_plaquette_eq_of_pullback hM' μ h p' hp'
    rw [← hpe]
    exact hU p hp
  · intro hU p hp
    obtain ⟨p', hp', hpe⟩ := exists_plaquette_eq_of_pullback hM μ (fun l ↦ (h l).symm) p hp
    rw [← hpe]
    exact hU p' hp'

/-- **The field `pattern` of `IsBlockAverage` for the Lie-mean `𝓜`** at `M₀ = 3`, every `ω`, every
rank: on tori of at least three blocks per direction, two fields with the same pull-back to `ℤ^ι`
from the block centres have the same `𝓜` on links of the same direction. The branch set
`S_c(ω)` (`mem_doubleBlockSmallSet_iff_of_pullback`), the domain of branch (b), both generators and
the straight transport read the field through its transports from points `centre + v`
(`pathHolonomy_eq_of_pullback`). -/
theorem lieMeanExtendedBlockAverageMap_pattern (ω : ℝ) (M M' : ℕ) [NeZero M] [NeZero M']
    (hM : 3 ≤ M) (hM' : 3 ≤ M')
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (h : ∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) :
    lieMeanExtendedBlockAverageMap ω L M U c = lieMeanExtendedBlockAverageMap ω L M' U' c' := by
  obtain ⟨z, μ⟩ := c
  obtain ⟨z', μ'⟩ := c'
  simp only at hdir h
  subst hdir
  have hS := mem_doubleBlockSmallSet_iff_of_pullback (ω := ω) hM hM' μ h
  have h0 (w : List (ι × Bool)) : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) w =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L M' z') w := by
    simpa using pathHolonomy_eq_of_pullback h 0 w
  have hu : ∀ (v : ι → ℤ) (w : List (ι × Bool)),
      pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L M z + ZMod.torusCast (L * M) v) w =
        pathHolonomy (Pi.single · 1) (toUnitaryField U')
          (torusBlockCenter L M' z' + ZMod.torusCast (L * M') v) w := fun v w ↦ by
    rw [pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField, pathHolonomy_eq_of_pullback h]
  have hu0 (w : List (ι × Bool)) : pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L M z) w = pathHolonomy (Pi.single · 1) (toUnitaryField U')
        (torusBlockCenter L M' z') w := by
    simpa using hu 0 w
  have hsum (M'' : ℕ) (y : ι → ZMod (L * M'')) (m : ι → ℤ) :
      y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * M'')) = y + ZMod.torusCast (L * M'') m := by
    rw [sum_zsmul_single_one]
    rfl
  have hcastL (M'' : ℕ) (y : ι → ZMod (L * M'')) (m : ι → ℤ) :
      y + ZMod.torusCast (L * M'') m + L • (Pi.single μ 1 : ι → ZMod (L * M'')) =
        y + ZMod.torusCast (L * M'') (m + L • Pi.single μ 1) := by
    rw [map_add, map_nsmul, ZMod.torusCast_single, add_assoc]
  have hga : lieMeanBlockGenerator L M U ⟨z, μ⟩ = lieMeanBlockGenerator L M' U' ⟨z', μ⟩ := by
    unfold lieMeanBlockGenerator lieMeanBlockLoop contourLieMean
    simp only [hsum, hcastL, hu0, hu]
  have hD : U ∈ intrinsicBlockAverageDomain n L M ⟨z, μ⟩ ↔
      U' ∈ intrinsicBlockAverageDomain n L M' ⟨z', μ⟩ := by
    unfold intrinsicBlockAverageDomain
    simp only [Set.mem_ofPred_eq, h0]
  have hgb : intrinsicBlockAverageGenerator L M U ⟨z, μ⟩ =
      intrinsicBlockAverageGenerator L M' U' ⟨z', μ⟩ := by
    unfold intrinsicBlockAverageGenerator
    simp only [h0]
  unfold lieMeanExtendedBlockAverageMap
  by_cases h₁ : U ∈ doubleBlockSmallSet n L M ω ⟨z, μ⟩
  · simp only [h₁, hS.1 h₁, ↓reduceIte]
    exact congrArg₂ (· * ·) (congrArg Matrix.specialUnitaryGroup.expTracelessPart
      (Subtype.ext hga)) (h0 _)
  · simp only [h₁, (not_congr hS).1 h₁, ↓reduceIte]
    by_cases h₂ : U ∈ intrinsicBlockAverageDomain n L M ⟨z, μ⟩
    · simp only [h₂, hD.1 h₂, ↓reduceIte]
      exact congrArg₂ (· * ·) (congrArg Matrix.specialUnitaryGroup.expTracelessPart
        (Subtype.ext hgb)) (h0 _)
    · simp only [h₂, (not_congr hD).1 h₂, ↓reduceIte]
      exact h0 _

end LatticeGauge
