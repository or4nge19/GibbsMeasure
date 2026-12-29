/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusLimit

/-!
# The averages of a member of `IsBlockAverage` near regular fields: growth and domain

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, Proposition 1
near the blocks, in the form read by the tower induction of the continuity of the mixed data
(`continuousOn_finestAverage_apply_of_near_of_local`, `MixedDataContinuity`). For every member
`𝓐` of `IsBlockAverage` (a variable) the one-step hypotheses of that induction are theorems
(TRANSFERRED to every member): the growth of the plaquettes (`hgrow`), the domain (`hdom`), the
continuity (`hcont`) and the locality; hence the continuity of the averages along the tower.

* `torusDist_torusBlockCenter_le_of_mem_corners`: a fine site over a corner of a coarse plaquette
  `p` is within `(d + 2) L` of the centre of the block of `p.site`.
* `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le_of_near` (**`hgrow`, ball form**):
  CMP 98 (51) for a member, with the hypothesis on the fine plaquettes within `(d + 2) L` of the
  centre of the block of `p'.site` (a ball containing Bałaban's `Δ(p')`, (46)); the constants are
  those of `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`.
* `norm_gaugeTransform_combGauge_specialUnitary_sub_one_le`: the comb gauge bound of
  `norm_gaugeTransform_combGauge_sub_one_le` for `SU(n)`-valued fields and gauges.
* `norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks` (**`hdom`**, no data of a
  member): on a coarse torus of side `≥ 3`, if the fine plaquettes within `2 (d + 1) L` of the
  centre of the block of `c.site` are within `ϖ` of `1`, the comb gauge from that centre (CMP 98
  (45)–(46) on the box of the pair of blocks of `c`) puts every link of the double block of `c`
  within `2 (d - 1) L ϖ` of `1`. For the set `D c` of fields with a gauge transform within `ρ` of
  `1` on the double block of `c`, this is the hypothesis `hdom` for every member.
* `IsBlockAverage.exists_continuousOn_apply_of_forall_norm_sub_one_lt`,
  `IsBlockAverage.exists_continuousOn_apply_of_near_one`: near the flat field the average is
  continuous (`analytic`: the field is `exp (i Z)`, `Z` its intrinsic argument, and the average is
  `exp (i G Z)`), with a radius from ONE torus `M₁ = max M₀ 3` carried to every torus by the
  finite pattern on the double block.
* `IsBlockAverage.exists_continuousOn_apply_of_gaugeTransform_near` (**`hcont`**): continuity on
  the fields with SOME gauge transform near `1` on the double block — covariance (`gaugeTransform`)
  with a FIXED gauge per base point; the gauge need not depend on the field.
* `IsBlockAverage.exists_continuousOn_finestAverage_apply_of_near`: **the carrier's
  `continuousOn_finestAverage_apply_of_near` (D2 (b5) (i) at (0.4)) TRANSFERRED to every member**,
  with `C₀`, `ϖ₀` fixed before the tower and the coarsest level of side `≥ max M₀ 3`.
* Witnesses and instances: small fields `exp (i Z₀)`; nonzero geometric bounds
  `δ j = a (2 L²)^{K - j}` (`exists_pos_geometric_plaquetteBounds`); the ball form of (51) at the
  double-contour average (0.4) (`M₀ = 1`) and at the Lie-mean `𝓜` (`M₀ = 3`, every threshold); the
  continuity along the tower at `𝓜`.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### Growth: (51) on a ball about the centre of a block -/

omit [Fintype n] [DecidableEq n] in
/-- **A fine site over a corner of a coarse plaquette is near the centre of its base block**: if
the block of `x` is a corner of `p`, then `x` is within `(d + 2) L` of the centre of the block of
`p.site` (`d` from the centre to its own block, `2 L` across two coarse steps). -/
theorem torusDist_torusBlockCenter_le_of_mem_corners {L M : ℕ} [NeZero L] [NeZero M]
    {x : ι → ZMod (L * M)} {p : LatticePlaquette (ι → ZMod M) ι}
    (hx : torusBlockIndex L M x ∈ p.corners (Pi.single · 1)) :
    torusDist x (torusBlockCenter L M p.site) ≤ ((Fintype.card ι + 2) * L : ℕ) := by
  have h1 := Abelian.torusDist_torusBlockCenter_le_mul x p.site
  rw [corners_eq] at hx
  have h2 := torusDist_le_two_of_mem_corners p.site p.dir1 p.dir2 hx
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  push_cast
  nlinarith

/-- **CMP 98 (51) for a member, ball form** (the hypothesis `hgrow` of the tower induction): with
the constants `C₀ ≥ 0`, `ϖ₀ > 0` of `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`, on
every coarse torus of side `N ≥ max M₀ 3`, if every fine plaquette within `(d + 2) L` of the
centre of the block of `p'.site` is within `ϖ ≤ ϖ₀` of `1`, then
`|∂(𝓐 W)(p') - 1| ≤ L² ϖ + C₀ ϖ²`. The ball contains `Δ(p')` of (46). -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le_of_near {L M₀ : ℕ} [NeZero L]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
          torusDist q.site (torusBlockCenter L N p'.site) ≤ ((Fintype.card ι + 2) * L : ℕ) →
            ‖((plaquetteHolonomy (Pi.single · 1) W q : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N W) p' : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ := h𝓐.exists_norm_plaquetteHolonomy_sub_one_le
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN hN3 p' W ϖ hW hϖ ↦
    H N hN hN3 p' W ϖ (fun q hq ↦ hW q ?_) hϖ⟩
  refine torusDist_torusBlockCenter_le_of_mem_corners (hq q.site ?_)
  rw [corners_eq]
  exact Set.mem_insert _ _

/-! ### Domain: the comb gauge on the double block -/

/-- **The comb gauge of a special unitary field on a box** (the bound
`norm_gaugeTransform_combGauge_sub_one_le` for `SU(n)`-valued fields and gauges): if the
plaquettes of an integer box are within `ϖ ≥ 0` of `1`, every point of the box is within `s` of
`y` in each coordinate and the box embeds in the torus around `y`, then the comb gauge of `U` from
`y` puts every link of the box within `(d - 1) s ϖ` of `1`. -/
theorem norm_gaugeTransform_combGauge_specialUnitary_sub_one_le {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {K : ℕ} [NeZero K]
    {U : LatticeLink (ι → ZMod K) ι → Matrix.specialUnitaryGroup n ℂ} {a b : ι → ℤ} {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ϖ)
    {y : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    {s : ℕ} (hs : ∀ μ, b μ - y μ ≤ s ∧ y μ - a μ ≤ s) {m : ι → ℤ} {ν : ι}
    (hm : m ∈ integerBox a b) (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast K y) U) U ⟨ZMod.torusCast K m, ν⟩ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * s * ϖ := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' ν)
  have hmap : Matrix.specialUnitaryGroup.toUnitary (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast K y) U) U
        ⟨ZMod.torusCast K m, ν⟩) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast K y)
          (Matrix.specialUnitaryGroup.toUnitary ∘ U)) (Matrix.specialUnitaryGroup.toUnitary ∘ U)
          ⟨ZMod.torusCast K m, ν⟩ := by
    simp only [combGauge, gaugeTransform_apply, map_mul, map_inv, map_pathHolonomy,
      Function.comp_apply]
  have h := norm_gaugeTransform_combGauge_sub_one_le ho ho'
    (W := Matrix.specialUnitaryGroup.toUnitary ∘ U)
    (fun p hp hp' ↦ by rw [coe_plaquetteHolonomy_comp_toUnitary]; exact hW p hp hp') hy hK hm hm'
  rw [← hmap, Matrix.specialUnitaryGroup.coe_toUnitary] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hϖ)
  have hlen : (o₁ ++ ν :: o₂).length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup ho]
    congr 1
    ext μ
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact ho' μ
  have h₂ : o₂.length ≤ Fintype.card ι - 1 := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hsum : (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤ (Fintype.card ι - 1) * s := by
    calc (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum
        ≤ (o₂.map fun μ ↦ (m μ - y μ).natAbs).length • s :=
          List.sum_le_length_nsmul _ _ fun k hk ↦ by
            obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
            have := hm μ
            have := hs μ
            omega
      _ ≤ (Fintype.card ι - 1) * s := by
          rw [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ h₂
  exact_mod_cast hsum

/-- **The box of the double block, seen from the centre of the first block**: on a coarse torus of
side `M ≥ 3`, the centre lift lies in the box of the pair of blocks of `c`, the box embeds around
it, every point of the box is within `2 L` of it in each coordinate, and every site of the box is
within `2 (d + 1) L` of the centre of the block of `c.site`. -/
theorem doubleBlockBox_geometry {L M : ℕ} [NeZero L] [NeZero M] (hM : 3 ≤ M)
    (c : LatticeLink (ι → ZMod M) ι) :
    blockCentreLift L c.site ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) ∧
      (∀ ν, 2 * (blockBoxHigh L c.site c.dir L ν - blockCentreLift L c.site ν) <
          ((L * M : ℕ) : ℤ) ∧
        2 * (blockCentreLift L c.site ν - blockBoxLow L c.site ν) < ((L * M : ℕ) : ℤ)) ∧
      (∀ ν, blockBoxHigh L c.site c.dir L ν - blockCentreLift L c.site ν ≤ ((2 * L : ℕ) : ℤ) ∧
        blockCentreLift L c.site ν - blockBoxLow L c.site ν ≤ ((2 * L : ℕ) : ℤ)) ∧
      ∀ m ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L),
        torusDist (ZMod.torusCast (L * M) m) (torusBlockCenter L M c.site) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
  have hL := NeZero.pos L
  have hLN : (L : ℤ) * M ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * M : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hM
    push_cast at h3
    linarith
  have h2L : 2 * (L / 2 : ℕ) ≤ L := Nat.mul_div_le L 2
  have hsμ (ν : ι) : 0 ≤ (Pi.single c.dir (L : ℤ) : ι → ℤ) ν ∧
      (Pi.single c.dir (L : ℤ) : ι → ℤ) ν ≤ L := by
    by_cases hν : ν = c.dir
    · subst hν; simp
    · simp [Pi.single_eq_of_ne hν]
  have hs : ∀ ν, blockBoxHigh L c.site c.dir L ν - blockCentreLift L c.site ν ≤
      ((2 * L : ℕ) : ℤ) ∧ blockCentreLift L c.site ν - blockBoxLow L c.site ν ≤
        ((2 * L : ℕ) : ℤ) := fun ν ↦ by
    have := hsμ ν
    simp only [blockBoxLow, blockBoxHigh]
    push_cast
    omega
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_, hs, fun m hm ↦ ?_⟩
  · have := hsμ ν
    simp only [blockBoxLow, blockBoxHigh]
    omega
  · have := hsμ ν
    simp only [blockBoxLow, blockBoxHigh]
    push_cast
    omega
  · rw [← torusCast_blockCentreLift]
    refine (torusDist_torusCast_le m (blockCentreLift L c.site)).trans ?_
    have h1 : ∀ ν ∈ Finset.univ, ((m ν - blockCentreLift L c.site ν).natAbs : ℝ) ≤
        ((2 * L : ℕ) : ℝ) := fun ν _ ↦ by
      have := hm ν
      have := hs ν
      exact_mod_cast (by omega : (m ν - blockCentreLift L c.site ν).natAbs ≤ 2 * L)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

/-- **The domain hypothesis `hdom` for every member** (CMP 98, proof of Proposition 1, (45)–(46),
on the double block of a coarse link; no data of the member): on a coarse torus of side `M ≥ 3`,
if every fine plaquette within `2 (d + 1) L` of the centre of the block of `c.site` is within
`ϖ ≥ 0` of `1`, then the comb gauge of `V` from that centre puts every link of the double block of
`c` within `2 (d - 1) L ϖ` of `1`. -/
theorem norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks {L M : ℕ} [NeZero L]
    [NeZero M] (hM : 3 ≤ M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod M) ι} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ϖ)
    {l : LatticeLink (ι → ZMod (L * M)) ι} (hl : l ∈ doubleBlockLinks L M c) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge Finset.univ.toList (ZMod.torusCast (L * M) (blockCentreLift L c.site)) V) V l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) * ϖ := by
  obtain ⟨hy, hK, hs, hdist⟩ := doubleBlockBox_geometry (ι := ι) (L := L) hM c
  obtain ⟨m, hm, hm', hml⟩ := exists_lift_of_mem_doubleBlockLinks hM hl
  have hl' : l = ⟨ZMod.torusCast (L * M) m, l.dir⟩ := by rw [hml]
  rw [hl']
  exact norm_gaugeTransform_combGauge_specialUnitary_sub_one_le
    (Finset.nodup_toList (Finset.univ : Finset ι))
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ
    (fun p hp _ ↦ hV _ (hdist _ hp)) hy hK hs hm hm'

/-! ### Witnesses and instances -/

/-- **Witness of `hdom`**: for a small special unitary field `exp (i Z₀)`, `‖Z₀ l‖ ≤ θ` on every
link, every plaquette is within `4 θ` of `1`, so the comb gauge from the centre of any block puts
the double block of every coarse link within `8 (d - 1) L θ` of `1`. -/
theorem norm_gaugeTransform_combGauge_specialUnitaryField_sub_one_le {L M : ℕ} [NeZero L]
    [NeZero M] (hM : 3 ≤ M) (Z₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)
    (hZ₀ : fieldStar Z₀ = Z₀) (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : ∀ l, ‖Z₀ l‖ ≤ θ) (c : LatticeLink (ι → ZMod M) ι)
    {l : LatticeLink (ι → ZMod (L * M)) ι} (hl : l ∈ doubleBlockLinks L M c) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge Finset.univ.toList (ZMod.torusCast (L * M) (blockCentreLift L c.site))
          (specialUnitaryField Z₀ hZ₀ ht₀)) (specialUnitaryField Z₀ hZ₀ ht₀) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) * (4 * θ) :=
  norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks hM (by positivity)
    (fun p _ ↦ norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul Z₀ hZ₀ ht₀ hθ p) hl

/-- **The ball form of (51) at the double-contour average (0.4) of CMP 109** (the member at
`M₀ = 1`, `isBlockAverage_torusSpecialUnitaryBlockAverageMap`), every dimension and every `n`. -/
theorem exists_norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near
    {L : ℕ} [NeZero L] :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
          torusDist q.site (torusBlockCenter L N p'.site) ≤ ((Fintype.card ι + 2) * L : ℕ) →
            ‖((plaquetteHolonomy (Pi.single · 1) W q : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N W) p' :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι)
    (n := n) (L := L)).exists_norm_plaquetteHolonomy_sub_one_le_of_near
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN ↦ h N NeZero.one_le hN⟩

/-- **The ball form of (51) at the Lie-mean `𝓜`** (the member at `M₀ = 3`,
`isBlockAverage_lieMeanExtendedBlockAverageMap`), at every threshold, every rank and every
dimension, coarse tori of side `≥ 3`. -/
theorem exists_norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_of_near
    {L : ℕ} [NeZero L] {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
          torusDist q.site (torusBlockCenter L N p'.site) ≤ ((Fintype.card ι + 2) * L : ℕ) →
            ‖((plaquetteHolonomy (Pi.single · 1) W q : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (lieMeanExtendedBlockAverageMap ω L N W) p' :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_lieMeanExtendedBlockAverageMap
    hT).exists_norm_plaquetteHolonomy_sub_one_le_of_near
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN ↦ h N hN hN⟩

/-! ### Continuity near the flat field -/

/-- **The intrinsic chart of a special unitary field is Hermitian**: the field of intrinsic
arguments `l ↦ arg (W l)` (`Unitary.argSelfAdjoint` of `W l` as a unitary). -/
theorem fieldStar_argSelfAdjoint_specialUnitary {Y : Type*}
    (W : Y → Matrix.specialUnitaryGroup n ℂ) :
    fieldStar (fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) :=
  funext fun l ↦ by
    rw [fieldStar_apply]
    exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint _).2

/-- **The intrinsic chart of a special unitary field near `1` is traceless**: if every link is
within `ρ ≤ 2 / (n + 1)` of `1` (`Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`). -/
theorem argSelfAdjoint_specialUnitary_mem_tracelessFields {Y : Type*}
    {W : Y → Matrix.specialUnitaryGroup n ℂ} {ρ : ℝ} (hρ : ρ ≤ 2 / ((Fintype.card n : ℝ) + 1))
    (hW : ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ) :
    (fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈ tracelessFields n Y :=
  mem_tracelessFields.2 fun l ↦ by
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [Matrix.trace]
    · have hk : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
      exact Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt (W l).2 ((hW l).trans_le
        (hρ.trans (div_le_div_of_nonneg_left (by norm_num) hk (by linarith))))

/-- **The intrinsic chart of a special unitary field near `1` is small**: `‖arg (W l)‖ ≤ π / 2 ρ`
when every link is within `ρ` of `1`. -/
theorem norm_argSelfAdjoint_specialUnitary_le {Y : Type*} [Fintype Y]
    {W : Y → Matrix.specialUnitaryGroup n ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW : ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ρ) :
    ‖fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ Real.pi / 2 * ρ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦
    (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ))).trans (mul_le_mul_of_nonneg_left (hW l) (by positivity))

/-- **The intrinsic chart recovers the field**: `exp (i arg (W l)) = W l` when every link is
within `2` of `1` (`exp_I_smul_argSelfAdjoint`). -/
theorem specialUnitaryField_argSelfAdjoint {Y : Type*} {W : Y → Matrix.specialUnitaryGroup n ℂ}
    (hW : ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 2)
    (hZ : fieldStar (fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ))
    (ht : (fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈ tracelessFields n Y) :
    specialUnitaryField (fun l ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) hZ ht = W :=
  funext fun l ↦ Subtype.ext (by
    rw [coe_specialUnitaryField]
    exact exp_I_smul_argSelfAdjoint (hW l))

/-- **The intrinsic chart is continuous near `1`** (`Unitary.continuousOn_argSelfAdjoint` on the
ball of radius `2` about `1`, link by link). -/
theorem continuousOn_argSelfAdjoint_specialUnitary {Y : Type*} :
    ContinuousOn (fun (W : Y → Matrix.specialUnitaryGroup n ℂ) (l : Y) ↦ (Unitary.argSelfAdjoint
      (⟨(W l : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ))
      {W | ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 2} :=
  continuousOn_pi.2 fun l ↦ continuous_subtype_val.comp_continuousOn
    (Unitary.continuousOn_argSelfAdjoint.comp
      ((continuous_subtype_val.comp (continuous_apply l)).subtype_mk fun W ↦
        Matrix.specialUnitaryGroup_le_unitaryGroup (W l).2).continuousOn fun W hW ↦ by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
          exact hW l)

/-- **A radius for the chart near `1`**: for `r > 0` and `k : ℕ` there is `ρ > 0` with
`ρ ≤ 2 / (k + 1)` and `π / 2 ρ < r`. -/
theorem exists_pos_le_two_div_and_pi_div_two_mul_lt {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 2 / ((k : ℝ) + 1) ∧ Real.pi / 2 * ρ < r := by
  refine ⟨min (r / 4) (2 / ((k : ℝ) + 1)), lt_min (by positivity) (by positivity),
    min_le_right _ _, ?_⟩
  have h2 : Real.pi / 2 * min (r / 4) (2 / ((k : ℝ) + 1)) ≤ Real.pi / 2 * (r / 4) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have h3 : Real.pi / 2 * (r / 4) < r := by nlinarith [Real.pi_lt_four]
  linarith

/-- **A member is continuous near the flat field on one torus** (from `analytic`: near `1` the
field is `exp (i Z)`, `Z` its intrinsic argument, continuous in the field, and the average is
`exp (i G Z)` with `G` analytic near `0`): on a torus `M ≥ M₀` there is `ρ > 0` such that on the
fields with every link within `ρ` of `1` the average on every coarse link is continuous. -/
theorem IsBlockAverage.exists_continuousOn_apply_of_forall_norm_sub_one_lt {L M₀ : ℕ} [NeZero L]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} [NeZero M] (hM : M₀ ≤ M) :
    ∃ ρ > 0, ∀ c : LatticeLink (ι → ZMod M) ι,
      ContinuousOn (fun W ↦ 𝓐 M W c)
        {W | ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} := by
  obtain ⟨G, -, hGa, -, hGsu⟩ := h𝓐.analytic M hM
  obtain ⟨r₁, hr₁, hrb⟩ := Metric.eventually_nhds_iff.1 hGsu
  obtain ⟨r₂, hr₂, hran⟩ := Metric.eventually_nhds_iff.1 hGa.eventually_analyticAt
  obtain ⟨ρ, hρ0, hρ2, hρr⟩ :=
    exists_pos_le_two_div_and_pi_div_two_mul_lt (lt_min hr₁ hr₂) (Fintype.card n)
  have hρ2' : ρ ≤ 2 := hρ2.trans (div_le_self (by norm_num)
    (by linarith [(Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)]))
  refine ⟨ρ, hρ0, fun c ↦ ?_⟩
  set S := {W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ |
    ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} with hS
  have hZt (W : S) := argSelfAdjoint_specialUnitary_mem_tracelessFields hρ2 W.2
  let Zs : S → ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) := fun W ↦ ⟨_, hZt W⟩
  have hZsc : Continuous Zs := (continuousOn_iff_continuous_domRestrict.1
    (continuousOn_argSelfAdjoint_specialUnitary.mono fun W hW l ↦
      (hW l).trans_le hρ2')).subtype_mk fun W ↦ hZt W
  have hmaps (W : S) : Zs W ∈ Metric.ball 0 (min r₁ r₂) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_argSelfAdjoint_specialUnitary_le hρ0.le fun l ↦ (W.2 l).le).trans_lt hρr
  have hGc : ContinuousOn G (Metric.ball 0 (min r₁ r₂)) := fun Z hZ ↦
    (hran (lt_of_lt_of_le (Metric.mem_ball.1 hZ)
      (min_le_right _ _))).continuousAt.continuousWithinAt
  have heq : S.domRestrict (Subtype.val ∘ fun W ↦ 𝓐 M W c) =
      fun W ↦ NormedSpace.exp (Complex.I • G (Zs W) c) := by
    funext W
    have h := hrb ((Metric.mem_ball.1 (hmaps W)).trans_le (min_le_left _ _))
      (fieldStar_argSelfAdjoint_specialUnitary W.1) c
    exact (congrArg (fun V ↦ ((𝓐 M V c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ))
      (specialUnitaryField_argSelfAdjoint (fun l ↦ (W.2 l).trans_le hρ2')
        (fieldStar_argSelfAdjoint_specialUnitary W.1) (hZt W))).symm.trans h
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
  refine (continuous_congr fun W ↦ congrFun heq W).2 ?_
  have hexp : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
    continuous_iff_continuousAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt
  exact hexp.comp (((continuous_apply c).comp (hGc.comp_continuous hZsc hmaps)).const_smul
    Complex.I)

/-- **A member is continuous near the flat field on the double block, uniformly in the torus**:
there is `ρ > 0` such that on every torus `M ≥ M₀` the average on a coarse link `c` is continuous
on the fields whose links on the double block of `c` are within `ρ` of `1`. The radius comes from
ONE torus `M₁ = max M₀ 3`: the field read from the centre of `c` is carried to the double block of
`⟨0, c.dir⟩` there (`1` elsewhere), a continuous map, and the average is carried back by the
finite pattern (`IsBlockAverage.apply_eq_of_box`). -/
theorem IsBlockAverage.exists_continuousOn_apply_of_near_one {L M₀ : ℕ} [NeZero L]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ c : LatticeLink (ι → ZMod M) ι,
      ContinuousOn (fun W ↦ 𝓐 M W c)
        {W | ∀ l ∈ doubleBlockLinks L M c,
          ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} := by
  classical
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = max M₀ 3 := ⟨_, rfl⟩
  have h3 : 3 ≤ M₁ := hM₁ ▸ le_max_right _ _
  have h0₁ : M₀ ≤ M₁ := hM₁ ▸ le_max_left _ _
  have : NeZero M₁ := ⟨by omega⟩
  obtain ⟨ρ, hρ, hC⟩ := h𝓐.exists_continuousOn_apply_of_forall_norm_sub_one_lt h0₁
  refine ⟨ρ, hρ, fun M _ hM c ↦ ?_⟩
  set c₁ : LatticeLink (ι → ZMod M₁) ι := ⟨0, c.dir⟩ with hc₁
  -- the field read from the centre of `c`, on the double block of `c₁`; `1` elsewhere
  let T : (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod (L * M₁)) ι → Matrix.specialUnitaryGroup n ℂ := fun W l ↦
    if hl : l ∈ doubleBlockLinks L M₁ c₁ then
      W ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site), l.dir⟩
    else 1
  have hTc : Continuous T := continuous_pi fun l ↦ by
    by_cases hl : l ∈ doubleBlockLinks L M₁ c₁
    · simp only [T, hl, ↓reduceDIte]
      exact continuous_apply _
    · simp only [T, hl, ↓reduceDIte]
      exact continuous_const
  have hlink (l : LatticeLink (ι → ZMod (L * M₁)) ι) (hl : l ∈ doubleBlockLinks L M₁ c₁) :
      (⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M)
        ((exists_lift_of_mem_doubleBlockLinks h3 hl).choose - blockCentreLift L c₁.site), l.dir⟩ :
          LatticeLink (ι → ZMod (L * M)) ι) ∈ doubleBlockLinks L M c := by
    have hs := (exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
    have hv := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.1
    have hv' := sub_blockCentreLift_mem_integerBox c₁.site c₁.dir hs.2.1
    rw [add_sub_right_comm] at hv'
    exact mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hv'
  have hmaps : Set.MapsTo T
      {W | ∀ l ∈ doubleBlockLinks L M c,
        ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ}
      {W | ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} :=
    fun W hW l ↦ by
      by_cases hl : l ∈ doubleBlockLinks L M₁ c₁
      · simp only [T, hl, ↓reduceDIte]
        exact hW _ (hlink l hl)
      · simp only [T, hl, ↓reduceDIte, OneMemClass.coe_one, sub_self, norm_zero]
        exact hρ
  have hTv (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) (v : ι → ℤ)
      (ν : ι)
      (hv : v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν'))
      (hv' : v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν')) :
      T W ⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ =
        W ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ := by
    have hl : (⟨torusBlockCenter L M₁ c₁.site + ZMod.torusCast (L * M₁) v, ν⟩ :
        LatticeLink (ι → ZMod (L * M₁)) ι) ∈ doubleBlockLinks L M₁ c₁ :=
      mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M₁) c₁.site c₁.dir hv hv'
    have hs := (exists_lift_of_mem_doubleBlockLinks h3 hl).choose_spec
    have hmem : blockCentreLift L c₁.site + v ∈
        integerBox (blockBoxLow L c₁.site) (blockBoxHigh L c₁.site c₁.dir L) := fun ν' ↦ by
      have := hv ν'
      simp only [blockBoxLow, blockBoxHigh, Pi.add_apply]
      constructor <;> linarith [this.1, this.2]
    have heq := eq_of_torusCast_eq_of_mem_integerBox h3 c₁.site c₁.dir hs.1 hmem (by
      rw [hs.2.2, map_add, torusCast_blockCentreLift])
    simp only [T, hl, ↓reduceDIte]
    rw [heq, add_sub_cancel_left]
  have hTe (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :
      𝓐 M W c = 𝓐 M₁ (T W) c₁ :=
    h𝓐.apply_eq_of_box hM h0₁ W (T W) c c₁ rfl fun v ν hv hv' ↦ (hTv W v ν hv hv').symm
  exact ((hC c₁).comp hTc.continuousOn hmaps).congr fun W _ ↦ hTe W

/-- **The continuity hypothesis `hcont` for every member** (CMP 98 (11) covariance with a FIXED
gauge, and continuity near the flat field): there is `ρ > 0` such that on every torus `M ≥ M₀`
the average on a coarse link `c` is continuous on the fields that have SOME gauge transform with
every link of the double block of `c` within `ρ` of `1`. At a field `W₀` of that set with gauge
`g`, `𝓐 W c = g(c₋')⁻¹ 𝓐(W^g) c g(c₊')` for every `W` (the field `gaugeTransform`), `W ↦ W^g` is
continuous and maps a neighbourhood of `W₀` into the near set of
`IsBlockAverage.exists_continuousOn_apply_of_near_one`. The gauge need not depend on the field. -/
theorem IsBlockAverage.exists_continuousOn_apply_of_gaugeTransform_near {L M₀ : ℕ} [NeZero L]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ c : LatticeLink (ι → ZMod M) ι,
      ContinuousOn (fun W ↦ 𝓐 M W c)
        {W | ∃ g : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ,
          ∀ l ∈ doubleBlockLinks L M c, ‖((LatticeGauge.gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g W l : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ < ρ} := by
  obtain ⟨ρ, hρ, hD⟩ := h𝓐.exists_continuousOn_apply_of_near_one
  refine ⟨ρ, hρ, fun M _ hM c W₀ hW₀ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hW₀
  have hgtc : Continuous (LatticeGauge.gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) g :
      (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :=
    continuous_pi fun l ↦ by
      simp only [gaugeTransform_apply]
      exact (continuous_const.mul (continuous_apply l)).mul continuous_const
  have hOo : IsOpen {W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ |
      ∀ l ∈ doubleBlockLinks L M c,
        ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} := by
    have e : {W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ |
        ∀ l ∈ doubleBlockLinks L M c,
          ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} =
        ⋂ l ∈ doubleBlockLinks L M c,
          {W | ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ} := by
      ext W
      simp
    rw [e]
    exact isOpen_biInter_finset fun l _ ↦ isOpen_lt (continuous_norm.comp
      ((continuous_subtype_val.comp (continuous_apply l)).sub continuous_const)) continuous_const
  have hcov (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :
      𝓐 M W c = (g (torusBlockCenter L M c.site))⁻¹ *
        𝓐 M (LatticeGauge.gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) g W) c *
          g (torusBlockCenter L M (LatticeLink.target (Pi.single · 1) c)) := by
    rw [h𝓐.gaugeTransform M g W, gaugeTransform_apply]
    simp only [Function.comp_apply]
    group
  have hat : ContinuousAt (fun W ↦ 𝓐 M (LatticeGauge.gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) g W) c) W₀ :=
    ((hD M hM c).continuousAt (hOo.mem_nhds hg)).comp hgtc.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  rw [show (fun W ↦ 𝓐 M W c) = fun W ↦ (g (torusBlockCenter L M c.site))⁻¹ *
      𝓐 M (LatticeGauge.gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) g W) c *
        g (torusBlockCenter L M (LatticeLink.target (Pi.single · 1) c)) from funext hcov]
  exact (continuousAt_const.mul hat).mul continuousAt_const

/-! ### The averages of a member along the tower are continuous near regular fields -/

/-- **The averages of a member along the tower are continuous near a set of sites** (the
carrier's `continuousOn_finestAverage_apply_of_near`, D2 (b5) (i) at (0.4), TRANSFERRED to every
member of `IsBlockAverage`; CMP 98 Proposition 1 near the blocks with the continuity of each step):
there are `C₀ ≥ 0`, `ϖ₀ > 0`, fixed before the tower, such that for every tower whose coarsest
level `i` has side `≥ max M₀ 3`, sets of sites `Z j` closed under "within `2 (d + 1) L` of a block
centre of `Z j`", and bounds `0 ≤ δ (j + 1) ≤ ϖ₀` with `L² δ (j + 1) + C₀ δ (j + 1)² ≤ δ j`: if on
the set `R` of finest fields every plaquette at a site of `Z K` is within `δ K` of `1`, then on
`R` the average on level `i` is continuous on every link from `Z i`, and its plaquettes at the
sites of `Z i` are within `δ i` of `1`. No quantitative field of the class is used. -/
theorem IsBlockAverage.exists_continuousOn_finestAverage_apply_of_near {L M₀ : ℕ} [NeZero L]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i : ℕ), i ≤ K →
      M₀ ≤ towerSize L N i → 3 ≤ towerSize L N i →
      ∀ (R : Set (LevelField ι n L N K)) (Z : (j : ℕ) → Set (ι → ZMod (towerSize L N j)))
        (δ : ℕ → ℝ),
      (∀ j, i ≤ j → j < K → ∀ z ∈ Z j, ∀ x : ι → ZMod (towerSize L N (j + 1)),
        torusDist x (torusBlockCenter L (towerSize L N j) z) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) → x ∈ Z (j + 1)) →
      (∀ j, i ≤ j → j < K → 0 ≤ δ (j + 1) ∧ δ (j + 1) ≤ ϖ₀ ∧
        (L : ℝ) ^ 2 * δ (j + 1) + C₀ * δ (j + 1) ^ 2 ≤ δ j) →
      (∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Z K →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ K) →
      (∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site ∈ Z i →
          ContinuousOn (fun U ↦ finestAverage L N i U c
            fun j (V : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) V) R) ∧
        ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι, p.site ∈ Z i →
          ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N i U b
            fun j (V : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) V) p :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ i := by
  classical
  obtain ⟨C₀, ϖ₁, hC₀, hϖ₁, Hg⟩ := h𝓐.exists_norm_plaquetteHolonomy_sub_one_le_of_near
  obtain ⟨ρ, hρ, Hc⟩ := h𝓐.exists_continuousOn_apply_of_gaugeTransform_near
  have hk0 : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) := by positivity
  refine ⟨C₀, min ϖ₁ (ρ / (((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) + 1)), hC₀,
    lt_min hϖ₁ (by positivity), fun N _ K i hiK hM hM3 R Z δ hZ hδ hK ↦ ?_⟩
  have hside (j : ℕ) (hj : i ≤ j) : M₀ ≤ towerSize L N j ∧ 3 ≤ towerSize L N j :=
    ⟨le_towerSize_of_le hM hj, le_towerSize_of_le hM3 hj⟩
  have hr2 : (((Fintype.card ι + 2) * L : ℕ) : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L (by omega)
  refine continuousOn_finestAverage_apply_of_near_of_local hiK
    (fun j (V : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) V) Z δ
    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
    (fun j c ↦ {l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι |
      l ∈ doubleBlockLinks L (towerSize L N j) c})
    (fun j c ↦ {V : LevelField ι n L N (j + 1) |
      ∃ g : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ,
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
          l ∈ doubleBlockLinks L (towerSize L N j) c →
            ‖((LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              g V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ρ})
    hZ ?_ ?_ ?_ ?_ ?_ hK
  · -- the read links lie in the box of the pair of blocks, within `2 (d + 1) L` of the centre
    intro j hij _ c l hl
    obtain ⟨-, -, -, hdist⟩ := doubleBlockBox_geometry (ι := ι) (L := L) (hside j hij).2 c
    obtain ⟨m, hm, -, hml⟩ := exists_lift_of_mem_doubleBlockLinks (hside j hij).2 hl
    have h := hdist m hm
    rw [hml] at h
    exact h
  · -- locality of the average and of the domain
    intro j hij _ c V V' hVV'
    have := (hside j hij).1
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, fun l hl ↦ ?_⟩, h𝓐.congr _ V V' c fun l hl ↦ hVV' l hl⟩
    rw [gaugeTransform_apply, ← hVV' l hl, ← gaugeTransform_apply]
    exact hg l hl
  · -- continuity on the domain
    intro j hij _ c
    exact Hc (towerSize L N j) (hside j hij).1 c
  · -- the domain: the comb gauge from the centre of the block
    intro j hij hjK c V hV
    obtain ⟨hδ0, hδϖ, -⟩ := hδ j hij hjK
    refine ⟨combGauge Finset.univ.toList
      (ZMod.torusCast (L * towerSize L N j) (blockCentreLift L c.site)) V, fun l hl ↦
        (norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks (hside j hij).2 hδ0
          hV hl).trans_lt ?_⟩
    have h1 : δ (j + 1) ≤ ρ / (((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) + 1) :=
      hδϖ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    have h3 : ((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) *
        (ρ / (((Fintype.card ι - 1 : ℕ) : ℝ) * (2 * L : ℕ) + 1)) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- growth: (51) on the ball
    intro j hij hjK V p hV
    obtain ⟨-, hδϖ, hgrow⟩ := hδ j hij hjK
    exact (Hg (towerSize L N j) (hside j hij).1 (hside j hij).2 p V (δ (j + 1))
      (fun q hq ↦ hV q (hq.trans hr2)) (hδϖ.trans (min_le_left _ _))).trans hgrow

/-- **Witness of the bound hypotheses**: for `C₀ ≥ 0`, `ϖ₀ > 0` and every depth there is `a > 0`
such that the geometric bounds `δ j = a (2 L²)^{K - j}` (nonzero) satisfy `0 ≤ δ (j + 1) ≤ ϖ₀`
and `L² δ (j + 1) + C₀ δ (j + 1)² ≤ δ j` for `j < K`. -/
theorem exists_pos_geometric_plaquetteBounds {L : ℕ} [NeZero L] {C₀ ϖ₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hϖ₀ : 0 < ϖ₀) (K : ℕ) :
    ∃ a > 0, ∀ j, j < K →
      0 ≤ a * (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) ∧
        a * (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) ≤ ϖ₀ ∧
        (L : ℝ) ^ 2 * (a * (2 * (L : ℝ) ^ 2) ^ (K - (j + 1))) +
            C₀ * (a * (2 * (L : ℝ) ^ 2) ^ (K - (j + 1))) ^ 2 ≤
          a * (2 * (L : ℝ) ^ 2) ^ (K - j) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hq : (1 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
  have hm : 0 < min ϖ₀ ((L : ℝ) ^ 2 / (C₀ + 1)) := lt_min hϖ₀ (by positivity)
  refine ⟨min ϖ₀ ((L : ℝ) ^ 2 / (C₀ + 1)) / (2 * (L : ℝ) ^ 2) ^ K, by positivity,
    fun j hjK ↦ ?_⟩
  have hqK : 0 < (2 * (L : ℝ) ^ 2) ^ K := by positivity
  have ht : (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) ≤ (2 * (L : ℝ) ^ 2) ^ K :=
    pow_le_pow_right₀ hq (by omega)
  have hx : min ϖ₀ ((L : ℝ) ^ 2 / (C₀ + 1)) / (2 * (L : ℝ) ^ 2) ^ K *
      (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) ≤ min ϖ₀ ((L : ℝ) ^ 2 / (C₀ + 1)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hqK]
    exact mul_le_mul_of_nonneg_left ht hm.le
  have hsucc : (2 * (L : ℝ) ^ 2) ^ (K - j) =
      (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) * (2 * (L : ℝ) ^ 2) := by
    rw [← pow_succ]
    congr 1
    omega
  generalize hX : min ϖ₀ ((L : ℝ) ^ 2 / (C₀ + 1)) / (2 * (L : ℝ) ^ 2) ^ K *
    (2 * (L : ℝ) ^ 2) ^ (K - (j + 1)) = x at hx
  have hx0 : 0 ≤ x := by rw [← hX]; positivity
  have hxL : x ≤ (L : ℝ) ^ 2 / (C₀ + 1) := hx.trans (min_le_right _ _)
  have hCx : C₀ * x ≤ (L : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hxL
    nlinarith
  rw [hsucc, ← mul_assoc, hX]
  refine ⟨hx0, hx.trans (min_le_left _ _), ?_⟩
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hCx)]

/-- **The continuity of the averages along the tower at the Lie-mean `𝓜`** (the member at
`M₀ = 3`, `isBlockAverage_lieMeanExtendedBlockAverageMap`), at every threshold, every rank and
every dimension, from a coarsest level of side `≥ 3`. -/
theorem exists_continuousOn_finestAverage_lieMeanExtendedBlockAverageMap_apply_of_near
    {L : ℕ} [NeZero L] {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i : ℕ), i ≤ K →
      3 ≤ towerSize L N i →
      ∀ (R : Set (LevelField ι n L N K)) (Z : (j : ℕ) → Set (ι → ZMod (towerSize L N j)))
        (δ : ℕ → ℝ),
      (∀ j, i ≤ j → j < K → ∀ z ∈ Z j, ∀ x : ι → ZMod (towerSize L N (j + 1)),
        torusDist x (torusBlockCenter L (towerSize L N j) z) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) → x ∈ Z (j + 1)) →
      (∀ j, i ≤ j → j < K → 0 ≤ δ (j + 1) ∧ δ (j + 1) ≤ ϖ₀ ∧
        (L : ℝ) ^ 2 * δ (j + 1) + C₀ * δ (j + 1) ^ 2 ≤ δ j) →
      (∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Z K →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ K) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site ∈ Z i →
        ContinuousOn (fun U ↦ finestAverage L N i U c
          fun j (V : LevelField ι n L N (j + 1)) ↦
            lieMeanExtendedBlockAverageMap ω L (towerSize L N j) V) R := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_lieMeanExtendedBlockAverageMap
    hT).exists_continuousOn_finestAverage_apply_of_near
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i hiK hN3 R Z δ hZ hδ hK ↦
    (h N K i hiK hN3 hN3 R Z δ hZ hδ hK).1⟩

end LatticeGauge
