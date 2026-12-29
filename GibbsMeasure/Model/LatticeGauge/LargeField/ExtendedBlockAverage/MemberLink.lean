/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Member

/-!
# The extended block average: the links of its averages near a block

The extended block average `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω L`
(`theorem_0_complete_account_raw_I.tex` (5d883a6) L808–842) is a member of
`LatticeGauge.IsBlockAverage L 3` for all small tolerances
(`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`), so the link statements
of the class (`BlockAverageClassLink`) hold for it. T. Bałaban, CMP 109 (1987), p. 254, after
(0.12), asserts without proof that "all results of the paper [12] are valid" for the symmetrised
average; the link statements below are the carrier's localisation of CMP 98 Propositions 1–2 to a
block (`norm_levelFieldN_sub_one_le_of_near`), at this map.

* `eventually_exists_norm_torusSpecialUnitaryExtendedBlockAverageMap_sub_one_le_of_near`: the
  one-step link bound `C δ + L b` on coarse tori of side at least `3`.
* `eventually_exists_norm_finestAverage_extended_sub_one_le_of_near`: **the links of the levels
  inside a small block** along the tower of `𝓜`, constants `c₀, c₁` chosen after `r`, `ε`, `ω`
  and before the base torus, the depth, the field, the site and the scale; levels `i ≥ 1` on
  towers with `3 ≤ L N`.
* `eventually_exists_norm_finestAverage_extended_specialUnitaryField_sub_one_le_of_near`: the
  link statement at the small fields `exp (i Z₀)`, at constants of its own, with the regime as a
  hypothesis.
* `eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness`: ONE pair
  `c₀, c₁` carrying the link statement at `𝓜` and, at the same `c₀`, for every scale `j` a
  `θ > 0` in the regime such that every field `exp (i Z₀)` with `‖Z₀‖ ≤ θ` meets the plaquette
  and link premises at `a = 4 θ`.
* `eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near`: the statement at
  the constants of the order of choice (`rBary`, `εBary`, `thresholdOfTolerance … εBary`), for
  every rank, far enough along the order; the constants read `L`, `rBary`, `εBary` only.

**Constants.** `c₀`, `c₁` depend on `d`, `n`, `L` and on `r`, `ε`, `ω`; constants uniform in `ω`
are OWED (lgt `docs/ym/Divergences.md`, the row of CMP 109 p. 254).

**The guard.** `M₀ = 3`: on the tower over `N = 2` (YM4's torus `(ℤ/2L^p)⁴`, `L ≥ 2`) every level
`i ≥ 1` is covered and the step onto the level `0` (side `2`) is never applied by these
statements.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The one-step link bound at the extended block average**: for all small `r`, then all small
`ε`, and every threshold `ω > 0` there are `C ≥ 0`, `δ₀ > 0`, chosen before the torus, the link
and the field, such that on every coarse torus of side `M ≥ 3`, if every fine plaquette within
`2 (d + 1) L` of the centre of the block of `c.site` is within `δ`, `0 ≤ δ ≤ δ₀`, of `1` and the
`L` links of the straight transport of `c` are within `b` of `1`, then
`‖𝓜 U (c) - 1‖ ≤ C δ + L b` (the coefficient of `b` is exactly `L`). The instance of
`IsBlockAverage.exists_norm_sub_one_le_of_near` at the member
`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`; `C`, `δ₀` depend on `d`,
`n`, `L` and on `r`, `ε`, `ω`. -/
theorem eventually_exists_norm_torusSpecialUnitaryExtendedBlockAverageMap_sub_one_le_of_near :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (M : ℕ) [NeZero M], 3 ≤ M →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (δ b : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          torusDist p.site (torusBlockCenter L M c.site) ≤
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) →
        (∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)),
          ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ b) →
        ‖((torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U c :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ C * δ + L * b := by
  filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨C, δ₀, hC, hδ₀, h⟩ := (hε ω hω).exists_norm_sub_one_le_of_near
  exact ⟨C, δ₀, hC, hδ₀, fun M _ hM U c δ b hδ0 hδ hp hl ↦ h M hM hM U c δ b hδ0 hδ hp hl⟩

/-- **The links of the levels inside a small block, along the tower of the extended block
average** (the carrier's localisation of T. Bałaban's CMP 98 (1985), 17, Propositions 1–2, p. 26,
to a block, `norm_levelFieldN_sub_one_le_of_near`, at `𝓜`; asserted for the average (0.12) in
CMP 109 p. 254 only through "all results of the paper [12] are valid for it"): for `L ≥ 2`, all
small `r`, then all small `ε`, and every threshold `ω > 0` there are `c₀, c₁ ≥ 0`, chosen before
the base torus, the depth, the field, the site and the scale, such that on every base torus with
`3 ≤ L N`, for every depth `K`, fine site `c`, `j ≤ K` and `a ≥ 0` with `c₀ L^{2j} a ≤ 1`: if the
finest plaquettes within `4 (d + 1) L^j` of `c` are within `a` of `1` and the finest links with
both ends in the block of level `K - j` of `c` are within `d L^j a` of `1`, then every link of
level `i ∈ (K - j, K]` with both ends in that block has the `𝓜`-average within
`L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1`. The instance of
`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near` at the member
`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap` (`M₀ = 3`). `c₀`, `c₁`
depend on `d`, `n`, `L` and on `r`, `ε`, `ω`; the radius is explicit. Only the levels
`i > K - j ≥ 0` are read: the step onto the level `0` is never applied, and on the tower over
`N = 2` with `L ≥ 2` (`3 ≤ 2 L`) every level `i ≥ 1` is covered. This statement together with a
witness of its premises at the same constants:
`eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness`. -/
theorem eventually_exists_norm_finestAverage_extended_sub_one_le_of_near (hL : 2 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N K : ℕ) [NeZero N], 3 ≤ L * N →
      ∀ (U : LevelField ι n L N K) (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
      ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ a) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          Fintype.card ι * (L : ℝ) ^ j * a) →
      ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        ‖((finestAverage L N i U l fun m (V : LevelField ι n L N (m + 1)) ↦
            torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N m) V :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
            c₁ * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨c₀, c₁, h0, h1, h⟩ := (hε ω hω).exists_norm_finestAverage_sub_one_le_of_near hL
  exact ⟨c₀, c₁, h0, h1, fun N K _ hN ↦ h N K hN hN⟩

/-- **The link statement at the extended block average at small fields**: for `L ≥ 2`, all small
`r`, then all small `ε`, and every threshold `ω > 0` there are `c₀, c₁ ≥ 0` such that on every
tower with `3 ≤ L N`, for every finest field `exp (i Z₀)`, `Z₀` traceless Hermitian with
`‖Z₀‖ ≤ θ` on every link, every fine site `c` and every `j ≤ K` with `c₀ L^{2j} 4 θ ≤ 1`, every
link of level `i ∈ (K - j, K]` in the block of level `K - j` of `c` has the `𝓜`-average within
`L^{K-i} d L^j 4 θ + c₁ L^{2(K-i)} 4 θ` of `1`. The instance of
`IsBlockAverage.exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near` at the member
`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`. This statement binds its
own `c₀, c₁` (it does not tie them to the constants of
`eventually_exists_norm_finestAverage_extended_sub_one_le_of_near`) and takes the regime as a
hypothesis. The link statement together with a `θ > 0` in the regime whose small fields meet its
premises, at ONE pair of constants:
`eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness`. -/
theorem eventually_exists_norm_finestAverage_extended_specialUnitaryField_sub_one_le_of_near
    (hL : 2 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N K : ℕ) [NeZero N], 3 ≤ L * N →
      ∀ (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (hZ₀ : fieldStar Z₀ = Z₀)
        (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)) (θ : ℝ),
        (∀ l, ‖Z₀ l‖ ≤ θ) → ∀ (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
        c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 →
        ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((finestAverage L N i (specialUnitaryField Z₀ hZ₀ ht₀) l
              fun m (V : LevelField ι n L N (m + 1)) ↦
                torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N m) V :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * (4 * θ)) +
              c₁ * ((L : ℝ) ^ (2 * (K - i)) * (4 * θ)) := by
  filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨c₀, c₁, h0, h1, h⟩ :=
    (hε ω hω).exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near hL
  exact ⟨c₀, c₁, h0, h1, fun N K _ hN ↦ h N K hN hN⟩

/-- **The links of the levels inside a small block along the tower of the extended block average,
with a witness of the premises at the same constants**: for `L ≥ 2`, all small `r`, then all
small `ε`, and every threshold `ω > 0` there are `c₀, c₁ ≥ 0` such that (1) the statement of
`eventually_exists_norm_finestAverage_extended_sub_one_le_of_near` holds at `c₀, c₁` (towers with
`3 ≤ L N`), and (2) at the same `c₀`, for every scale `j` there is `θ > 0` with
`c₀ L^{2j} 4 θ ≤ 1` such that on every tower every finest field `exp (i Z₀)`, `Z₀` traceless
Hermitian with `‖Z₀‖ ≤ θ` on every link, has every plaquette within `4 θ` of `1` and every link
within `d L^j 4 θ` of `1`: for these fields the premises of (1) at `a = 4 θ` hold together (the
regime is the one premise that depends on the constants; the proof's `θ = (4 (c₀ + 1) L^{2j})⁻¹`
reads only `c₀`, `L` and `j`; the statement chooses `θ` after `c₀`, `c₁` and `j`, before the torus,
the depth and the field).
The instance of `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness` at the
member `eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`. The statement
quantifies over the family `Z₀` (`Z₀ = 0` is one member); no particular non-constant field is
exhibited. The same at the constants of the order of choice is not stated in this file. -/
theorem eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness
    (hL : 2 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      (∀ (N K : ℕ) [NeZero N], 3 ≤ L * N →
        ∀ (U : LevelField ι n L N K) (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
        ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * (L : ℝ) ^ j →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ a) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            Fintype.card ι * (L : ℝ) ^ j * a) →
        ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((finestAverage L N i U l fun m (V : LevelField ι n L N (m + 1)) ↦
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N m) V :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
              c₁ * ((L : ℝ) ^ (2 * (K - i)) * a)) ∧
      ∀ j : ℕ, ∃ θ : ℝ, 0 < θ ∧ c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 ∧
        ∀ (N K : ℕ) (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
          (hZ₀ : fieldStar Z₀ = Z₀)
          (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)),
          (∀ l, ‖Z₀ l‖ ≤ θ) →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z₀ hZ₀ ht₀) p :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 4 * θ) ∧
          ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ‖((specialUnitaryField Z₀ hZ₀ ht₀ l : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * (4 * θ) := by
  filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨c₀, c₁, h0, h1, H, Hw⟩ :=
    (hε ω hω).exists_norm_finestAverage_sub_one_le_of_near_and_witness hL
  exact ⟨c₀, c₁, h0, h1, fun N K _ hN ↦ H N K hN hN, Hw⟩

/-- **The links of the levels inside a small block at the constants of the order of choice**:
for every rank `N` (fixed before the order of choice), far enough along the order of choice with
the class constant (`EventuallyChosenAt`; only the letters `L`, `rBary`, `εBary` are read), for
`L ≥ 2` there are `c₀, c₁ ≥ 0` such that the statement of
`eventually_exists_norm_finestAverage_extended_sub_one_le_of_near` holds along the tower of the
one-step maps `torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
(thresholdOfTolerance … 𝔭.εBary) L`, `d = 4`, over every base torus `N'` with `3 ≤ L N'` (the
tower over `N' = 2`: every `L ≥ 2`). From `eventuallyChosenAt_isBlockAverage_extended` and
`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near`. The constants are chosen after `L`,
`rBary`, `εBary` and before every later letter of the order (the property reads no later
letter). That the regime `c₀ L^{2j} a ≤ 1` holds at a later letter of the order is NOT stated
here. Only the levels `i > K - j ≥ 0` are read: the step onto the level `0` is never applied. -/
theorem eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N' K : ℕ) [NeZero N'], 3 ≤ L * N' →
      ∀ (U : LevelField (Fin 4) (Fin N) L N' K) (c : Fin 4 → ZMod (towerSize L N' K)) (j : ℕ),
        j ≤ K → ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        torusDist p.site c ≤ 4 * (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        towerIndex L N' K (K - j) l.site = towerIndex L N' K (K - j) c →
        towerIndex L N' K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N' K (K - j) c →
        ‖((U l : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * a) →
      ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' i)) (Fin 4),
        towerIndex L N' i (K - j) l.site = towerIndex L N' K (K - j) c →
        towerIndex L N' i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N' K (K - j) c →
        ‖((finestAverage L N' i U l fun m (V : LevelField (Fin 4) (Fin N) L N' (m + 1)) ↦
            torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L N' m) V :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card (Fin 4) * (L : ℝ) ^ j * a) +
            c₁ * ((L : ℝ) ^ (2 * (K - i)) * a) :=
  (eventuallyChosenAt_isBlockAverage_extended N).mono fun L 𝔭 _ _ h ↦ by
    intro hL0 hL
    obtain ⟨c₀, c₁, h0, h1, H⟩ := (@h hL0).exists_norm_finestAverage_sub_one_le_of_near hL
    exact ⟨c₀, c₁, h0, h1, fun N' K _ hN ↦ H N' K hN hN⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventually_exists_norm_torusSpecialUnitaryExtendedBlockAverageMap_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_exists_norm_torusSpecialUnitaryExtendedBlockAverageMap_sub_one_le_of_near

/-- info:
'LatticeGauge.eventually_exists_norm_finestAverage_extended_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_exists_norm_finestAverage_extended_sub_one_le_of_near

/-- info:
'LatticeGauge.eventually_exists_norm_finestAverage_extended_specialUnitaryField_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_exists_norm_finestAverage_extended_specialUnitaryField_sub_one_le_of_near

/-- info:
'LatticeGauge.eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_exists_norm_finestAverage_extended_sub_one_le_of_near_and_witness

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near
