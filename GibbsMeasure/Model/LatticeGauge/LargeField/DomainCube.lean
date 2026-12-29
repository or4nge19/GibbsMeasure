/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeAxialGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteBlocks

/-!
# The cube of CMP 102b §F in a domain sequence: (144)–(146) on the space (6)

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), §F, F.md:3–15:
"Let us take a cube `□` intersecting `Ω_j` but not `Ω_{j+1}` … `𝔖̃` is a cube with
`dist(□, 𝔖̃^c) = 2 R₁ M₁ L^j η`. Thus … `𝔖̃ ⊂ B^{j-1}(Λ_{j-1}) ∪ B^j(Λ_j) ⊂ Ω_{j-1}` … The
configuration `U_k` belongs to the space (2) with `ε₀` sufficiently small, hence `U′_k` satisfies
the conditions (2) on `𝔖̃` with `L² ε₀ η²` on the right-hand side. This, Proposition 2 from [4],
and the generalized axial gauge conditions imply (145) … The inequality (1.65) [6] implies further
(146)". CMP 99a §F (F.md:25) makes the geometry explicit: "We assume that `RM` is bigger than
`R₁M₁`, for example `L^{-1} R M > 2 d R₁ M₁`, thus we have `𝔖̃ ⊂ Ω_{k-1}`".

On the carrier the cube of a site `x₀ ∈ Ω_{j+1}` (layer `j + 1 ≥ 1`) lives on the levels
`m ≤ i ≤ m + (j + 1)` of the tower whose finest level is `m + (j + 1)`: its links on the level `i`
are those whose site has its site of level `m` within `R` of `y`, the site of level `m` of `x₀`
(an `ℓ¹` ball of the level `m`, `torusDist`).

* `IsDomainSequence.mem_of_torusDist_le`: **CMP 102b (1) in the torus distance**: the `ℓ¹` ball of
  radius `ϱ L^j` about a site of `Ω_{j+1}` lies in `Ω_j`;
* `IsDomainSequence.two_mul_lt_card_mul_towerSize_of_notMem`,
  `IsDomainSequence.two_mul_succ_le_towerSize_of_notMem`: **a site outside `Ω_j` forces a large
  torus** (`2 ϱ L^j < d · |T|`); hence the coarse torus of the cube has side `> 2 (R + 1)` for
  `d L (R + 1) ≤ ϱ`;
* `IsDomainSequence.cube_or_next_index`: **CUBE-INNER, the cube of the next index** (F.md:3–9
  corrected): for `x₀ ∉ Ω_{j+2}` and `r + r' ≤ ϱ L^{j+2}`, either the ball of radius `r` about
  `x₀` avoids `Ω_{j+2}`, or some `x₁ ∈ Ω_{j+2}` within `r` of `x₀` has its ball of radius `r'`
  outside `Ω_{j+3}` (the source's `𝔖̃ ⊂ B^{j-1}(Λ_{j-1}) ∪ B^j(Λ_j)` fails for cubes close to the
  next domain; they are the cubes of the next index); witness
  `cube_or_next_index_hypotheses_empty`;
* `norm_plaquetteHolonomy_sub_one_le_of_site_mem`: **(2) on `Ω_j` at the scale of the cube**: a
  field of the space (6) at `ε₀` (`domainRegularSet` of the domains after `k` steps, any link
  observable) has its plaquettes with site in `Ω_j`, `j ≤ k`, within `L² ε₀ L^{-2(j+1)}` of `1`
  (F.md:7, "`L² ε₀ η²`" at the scale `L^{j+1}` of the cube);
* `towerIndex_levelCenter`, `torusDist_levelCenter_towerIndex_le`, `sum_range_pow_le`,
  `cube_radius_center_le`, `cube_radius_block_le`: geometry of the iterated block centres and the
  radii of the read cones;
* `exists_gaugeTransform_cube_of_mem_domainRegularSet`: **CMP 102b (145)–(146) for a configuration
  of the space (6)** on the cube of `x₀`, with `α₀ = L² ε₀`: for
  `L (R + 3 d + 2 + (2 d + 3) L) ≤ ϱ` the read cones of the cube lie in `Ω_j`
  (F.md:7, "`𝔖̃ ⊂ Ω_{j-1}`"), so the hypotheses of
  `exists_gaugeTransform_norm_finestAverage_sub_one_le` hold; witness
  `cube_hypotheses_of_flat`;
* `isMixedPlaquette_of_corners`: the plaquettes of `Λ_j` from their corners (CMP 102b (7));
* `norm_finestAverage_cube_sub_one_le_of_mixedCurvatureSmall`: **CMP 102b (160) in the gauge of the
  cube, reduced to the plaquettes of `□′`**: with `Ω₀` the torus and the data satisfying (7) at
  `ε₁`, the coarse plaquettes over `Ω_{j+1}` (`□″`) are plaquettes of `Λ_{j+1}`, and the plaquettes
  over two blocks of `□′` on the next level are plaquettes of `Λ_j`; the axial gauge from `y` and
  the local Lemma 1 give `|Ū′^m - 1| ≤ R max(ε₁, δ)` and `|Ū′^{m+1} - 1| ≤ R max(ε₁, δ) + C_L ε₁`,
  `δ` a bound of the coarse plaquettes of `□′`;
* `norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks`: **the plaquettes of `□′`**
  (F.md:117): from (7) on the plaquettes of `Λ_j` in the four blocks of their corners, CMP 98
  Proposition 1 on the four blocks (`AveragePlaquetteBlocks`) gives `L² ε₁ + C₀ (L² ε₁)²`, on every
  torus: `norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks` lifts the
  four-block Proposition 1 along the cover `(ℤ/LqN)^ι → (ℤ/LN)^ι` (`torusBlockIndex_torusReduce`,
  `torusSpecialUnitaryBlockAverageMap_comp_torusReduce`; SMALL-TORUS for P1-BLOCK);
* `exists_gaugeTransform_cube_of_mem_domainRegularSet_of_mixedCurvatureSmall`: **L1 in one gauge**:
  (145), (146) and (160) for one gauge transform, `|Ū′^m - 1| ≤ R · 2 L² ε₁` (the source's
  `2 L² ε₁` on `□′`), the ball of `(160)` in `Ω_j` by the separation; witness of its data
  hypotheses `cube_data_hypotheses_of_flat`;
* `Multiscale.layer_mono`, `linkLayer_mono`, `plaquetteLayer_mono`,
  `domainRegularSet_subset_of_le`, `domainRegularSet_subset_inter`: **CMP 102b (150), first
  conjunct**: the space (6) at `ε₀` lies in the space of the local domains `Ω_j ∩ B_j` of a cube
  (the nested boxes of CMP 102b (144) are rs57's `torusBox` tower,
  `isDomainSequence_inter_patchBox`, a domain sequence with the source's collars).

**Torus size.** The cube needs the coarse torus of side `≥ 2 (R + 1)` (`hRM`). It follows from the
separation when `Ω_j` is not the whole torus (`two_mul_succ_le_towerSize_of_notMem`). When
`Ω_j` is the whole torus and the torus is small, the cube of the source wraps around the torus and
(145) is not available (a flat field with a nontrivial Polyakov loop has every plaquette `1`); the
source assumes tacitly a torus larger than its cubes (Divergences E2-ROUTE, SMALL-TORUS).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **CMP 102b (1) in the torus distance** (CMP 99a (1.4): `(L^j η)^{-1} dist(Ω_j^c, Ω_{j+1}) >
R M₁`, `ϱ = R M₁`, `η = 1` on the finest torus): the `ℓ¹` ball of radius `ϱ L^j` about a site of
`Ω_{j+1}` lies in `Ω_j` (the graph distance is at most `torusDist`,
`Multiscale.dist_le_torusDist`). -/
theorem IsDomainSequence.mem_of_torusDist_le (hΩ : IsDomainSequence L N K M ϱ Ω) {j : ℕ}
    (hjK : j < K) {x z : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω (j + 1))
    (hz : torusDist z x ≤ ϱ * (L : ℝ) ^ j) : z ∈ Ω j := by
  by_contra h
  have h1 := hΩ.separated j hjK z h x hx
  have h2 := Multiscale.dist_le_torusDist z x
  linarith

/-- **A site outside `Ω_j` forces a large torus**: with a site of `Ω_{j+1}` at distance
`> ϱ L^j` (CMP 102b (1)) and every `ℓ¹` distance of the torus at most `d ⌊|T|/2⌋`,
`2 ϱ L^j < d |T|`. -/
theorem IsDomainSequence.two_mul_lt_card_mul_towerSize_of_notMem
    (hΩ : IsDomainSequence L N K M ϱ Ω) {j : ℕ} (hjK : j < K) {x z : ι → ZMod (towerSize L N K)}
    (hx : x ∈ Ω (j + 1)) (hz : z ∉ Ω j) :
    2 * (ϱ * (L : ℝ) ^ j) < Fintype.card ι * towerSize L N K := by
  have h1 := hΩ.separated j hjK z hz x hx
  have h2 := Multiscale.dist_le_torusDist z x
  have h3 : torusDist z x ≤ Fintype.card ι * ((towerSize L N K / 2 : ℕ) : ℝ) := by
    rw [torusDist]
    calc ∑ ν, ((z ν - x ν).valMinAbs.natAbs : ℝ)
        ≤ ∑ _ν : ι, ((towerSize L N K / 2 : ℕ) : ℝ) :=
          sum_le_sum fun ν _ ↦ by exact_mod_cast ZMod.natAbs_valMinAbs_le _
      _ = Fintype.card ι * ((towerSize L N K / 2 : ℕ) : ℝ) := by simp
  have h4 : ((towerSize L N K / 2 : ℕ) : ℝ) * 2 ≤ towerSize L N K := by
    exact_mod_cast Nat.div_mul_le_self _ 2
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h4 hd
  linarith

/-- **The coarse torus of the cube is large if `Ω_j` is not the whole torus**: on the tower of
finest level `m + (j + 1)`, a site of `Ω_{j+1}`, a site outside `Ω_j` and `d L (R + 1) ≤ ϱ` give
`2 (R + 1) ≤ |T^{(m)}|` (`two_mul_lt_card_mul_towerSize_of_notMem`). -/
theorem IsDomainSequence.two_mul_succ_le_towerSize_of_notMem {m j : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + (j + 1))))}
    (hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ Ω) {x z : ι → ZMod (towerSize L N (m + (j + 1)))}
    (hx : x ∈ Ω (j + 1)) (hz : z ∉ Ω j) {R : ℕ}
    (hϱ : Fintype.card ι * L * ((R : ℝ) + 1) ≤ ϱ) : 2 * (R + 1) ≤ towerSize L N m := by
  have h := hΩ.two_mul_lt_card_mul_towerSize_of_notMem (by omega) hx hz
  have hT : (towerSize L N (m + (j + 1)) : ℝ) = (L : ℝ) ^ (j + 1) * towerSize L N m := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    push_cast
    ring
  rw [hT] at h
  have hP : 0 ≤ (L : ℝ) ^ j := by positivity
  have h6 := mul_le_mul_of_nonneg_right hϱ hP
  have e1 : (Fintype.card ι * (L : ℝ) ^ (j + 1)) * (2 * ((R : ℝ) + 1)) =
      2 * (Fintype.card ι * L * ((R : ℝ) + 1) * (L : ℝ) ^ j) := by ring
  have e2 : (Fintype.card ι * (L : ℝ) ^ (j + 1)) * towerSize L N m =
      Fintype.card ι * ((L : ℝ) ^ (j + 1) * towerSize L N m) := by ring
  have key : (Fintype.card ι * (L : ℝ) ^ (j + 1)) * (2 * ((R : ℝ) + 1)) <
      (Fintype.card ι * (L : ℝ) ^ (j + 1)) * towerSize L N m := by
    rw [e1, e2]
    linarith
  have hpos : 0 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ (j + 1) := by positivity
  have h7 := lt_of_mul_lt_mul_left key hpos
  exact_mod_cast h7.le

/-- **CUBE-INNER: the cube of a site near `Ω_{j+2}` is the cube of the next index** (CMP 102b
F.md:3–9, corrected). The source takes "a cube `□` intersecting `Ω_j` but not `Ω_{j+1}`" and
asserts `𝔖̃ ⊂ B^{j-1}(Λ_{j-1}) ∪ B^j(Λ_j)`, i.e. that the enlarged cube `𝔖̃` (`2 R₁ M₁ L^j η`
beyond `□`) does not meet the next domain; this fails when `□` is close to `Ω_{j+1}`, and such a
cube has to be treated at the next index. Here (shifted by one index, the carrier's cube of a site
`x₀ ∈ Ω_{j+1}` reads the ball of radius `r` about `x₀` and needs it outside `Ω_{j+2}`): for a site
`x₀ ∉ Ω_{j+2}` and radii with `r + r' ≤ ϱ L^{j+2}`, either the ball of radius `r` about `x₀`
avoids `Ω_{j+2}` (the cube of `x₀` at its own index), or there is `x₁ ∈ Ω_{j+2}` within `r` of `x₀`
whose ball of radius `r'` avoids `Ω_{j+3}` (the cube of `x₁` at the next index contains `x₀`, and
the selection stops there): a site of `Ω_{j+3}` is farther than `ϱ L^{j+2}` from `x₀ ∉ Ω_{j+2}`
(CMP 102b (1), the separation). -/
theorem IsDomainSequence.cube_or_next_index (hΩ : IsDomainSequence L N K M ϱ Ω) {j : ℕ}
    (hjK : j + 2 < K) {x₀ : ι → ZMod (towerSize L N K)} (hx₀ : x₀ ∉ Ω (j + 2)) {r r' : ℝ}
    (hrr : r + r' ≤ ϱ * (L : ℝ) ^ (j + 2)) :
    (∀ x, torusDist x x₀ ≤ r → x ∉ Ω (j + 2)) ∨
      ∃ x₁ ∈ Ω (j + 2), torusDist x₀ x₁ ≤ r ∧ ∀ x, torusDist x x₁ ≤ r' → x ∉ Ω (j + 3) := by
  by_cases h : ∀ x, torusDist x x₀ ≤ r → x ∉ Ω (j + 2)
  · exact Or.inl h
  · right
    simp only [not_forall, not_not] at h
    obtain ⟨x₁, h1, h2⟩ := h
    refine ⟨x₁, h2, (torusDist_comm x₀ x₁).trans_le h1, fun x hx hx3 ↦ ?_⟩
    have hsep := hΩ.separated (j + 2) hjK x₀ hx₀ x hx3
    have hd := Multiscale.dist_le_torusDist x₀ x
    have ht := torusDist_triangle x₀ x₁ x
    rw [torusDist_comm x₀ x₁, torusDist_comm x₁ x] at ht
    linarith

/-- **Witness of the hypotheses of `IsDomainSequence.cube_or_next_index`**: the domain sequence
with `Ω₀` the torus and every later domain empty, any site, and radii `0`. -/
theorem cube_or_next_index_hypotheses_empty (M : ℕ) (hϱ : 0 ≤ ϱ) (j : ℕ)
    (x₀ : ι → ZMod (towerSize L N K)) :
    IsDomainSequence L N K M ϱ
      (fun i ↦ if i = 0 then (univ : Finset (ι → ZMod (towerSize L N K))) else ∅) ∧
      x₀ ∉ (fun i ↦ if i = 0 then (univ : Finset (ι → ZMod (towerSize L N K))) else ∅) (j + 2) ∧
      (0 : ℝ) + 0 ≤ ϱ * (L : ℝ) ^ (j + 2) := by
  refine ⟨⟨fun i _ ↦ by simp, fun i _ x y _ hx ↦ ?_, fun i _ x _ y hy ↦ by simp at hy⟩,
    by simp, by rw [add_zero]; positivity⟩
  split_ifs at hx ⊢
  · exact mem_univ y
  · simp at hx


omit [Fintype ι] [LinearOrder ι] in
/-- **The block index commutes with the reduction of the tori** `(ℤ/LP)^ι → (ℤ/LN)^ι`,
`N ∣ P`. -/
theorem torusBlockIndex_torusReduce {P : ℕ} [NeZero P] (h : N ∣ P) (x : ι → ZMod (L * P)) :
    torusBlockIndex L N (Abelian.torusReduce ι (mul_dvd_mul_left L h) x) =
      Abelian.torusReduce ι h (torusBlockIndex L P x) := by
  funext μ
  simp only [torusBlockIndex, Abelian.torusReduce_apply, map_natCast]
  rw [← Abelian.torusReduce_apply, Abelian.val_torusReduce, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod]

/-- **CMP 98 Proposition 1 with (44) on the four blocks, for the special unitary average, on every
torus** (SMALL-TORUS for P1-BLOCK; the source has no torus): the statement of
`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks_of_le` without
the side condition `L N ≥ 2 ((2 d + 3) L + 2)`. Proof: pull `U` back to the cover
`(ℤ/L q N)^ι → (ℤ/LN)^ι`, `q = 2 ((2 d + 3) L + 2)` (`Abelian.torusReduce`); its plaquettes are
plaquettes of `U` (`plaquetteHolonomy_comp_map`) with the block indices reduced
(`torusBlockIndex_torusReduce`), the special unitary average commutes with the reduction
(`torusSpecialUnitaryBlockAverageMap_comp_torusReduce`), and the coarse plaquette at a lift of
`z` is the coarse plaquette at `z`. -/
theorem norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N)
    {μ ν : ι} (hμν : μ < ν) {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U)
        ⟨z, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        (L ^ 2 * δ) ^ 2 := by
  set q : ℕ := 2 * ((2 * Fintype.card ι + 3) * L + 2) with hq
  have hq0 : 0 < q := by omega
  have : NeZero (q * N) := ⟨Nat.mul_ne_zero hq0.ne' (NeZero.ne N)⟩
  have h : N ∣ q * N := dvd_mul_left N q
  have hπ := Abelian.torusReduce_single (ι := ι) (mul_dvd_mul_left L h)
  have hπc := Abelian.torusReduce_single (ι := ι) h
  set z' : ι → ZMod (q * N) := fun μ ↦ ((z μ).val : ZMod (q * N)) with hz'def
  have hz' : Abelian.torusReduce ι h z' = z := funext fun μ ↦ by
    rw [Abelian.torusReduce_apply, hz'def, map_natCast, ZMod.natCast_zmod_val]
  have hN : 2 * ((2 * Fintype.card ι + 3) * L + 2) ≤ L * (q * N) := by
    rw [← hq]
    have h1 : q ≤ q * N := Nat.le_mul_of_pos_right q (NeZero.pos N)
    have h2 : q * N ≤ L * (q * N) := Nat.le_mul_of_pos_left _ (NeZero.pos L)
    omega
  have hcorner : ∀ p : LatticePlaquette (ι → ZMod (L * (q * N))) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * (q * N)))),
        torusBlockIndex L (q * N) c ∈ ({z', z' + Pi.single μ 1, z' + Pi.single ν 1,
          z' + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod (q * N)))) →
      ∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * (q * N)))),
        torusBlockIndex L N (Abelian.torusReduce ι (mul_dvd_mul_left L h) c) ∈
          ({z, z + Pi.single μ 1, z + Pi.single ν 1, z + Pi.single μ 1 + Pi.single ν 1} :
            Set (ι → ZMod N)) := by
    intro p hc c hc'
    rw [torusBlockIndex_torusReduce h]
    have hb := hc c hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb ⊢
    rcases hb with hb | hb | hb | hb <;> rw [hb] <;> simp [hz', hπc]
  have key := norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks_of_le
    (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) z' hμν
    (δ := δ) (fun p hc ↦ ?_) hN hδ hn
  · have hf : torusSpecialUnitaryBlockAverageMap L (q * N)
        (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
        fun c ↦ torusSpecialUnitaryBlockAverageMap L N U ⟨Abelian.torusReduce ι h c.site, c.dir⟩ :=
      funext fun c ↦ torusSpecialUnitaryBlockAverageMap_comp_torusReduce h U c
    rw [hf, plaquetteHolonomy_comp_map _ hπc] at key
    simpa only [hz'] using key
  · rw [plaquetteHolonomy_comp_map _ hπ U p]
    refine hp _ fun c hc' ↦ ?_
    have hm := hcorner p hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc' hm
    rcases hc' with rfl | rfl | rfl | rfl
    · exact hm _ (Or.inl rfl)
    · simpa [map_add, hπ] using hm _ (Or.inr (Or.inl rfl))
    · simpa [map_add, hπ] using hm _ (Or.inr (Or.inr (Or.inl rfl)))
    · simpa [map_add, hπ] using hm _ (Or.inr (Or.inr (Or.inr rfl)))

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero N] in
/-- **(2) on `Ω_j` at the scale of the cube** (F.md:7: "`U′_k` satisfies the conditions (2) on
`𝔖̃` with `L² ε₀ η²` on the right-hand side"): a field of the space (6) at `ε₀` (the class of the
domains after `k` steps on `Ω₀` at the constant thresholds `ε₀`, any link observable) has its
plaquettes with site in `Ω_j`, `j ≤ k`, within `ε₀ L^{-2j} = L² ε₀ L^{-2(j+1)}` of `1`: such a
plaquette meets `Ω₀` and has layer at least `j`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_site_mem {K M k j : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hjk : j ≤ k) (hjK : j ≤ K)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {U : LevelField ι n L N K}
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (hp : p.site ∈ Ω j) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j + 1)) := by
  have hmeet : p.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) :=
    Or.inl (Finset.mem_coe.2 (hΩ.antitone_le (Nat.zero_le j) hjK hp))
  have hlay : j ≤ plaquetteLayer (Pi.single · 1) k (truncatedDomains Ω k) p :=
    le_plaquetteLayer_of_mem _ hjk (Or.inl (by rw [truncatedDomains_of_le hjk]; exact hp))
  have h := hU.1 p hmeet
  have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p =
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
    simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hs : levelSpacing L (plaquetteLayer (Pi.single · 1) k (truncatedDomains Ω k) p) ^ 2 ≤
      levelSpacing L j ^ 2 :=
    pow_le_pow_left₀ (levelSpacing_nonneg L _) (levelSpacing_anti hL1 hlay) 2
  have hlast : ε₀ * levelSpacing L j ^ 2 = (L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j + 1)) := by
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [levelSpacing]
    field_simp
    ring
  calc ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖
      = ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ := by rw [e]; rfl
    _ ≤ ε₀ * levelSpacing L (plaquetteLayer (Pi.single · 1) k (truncatedDomains Ω k) p) ^ 2 :=
        h.le
    _ ≤ ε₀ * levelSpacing L j ^ 2 := mul_le_mul_of_nonneg_left hs hε₀
    _ = _ := hlast

omit [NeZero L] in
/-- `1 + L + ⋯ + L^{t-1} ≤ L^t - 1` for `L ≥ 2`. -/
theorem sum_range_pow_le (hL : 2 ≤ L) (t : ℕ) :
    ∑ i ∈ range t, (L : ℝ) ^ i ≤ (L : ℝ) ^ t - 1 := by
  have h := geom_sum_mul (L : ℝ) t
  have hL' : (1 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hs : 0 ≤ ∑ i ∈ range t, (L : ℝ) ^ i := sum_nonneg fun _ _ ↦ by positivity
  have h2 := mul_le_mul_of_nonneg_left hL' hs
  linarith

omit [Fintype ι] [LinearOrder ι] in
/-- **The iterated block centre of a site of level `m` is a site of its block.** -/
theorem towerIndex_levelCenter (m k : ℕ) (y : ι → ZMod (towerSize L N m)) :
    towerIndex L N (m + k) m (levelCenter L N m k y) = y := by
  rw [← levelEmbed_eq_levelCenter]
  exact towerIndex_levelEmbed (m + k) ⟨m, by omega⟩ y

omit [LinearOrder ι] in
/-- **A fine site is within `d (L^k - 1)` of the iterated block centre of its block.** -/
theorem torusDist_levelCenter_towerIndex_le {m k : ℕ} (x : ι → ZMod (towerSize L N (m + k))) :
    torusDist (levelCenter L N m k (towerIndex L N (m + k) m x)) x ≤
      Fintype.card ι * ((L : ℝ) ^ k - 1) := by
  have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) (Nat.le_add_right m k)
    (levelCenter L N m k (towerIndex L N (m + k) m x)) x
  rw [towerIndex_levelCenter, torusDist_self, mul_zero, zero_add, Nat.add_sub_cancel_left] at h
  exact h

/-- The radius of the read cone of the ball about the centre (`hUm` of
`exists_gaugeTransform_norm_finestAverage_sub_one_le`), from `x₀`: at most
`P (R + 3 d + 2 + (2 d + 3) L)`, `P = L^{j+1}`. -/
theorem cube_radius_center_le {P S d Lr R a b : ℝ} (hP : 1 ≤ P) (hd : 0 ≤ d) (hLr : 0 ≤ Lr)
    (hS : S ≤ P - 1) (ha : a ≤ P * (R + 1) + ((2 * d + 3) * Lr + 1) * S)
    (hb : b ≤ d * (P - 1)) : a + b ≤ P * (R + 3 * d + 2 + (2 * d + 3) * Lr) := by
  have h1 : ((2 * d + 3) * Lr + 1) * S ≤ ((2 * d + 3) * Lr + 1) * P :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 0 ≤ P * d := mul_nonneg (by linarith) hd
  nlinarith

/-- The radius of the read cone of the two blocks of a coarse link (`hUi` of
`exists_gaugeTransform_norm_finestAverage_sub_one_le`), from `x₀`. -/
theorem cube_radius_block_le {P A S d Lr R a b : ℝ} (hP : 1 ≤ P) (hd : 0 ≤ d) (hLr : 0 ≤ Lr)
    (hA : A ≤ (d + 1) * P) (hS : S ≤ P) (ha : a ≤ A + ((2 * d + 3) * Lr + 1) * S)
    (hb : b ≤ P * R + d * (P - 1)) : a + b ≤ P * (R + 3 * d + 2 + (2 * d + 3) * Lr) := by
  have h1 : ((2 * d + 3) * Lr + 1) * S ≤ ((2 * d + 3) * Lr + 1) * P :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : 0 ≤ P * d := mul_nonneg (by linarith) hd
  nlinarith

/-- An axial gauge for the whole tower over a ball, from a finest plaquette bound
on its padded neighbourhood. The observation can lie outside the top domain. -/
theorem exists_gaugeTransform_cube_of_plaquetteBound (hL : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m q : ℕ}
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m)
    (U : LevelField ι n L N (m + q)) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (x₀ : ι → ZMod (towerSize L N (m + q))) {R : ℕ} (hRM : 2 * (R + 1) ≤ towerSize L N m)
    (hplaq : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + q))) ι,
      torusDist p.site x₀ ≤ (L : ℝ) ^ q *
        (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * q)) :
    ∃ u₁ u : (ι → ZMod (towerSize L N (m + q))) → Matrix.specialUnitaryGroup n ℂ,
      IsTowerRelativeAxial L N o 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) ∧
      (∀ i, m ≤ i → i < m + q → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1) ∧
      (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b) =
        baseAxial (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) b)
          (towerIndex L N (m + q) m x₀) ∧
      ∀ i, m ≤ i → i ≤ m + q → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist (towerIndex L N i m l.site) (towerIndex L N (m + q) m x₀) ≤ R →
        ‖((finestAverage L N i
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * (α₀ +
          2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
            α₀ ^ 2) +
        (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j' ∈ Finset.Icc (m + 1) i, (α₀ / (L : ℝ) ^ (2 * (j' - m)) +
            2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              (α₀ / (L : ℝ) ^ (2 * (j' - m))) ^ 2) := by
  set y := towerIndex L N (m + q) m x₀ with hy
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ q := one_le_pow₀ hL1
  -- the links of the cube on the level `i`: their site of level `m` within `R` of `y`
  set S : (i : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N i)) ι) :=
    fun i ↦ {l | torusDist (towerIndex L N i m l.site) y ≤ R} with hSdef
  have hSm : ∀ l ∈ S m, torusDist l.site y ≤ R := by
    intro l hl
    change torusDist (towerIndex L N m m l.site) y ≤ R at hl
    rwa [towerIndex_self] at hl
  have hS : ∀ i, m ≤ i → i < m + q → ∀ l ∈ S (i + 1),
      (⟨torusBlockIndex L (towerSize L N i) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ S i := by
    intro i hmi _ l hl
    change torusDist (towerIndex L N (i + 1) m l.site) y ≤ R at hl
    change torusDist (towerIndex L N i m (torusBlockIndex L (towerSize L N i) l.site)) y ≤ R
    rwa [towerIndex_succ_eq_towerIndex_torusBlockIndex hmi] at hl
  -- the read cone of the ball about the centre
  have hUm : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + q))) ι,
      torusDist p.site (levelCenter L N m q y) ≤ (L : ℝ) ^ q * (R + 1) +
        ((2 * Fintype.card ι + 3) * L + 1) * ∑ i ∈ Finset.range q, (L : ℝ) ^ i →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * q) := by
    intro p hp
    refine hplaq p ((torusDist_triangle _ (levelCenter L N m q y) _).trans ?_)
    exact cube_radius_center_le hP hd (Nat.cast_nonneg L) (sum_range_pow_le hL q) hp
      (torusDist_levelCenter_towerIndex_le x₀)
  -- the read cones of the two blocks of the coarse links
  have hUi : ∀ i, m ≤ i → i < m + q → ∀ l ∈ S (i + 1),
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + q))) ι,
      torusDist p.site (towerLift L N (m + q) (i + 1)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site))) ≤
        (L : ℝ) ^ (m + q - (i + 1)) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) +
          ((2 * Fintype.card ι + 3) * L + 1) *
            ∑ i' ∈ Finset.range (m + q - (i + 1)), (L : ℝ) ^ i' →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * q) := by
    intro i hmi hik l hl p hp
    change torusDist (towerIndex L N (i + 1) m l.site) y ≤ R at hl
    set w := towerLift L N (m + q) (i + 1)
      (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site))
      with hw
    have hwm : towerIndex L N (m + q) m w = towerIndex L N (i + 1) m l.site := by
      have hz : towerIndex L N (m + q) (i + 1) w =
          torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site) :=
        (congrArg (towerIndex L N (m + q) (i + 1))
          (towerLift_eq_levelEmbed (show i + 1 ≤ m + q by omega)
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site) :
              ι → ZMod (towerSize L N (i + 1))))).trans
          (towerIndex_levelEmbed (m + q) ⟨i + 1, by omega⟩ _)
      have h1 : towerIndex L N (m + q) m w = towerIndex L N (i + 1) m
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site)) :=
        (LargeField.towerIndex_towerIndex (show m ≤ i + 1 by omega)
          (show i + 1 ≤ m + q by omega) w).symm.trans
          (congrArg (towerIndex L N (i + 1) m) hz)
      have h2 := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hmi
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site))
      rw [torusBlockIndex_torusBlockCenter] at h2
      have h3 := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hmi l.site
      exact h1.trans (h2.trans h3.symm)
    have hb : torusDist w x₀ ≤
        (L : ℝ) ^ q * R + Fintype.card ι * ((L : ℝ) ^ q - 1) := by
      have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N)
        (Nat.le_add_right m q) w x₀
      rw [Nat.add_sub_cancel_left, hwm] at h
      refine h.trans ?_
      gcongr
    have hpow : (L : ℝ) ^ (m + q - (i + 1)) * L ≤ (L : ℝ) ^ q := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hL1 (by omega)
    have hA : (L : ℝ) ^ (m + q - (i + 1)) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ≤
        ((Fintype.card ι : ℝ) + 1) * (L : ℝ) ^ q := by
      rw [show (((Fintype.card ι + 1) * L : ℕ) : ℝ) = ((Fintype.card ι : ℝ) + 1) * L by
        push_cast; ring]
      calc (L : ℝ) ^ (m + q - (i + 1)) * (((Fintype.card ι : ℝ) + 1) * L)
          = ((Fintype.card ι : ℝ) + 1) * ((L : ℝ) ^ (m + q - (i + 1)) * L) := by ring
        _ ≤ ((Fintype.card ι : ℝ) + 1) * (L : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    have hS' : ∑ i' ∈ Finset.range (m + q - (i + 1)), (L : ℝ) ^ i' ≤ (L : ℝ) ^ q := by
      have h1 := sum_range_pow_le hL (m + q - (i + 1))
      have h2 := pow_le_pow_right₀ hL1 (show m + q - (i + 1) ≤ q by omega)
      linarith
    refine hplaq p ((torusDist_triangle _ w _).trans ?_)
    exact cube_radius_block_le hP hd (Nat.cast_nonneg L) hA hS' hp hb
  obtain ⟨u₁, u, h1, h2, h3, h4⟩ := exists_gaugeTransform_norm_finestAverage_sub_one_le hL ho
    ho' hN U hα₀ hC hn y hRM S hSm hS hUm hUi
  exact ⟨u₁, u, h1, h2, h3, fun i hmi hik l hl ↦ h4 i hmi hik l hl⟩

/-- **CMP 102b (145)–(146) for a configuration of the space (6)** (F.md:3–15, with the geometry of
CMP 99a §F, F.md:25: "`L^{-1} R M > 2 d R₁ M₁`, thus we have `𝔖̃ ⊂ Ω_{k-1}`"): let `L ≥ 2`,
`α₀ = L² ε₀` with `C₀ α₀ ≤ 1/3` and `4 n (d + 1)² α₀ < 1`, `Ω` a domain sequence on the tower of
finest level `m + (j + 1)` with separation `ϱ`, `U` a field of the space (6) at `ε₀` (the class of
the domains after `k ≥ j` steps on `Ω₀`, constant thresholds `ε₀`, any link observable), `x₀` a
site of `Ω_{j+1}` and `y` its site of the level `m`. If `2 d + 3 ≤ R`,
`L (R + 3 d + 2 + (2 d + 3) L) ≤ ϱ` and the torus of the level `m` has side `≥ 2 (R + 1)`, then
the read cones of the cube of radius `R` about `y` lie in `Ω_j`
(`IsDomainSequence.mem_of_torusDist_le`), where (2) bounds the plaquettes by `L² ε₀ L^{-2(j+1)}`
(`norm_plaquetteHolonomy_sub_one_le_of_site_mem`),
and the generalized axial gauge of the cube (`exists_gaugeTransform_norm_finestAverage_sub_one_le`:
`U″ ∈ Ax_k(𝔅_k, 1)`, `U′` with its axial transports on the levels `m < i + 1` and
`Ū′^m = baseAxial (Ū″^m) y`) gives on every level `m ≤ i ≤ m + (j + 1)` and every link whose site
of level `m` is within `R` of `y`:
`|Ū′^i - 1| ≤ R (α₀ + 2 C₀ α₀²) + C_L ∑_{m < j' ≤ i} (α_{j'} + 2 C₀ α_{j'}²)`,
`α_{j'} = α₀ L^{-2(j' - m)}` ((145) on the level `m`, (146) below it; the printed constants are
`|x - y| 2 L² ε₀` and `11 d² ε₀ + 8 d L² M ε₀`, Divergences E2-ROUTE). The torus size `hRM` follows
from the separation when `Ω_j` is not the whole torus
(`IsDomainSequence.two_mul_succ_le_towerSize_of_notMem`). -/
theorem exists_gaugeTransform_cube_of_mem_domainRegularSet (hL : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m j k M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + (j + 1))))}
    (hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ Ω) (hjk : j ≤ k)
    {S : (LatticeLink (ι → ZMod (towerSize L N (m + (j + 1)))) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N (m + (j + 1)))) ι → Matrix n n ℂ}
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1)
    (U : LevelField ι n L N (m + (j + 1)))
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) (truncatedDomains Ω k) k
      (Ω 0 : Set (ι → ZMod (towerSize L N (m + (j + 1))))))
    {x₀ : ι → ZMod (towerSize L N (m + (j + 1)))} (hx₀ : x₀ ∈ Ω (j + 1)) {R : ℕ}
    (hR : 2 * Fintype.card ι + 3 ≤ R)
    (hϱ : (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) ≤ ϱ)
    (hRM : 2 * (R + 1) ≤ towerSize L N m) :
    ∃ u₁ u : (ι → ZMod (towerSize L N (m + (j + 1)))) → Matrix.specialUnitaryGroup n ℂ,
      IsTowerRelativeAxial L N o 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) ∧
      (∀ i, m ≤ i → i < m + (j + 1) → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1) ∧
      (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b) =
        baseAxial (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) b)
          (towerIndex L N (m + (j + 1)) m x₀) ∧
      ∀ i, m ≤ i → i ≤ m + (j + 1) → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist (towerIndex L N i m l.site) (towerIndex L N (m + (j + 1)) m x₀) ≤ R →
        ‖((finestAverage L N i
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * ((L : ℝ) ^ 2 * ε₀ +
          2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
            ((L : ℝ) ^ 2 * ε₀) ^ 2) +
        (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j' ∈ Finset.Icc (m + 1) i, ((L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j' - m)) +
            2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              ((L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j' - m))) ^ 2) := by
  have hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (2 * (R + 1)) := by nlinarith
      _ ≤ L * towerSize L N m := Nat.mul_le_mul_left L hRM
  -- the ball of radius `L^{j+1} c` about `x₀` lies in `Ω_j`, where (2) bounds the plaquettes
  have hplaq : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + (j + 1)))) ι,
      torusDist p.site x₀ ≤ (L : ℝ) ^ (j + 1) *
        (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j + 1)) := by
    intro p hp
    refine norm_plaquetteHolonomy_sub_one_le_of_site_mem hΩ hjk (by omega) hε₀ hU p
      (hΩ.mem_of_torusDist_le (by omega) hx₀ (hp.trans ?_))
    calc (L : ℝ) ^ (j + 1) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L)
        = (L : ℝ) ^ j * ((L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L)) :=
          by ring
      _ ≤ (L : ℝ) ^ j * ϱ := mul_le_mul_of_nonneg_left hϱ (by positivity)
      _ = ϱ * (L : ℝ) ^ j := mul_comm _ _
  exact exists_gaugeTransform_cube_of_plaquetteBound hL ho ho' hN U
    (by positivity : 0 ≤ (L : ℝ) ^ 2 * ε₀) hC hn x₀ hRM hplaq

/-- **Witness of the hypotheses of `exists_gaugeTransform_cube_of_mem_domainRegularSet`**: on a
torus of side `N ≥ 2 (2 d + 4)` the whole torus is a domain sequence for every separation `ϱ`
(so `hϱ` holds at `ϱ = L (R + 3 d + 2 + (2 d + 3) L)`), the flat field lies in the space (6) at
every `ε₀ > 0` with Bałaban's `D⋆ ∂U` (`plaquetteDivergence`), every site lies in `Ω_{j+1}`, and
`R = 2 d + 3` meets `hR` and `hRM`; `hC`, `hn` hold for `ε₀` small. -/
theorem cube_hypotheses_of_flat {m j : ℕ} (k M : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hN : 2 * (2 * Fintype.card ι + 3 + 1) ≤ N) (x₀ : ι → ZMod (towerSize L N (m + (j + 1)))) :
    (∀ ϱ : ℝ, IsDomainSequence L N (m + (j + 1)) M ϱ
      fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1)))))) ∧
    toUnitaryLevelField (1 : LevelField ι n L N (m + (j + 1))) ∈
      domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
        (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1)))))) k) k
        ((univ : Finset (ι → ZMod (towerSize L N (m + (j + 1))))) :
          Set (ι → ZMod (towerSize L N (m + (j + 1))))) ∧
    x₀ ∈ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1))))) ∧
    2 * (2 * Fintype.card ι + 3 + 1) ≤ towerSize L N m := by
  refine ⟨fun ϱ ↦ ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
    fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, ?_, mem_univ x₀, ?_⟩
  · rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet (Pi.single · 1) (fun l ↦ plaquetteDivergence_one _ 1 l)
      (NeZero.pos L) _ k _ (fun _ _ ↦ hε₀) (fun _ _ ↦ hε₀)
  · refine hN.trans ?_
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m)

/-! ### CMP 102b (160): the data of the cube in its gauge -/

omit [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **A plaquette with a corner over `Ω_{K-i}` and none over `Ω_{K-i+1}` is a plaquette of
`Λ_{K-i}`** (`IsMixedPlaquette`, CMP 102b (7)). -/
theorem isMixedPlaquette_of_corners {K : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {i : Fin (K + 1)} {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι}
    (h1 : ∃ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))),
      c ∈ (Ω (K - i)).image (towerIndex L N K i))
    (h2 : ∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))),
      c ∉ (Ω (K - i + 1)).image (towerIndex L N K i)) :
    IsMixedPlaquette Ω i p := by
  obtain ⟨c, hc, hcΩ⟩ := h1
  refine ⟨?_, Or.inr ⟨h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), h2 _ (by simp)⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl hcΩ
  · exact Or.inr (Or.inl hcΩ)
  · exact Or.inr (Or.inr (Or.inl hcΩ))
  · exact Or.inr (Or.inr (Or.inr hcΩ))

/-- **The plaquettes of `□′` from (7)** (CMP 102b F.md:117: "`|V′₁(∂p) - 1| < 2 L² ε₁` for
`p ⊂ □′_k^{(k)}`", by CMP 98 Proposition 1 with its locality remark, CMP 98 B.md:141): let `Ω` be
a domain sequence on the tower of finest level `m + (j + 1)` with `Ω₀` the torus and `2 d L ≤ ϱ`,
`U` a finest field whose data after `k ≥ j + 1` steps satisfy (7) at `ε₁`, and let the fine sites
over the ball of radius `R + 3` about the site `y` of level `m` lie in `Ω_j`. Then every plaquette
of `Ū^m` within `R + 1` of `y` with no corner over `Ω_{j+1}` (a plaquette of `□′`) is within
`L² ε₁ + C₀ (L² ε₁)²` of `1`, for `42 κ L² ε₁ ≤ 1` and `n (2 (d + 1) L)² ε₁ < 2`, on every torus
(the side condition of r7 removed by the cover lift). The plaquettes of level `m + 1` in the four
blocks of its corners are plaquettes of `Λ_j` (a corner over `Ω_j`, none over `Ω_{j+1}`), bounded
by (7), and `Ū^m` is their special unitary average
(`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks`). -/
theorem norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks {m j k M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + (j + 1))))}
    (hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ Ω) (h0 : Ω 0 = univ)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) (hjk : j + 1 ≤ k)
    (U : LevelField ι n L N (m + (j + 1))) {ε₁ : ℝ}
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε₁ (mixedData (truncatedDomains Ω k) U))
    (hsmall : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2)
    (y : ι → ZMod (towerSize L N m)) {R : ℕ}
    (hin : ∀ x : ι → ZMod (towerSize L N (m + (j + 1))),
      torusDist (towerIndex L N (m + (j + 1)) m x) y ≤ R + 3 → x ∈ Ω j)
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) (hp : torusDist p.site y ≤ R + 1)
    (hc : ∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N m))),
      c ∉ (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N m U b) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      (L : ℝ) ^ 2 * ε₁ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        ((L : ℝ) ^ 2 * ε₁) ^ 2 := by
  have hΩt := isDomainSequence_truncatedDomains hΩ k
  have h0t : truncatedDomains Ω k 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  have hcurv := (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence hΩt h0t hϱ).1 hΦ
  have hidx : ∀ x : ι → ZMod (towerSize L N (m + 1)),
      towerIndex L N (m + 1) m x = torusBlockIndex L (towerSize L N m) x := fun x ↦
    (towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) le_rfl x).trans
      (towerIndex_self _)
  obtain ⟨z, μ, ν, hμν⟩ := p
  rw [finestAverage_succ (show m + 1 ≤ m + (j + 1) by omega) U]
  refine norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks _ z hμν
    (fun q hq ↦ ?_) hsmall hn
  have hmix : IsMixedPlaquette (truncatedDomains Ω k) ⟨m + 1, by omega⟩ q := by
    refine isMixedPlaquette_of_corners ⟨q.site, Set.mem_insert _ _, ?_⟩ ?_
    · have e1 : m + (j + 1) - (m + 1) = j := by omega
      simp only [Fin.val_mk, e1, truncatedDomains_of_le (show j ≤ k by omega)]
      obtain ⟨x, hx⟩ := exists_towerIndex_eq (L := L) (N := N)
        (show m + 1 ≤ m + (j + 1) by omega) (q.site : ι → ZMod (towerSize L N (m + 1)))
      have hxm : towerIndex L N (m + (j + 1)) m x =
          torusBlockIndex L (towerSize L N m) q.site :=
        ((LargeField.towerIndex_towerIndex (show m ≤ m + 1 by omega)
          (show m + 1 ≤ m + (j + 1) by omega) x).symm.trans
          (congrArg (towerIndex L N (m + 1) m) hx)).trans (hidx _)
      refine Finset.mem_image.2 ⟨x, hin x ?_, hx⟩
      rw [hxm]
      have hd := torusDist_le_two_of_mem_corners z μ ν (hq q.site (Set.mem_insert _ _))
      have h3 := torusDist_triangle (torusBlockIndex L (towerSize L N m) q.site) z y
      linarith
    · intro c hc' hcΩ
      have e2 : m + (j + 1) - (m + 1) + 1 = j + 1 := by omega
      simp only [Fin.val_mk, e2, truncatedDomains_of_le hjk] at hcΩ
      obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 hcΩ
      have hxm : towerIndex L N (m + (j + 1)) m x = torusBlockIndex L (towerSize L N m) c :=
        ((LargeField.towerIndex_towerIndex (show m ≤ m + 1 by omega)
          (show m + 1 ≤ m + (j + 1) by omega) x).symm.trans
          (congrArg (towerIndex L N (m + 1) m) hxc)).trans (hidx _)
      refine hc _ (hq c hc') ?_
      rw [← hxm]
      exact Finset.mem_image.2 ⟨x, hx, rfl⟩
  exact (hcurv ⟨m + 1, by omega⟩ q hmix).le

/-- **CMP 102b (160) in the gauge of the cube, reduced to the plaquettes of `□′`** (F.md:117: "Now
we use the assumption (7) for `V`, hence for `V′`. It implies that `|V′₁(∂p) - 1| < ε₁` for
`p ∈ □″_k^{(k)}` and `|V′₁(∂p) - 1| < 2 L² ε₁` for `p ⊂ □′_k^{(k)}` … hence
`|V′₁(x, x′) - 1| < |x - y| 2 L² ε₁` … we apply the Lemma 1 of [6] … `α₀ = L² ε₁`"): let `Ω` be a
domain sequence on the tower of finest level `m + (j + 1)` with `Ω₀` the torus and `2 d L ≤ ϱ`,
`U` a finest field whose data after `k ≥ j + 1` steps satisfy (7) at `ε₁`, and `u₁`, `u` gauges
with the axial transports of `U′ = U^u` trivial below the level `m` and `Ū′^m = baseAxial (Ū^m_{u₁})
y` (the gauge of `exists_gaugeTransform_cube_of_mem_domainRegularSet`). Let the fine sites over
the ball of radius `R + 3` about `y` lie in `Ω_j` and not in `Ω_{j+2}` (the cube `𝔖̃` in
`Ω_{j} ∖ Ω_{j+2}`). If the plaquettes of `Ū^m` within `R + 1` of `y` with no corner over `Ω_{j+1}`
(those of `□′`) are within `δ` of `1`, then on the level `m` (`□″`, the data of `Λ_{j+1}`)
`|Ū′^m - 1| ≤ R max(ε₁, δ)` within `R` of `y`, and on the level `m + 1`, on the links over two
blocks not over `Ω_{j+1}` (`□′`, the data of `Λ_j`), `|Ū′^{m+1} - 1| ≤ R max(ε₁, δ) + C_L ε₁`
(the local Lemma 1 with the plaquettes of `Λ_j` over the two blocks). The plaquettes of `□″` are
plaquettes of `Λ_{j+1}` and are bounded by (7)
(`mixedCurvatureSmall_mixedData_iff_of_isDomainSequence`). The bound `δ` of the plaquettes of
`□′` is the hypothesis `hP`; CMP 98 Proposition 1 on the four blocks gives
`δ = L² ε₁ + C₀ (L² ε₁)² ≤ 2 L² ε₁`
(`norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks`, used in
`exists_gaugeTransform_cube_of_mem_domainRegularSet_of_mixedCurvatureSmall`). -/
theorem norm_finestAverage_cube_sub_one_le_of_mixedCurvatureSmall {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m j k M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + (j + 1))))}
    (hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ Ω) (h0 : Ω 0 = univ)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) (hjk : j + 1 ≤ k)
    (U : LevelField ι n L N (m + (j + 1))) {ε₁ δ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2)
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε₁ (mixedData (truncatedDomains Ω k) U))
    (u₁ u : (ι → ZMod (towerSize L N (m + (j + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (towerSize L N m))
    (hax : ∀ i, m ≤ i → i < m + (j + 1) → ∀ x : ι → ZMod (L * towerSize L N i),
      pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1)
    (hbase : (fun b ↦ finestAverage L N m
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b) =
      baseAxial (fun b ↦ finestAverage L N m
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) b) y)
    {R : ℕ} (hRM : 2 * (R + 1) ≤ towerSize L N m)
    (hin : ∀ x : ι → ZMod (towerSize L N (m + (j + 1))),
      torusDist (towerIndex L N (m + (j + 1)) m x) y ≤ R + 3 → x ∈ Ω j)
    (hout : ∀ x : ι → ZMod (towerSize L N (m + (j + 1))),
      torusDist (towerIndex L N (m + (j + 1)) m x) y ≤ R + 3 →
        x ∉ truncatedDomains Ω k (j + 2))
    (hP : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, torusDist p.site y ≤ R + 1 →
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N m))),
        c ∉ (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m)) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N m U b) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ) :
    (∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι, torusDist l.site y ≤ R →
      ‖((finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ R * max ε₁ δ) ∧
    ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
      torusDist (torusBlockIndex L (towerSize L N m) l.site) y ≤ R →
      torusBlockIndex L (towerSize L N m) l.site ∉
        (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m) →
      torusBlockIndex L (towerSize L N m) l.site + Pi.single l.dir 1 ∉
        (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m) →
      ‖((finestAverage L N (m + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * max ε₁ δ + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) * ε₁ := by
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hU'
  set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U with hU₁
  have hΩt := isDomainSequence_truncatedDomains hΩ k
  have h0t : truncatedDomains Ω k 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  have hcurv := (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence hΩt h0t hϱ).1 hΦ
  -- the plaquettes of `Ū^m` within `R + 1` of `y`
  have hPm : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, torusDist p.site y ≤ R + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N m U b) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ max ε₁ δ := by
    intro p hp
    by_cases hc : ∃ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N m))),
        c ∈ (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m)
    · have hmix : IsMixedPlaquette (truncatedDomains Ω k) ⟨m, by omega⟩ p := by
        refine isMixedPlaquette_of_corners ?_ ?_
        · simp only [Fin.val_mk, Nat.add_sub_cancel_left, truncatedDomains_of_le hjk]
          exact hc
        · intro c hc' hcΩ
          simp only [Fin.val_mk, Nat.add_sub_cancel_left] at hcΩ
          obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 hcΩ
          have hd := torusDist_le_two_of_mem_corners p.site p.dir1 p.dir2 hc'
          have h3 := torusDist_triangle c p.site y
          refine hout x ?_ hx
          rw [hxc]
          linarith
      exact (hcurv ⟨m, by omega⟩ p hmix).le.trans (le_max_left _ _)
    · exact (hP p hp fun c hc' hcΩ ↦ hc ⟨c, hc', hcΩ⟩).trans (le_max_right _ _)
  -- (160) on the level `m`: the axial gauge from `y`
  have hm : ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι, torusDist l.site y ≤ R →
      ‖((finestAverage L N m U' l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * max ε₁ δ := by
    intro l hl
    rw [show finestAverage L N m U' l = baseAxial (fun b ↦ finestAverage L N m U₁ b) y l from
      congrFun hbase l, ← coe_baseAxial_toUnitaryLevelField]
    refine norm_baseAxial_sub_one_le_of_le (le_max_of_le_left hε₁) y hRM (fun p hp ↦ ?_) l hl
    have e : plaquetteHolonomy (Pi.single · 1)
        (toUnitaryLevelField (fun b ↦ finestAverage L N m U₁ b)) p =
        Matrix.specialUnitaryGroup.toUnitary
          (plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N m U₁ b) p) := by
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [e]
    have hg : (fun b ↦ finestAverage L N m U₁ b) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u₁ ∘ towerLift L N (m + (j + 1)) m) (fun b ↦ finestAverage L N m U b) :=
      finestAverage_gaugeTransform (by omega) u₁ U
    have h := norm_coe_plaquetteHolonomy_gaugeTransform_sub_one
      (u₁ ∘ towerLift L N (m + (j + 1)) m) (fun b ↦ finestAverage L N m U b) p
    rw [← hg] at h
    exact h.trans_le (hPm p hp)
  refine ⟨hm, fun l hl hz hz' ↦ ?_⟩
  -- (160) on the level `m + 1`: the local Lemma 1 over the two blocks of `□′`
  set img := (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m) with himg
  have hidx : ∀ x : ι → ZMod (towerSize L N (m + 1)),
      towerIndex L N (m + 1) m x = torusBlockIndex L (towerSize L N m) x := fun x ↦
    (towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) le_rfl x).trans
      (towerIndex_self _)
  set S : (i : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N i)) ι) := fun i ↦
    {l | (i = m ∧ torusDist (towerIndex L N i m l.site) y ≤ R) ∨
      (i = m + 1 ∧ torusDist (towerIndex L N i m l.site) y ≤ R ∧
        towerIndex L N i m l.site ∉ img ∧ towerIndex L N i m l.site + Pi.single l.dir 1 ∉ img)}
    with hSdef
  set δs : ℕ → ℝ := fun i ↦ if i = m + 1 then ε₁ else 0 with hδs
  have hax' : ∀ i, m ≤ i → i < m + (j + 1) → ∀ x : ι → ZMod (L * towerSize L N i),
      pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1) U')
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
        pathHolonomy (Pi.single · 1)
          (finestAverage L N (i + 1) (1 : LevelField ι n L N (m + (j + 1))))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) := fun i hmi hik x ↦
    (hax i hmi hik x).trans (by rw [finestAverage_one]; exact (pathHolonomy_one _ _ _).symm)
  have hδ' : ∀ i, m ≤ i → i < m + (j + 1) → 0 ≤ δs (i + 1) := fun i _ _ ↦ by
    simp only [hδs]
    split_ifs
    · exact hε₁
    · exact le_rfl
  have hn' : ∀ i, m ≤ i → i < m + (j + 1) → (Fintype.card n : ℝ) *
      (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δs (i + 1)) < 2 := fun i _ _ ↦ by
    simp only [hδs]
    split_ifs
    · exact hn
    · simp
  have h0' : ∀ l ∈ S m, ‖((finestAverage L N m U' l : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - finestAverage L N m (1 : LevelField ι n L N (m + (j + 1))) l‖ ≤
        R * max ε₁ δ := by
    intro l hl
    rw [finestAverage_one_apply, OneMemClass.coe_one]
    rcases hl with ⟨-, hl⟩ | ⟨h, -⟩
    · rw [towerIndex_self] at hl
      exact hm l hl
    · omega
  have hS' : ∀ i, m ≤ i → i < m + (j + 1) → ∀ l ∈ S (i + 1),
      ‖((finestAverage L N (i + 1) U' l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        finestAverage L N (i + 1) (1 : LevelField ι n L N (m + (j + 1))) l‖ ≤ R * max ε₁ δ ∨
      ((⟨torusBlockIndex L (towerSize L N i) l.site, l.dir⟩ :
          LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ S i ∧
        IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1} (δs (i + 1))
          (toUnitaryLevelField
            (finestAverage L N (i + 1) (1 : LevelField ι n L N (m + (j + 1))))) ∧
        IsPlaquetteBoundOver L (towerSize L N i) {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1} (δs (i + 1))
          (toUnitaryLevelField (finestAverage L N (i + 1) U'))) := by
    intro i hmi hik l hl
    rcases hl with ⟨h, -⟩ | ⟨h, hl1, hl2, hl3⟩
    · omega
    obtain rfl : m = i := by omega
    rw [hidx] at hl1 hl2 hl3
    refine Or.inr ⟨Or.inl ⟨rfl, by rw [towerIndex_self]; exact hl1⟩, ?_, ?_⟩
    · intro p _
      have e : toUnitaryLevelField (fun b ↦ finestAverage L N (m + 1)
          (1 : LevelField ι n L N (m + (j + 1))) b) =
          (1 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → unitary (Matrix n n ℂ)) := by
        rw [finestAverage_one, toUnitaryLevelField_one]
        rfl
      rw [e]
      simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
        OneMemClass.coe_one, sub_self, norm_zero]
      exact hδ' _ le_rfl hik
    · rw [hU', finestAverage_gaugeTransform (i := m + 1) (by omega)]
      refine IsPlaquetteBoundOver.gaugeTransform ?_ _
      intro q hq
      have hδm : δs (m + 1) = ε₁ := by simp only [hδs, ↓reduceIte]
      rw [hδm]
      have hblock : ∀ c ∈ ({q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1} :
            Set (ι → ZMod (L * towerSize L N m))),
          torusDist (torusBlockIndex L (towerSize L N m) c) y ≤ R + 1 := by
        intro c hc
        rcases hq c hc with h | h
        · rw [h]
          linarith
        · rw [Set.mem_singleton_iff.1 h]
          have h1 := torusDist_triangle
            (torusBlockIndex L (towerSize L N m) l.site + Pi.single l.dir 1)
            (torusBlockIndex L (towerSize L N m) l.site) y
          have h2 := torusDist_add_single_le (torusBlockIndex L (towerSize L N m) l.site) l.dir
          rw [torusDist_comm] at h2
          linarith
      have hmix : IsMixedPlaquette (truncatedDomains Ω k) ⟨m + 1, by omega⟩ q := by
        refine isMixedPlaquette_of_corners ⟨q.site, Set.mem_insert _ _, ?_⟩ ?_
        · have e1 : m + (j + 1) - (m + 1) = j := by omega
          simp only [Fin.val_mk, e1, truncatedDomains_of_le (show j ≤ k by omega)]
          obtain ⟨x, hx⟩ := exists_towerIndex_eq (L := L) (N := N)
            (show m + 1 ≤ m + (j + 1) by omega) (q.site : ι → ZMod (towerSize L N (m + 1)))
          have hxm : towerIndex L N (m + (j + 1)) m x =
              torusBlockIndex L (towerSize L N m) q.site :=
            ((LargeField.towerIndex_towerIndex (show m ≤ m + 1 by omega)
              (show m + 1 ≤ m + (j + 1) by omega) x).symm.trans
              (congrArg (towerIndex L N (m + 1) m) hx)).trans (hidx _)
          refine Finset.mem_image.2 ⟨x, hin x ?_, hx⟩
          rw [hxm]
          linarith [hblock q.site (by simp)]
        · intro c hc hcΩ
          have e2 : m + (j + 1) - (m + 1) + 1 = j + 1 := by omega
          simp only [Fin.val_mk, e2, truncatedDomains_of_le hjk] at hcΩ
          obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 hcΩ
          have hxm : towerIndex L N (m + (j + 1)) m x =
              torusBlockIndex L (towerSize L N m) c :=
            ((LargeField.towerIndex_towerIndex (show m ≤ m + 1 by omega)
              (show m + 1 ≤ m + (j + 1) by omega) x).symm.trans
              (congrArg (towerIndex L N (m + 1) m) hxc)).trans (hidx _)
          have himx : torusBlockIndex L (towerSize L N m) c ∈ img := by
            rw [← hxm]
            exact Finset.mem_image.2 ⟨x, hx, rfl⟩
          rcases hq c hc with h | h
          · rw [h] at himx
            exact hl2 himx
          · rw [Set.mem_singleton_iff.1 h] at himx
            exact hl3 himx
      have h := hcurv ⟨m + 1, by omega⟩ q hmix
      have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryField (finestAverage L N (m + 1) U)) q =
          Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1)
            (fun b : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              finestAverage L N (m + 1) U b) q) := by
        simp only [toUnitaryField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
      rw [e]
      exact h.le
  have hlS : l ∈ S (m + 1) := Or.inr ⟨rfl, by rw [hidx]; exact hl, by rw [hidx]; exact hz,
    by rw [hidx]; exact hz'⟩
  have key := norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks (m₀ := m) ho ho' hax'
    hδ' hn' S h0' hS' (m + 1) (by omega) (by omega) l hlS
  rw [finestAverage_one_apply, OneMemClass.coe_one] at key
  simp only [Finset.Icc_self, Finset.sum_singleton, hδs, ↓reduceIte] at key
  exact key

/-- **L1 of CMP 102b §F in one gauge: (145), (146) and (160)** (F.md:7–15 and F.md:117; the
gauge of the cube is the one of both, "It satisfies the generalized axial gauge conditions on
`□_k^{(k)}` with a center at the point `y`"): under the hypotheses of
`exists_gaugeTransform_cube_of_mem_domainRegularSet` with `Ω₀` the torus, if moreover the data of
`U` after `k` steps satisfy (7) at `ε₁` (`n (2 (d + 1) L)² ε₁ < 2`, `C₀ L² ε₁ ≤ 1/3`) and the
fine sites over the ball of radius `R + 3` about `y` are not in `Ω_{j+2}`, then one gauge transform
`U′ = U^u` has its axial transports trivial below the level `m`, (145)–(146) at `α₀ = L² ε₀`
on the cube, and (160): `|Ū′^m - 1| ≤ R · 2 L² ε₁` within `R` of `y` and
`|Ū′^{m+1} - 1| ≤ R · 2 L² ε₁ + C_L ε₁` on the links of `□′` (two blocks not over `Ω_{j+1}`).
The ball of radius `R + 3` lies in `Ω_j` by the separation (`IsDomainSequence.mem_of_torusDist_le`);
the plaquettes of `□′` are within the source's `2 L² ε₁` of `1` by CMP 98 Proposition 1 on the
four blocks (`norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks`, F.md:117). The
differences from the printed (160) (`|B| ≤ (8 d² L² + 4 L² |x - y|) ε₁` for `B = -i log V₁`) are
recorded in Divergences E2-ROUTE (the radius `R` for `|x - y|`, `C_L ε₁` for `8 d² L² ε₁`, the
link `V′` for its logarithm). -/
theorem exists_gaugeTransform_cube_of_mem_domainRegularSet_of_mixedCurvatureSmall (hL : 2 ≤ L)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m j k M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + (j + 1))))}
    (hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ Ω) (h0 : Ω 0 = univ) (hjk : j + 1 ≤ k)
    {S : (LatticeLink (ι → ZMod (towerSize L N (m + (j + 1)))) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N (m + (j + 1)))) ι → Matrix n n ℂ}
    {ε₀ ε₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1)
    (hC₁ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 / 3)
    (hn₁ : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2)
    (U : LevelField ι n L N (m + (j + 1)))
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) (truncatedDomains Ω k) k
      (Ω 0 : Set (ι → ZMod (towerSize L N (m + (j + 1))))))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε₁ (mixedData (truncatedDomains Ω k) U))
    {x₀ : ι → ZMod (towerSize L N (m + (j + 1)))} (hx₀ : x₀ ∈ Ω (j + 1)) {R : ℕ}
    (hR : 2 * Fintype.card ι + 3 ≤ R)
    (hϱ : (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) ≤ ϱ)
    (hRM : 2 * (R + 1) ≤ towerSize L N m)
    (hout : ∀ x : ι → ZMod (towerSize L N (m + (j + 1))),
      torusDist (towerIndex L N (m + (j + 1)) m x) (towerIndex L N (m + (j + 1)) m x₀) ≤
        R + 3 → x ∉ truncatedDomains Ω k (j + 2)) :
    ∃ u : (ι → ZMod (towerSize L N (m + (j + 1)))) → Matrix.specialUnitaryGroup n ℂ,
      (∀ i, m ≤ i → i < m + (j + 1) → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1) ∧
      (∀ i, m ≤ i → i ≤ m + (j + 1) → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist (towerIndex L N i m l.site) (towerIndex L N (m + (j + 1)) m x₀) ≤ R →
        ‖((finestAverage L N i
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * ((L : ℝ) ^ 2 * ε₀ +
          2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
            ((L : ℝ) ^ 2 * ε₀) ^ 2) +
        (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j' ∈ Finset.Icc (m + 1) i, ((L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j' - m)) +
            2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              ((L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * (j' - m))) ^ 2)) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        torusDist l.site (towerIndex L N (m + (j + 1)) m x₀) ≤ R →
        ‖((finestAverage L N m
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ R * (2 * ((L : ℝ) ^ 2 * ε₁))) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        torusDist (torusBlockIndex L (towerSize L N m) l.site)
          (towerIndex L N (m + (j + 1)) m x₀) ≤ R →
        torusBlockIndex L (towerSize L N m) l.site ∉
          (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m) →
        torusBlockIndex L (towerSize L N m) l.site + Pi.single l.dir 1 ∉
          (Ω (j + 1)).image (towerIndex L N (m + (j + 1)) m) →
        ‖((finestAverage L N (m + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          R * (2 * ((L : ℝ) ^ 2 * ε₁)) + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
            2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) * ε₁ := by
  obtain ⟨u₁, u, -, hax, hbase, hbd⟩ := exists_gaugeTransform_cube_of_mem_domainRegularSet hL ho
    ho' hΩ (by omega : j ≤ k) hε₀ hC hn U hU hx₀ hR hϱ hRM
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ' : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have h1 : 2 * (Fintype.card ι : ℝ) ≤
        R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L := by nlinarith
    calc 2 * (Fintype.card ι : ℝ) * L = (L : ℝ) * (2 * Fintype.card ι) := by ring
      _ ≤ (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ϱ := hϱ
  have hin : ∀ x : ι → ZMod (towerSize L N (m + (j + 1))),
      torusDist (towerIndex L N (m + (j + 1)) m x) (towerIndex L N (m + (j + 1)) m x₀) ≤
        R + 3 → x ∈ Ω j := by
    intro x hx
    refine hΩ.mem_of_torusDist_le (by omega) hx₀ ?_
    have h1 := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N)
      (Nat.le_add_right m (j + 1)) x x₀
    rw [Nat.add_sub_cancel_left] at h1
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ (j + 1) := one_le_pow₀ hL1
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (j + 1))
    have h3 : (3 : ℝ) + Fintype.card ι ≤
        3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (j + 1))
    have h5 := mul_le_mul_of_nonneg_left hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)
    have e : (L : ℝ) ^ (j + 1) = (L : ℝ) ^ j * L := pow_succ _ _
    rw [e] at h1 h2 h4
    linarith
  -- the plaquettes of `□′`: CMP 98 Proposition 1 on the four blocks
  have hκ1 : 1 ≤ Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h1 : (1 : ℝ) ≤ Real.pi * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hx0 : 0 ≤ (L : ℝ) ^ 2 * ε₁ := by positivity
  have hκx : Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) * ((L : ℝ) ^ 2 * ε₁) ≤
      (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * ε₁) := by
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hκ1 two_ne_zero) hx0
  have hsmall : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 := by linarith
  have hδ₁ : max ε₁ ((L : ℝ) ^ 2 * ε₁ + 432 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2 * ((L : ℝ) ^ 2 * ε₁) ^ 2) ≤ 2 * ((L : ℝ) ^ 2 * ε₁) := by
    have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have h1 : ε₁ ≤ (L : ℝ) ^ 2 * ε₁ := le_mul_of_one_le_left hε₁ hL4
    have h2 : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        ((L : ℝ) ^ 2 * ε₁) ^ 2 ≤ 1 / 3 * ((L : ℝ) ^ 2 * ε₁) := by
      rw [sq ((L : ℝ) ^ 2 * ε₁), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC₁ hx0
    exact max_le (by linarith) (by linarith)
  obtain ⟨h160m, h160s⟩ := norm_finestAverage_cube_sub_one_le_of_mixedCurvatureSmall ho ho' hΩ
    h0 hϱ' hjk U hε₁ hn₁ hΦ u₁ u _ hax hbase hRM hin hout fun p hp hc ↦
      norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks hΩ h0 hϱ' hjk U hΦ hsmall
        hn₁ _ hin p hp hc
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  exact ⟨u, hax, hbd, fun l hl ↦ (h160m l hl).trans (mul_le_mul_of_nonneg_left hδ₁ hR0),
    fun l hl hz hz' ↦ (h160s l hl hz hz').trans
      (add_le_add (mul_le_mul_of_nonneg_left hδ₁ hR0) le_rfl)⟩

/-- **Witness of the data hypotheses of (160)**
(`norm_finestAverage_cube_sub_one_le_of_mixedCurvatureSmall`,
`exists_gaugeTransform_cube_of_mem_domainRegularSet_of_mixedCurvatureSmall`): on the whole torus,
after `k = j + 1` steps, the data of the flat field satisfy (7) at every `ε₁ > 0`, no site lies in
the truncated `Ω_{j+2}`, and the plaquettes of the averages of the flat field are within every
`δ ≥ 0` of `1`. -/
theorem cube_data_hypotheses_of_flat {m j M : ℕ} {ϱ : ℝ} (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 ≤ δ) :
    MixedCurvatureSmall
        (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1))))))
          (j + 1)) ε₁ (mixedData
          (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1))))))
            (j + 1)) (1 : LevelField ι n L N (m + (j + 1)))) ∧
    (∀ x : ι → ZMod (towerSize L N (m + (j + 1))), x ∉ truncatedDomains
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1)))))) (j + 1) (j + 2)) ∧
    ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage L N m (1 : LevelField ι n L N (m + (j + 1))) b) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ := by
  have hΩ : IsDomainSequence L N (m + (j + 1)) M ϱ
      fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + (j + 1))))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hflat : ∀ i : ℕ, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      plaquetteHolonomy (Pi.single · 1)
        (fun b ↦ finestAverage L N i (1 : LevelField ι n L N (m + (j + 1))) b) p = 1 := by
    intro i p
    simp only [finestAverage_one_apply, plaquetteHolonomy, squareHolonomy, mul_one, inv_one]
  refine ⟨?_, fun x ↦ ?_, fun p ↦ ?_⟩
  · refine (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence
      (isDomainSequence_truncatedDomains hΩ (j + 1))
      ((truncatedDomains_of_le (Nat.zero_le _)).trans rfl) hϱ).2 fun i p _ ↦ ?_
    rw [show finestAverage L N i (1 : LevelField ι n L N (m + (j + 1))) =
      fun b ↦ finestAverage L N i (1 : LevelField ι n L N (m + (j + 1))) b from rfl, hflat]
    simpa using hε₁
  · simp [truncatedDomains]
  · rw [hflat]
    simpa using hδ

end LatticeGauge.LargeField

namespace LatticeGauge

/-! ### CMP 102b (150): the space (6) inside the local domains of a cube -/

/-- **The layer grows with the domains and the depth.** -/
theorem Multiscale.layer_mono {V : Type*} [DecidableEq V] {k k' : ℕ} {Ω Ω' : ℕ → Finset V}
    (hk : k' ≤ k) (hΩ : ∀ j, Ω' j ⊆ Ω j) (x : V) :
    Multiscale.layer k' Ω' x ≤ Multiscale.layer k Ω x :=
  Nat.findGreatest_mono (fun j hj ↦ hΩ j hj) hk

/-- **The layer of a link grows with the domains and the depth.** -/
theorem linkLayer_mono {X ι : Type*} [DecidableEq X] [Add X] (e : ι → X) {k k' : ℕ}
    {Ω Ω' : ℕ → Finset X} (hk : k' ≤ k) (hΩ : ∀ j, Ω' j ⊆ Ω j) (l : LatticeLink X ι) :
    linkLayer e k' Ω' l ≤ linkLayer e k Ω l :=
  max_le_max (Multiscale.layer_mono hk hΩ _) (Multiscale.layer_mono hk hΩ _)

/-- **The layer of a plaquette grows with the domains and the depth.** -/
theorem plaquetteLayer_mono {X ι : Type*} [DecidableEq X] [Add X] [LT ι] (e : ι → X)
    {k k' : ℕ} {Ω Ω' : ℕ → Finset X} (hk : k' ≤ k) (hΩ : ∀ j, Ω' j ⊆ Ω j)
    (p : LatticePlaquette X ι) : plaquetteLayer e k' Ω' p ≤ plaquetteLayer e k Ω p :=
  max_le_max (max_le_max (Multiscale.layer_mono hk hΩ _) (Multiscale.layer_mono hk hΩ _))
    (max_le_max (Multiscale.layer_mono hk hΩ _) (Multiscale.layer_mono hk hΩ _))

/-- **At constant thresholds the class grows as the domains, the depth and the region shrink**
(CMP 102b (150), first conjunct: "`U′_k ∈ 𝔘_k({Ω′_j}, ε₀)`", `Ω′_j ⊆ Ω_j`): smaller domains give
smaller layers, hence the larger bounds `ε₀ L^{-2j′}`, `ε₀ L^{-3j′}`, on fewer plaquettes and
links. -/
theorem domainRegularSet_subset_of_le {X ι A : Type*} [AddCommGroup X] [DecidableEq X]
    [LinearOrder ι] [CStarAlgebra A] {e : ι → X}
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ} (hL : 1 ≤ L) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {Ω Ω' : ℕ → Finset X} {k k' : ℕ} (hk : k' ≤ k) (hΩ : ∀ j, Ω' j ⊆ Ω j)
    {Y Y' : Set X} (hY : Y' ⊆ Y) :
    domainRegularSet e S L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k Y ⊆
      domainRegularSet e S L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω' k' Y' := by
  intro U hU
  refine ⟨fun p hp ↦ (hU.1 p (hp.mono hY)).trans_le ?_,
    fun l hl ↦ (hU.2 l (hl.mono hY)).trans_le ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L _)
      (levelSpacing_anti hL (plaquetteLayer_mono e hk hΩ p)) 2) hε₀
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L _)
      (levelSpacing_anti hL (linkLayer_mono e hk hΩ l)) 3) hε₀

/-- **CMP 102b (150), first conjunct, for the local domains of a cube** (F.md:41: the space
`𝔘_k({Ω′_j}, ε₀)` of the cube tower, `Ω′_j = Ω_j ∩ B_j` the domains cut by the boxes of the cube,
`isDomainSequence_inter_patchBox`; the source's `Ω′_j = □_j` for `j < k` when the boxes lie in
`Ω_{k-1}`): a field of the space (6) of `Ω` on `Ω₀` lies in the space of the local domains on
`Ω₀ ∩ B₀`, at the same `ε₀`. -/
theorem domainRegularSet_subset_inter {X ι A : Type*} [AddCommGroup X] [DecidableEq X]
    [LinearOrder ι] [CStarAlgebra A] {e : ι → X}
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ} (hL : 1 ≤ L) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (Ω B : ℕ → Finset X) (k : ℕ) :
    domainRegularSet e S L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k (Ω 0 : Set X) ⊆
      domainRegularSet e S L (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun j ↦ Ω j ∩ B j) k
        ((Ω 0 ∩ B 0 : Finset X) : Set X) :=
  domainRegularSet_subset_of_le hL hε₀ le_rfl (fun j ↦ Finset.inter_subset_left)
    (by simp only [Finset.coe_inter]; exact Set.inter_subset_left)

end LatticeGauge
