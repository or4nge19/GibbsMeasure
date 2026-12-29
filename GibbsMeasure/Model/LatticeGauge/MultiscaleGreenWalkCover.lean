/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkDecay

/-!
# The walk expansion of `G'` over the cubes of the print

T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, (3.87)–(3.94), at the family `𝒟`
of p. 408 (the cubes `c + [-M L^j, M L^j)^ι` of the grid of side `M L^j` with a big block in
`B^j(Λ_j)`, `coverCentres`), the corrected cutoffs `ĥ_□ = b_□ / √W` of rs61 (3.1)
(`coverCutoff`; CMP 96 (2.36) is false, see `DomainCubePartition`) and the corrected localisation
`Ω_n(□) = Ω_n ∩ B_n` of rs57 §2.4–2.5 (`isDomainSequence_inter_patchBox`).

* `IsDomainSequence.card_filter_coverBump_ne_zero_of_layerCorner_le`,
  `IsDomainSequence.exists_card_le_coverCutoff_eq_zero`: at most `3 · 2^d` cubes of `𝒟` have their
  cutoff nonzero on the cell or the bonds of a site (the rows of `Δ'_a`), uniformly in the depth;
* `IsDomainSequence.sum_coverCutoff_sq_coe`: with `Ω₀` the whole torus the cutoffs square-sum to
  one as a family indexed by the cubes;
* `exists_coverCutoff_cutoff_bounds`: the cutoff bounds of (3.89) in the scales of any contained
  multiscale geometry: first differences `C₁ L / M / ℓ'`, Laplacian `d C₂ L⁴ / M² / ℓ'²`, and the
  variation `2 d C₁ L² / M` across a cell (lower-bound principle for the layer distance);
* `coverCutoff_ne_zero_patch`: the cutoff of a cube lives in the outer box of its localized
  sequence, where (with the bond neighbours) the local and global layers agree;
* `exists_isUnit_and_hasSum_walkProd_coverCutoff`: **(3.90) and (3.94) at the cubes of the
  print**, for every domain sequence with `Ω₀` the torus, `M` and `A` large, and every field of
  the plaquette class `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` (in the place of (3.35)): the averaging
  hypotheses, the local gauges and the cutoff bounds of every cube are discharged here, and the
  walks of length `n` contribute `O(M⁻¹)ⁿ` in the weight `ℓ(y)⁻² e^{t ρ(x, y)}`;
* `exists_nonconstant_isDomainSequence_one`: depth-`1` data, `Ω₁` proper, a non-constant field and
  cutoff, with every hypothesis of the theorems at the cubes of the print (here and in
  `MultiscaleGreenWalkDist*`, `MultiscaleCornerParametrix*`) a conjunct or a consequence of the
  conjuncts (`8 |ι| M ≤ ϱ L`; `2 C ≤ M` at `M₁ = ⌈2 C⌉`), except the contour choice, the direction
  list, the defining equations and the trivial `k = 1`, `M₀ = 1` items, for all `ϱ₁`, `ε₁ > 0`,
  `ν₁`, `M₁`;
* `exists_nonconstant_hasSum_walkProd_coverCutoff`: at a depth-`1` witness with `Ω₁` proper, a
  non-constant field and a non-constant cutoff (at those data).

The print bounds a walk term by `e^{-(1/2) δ₀ d(ω, y, y')}` with the distance (3.93) relative to the
walk, which is at least `ρ(y, y')`; here the walks of each length are summed and the decay is in
`ρ(y, y')`.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section CoverCount

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The cubes of `𝒟` meeting the cell or the bonds of a site are uniformly few** (CMP 96,
p. 229 and (2.2); CMP 99 (1985), 389, p. 409, the overlap of the cover read by the rows of
`Δ'_a`): for a domain sequence with `Ω₀` the whole torus, `13 |ι| M L < ϱ`, `5 ≤ M`, `M ∣ N` and
`5 (|ι| L + 2) ≤ 2 M`, at most `3 · 2^{|ι|}` cubes `(j, c)` of `𝒟` have their bump nonzero at a
site of the cell of `x` or within `ℓ¹` distance `2` of `x`: their levels are within one of the
layer of `x` (`IsDomainSequence.layer_le_add_one_of_mem_coverCentres`, at that site), the sites
are within `|ι| L^{j(x)} + 2` of `x` (`torusDist_le_of_layerCorner_eq`), and each level contributes
at most `2^{|ι|}` (`card_filter_grid_coverBump_ne_zero_le`). -/
theorem _root_.LatticeGauge.IsDomainSequence.card_filter_coverBump_ne_zero_of_layerCorner_le
    [Nonempty ι] (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 5 ≤ M) (hMN : M ∣ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) (hML : 5 * (Fintype.card ι * L + 2) ≤ 2 * M)
    (h0 : Ω 0 = univ) (x : ι → ZMod (towerSize L N k)) :
    #(((range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
      fun β ↦ ∃ y, (layerCorner L k Ω y = layerCorner L k Ω x ∨ torusNatDist y x ≤ 2) ∧
        coverBump (M * L ^ β.1) β.2 y ≠ 0) ≤ 3 * 2 ^ Fintype.card ι := by
  have hL := NeZero.pos L
  have hgeom := hΩ.isMultiscaleGeometry
  set i := layer k Ω x with hi
  let F : ℕ → Finset (ι → ZMod (towerSize L N k)) := fun j' ↦ (coverCentres L N k M Ω j').filter
    fun c ↦ ∃ y, torusNatDist y x ≤ Fintype.card ι * L ^ i + 2 ∧ coverBump (M * L ^ j') c y ≠ 0
  let J : Finset ℕ := (Icc (i - 1) (i + 1)).filter (· ≤ k)
  refine (card_le_card (t := J.biUnion fun j' ↦ (F j').image (Prod.mk j')) fun β hβ ↦ ?_).trans ?_
  · obtain ⟨j', c'⟩ := β
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨⟨hj', hc'⟩, y, hy, hb⟩ := hβ
    have hm : 0 < M * L ^ j' := Nat.mul_pos (by omega) (pow_pos hL _)
    have hcube := mem_torusBox_of_coverBump_ne_zero hm hb
    have key : (i ≤ j' + 1 ∧ j' ≤ i + 1) ∧ torusNatDist y x ≤ Fintype.card ι * L ^ i + 2 := by
      rcases hy with hy | hy
      · have hly : layer k Ω y = i := by
          rw [hi, ← layer_layerCorner hL hgeom.nested hgeom.block y, hy,
            layer_layerCorner hL hgeom.nested hgeom.block x]
        have hyy : torusNatDist y y ≤ 2 := by
          rw [torusNatDist_eq_zero_iff.2 rfl]
          omega
        have hlev := hΩ.layer_le_add_one_of_mem_coverCentres (by omega) hϱ (by omega) hc'
          hcube (h0 ▸ mem_univ y) hyy
        rw [hly] at hlev
        refine ⟨hlev, ?_⟩
        have hd := torusDist_le_of_layerCorner_eq hgeom hy
        rw [torusDist_eq_torusNatDist, hly] at hd
        have hd' : torusNatDist y x ≤ Fintype.card ι * L ^ i := by exact_mod_cast hd
        omega
      · exact ⟨hΩ.layer_le_add_one_of_mem_coverCentres (by omega) hϱ (by omega) hc' hcube
          (h0 ▸ mem_univ x) hy, by omega⟩
    refine mem_biUnion.2 ⟨j', mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩,
      mem_image.2 ⟨c', mem_filter.2 ⟨hc', y, key.2, hb⟩, rfl⟩⟩
  · refine card_biUnion_le.trans ?_
    have hF : ∀ j' ∈ J, #((F j').image (Prod.mk j')) ≤ 2 ^ Fintype.card ι := fun j' hj' ↦ by
      obtain ⟨hj'i, hj'k⟩ := mem_filter.1 hj'
      have hj'i' := (mem_Icc.1 hj'i).1
      refine card_image_le.trans ?_
      have hdvd : M * L ^ j' ∣ towerSize L N k := by
        rw [towerSize_eq, mul_comm (L ^ k)]
        exact Nat.mul_dvd_mul hMN (pow_dvd_pow L hj'k)
      have hm : 0 < M * L ^ j' := Nat.mul_pos (by omega) (pow_pos hL _)
      have hpow : L ^ i ≤ L * L ^ j' := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hL (by omega)
      have h1 : 1 ≤ L ^ j' := Nat.one_le_pow _ _ hL
      have hR : 5 * (Fintype.card ι * L ^ i + 2) ≤ 2 * (M * L ^ j') := by
        calc 5 * (Fintype.card ι * L ^ i + 2)
            ≤ 5 * (Fintype.card ι * (L * L ^ j') + 2 * L ^ j') :=
              Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (by omega))
          _ = 5 * (Fintype.card ι * L + 2) * L ^ j' := by ring
          _ ≤ 2 * M * L ^ j' := Nat.mul_le_mul_right _ hML
          _ = 2 * (M * L ^ j') := by ring
      exact card_filter_grid_coverBump_ne_zero_le hm hdvd _
        (fun c hc ↦ (mem_coverCentres.1 hc).1) x hR
    refine (sum_le_sum hF).trans ?_
    rw [sum_const, smul_eq_mul]
    have hJ : #J ≤ 3 := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact Nat.mul_le_mul_right _ hJ

/-- **The cubes of `𝒟` whose cutoff is nonzero at the cell or the bonds of a site**, as a set of
indices of the cover: at most `3 · 2^{|ι|}` of them
(`IsDomainSequence.card_filter_coverBump_ne_zero_of_layerCorner_le`), every other cutoff vanishing
on the cell of `x` and within `ℓ¹` distance `2` of `x`. -/
theorem _root_.LatticeGauge.IsDomainSequence.exists_card_le_coverCutoff_eq_zero [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 5 ≤ M) (hMN : M ∣ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) (hML : 5 * (Fintype.card ι * L + 2) ≤ 2 * M)
    (h0 : Ω 0 = univ) (x : ι → ZMod (towerSize L N k)) :
    ∃ s : Finset ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1),
      s.card ≤ 3 * 2 ^ Fintype.card ι ∧ ∀ β ∉ s, ∀ y : ι → ZMod (towerSize L N k),
        (layerCorner L k Ω y = layerCorner L k Ω x ∨ torusNatDist y x ≤ 2) →
          coverCutoff L N k M Ω β.1.1 β.1.2 y = 0 := by
  refine ⟨((((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1).filter fun β ↦ ∃ y, (layerCorner L k Ω y =
        layerCorner L k Ω x ∨ torusNatDist y x ≤ 2) ∧ coverBump (M * L ^ β.1) β.2 y ≠ 0).subtype
      (· ∈ (range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1)), ?_, fun β hβ y hy ↦ ?_⟩
  · rw [card_subtype]
    exact (card_filter_le _ _).trans
      (hΩ.card_filter_coverBump_ne_zero_of_layerCorner_le hM hMN hϱ hML h0 x)
  · by_contra hne
    refine hβ (mem_subtype.2 (mem_filter.2 ⟨β.2, y, hy, fun h ↦ hne ?_⟩))
    rw [coverCutoff, h, zero_div]

/-- **The cutoffs of `𝒟` square-sum to one**, as a sum over the indices of the cover, when `Ω₀` is
the whole torus (`sum_coverCutoff_sq_of_mem`); each is at most `1` in modulus. -/
theorem _root_.LatticeGauge.IsDomainSequence.sum_coverCutoff_sq_coe
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N)
    (h0 : Ω 0 = univ) (x : ι → ZMod (towerSize L N k)) :
    ∑ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1), coverCutoff L N k M Ω β.1.1 β.1.2 x ^ 2 = 1 ∧
    ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1), |coverCutoff L N k M Ω β.1.1 β.1.2 x| ≤ 1 := by
  have hsum : ∑ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), coverCutoff L N k M Ω β.1.1 β.1.2 x ^ 2 = 1 := by
    rw [Finset.sum_coe_sort _ (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        coverCutoff L N k M Ω β.1 β.2 x ^ 2),
      sum_finset_product _ (range (k + 1)) (coverCentres L N k M Ω) fun β ↦ by
        simp [mem_filter, mem_product]]
    exact sum_coverCutoff_sq_of_mem hΩ hM hMN hN (h0 ▸ mem_univ x)
  refine ⟨hsum, fun β ↦ (sq_le_one_iff_abs_le_one _).1 ?_⟩
  refine (single_le_sum (f := fun β : ↥((range (k + 1) ×ˢ univ).filter
    fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 x ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ β)).trans_eq ?_
  exact hsum

end CoverCount

section CoverCutoffBounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **The cutoff bounds of (3.89) for the normalised cutoffs of `𝒟`, in the scales of a contained
geometry** (CMP 99 (1985), 389, (3.88)–(3.89): `|∂h_□| = O(M⁻¹)`, `|Δh_□| = O(M⁻²)` in the
scale of the site, for the corrected cutoffs `ĥ_□ = b_□ / √W` of rs61 (3.1)): there are
`C₁ > 0`, `C₂ ≥ 0` such that for every domain sequence with `Ω₀` the whole torus,
`13 |ι| M L < ϱ`, `5 ≤ M`, `M ∣ N`, `2M ≤ N`, every cube `c ∈ 𝒟_j` and every multiscale geometry
`Ω'` contained in `Ω`, in the scales `ℓ'` of `Ω'`: `|ĥ_c(x + e_μ) - ĥ_c(x)| ≤ C₁ L / M / ℓ'(x)`,
`|∑_μ (ĥ_c(x + e_μ) + ĥ_c(x - e_μ) - 2 ĥ_c(x))| ≤ |ι| C₂ L⁴ / M² / ℓ'(x)²`, and `ĥ_c` varies by at
most `2 |ι| C₁ L² / M` across a cell of `Ω'` (the lower-bound principle
`SimpleGraph.Reachable.sub_le_weightedDist` for the layer distance of `Ω`, which is at most that
of `Ω'`, `layerDist_le_layerDist_of_subset`, and at most `2 |ι|` across a cell of `Ω'`). -/
theorem exists_coverCutoff_cutoff_bounds : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 2 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ → Ω 0 = univ →
      ∀ {j : ℕ} {c : ι → ZMod (towerSize L N k)}, j ≤ k → c ∈ coverCentres L N k M Ω j →
      ∀ Ω' : ℕ → Finset (ι → ZMod (towerSize L N k)), IsMultiscaleGeometry L k Ω' →
      (∀ n, Ω' n ⊆ Ω n) →
      (∀ x μ, |coverCutoff L N k M Ω j c (x + Pi.single μ 1) - coverCutoff L N k M Ω j c x| ≤
        C₁ * L / M / layerScale L k Ω' x) ∧
      (∀ x, |∑ μ, (coverCutoff L N k M Ω j c (x + Pi.single μ 1) +
          coverCutoff L N k M Ω j c (x - Pi.single μ 1) - 2 * coverCutoff L N k M Ω j c x)| ≤
        Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2) ∧
      (∀ x y, layerCorner L k Ω' x = layerCorner L k Ω' y →
        |coverCutoff L N k M Ω j c x - coverCutoff L N k M Ω j c y| ≤
          2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M)) := by
  obtain ⟨C₀, hC₀, h₁⟩ := exists_abs_coverCutoff_sub_le (ι := ι)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_coverCutoff_second_le (ι := ι)
  refine ⟨C₀ + 1, C₂, by linarith, hC₂, fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ h0 {j c} hjk hc
    Ω' hgeom' hsub ↦ ?_⟩
  have hL := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ1 : 1 ≤ ϱ := by
    have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hdR) hMR) hLR
    linarith
  have hsep := hΩ.separated_of_one_le
  have hmem : ∀ z : ι → ZMod (towerSize L N k), z ∈ Ω 0 := fun z ↦ h0 ▸ mem_univ z
  have hlay : ∀ z, layer k Ω' z ≤ layer k Ω z := fun z ↦
    Nat.findGreatest_mono_left (fun n hn ↦ hsub n hn) k
  have hℓ : ∀ z, layerScale L k Ω' z ≤ (L : ℝ) ^ layer k Ω z := fun z ↦
    pow_le_pow_right₀ hLR (hlay z)
  have hℓ0 : ∀ z, 0 < layerScale L k Ω' z := fun z ↦ layerScale_pos hL z
  -- the first differences in the scales of `Ω`
  have hstep : ∀ z μ, |coverCutoff L N k M Ω j c (z + Pi.single μ 1) -
      coverCutoff L N k M Ω j c z| ≤ (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω z) := fun z μ ↦
    (h₁ hΩ hM hMN hN hϱ hjk hc z μ (hmem _) (hmem _)).trans
      (div_le_div_of_nonneg_right (by gcongr; linarith) (by positivity))
  refine ⟨fun x μ ↦ (hstep x μ).trans ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) (hℓ0 x))
      (mul_le_mul_of_nonneg_left (hℓ x) (by positivity))
  · -- the Laplacian, from the second differences at `x - e_μ`
    have hterm : ∀ μ, |coverCutoff L N k M Ω j c (x + Pi.single μ 1) +
        coverCutoff L N k M Ω j c (x - Pi.single μ 1) - 2 * coverCutoff L N k M Ω j c x| ≤
        C₂ * (L : ℝ) ^ 4 / (M * (L : ℝ) ^ layer k Ω x) ^ 2 := fun μ ↦ by
      have hyx : x - Pi.single μ 1 + Pi.single μ 1 = x := sub_add_cancel x _
      have h := h₂ hΩ hM hMN hN hϱ hjk hc (x - Pi.single μ 1) μ μ (hmem _) (hmem _) (hmem _)
        (hmem _)
      rw [hyx] at h
      have hlx : layer k Ω x ≤ layer k Ω (x - Pi.single μ 1) + 1 := by
        have h' := layer_add_single_le hgeom hsep hϱ1 (x - Pi.single μ 1) μ
        rwa [hyx] at h'
      have hpow : (L : ℝ) ^ layer k Ω x ≤ L * (L : ℝ) ^ layer k Ω (x - Pi.single μ 1) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hLR hlx
      have hp : (M * (L : ℝ) ^ layer k Ω x) ^ 2 ≤
          (L : ℝ) ^ 2 * (M * (L : ℝ) ^ layer k Ω (x - Pi.single μ 1)) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      calc |coverCutoff L N k M Ω j c (x + Pi.single μ 1) +
            coverCutoff L N k M Ω j c (x - Pi.single μ 1) - 2 * coverCutoff L N k M Ω j c x|
          = |coverCutoff L N k M Ω j c (x + Pi.single μ 1) - coverCutoff L N k M Ω j c x -
            coverCutoff L N k M Ω j c x + coverCutoff L N k M Ω j c (x - Pi.single μ 1)| := by
            congr 1
            ring
        _ ≤ C₂ * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ layer k Ω (x - Pi.single μ 1)) ^ 2 := h
        _ = C₂ * (L : ℝ) ^ 4 /
            ((L : ℝ) ^ 2 * (M * (L : ℝ) ^ layer k Ω (x - Pi.single μ 1)) ^ 2) := by
            field_simp
        _ ≤ C₂ * (L : ℝ) ^ 4 / (M * (L : ℝ) ^ layer k Ω x) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hq : (M * layerScale L k Ω' x) ^ 2 ≤ (M * (L : ℝ) ^ layer k Ω x) ^ 2 :=
      pow_le_pow_left₀ (mul_pos (by positivity) (hℓ0 x)).le
        (mul_le_mul_of_nonneg_left (hℓ x) (by positivity)) 2
    calc (Fintype.card ι : ℝ) * (C₂ * (L : ℝ) ^ 4 / (M * (L : ℝ) ^ layer k Ω x) ^ 2)
        ≤ Fintype.card ι * (C₂ * (L : ℝ) ^ 4 / (M * layerScale L k Ω' x) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
            (pow_pos (mul_pos (by positivity) (hℓ0 x)) 2) hq) (by positivity)
      _ = Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 / layerScale L k Ω' x ^ 2 := by
          rw [mul_pow]
          ring
  · -- the variation across a cell of `Ω'`, by the lower-bound principle for the layer distance
    set K : ℝ := (C₀ + 1) * (L : ℝ) ^ 2 / M with hK
    have hK0 : 0 < K := by positivity
    have hedge : ∀ u v, (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Adj u v →
        coverCutoff L N k M Ω j c v / K - coverCutoff L N k M Ω j c u / K ≤
          layerCost (L : ℝ) k Ω u v := by
      intro u v huv
      rw [← sub_div, div_le_iff₀ hK0]
      have hone : ∀ (w : ι → ZMod (towerSize L N k)) (p q : ℕ),
          p ≤ layer k Ω w + 1 → q ≤ layer k Ω w + 1 →
          (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω w) ≤ (L : ℝ)⁻¹ ^ max p q * K := by
        intro w p q hp hq
        have h1 : (L : ℝ)⁻¹ ^ (layer k Ω w + 1) ≤ (L : ℝ)⁻¹ ^ max p q :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hLR) (max_le hp hq)
        have he : (L : ℝ)⁻¹ ^ (layer k Ω w + 1) * K =
            (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω w) := by
          rw [hK, inv_pow, pow_succ]
          field_simp
        rw [← he]
        exact mul_le_mul_of_nonneg_right h1 hK0.le
      obtain ⟨-, μ, h | h⟩ := cubeWallGraph_adj_iff.1 huv
      · subst h
        exact (le_abs_self _).trans ((hstep u μ).trans
          (hone u _ _ (Nat.le_succ _) (layer_add_single_le hgeom hsep hϱ1 u μ)))
      · subst h
        have h2 := hstep v μ
        rw [abs_sub_comm] at h2
        exact (le_abs_self _).trans (h2.trans
          (hone v _ _ (layer_add_single_le hgeom hsep hϱ1 v μ) (Nat.le_succ _)))
    have hρ : ∀ x' y' : ι → ZMod (towerSize L N k),
        coverCutoff L N k M Ω j c y' - coverCutoff L N k M Ω j c x' ≤
          layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x' y' * K := by
      intro x' y'
      have h := (torus_connected.preconnected x' y').sub_le_weightedDist
        (F := fun z ↦ coverCutoff L N k M Ω j c z / K) (c := layerCost (L : ℝ) k Ω) hedge
      rw [← sub_div, div_le_iff₀ hK0] at h
      exact h
    have h1 := hρ y x
    have h2 := hρ x y
    rw [layerDist_comm (Nat.cast_nonneg L)] at h2
    have hsubd : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω y x ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω' y x :=
      layerDist_le_layerDist_of_subset hLR hsub (torus_connected.preconnected y x)
    have hcell := layerDist_le_of_layerCorner_eq hgeom'.one_le hgeom'.nested hgeom'.block hxy.symm
    calc |coverCutoff L N k M Ω j c x - coverCutoff L N k M Ω j c y|
        ≤ layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω y x * K :=
          abs_sub_le_iff.2 ⟨h1, h2⟩
      _ ≤ 2 * Fintype.card ι * K :=
          mul_le_mul_of_nonneg_right (hsubd.trans hcell) hK0.le
      _ = 2 * Fintype.card ι * ((C₀ + 1) * (L : ℝ) ^ 2 / M) := by rw [hK]

end CoverCutoffBounds

section CoverPatch

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The cutoff of a cube of `𝒟` lives where its localized sequence agrees with `Ω`**
(CMP 99 (1985), 389, p. 408, at the corrected localisation `Ω_n ∩ B_n` of rs57 §2.4–2.5): for a
domain sequence with `8 |ι| M ≤ ϱ L`, a cube `c ∈ 𝒟_j` and the margin `2 r₀ ≤ L^k N`, at a site
`x` where `ĥ_c(x) ≠ 0` the site lies in the box `B₀ = c + [-r₀, r₀)^ι`, and `x`, `x + e_μ`,
`x - e_μ` have the same layers for `Ω_n ∩ B_n` and for `Ω` (`layer_inter_patchBox_eq`: they lie in
the common box `c + [-4ML^j, 4ML^j)^ι`, which contains a site of layer `j` of the cube's big block
and so misses `Ω_{j+2}`, `IsDomainSequence.notMem_of_mem_torusBox`). -/
theorem coverCutoff_ne_zero_patch (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M)
    (hϱ : 8 * Fintype.card ι * M ≤ ϱ * L) {A j : ℕ} {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) {x : ι → ZMod (towerSize L N k)}
    (hx : coverCutoff L N k M Ω j c x ≠ 0) :
    x ∈ torusBox (c - fun _ ↦ (patchRadius L M A j 0 : ZMod (towerSize L N k)))
      (2 * patchRadius L M A j 0) ∧
    layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
      x = layer k Ω x ∧ ∀ μ,
    layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
      (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
    layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
      (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1) := by
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hb : coverBump (M * L ^ j) c x ≠ 0 := fun h ↦ hx (by rw [coverCutoff, h, zero_div])
  have hxm := mem_torusBox_of_coverBump_ne_zero hm hb
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  have hW : ∀ z, (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist z x ≤ 1 →
      z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) := fun z hz ↦ by
    by_contra hzW
    have h := sub_lt_dist_of_notMem_torusBox (r := 4 * (M * L ^ j)) (r' := M * L ^ j)
      (by omega) hzW hxm
    have hz' : (cubeWallGraph ι (ZMod (towerSize L N k))).dist z x ≤ 1 := hz
    omega
  have hxx : (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x x ≤ 1 := by
    rw [SimpleGraph.dist_self]
    exact zero_le_one
  -- a site of layer `j` in the cube, hence in the common box
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc
  have hcorner : c + ε ∈ torusBox (c + ε) (M * L ^ j) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hlev := (mem_filter.1 (hsub hcorner)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hlev
  obtain ⟨hlev0, hlevj⟩ := hlev
  have hzW : c + ε ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))) :=
    torusBox_sub_subset (by omega) (by omega) c (torusBox_add_subset_torusBox_sub hε hcorner)
  have hagree : ∀ z, (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist z x ≤ 1 →
      layer k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) z = layer k Ω z := fun z hz ↦ by
    refine layer_inter_patchBox_eq hΩ h0 (hW z hz) fun hj2 ↦ ?_
    have hz' : c + ε ∉ Ω (j + 1) := fun h ↦ by
      have := (hΩ.mem_iff_le_layer (by omega) hlev0).1 h
      omega
    refine hΩ.notMem_of_mem_torusBox hj2 hzW hz' ?_ (hW z hz)
    have hLj : (0 : ℝ) ≤ (L : ℝ) ^ j := by positivity
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hϱ' : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by exact_mod_cast hϱ
    push_cast
    rw [pow_succ]
    nlinarith
  refine ⟨torusBox_sub_subset (by omega) (by omega) c hxm, hagree x hxx, fun μ ↦
    ⟨hagree _ ?_, hagree _ ?_⟩⟩
  · rw [SimpleGraph.dist_comm]
    exact dist_add_single_le_one x μ
  · have h := dist_add_single_le_one (x - Pi.single μ 1) μ
    rwa [sub_add_cancel] at h

end CoverPatch

section DepthOneData

/-- **Depth-`1` data meeting every hypothesis of the theorems at the cubes of the print at once**
(the data of the depth-`1` witnesses of this file, `MultiscaleGreenWalkDist`,
`MultiscaleGreenWalkDistCorner`, `MultiscaleCornerParametrix`, `MultiscaleCornerParametrixBound`
and `MultiscaleCornerParametrixSquare`): for `d ≥ 2` (directions `μ₀ < ν₀`), `L ≥ 2`, `ε₁ > 0`
and any `ϱ₁`, `ν₁`, `M₁` there are a torus `(ℤ/L N)^ι`, `M` and `ϱ`, a domain sequence of depth
`1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and proper), a field
`U` that is not constant (the type records no plaquette with `U(∂p) ≠ 1`) with every plaquette
within `ε₁ ℓ(p)⁻²` of `1`, and a cube of `𝒟` whose cutoff is not constant, with the conjuncts
`M ≥ M₁`, `M ≥ 5`, `M ∣ N`, `2 M ≤ N`, `5 (|ι| L + 2) ≤ 2 M`, `13 |ι| M L < ϱ`, `ϱ₁ ≤ ϱ`,
`ϱ₁ ≤ 2 M`, `ϱ₁ ≤ M`, `L ∣ M`, `ν₁ L ≤ L N`, the margins `2 r_j(M, M) ≤ L N` of the patches and
the plaquette class at `ε₁` (`M = L P`, `N = M Q` with `P`, `Q` large). Every hypothesis of those
theorems at `A = M`, `M₀ = 1` is a conjunct or follows from the conjuncts (`8 |ι| M ≤ ϱ L` from
`13 |ι| M L < ϱ`; `2 C ≤ M` from `M ≥ M₁` at `M₁ = ⌈2 C⌉`), except the contour choice
(`contourFamily`), the direction list (`univ.toList`), the defining equations and the trivial
`k = 1`, `M₀ = 1` items, which the witnesses discharge. -/
theorem exists_nonconstant_isDomainSequence_one (ι : Type*) [Fintype ι] [LinearOrder ι]
    (κ : Type*) [Fintype κ] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (ϱ₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (ν₁ M₁ : ℕ) :
    ∃ (N M : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
      M₁ ≤ M ∧ 5 ≤ M ∧ M ∣ N ∧ 2 * M ≤ N ∧ 5 * (Fintype.card ι * L + 2) ≤ 2 * M ∧
      13 * Fintype.card ι * M * L < ϱ ∧ ϱ₁ ≤ ϱ ∧ ϱ₁ ≤ 2 * M ∧ ϱ₁ ≤ M ∧ L ∣ M ∧
      ν₁ * L ^ 1 ≤ towerSize L N 1 ∧ (∀ j ≤ 1, 2 * patchRadius L M M j 0 ≤ towerSize L N 1) ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε₁ / layerScale L 1 Ω p.site ^ 2 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hL1' : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈ϱ₁⌉₊ + 5 * (Fintype.card ι * L + 2) + M₁ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = L * P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 14 + ⌈4 * Real.pi / ε₁⌉₊ + ν₁ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = M * Q := ⟨_, rfl⟩
  have hPM : P ≤ M := by rw [hMdef]; exact Nat.le_mul_of_pos_left P hL0
  have hPM2 : 2 * P ≤ M := by rw [hMdef]; exact Nat.mul_le_mul_right P hL
  have hM5 : 5 ≤ M := by omega
  have hQ14 : 14 ≤ Q := by omega
  have hMQ : 14 * M ≤ N := by
    rw [hNdef, mul_comm 14 M]
    exact Nat.mul_le_mul_left M hQ14
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨hNpos.ne'⟩
  have hQN : Q ≤ N := by
    rw [hNdef]
    exact Nat.le_mul_of_pos_left Q (by omega)
  have hϱM : ϱ₁ ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil ϱ₁
    have h2 : ((⌈ϱ₁⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈ϱ₁⌉₊ ≤ M)
    linarith
  have hT : (towerSize L N 1 : ℕ) = L * N := by rw [towerSize_eq, pow_one]
  -- the domain sequence: `Ω₀` the torus, `Ω₁` one big block of side `M L`
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      Ω = fun j ↦ if j = 0 then univ else torusBox 0 (M * L ^ 1) := ⟨_, rfl⟩
  have h0 : Ω 0 = univ := by rw [hΩdef]; rfl
  have h1 : Ω 1 = torusBox 0 (M * L ^ 1) := by rw [hΩdef]; rfl
  have hdvd : M * L ^ 1 ∣ towerSize L N 1 := by
    rw [hT, hNdef, pow_one]
    exact ⟨Q, by ring⟩
  have hΩ : IsDomainSequence L N 1 M (13 * Fintype.card ι * M * L + 1) Ω := by
    refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x hx ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [h0]
      exact subset_univ _
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · rw [h0]
        exact mem_univ y
      · rw [h1] at hx ⊢
        exact mem_torusBox_of_val_div_eq hdvd (fun ν ↦ by simp) dvd_rfl hx hxy
    · obtain rfl : j = 0 := by omega
      exact absurd (h0 ▸ mem_univ x) hx
  have hmarg : ∀ j ≤ 1, 2 * patchRadius L M M j 0 ≤ towerSize L N 1 := by
    intro j hj
    rw [hT, hNdef]
    have hLM : M ≤ L * M := Nat.le_mul_of_pos_left M hL0
    have h14 : 14 * (L * M) ≤ L * (M * Q) := by
      rw [show L * (M * Q) = L * M * Q by ring]
      exact (Nat.mul_le_mul_left (L * M) hQ14).trans_eq' (by ring)
    have hp0 : patchRadius L M M 0 0 = 5 * M := by simp [patchRadius]
    have hp1 : patchRadius L M M 1 0 = 5 * (L * M) + 2 * M := by
      simp [patchRadius]
      ring
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rw [hp0]
      omega
    · rw [hp1]
      omega
  -- the field
  have hN4 : 4 * Real.pi / ε₁ ≤ N := by
    have h1 := Nat.le_ceil (4 * Real.pi / ε₁)
    have h2 : ((⌈4 * Real.pi / ε₁⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈4 * Real.pi / ε₁⌉₊ ≤ N)
    linarith
  have hκ₀ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ ε₁ * ((towerSize L N 1 : ℕ) : ℝ) ^ 2 := by
    rw [hT]
    push_cast
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    have h4 : 4 * Real.pi ≤ ε₁ * N := by
      rw [div_le_iff₀ hε₁] at hN4
      linarith
    calc 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 = (L : ℝ) ^ 2 * (4 * Real.pi) := by ring
      _ ≤ (L : ℝ) ^ 2 * (ε₁ * N) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ ≤ (L : ℝ) ^ 2 * (ε₁ * N ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hN1 (by norm_num)) hε₁.le) (sq_nonneg _)
      _ = ε₁ * ((L : ℝ) * N) ^ 2 := by ring
  have h3 : 3 ≤ towerSize L N 1 := by
    have hLN2 : 2 * N ≤ L * N := Nat.mul_le_mul_right N hL
    rw [hT]
    omega
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) (M := towerSize L N 1) h3 hμν (L := L) (k := 1) hL1' Ω hκ₀
  -- the numerical hypotheses
  have hϱ13 : (13 * Fintype.card ι * M * L : ℝ) < 13 * Fintype.card ι * M * L + 1 :=
    lt_add_one _
  have hϱϱ : ϱ₁ ≤ 13 * Fintype.card ι * M * L + 1 := by
    have hιR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hιR) hLR
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have : (M : ℝ) ≤ 13 * Fintype.card ι * M * L := by
      linarith only [mul_le_mul_of_nonneg_right h13 hM0]
    linarith only [this, hϱM]
  have hML : 5 * (Fintype.card ι * L + 2) ≤ 2 * M := by omega
  have hν : ν₁ * L ^ 1 ≤ towerSize L N 1 := by
    rw [hT, pow_one, mul_comm ν₁ L]
    exact Nat.mul_le_mul_left L (by omega)
  -- a cube whose cutoff is not constant
  have hsum : ∑ β ∈ (range (1 + 1) ×ˢ univ).filter (fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1), coverCutoff L N 1 M Ω β.1 β.2 0 ^ 2 = 1 := by
    rw [sum_finset_product _ (range (1 + 1)) (coverCentres L N 1 M Ω) fun β ↦ by
      simp [mem_filter, mem_product]]
    exact sum_coverCutoff_sq_of_mem hΩ (by omega) ⟨Q, hNdef⟩ (by omega) (h0 ▸ mem_univ _)
  obtain ⟨β, hβD, hβ⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hβ' : coverCutoff L N 1 M Ω β.1 β.2 0 ≠ 0 := fun h ↦ hβ (by rw [h]; ring)
  have hβk : β.1 ≤ 1 := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 hβD).1).1)
  have hm : 0 < M * L ^ β.1 := Nat.mul_pos (by omega) (pow_pos hL0 _)
  have hmL : M * L ^ β.1 ≤ M * L := Nat.mul_le_mul_left M
    ((Nat.pow_le_pow_right hL0 hβk).trans_eq (pow_one L))
  have hLN : 2 * (M * L) ≤ towerSize L N 1 := by
    rw [hT, mul_comm M L]
    exact (Nat.mul_le_mul_left L (by omega : 2 * M ≤ N)).trans_eq' (by ring)
  have hfar : coverCutoff L N 1 M Ω β.1 β.2
      (β.2 + Pi.single μ₀ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N 1))) = 0 := by
    refine coverCutoff_eq_zero_of_le (μ := μ₀) hm ?_
    rw [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    have hc := circleDist_intCast_of_le (n := towerSize L N 1) (z := ((M * L ^ β.1 : ℕ) : ℤ))
      (by positivity) (by exact_mod_cast (by omega : M * L ^ β.1 * 2 ≤ towerSize L N 1))
    rw [Int.cast_natCast] at hc
    rw [hc, Int.natAbs_natCast]
    omega
  refine ⟨N, M, inferInstance, 13 * Fintype.card ι * M * L + 1, Ω, U, hΩ, h0, ⟨0, ?_⟩,
    ⟨fun _ ↦ ((M * L ^ 1 : ℕ) : ZMod (towerSize L N 1)), ?_⟩,
    exists_ne_of_plaquetteHolonomy_ne_one hne, ⟨β, hβD, 0,
      β.2 + Pi.single μ₀ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N 1)), by rw [hfar]; exact hβ'⟩,
    by omega, hM5, ⟨Q, hNdef⟩, by omega, hML, hϱ13, hϱϱ,
    by linarith [hϱM, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)], hϱM, ⟨P, hMdef⟩, hν, hmarg, hU⟩
  · rw [h1, mem_torusBox_iff_val]
    intro ν
    simp only [Pi.zero_apply, sub_zero, ZMod.val_zero]
    exact Nat.mul_pos (by omega) (pow_pos hL0 _)
  · rw [h1, mem_torusBox_iff_val]
    intro hx
    have h := hx μ₀
    simp only [Pi.zero_apply, sub_zero] at h
    rw [ZMod.val_natCast_of_lt (by rw [pow_one]; omega)] at h
    exact lt_irrefl _ h

end DepthOneData

section CoverAssembly

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.90) and (3.94) at the cubes of the print** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7
and Corollary 3.8, at the family `𝒟` of p. 408 with the corrected cutoffs `ĥ_□ = b_□ / √W` of
rs61 (3.1) and the corrected localisation `Ω_n(□) = Ω_n ∩ B_n` of rs57 §2.4–2.5). For `L ≥ 2`
and `a > 0` there are `B ≥ 0`, a rate `t₀ > 0`, `C ≥ 0`, a smallness `ε₀ > 0`, a separation
`ϱ₁` and `ν₀`, depending on `d`, the number of colours, `L` and `a` only, such that: for every
domain sequence `Ω` of depth `k ≥ 1` with `Ω₀` the whole torus (p. 408: `T_1 ∖ Ω_1` in place
of `Λ₀`, `𝒟` a partition of `T`), `M` large (`5 ≤ M`, `5 (d L + 2) ≤ 2 M`, `2 C ≤ M`,
`ϱ₁ ≤ M`), `ϱ₁ ≤ 2 A`, `13 d M L < ϱ`, the divisibilities `M ∣ N`, `M₀ ∣ N`, `M₀ L ∣ M`,
`M₀ ∣ A`, `2 M ≤ N`, the margins `2 r₀ ≤ L^k N` of the local boxes and `ν₀ L^k ≤ L^k N`, every
contour choice and every field `U` with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₀` (the plaquette class,
in the place of (3.35)):
`Δ'_a` is invertible, `G'` is the absolutely convergent sum over the walks of cubes of `𝒟` of
`h_□₀ G'_□₀ h_□₀ K(h_□₁) G'_□₁ h_□₁ ⋯`, `G'_□` the Dirichlet propagator of `Ω_n(□)` on `Ω₀(□)`,
and for `0 ≤ t ≤ t₀`, with `ρ` the layer distance,
`∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ 2 · 3 · 2^d B √m`, and the walks of length `n` contribute
at most `3 · 2^d B √m (C / M)ⁿ` in that weight, `C / M ≤ 1/2` (the factor `O(M⁻¹)^{|ω|}` of
(3.94)). -/
theorem exists_isUnit_and_hasSum_walkProd_coverCutoff {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ B t₀ C ε₀ ϱ₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 5 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱ₁ ≤ M → ϱ₁ ≤ 2 * A →
      13 * Fintype.card ι * M * L < ϱ → M ∣ N → 2 * M ≤ N → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) → ν₀ * L ^ k ≤ towerSize L N k →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (EuclideanSpace ℂ κ →L[ℂ]
          EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, ‖((plaquetteHolonomy (Pi.single · 1) U
          p : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / layerScale L k Ω
          p.site ^ 2) →
      IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U))
          a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι →
          ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦
          ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F
          k Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse
          (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U))
          a)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦ (⟨(layerScale L k Ω y.1 ^ 2)⁻¹
          * Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod
          (towerSize L N k)))) (L : ℝ) k Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
          (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse (multiscaleOperator L k Ω U (cellKernelMatrix L
          k Ω (gaugeAverageKernel L N k F k Ω U)) a)) : ℝ) ≤ 2 * ((3 * 2 ^ Fintype.card ι : ℕ) * (B
          * Real.sqrt (Fintype.card κ))) ∧
      ∀ n : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦ (⟨(layerScale L k Ω
          y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι
          → ZMod (towerSize L N k)))) (L : ℝ) k Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
          (Real.exp_pos _).le⟩ : ℝ≥0)) (∑ ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β :
          ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1), (walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦
          ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F
          k Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω).map (‖·‖)) : ℝ) ≤
          (3 * 2 ^ Fintype.card ι : ℕ) * (B * Real.sqrt (Fintype.card κ)) * (C / M) ^ n := by
  classical
  have hL1' : 1 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  obtain ⟨γ, εc, ϱc, hγ, hεc, Hc⟩ := h
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1' (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B, t₀, ϱ₀, α₀, hB, ht₀, hα₀, hT⟩ :=
    exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverCutoff_cutoff_bounds (ι := ι)
  have hgac0 : 0 ≤ gaugeAverageConst (Fintype.card ι) := by
    simp only [gaugeAverageConst]; positivity
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B, t₀, (3 * 2 ^ Fintype.card ι : ℕ) * X * (B * Real.sqrt (Fintype.card κ)),
    min εc (min εg (α₀ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1))),
    max ϱ₀ (max ϱc ϱg), νg, hB, ht₀, by positivity,
    lt_min hεc (lt_min hεg (div_pos hα₀ (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N hM₀M hM₀A hmarg hν F hF o ho
      ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hεc' : ε ≤ εc := hεε₀.trans (min_le_left _ _)
  have hεg' : ε ≤ εg := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεα : ε ≤ α₀ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1) :=
    hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1L : (1 : ℝ) ≤ 13 * Fintype.card ι * L :=
    calc (1 : ℝ) ≤ 13 * 1 * 1 := by norm_num
      _ ≤ 13 * Fintype.card ι * L := by gcongr
  have h13 : (M : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    calc (M : ℝ) = M * 1 := (mul_one _).symm
      _ ≤ M * (13 * Fintype.card ι * L) := mul_le_mul_of_nonneg_left h1L hM0.le
      _ = 13 * Fintype.card ι * M * L := by ring
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hmin : max ϱ₀ (max ϱc ϱg) ≤ min ϱ (min (2 * A) M) :=
    le_min (by linarith) (le_min hϱA hϱM)
  have hϱ8 : 8 * Fintype.card ι * M ≤ ϱ * L :=
    calc (8 * Fintype.card ι * M : ℝ) ≤ 13 * Fintype.card ι * M := by
          have : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
          linarith
      _ ≤ 13 * Fintype.card ι * M * L := le_mul_of_one_le_right (by positivity) hLR
      _ ≤ ϱ := hϱ.le
      _ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
  have hpart := hΩ.sum_coverCutoff_sq_coe (by omega) hMN hN h0
  have hcount := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ hML h0
  -- the cubes of `𝒟` and their localized sequences
  have hDk : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.1 ≤ k := fun β ↦
    Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 β.2).1).1)
  have hDc : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦
    (mem_filter.1 β.2).2
  have hDS : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M))
      fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 n) := fun β ↦
    isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDc β)).1
      (hmarg _ (hDk β))
  have hsepX : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (ϱX : ℝ), ϱX ≤ max ϱ₀ (max ϱc ϱg) → ∀ j, 1 ≤ j →
      j < k → ∀ x ∉ Ω j ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 j : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 j),
      ∀ y ∈ Ω (j + 1) ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 (j + 1) : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 (j + 1)),
      ϱX * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun β ϱX hXϱ j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (hXϱ.trans hmin) (by positivity)) ((hDS β).separated_of_one_le j hj hjk x hx y hy)
  have hUβ : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hdist1 : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist x (x + Pi.single μ 1) ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist]
      exact (dist_add_single_le_one x μ).trans (by norm_num)
  have hdist1' : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist (x + Pi.single μ 1) x ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist, SimpleGraph.dist_comm, ← torusNatDist_eq_dist]
      exact hdist1 x μ
  -- the defect bound
  have hY : Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M :=
    div_le_div_of_nonneg_left (by positivity) hM0 (le_self_pow₀ hMR (by norm_num))
  have hle : (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) ≤ X / M := by
    have e : X / M = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
        Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M)) :=
      by rw [hX]; ring
    rw [e]
    linarith
  have hNε : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ))) ≤
      (3 * 2 ^ Fintype.card ι : ℕ) * X * (B * Real.sqrt (Fintype.card κ)) / M :=
    calc _ ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (X / M * (B * Real.sqrt (Fintype.card κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hBm) (by positivity)
      _ = _ := by ring
  have hhalf : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ))) ≤
      1 / 2 := by
    refine hNε.trans ?_
    rw [div_le_iff₀ hM0]
    linarith
  have key := hT N k k Ω hΩ.isMultiscaleGeometry F o ho ho' U
    ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)
    (fun (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1)) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n))
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 0))
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      1 * gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * ε))
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦ Cg * ε)
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2) (C₁ * L / M)
    (Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2) (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))
    (3 * 2 ^ Fintype.card ι) (3 * 2 ^ Fintype.card ι)
    (fun β ↦ (hDS β).isMultiscaleGeometry) (fun _ _ ↦ inter_subset_left)
    (fun β ↦ hsepX β ϱ₀ (le_max_left _ _))
    (fun β x hx y hy ↦ by
      have h := (hDS β).separated 0 hk x hx y hy
      simp only [pow_zero, mul_one] at h
      exact lt_of_le_of_lt ((le_max_left _ _).trans hmin) h)
    (fun β ↦ (Hc N k k _ (hDS β).isMultiscaleGeometry le_rfl
      (hsepX β ϱc ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).1)
    (fun _ ↦ by positivity)
    (fun β ↦ (Hc N k k _ (hDS β).isMultiscaleGeometry le_rfl
      (hsepX β ϱc ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).2)
    (fun _ ↦ mul_nonneg hCg hε)
    (fun _ ↦ by
      have hpos : (0 : ℝ) < Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1 := by
        positivity
      have h1 := (le_div_iff₀ hpos).1 hεα
      have h2 : 0 ≤ ε * 1 := by linarith
      linarith)
    (fun β x _ ↦ by
      obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k _ (hDS β).isMultiscaleGeometry.nested
        (hsepX β ϱg ((le_max_right _ _).trans (le_max_right _ _))) hν U ε hε hεg' (hUβ β) x
      exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩)
    (fun x ↦ (hpart x).1)
    (fun β x hx ↦ mem_inter.2 ⟨by rw [h0]; exact mem_univ x,
      (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).1⟩)
    (fun β x ↦ (hpart x).2 β)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.2)
    (fun β x hx ↦ (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).2)
    (fun x ↦ (hcount x).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ hs.2 β hβ x (Or.inl rfl)⟩)
    (fun x ↦ (hcount x.1).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ ⟨hs.2 β hβ x.1 (Or.inl rfl),
      fun y hy ↦ by
        by_contra hA
        rcases layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
            (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) a hA with hc | ⟨μ, hμ | hμ⟩
        · exact hy (hs.2 β hβ y.1 (Or.inl hc.symm))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1 y.1 μ)))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1' x.1 μ)))⟩⟩)
    (hhalf.trans_lt (by norm_num))
  have hNB : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (B * Real.sqrt (Fintype.card κ)) :=
    mul_nonneg (Nat.cast_nonneg _) hBm
  have hNε0 : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ))) := by
    positivity
  refine ⟨key.1, key.2.1, fun t ht htt ↦ ⟨(key.2.2 t ht htt).1.trans ?_,
    fun n ↦ ((key.2.2 t ht htt).2 n).trans ?_⟩⟩
  · refine (div_le_div_of_nonneg_left (c := 1 / 2) hNB (by norm_num) (by linarith)).trans_eq ?_
    ring
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNε0 hNε n) hNB

/-- **(3.90) and (3.94) at the cubes of the print, at a non-constant witness**
(`exists_isUnit_and_hasSum_walkProd_coverCutoff` at the depth-`1` data
`exists_nonconstant_isDomainSequence_one`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `A`, `ϱ`, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and
proper), a field `U` that is not constant (the plaquette class at `ε₀` holds at the data
(`exists_nonconstant_isDomainSequence_one` at `ε₁ = ε₀`); the witness's type does not record it), a
cube of `𝒟` whose cutoff is not constant, `B ≥ 0`, `C` with `C / M ≤ 1/2` and a rate `t > 0` at
which `Δ'_a` is invertible, `G'` is the sum of the walks over the cubes of `𝒟` with the propagators
of their localized sequences, `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ 2 · 3 · 2^d B √m`, and the
walks of length `n` contribute at most `3 · 2^d B √m (C / M)ⁿ`. -/
theorem exists_nonconstant_hasSum_walkProd_coverCutoff [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N M A : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))) (U :
        LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ)) (B C t : ℝ),
      IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ (∃ l l', U l ≠ U
          l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦ β.2 ∈
          coverCentres L N 1 M Ω β.1), ∃ x y, coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M
          Ω β.1 β.2 y) ∧
      0 ≤ B ∧ 0 < t ∧ C / M ≤ 1 / 2 ∧
      IsUnit (multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι →
          ZMod (towerSize L N 1)) ↦ β.2 ∈ coverCentres L N 1 M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          1))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L 1 (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1 contourFamily 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 *
          patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal
          (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1)) (fun β
          ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize
          L N 1)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
          _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n))
          U (cellKernelMatrix L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1
          contourFamily 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val
          Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N
          1 M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L 1 Ω U (cellKernelMatrix L
          1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)) a)) ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 1)) × κ ↦ (⟨(layerScale L 1 Ω y.1 ^ 2)⁻¹
          * Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod
          (towerSize L N 1)))) (L : ℝ) 1 Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
          (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse (multiscaleOperator L 1 Ω U (cellKernelMatrix L
          1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)) a)) : ℝ) ≤ 2 * ((3 * 2 ^ Fintype.card
          ι : ℕ) * (B * Real.sqrt (Fintype.card κ))) ∧
      ∀ n : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 1)) × κ ↦ (⟨(layerScale L 1 Ω
          y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι
          → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
          (Real.exp_pos _).le⟩ : ℝ≥0)) (∑ ω : Fin (n + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β :
          ℕ × (ι → ZMod (towerSize L N 1)) ↦ β.2 ∈ coverCentres L N 1 M Ω β.1), (walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          1))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L 1 (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1 contourFamily 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 *
          patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal
          (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1)) (fun β
          ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize
          L N 1)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
          _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n))
          U (cellKernelMatrix L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1
          contourFamily 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val
          Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N
          1 M Ω β.1.1 β.1.2 x.1)) ω).map (‖·‖)) : ℝ) ≤ (3 * 2 ^ Fintype.card ι : ℕ) * (B * Real.sqrt
          (Fintype.card κ)) * (C / M) ^ n := by
  classical
  obtain ⟨B, t₀, C, ε₀, ϱ₁, ν₀, hB, ht₀, hC, hε₀, H⟩ :=
    exists_isUnit_and_hasSum_walkProd_coverCutoff (ι := ι) (κ := κ) hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, hM5, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ :=
    exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₀ ν₀ ⌈2 * C⌉₊
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  obtain ⟨hU1, hU2, hU3⟩ := H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM5 hML hCM hϱM hA hϱ13 hMN hN
    (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg hν contourFamily isContourChoice_contourFamily
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) U ε₀ hε₀.le le_rfl hU
  obtain ⟨hU4, hU5⟩ := hU3 t₀ ht₀.le le_rfl
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  exact ⟨N, M, M, inferInstance, ϱ, Ω, U, B, C, t₀, hΩ, h0, hne, hout, hUne, hβ, hB, ht₀,
    by rw [div_le_iff₀ hM0]; linarith, hU1, hU2, hU4, hU5⟩

end CoverAssembly

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.IsDomainSequence.card_filter_coverBump_ne_zero_of_layerCorner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.card_filter_coverBump_ne_zero_of_layerCorner_le

/-- info:
'LatticeGauge.IsDomainSequence.exists_card_le_coverCutoff_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.exists_card_le_coverCutoff_eq_zero

/-- info:
'LatticeGauge.IsDomainSequence.sum_coverCutoff_sq_coe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.sum_coverCutoff_sq_coe

/-- info:
'LatticeGauge.Multiscale.exists_coverCutoff_cutoff_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_coverCutoff_cutoff_bounds

/-- info:
'LatticeGauge.Multiscale.coverCutoff_ne_zero_patch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.coverCutoff_ne_zero_patch

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff

/-- info: 'LatticeGauge.Multiscale.exists_nonconstant_isDomainSequence_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_nonconstant_isDomainSequence_one

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff
