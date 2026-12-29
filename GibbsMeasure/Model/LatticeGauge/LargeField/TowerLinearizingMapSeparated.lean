/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlFormSymm
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapTranspose
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch

/-!
# A domain sequence with a non-vacuous separation, and (73), P4c, P6 on it

T. Bałaban, CMP 99 (1985) 75, (1.3)–(1.4) (domain sequences: a site outside `Ω_j` is farther
than `ϱ L^j` from every site of `Ω_{j+1}`), and CMP 102 (1985) 277, (73), (88)–(89) and the
second line of (90) (C.md:201, D.md:91–110). The statements of lane BAL-P4 at the (0.4) chart
quantify over the domain sequences of separation `ϱ ≥ ϱ₀`; the compiled witnesses
(`towerFlatLinearizingMap_spec_hypotheses` and `…_two_levels`) have `Ω₀` the whole torus, so
their separation clause is vacuous. Here a domain sequence of depth `K = 1` whose separation
clause is NOT vacuous, at every `ϱ`, and the statements on it. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

* `isDomainSequence_twoLayerTorusBox`: the centred boxes `Ω₀ = [−r₀, r₀)^ι`,
  `r₀ = L (⌈ϱ⌉₊ + 2)`, and `Ω₁ = [−L, L)^ι` (cubes of side `1`) form a domain sequence of
  separation `ϱ` on every torus of side `L N` with `2 (⌈ϱ⌉₊ + 2) ≤ N`
  (`isDomainSequence_torusBox`; the gap `r₀ − L = L (⌈ϱ⌉₊ + 1)` exceeds `ϱ`). The radius is one
  block more than `L (⌈ϱ⌉ + 1)`, so that `Ω₀ ∖ Ω₁` is nonempty at every `ϱ`, also at `ϱ ≤ 0`;
* `towerFlatLinearizingMap_spec_hypotheses_separated`: at `N = 2 (⌈ϱ⌉₊ + 2) + 2 (R + 1)` this
  sequence meets the guard `2 (R + 1) ≤ L N` and has a site outside `Ω₀` and a site of `Ω₁` —
  the pair the separation clause speaks about —, a site of `Ω₀ ∖ Ω₁`, retained rows of both
  levels, and a complete axial order;
* `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel_analyticAt` (review RV107,
  edit E3): the counted form of (73) together with the holomorphy of `D` on the same ball;
* `exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_separated`,
  `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le_separated`,
  `exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap_separated`,
  `exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_separated`: (73) at the rate `δ₀ / 2`
  with `D` holomorphic, P4c in both forms and P6, at every `ϱ ≥ ϱ₀`, on that sequence.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Witness

/-- **Two centred boxes form a domain sequence with a non-vacuous separation** (CMP 99 (1985) 75,
(1.3)–(1.4)): for `L ≥ 1`, every separation `ϱ` and every torus of side `L N` with
`2 (⌈ϱ⌉₊ + 2) ≤ N`, the boxes `Ω₀ = [−r₀, r₀)^ι`, `r₀ = L (⌈ϱ⌉₊ + 2)`, and `Ω₁ = [−L, L)^ι`
(`Ω_j = torusBox (0 − r_j) (2 r_j)`) form a domain sequence of depth `1`, cubes of side `1` and
separation `ϱ`: the instance of `isDomainSequence_torusBox` at the centre `0` with the gap
`r₀ − r₁ = L (⌈ϱ⌉₊ + 1) ≥ ⌈ϱ⌉₊ + 1 > ϱ`. -/
theorem isDomainSequence_twoLayerTorusBox (hL : 1 ≤ L) (ϱ : ℝ) {N : ℕ} [NeZero N]
    (hN : 2 * (⌈ϱ⌉₊ + 2) ≤ N) :
    IsDomainSequence L N 1 1 ϱ fun j ↦ torusBox
      (0 - fun (_ : ι) ↦ ((if j = 0 then L * (⌈ϱ⌉₊ + 2) else L : ℕ) : ZMod (towerSize L N 1)))
      (2 * (if j = 0 then L * (⌈ϱ⌉₊ + 2) else L)) := by
  refine isDomainSequence_torusBox (c := 0)
    (r := fun j ↦ if j = 0 then L * (⌈ϱ⌉₊ + 2) else L)
    (fun j hj ↦ ?_) (fun j _ _ ν ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ (fun j hj _ ↦ ?_)
  · rw [one_mul, towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hj) N
  · simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simp
    · simp
  · obtain rfl : j = 0 := by omega
    simp only [zero_add, one_ne_zero, ↓reduceIte]
    exact (mul_one L).symm.le.trans (Nat.mul_le_mul le_rfl (by omega))
  · simp only [↓reduceIte]
    rw [towerSize_eq, pow_one]
    calc 2 * (L * (⌈ϱ⌉₊ + 2)) = L * (2 * (⌈ϱ⌉₊ + 2)) := by ring
      _ ≤ L * N := Nat.mul_le_mul le_rfl hN
  · obtain rfl : j = 0 := by omega
    simp only [zero_add, one_ne_zero, ↓reduceIte, pow_zero, mul_one]
    have e : L * (⌈ϱ⌉₊ + 2) - L = L * (⌈ϱ⌉₊ + 1) := by
      rw [show L * (⌈ϱ⌉₊ + 2) = L * (⌈ϱ⌉₊ + 1) + L by ring, Nat.add_sub_cancel]
    rw [e]
    push_cast
    have h1 : ϱ ≤ (⌈ϱ⌉₊ : ℝ) := Nat.le_ceil ϱ
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h0 : (0 : ℝ) ≤ ⌈ϱ⌉₊ := Nat.cast_nonneg _
    nlinarith

/-- **Witness of the hypotheses of `towerFlatLinearizingMap_spec` with a non-vacuous separation**
(rulings 3 of BAL-P4 r11 and 1 of r12; review RV107, finding 5): for every block side `L ≥ 1`
and every separation `ϱ`, with `N = 2 (⌈ϱ⌉₊ + 2) + 2 (R + 1)` there is a domain sequence of depth
`1` (`isDomainSequence_twoLayerTorusBox`: `Ω₀` the box of radius `L (⌈ϱ⌉₊ + 2)`, `Ω₁` the box
of radius `L`, cubes of side `1`) such that `2 (R + 1) ≤ L N`; a site lies outside `Ω₀` and a
site in `Ω₁` (so the separation clause at `j = 0` is a statement about an existing pair, at
distance `> ϱ`); a site lies in `Ω₀ ∖ Ω₁`; the retained rows of BOTH levels are nonempty; and
the list of all directions is a complete axial order without repetitions. -/
theorem towerFlatLinearizingMap_spec_hypotheses_separated [Nonempty ι] (hL : 1 ≤ L) (ϱ : ℝ) :
    ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
      (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
      (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
      ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o := by
  classical
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (⌈ϱ⌉₊ + 2) + 2 * (coarsePlaquetteRadius ι L + 1) :=
    ⟨_, rfl⟩
  have : NeZero N := ⟨by omega⟩
  have hN' : 2 * (⌈ϱ⌉₊ + 2) ≤ N := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = L * (⌈ϱ⌉₊ + 2) := ⟨_, rfl⟩
  have hLr : 2 * L ≤ r := by
    rw [hr]
    calc 2 * L = L * 2 := mul_comm _ _
      _ ≤ L * (⌈ϱ⌉₊ + 2) := Nat.mul_le_mul le_rfl (by omega)
  have hrn : 2 * r < towerSize L N 1 := by
    rw [towerSize_eq, pow_one, hN, hr]
    have hpos : 0 < 2 * (L * (coarsePlaquetteRadius ι L + 1)) :=
      Nat.mul_pos two_pos (Nat.mul_pos (by omega) (Nat.succ_pos _))
    calc 2 * (L * (⌈ϱ⌉₊ + 2)) < 2 * (L * (⌈ϱ⌉₊ + 2)) +
          2 * (L * (coarsePlaquetteRadius ι L + 1)) := Nat.lt_add_of_pos_right hpos
      _ = L * (2 * (⌈ϱ⌉₊ + 2) + 2 * (coarsePlaquetteRadius ι L + 1)) := by ring
  have hmem (s : ℕ) (x : ι → ZMod (towerSize L N 1)) :
      x ∈ torusBox (0 - fun _ ↦ (s : ZMod (towerSize L N 1))) (2 * s) ↔
        ∀ ν, (x ν + s).val < 2 * s := by
    rw [mem_torusBox_iff_val]
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add]
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)), Ω = fun j ↦ torusBox
      (0 - fun _ ↦ ((if j = 0 then L * (⌈ϱ⌉₊ + 2) else L : ℕ) : ZMod (towerSize L N 1)))
      (2 * (if j = 0 then L * (⌈ϱ⌉₊ + 2) else L)) := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N 1 1 ϱ Ω := by
    rw [hΩdef]
    exact isDomainSequence_twoLayerTorusBox hL ϱ hN'
  have hΩ0 (x : ι → ZMod (towerSize L N 1)) : x ∈ Ω 0 ↔ ∀ ν, (x ν + r).val < 2 * r := by
    rw [hΩdef, hr]
    simp only [↓reduceIte]
    exact hmem _ x
  have hΩ1 (x : ι → ZMod (towerSize L N 1)) : x ∈ Ω 1 ↔ ∀ ν, (x ν + L).val < 2 * L := by
    rw [hΩdef]
    simp only [one_ne_zero, ↓reduceIte]
    exact hmem _ x
  -- the layers: `1` on `Ω₁`, `0` off it
  have hlayer1 (x : ι → ZMod (towerSize L N 1)) (hx : x ∈ Ω 1) :
      Multiscale.layer 1 Ω x = 1 := by
    unfold Multiscale.layer
    exact Nat.findGreatest_eq hx
  have hlayer0 (x : ι → ZMod (towerSize L N 1)) (hx : x ∉ Ω 1) :
      Multiscale.layer 1 Ω x = 0 := by
    unfold Multiscale.layer
    refine Nat.findGreatest_eq_zero_iff.2 fun k hk hk1 ↦ ?_
    obtain rfl : k = 1 := by omega
    exact hx
  -- a site outside `Ω₀`
  obtain ⟨x₁, hx₁⟩ : ∃ x : ι → ZMod (towerSize L N 1), x = fun _ ↦ (r : ZMod _) := ⟨_, rfl⟩
  have hx1 : x₁ ∉ Ω 0 := by
    rw [hΩ0, hx₁]
    intro h
    have h1 := h μ₀
    change ((r : ZMod (towerSize L N 1)) + r).val < 2 * r at h1
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h1
    omega
  -- the site `0` of `Ω₁`
  have h01 : (0 : ι → ZMod (towerSize L N 1)) ∈ Ω 1 := by
    rw [hΩ1]
    intro ν
    change ((0 : ZMod (towerSize L N 1)) + L).val < 2 * L
    rw [zero_add, ZMod.val_natCast_of_lt (by omega)]
    omega
  have h00 : (0 : ι → ZMod (towerSize L N 1)) ∈ Ω 0 := hΩ.antitone 0 (by norm_num) h01
  -- a site of `Ω₀ ∖ Ω₁`, and its neighbour in the direction `μ₀`
  obtain ⟨z, hz⟩ : ∃ z : ι → ZMod (towerSize L N 1), z = fun _ ↦ (L : ZMod _) := ⟨_, rfl⟩
  have hz0 : z ∈ Ω 0 := by
    rw [hΩ0, hz]
    intro ν
    change ((L : ZMod (towerSize L N 1)) + r).val < 2 * r
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hz1 : z ∉ Ω 1 := by
    rw [hΩ1, hz]
    intro h
    have h1 := h μ₀
    change ((L : ZMod (towerSize L N 1)) + L).val < 2 * L at h1
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h1
    omega
  have hze1 : z + Pi.single μ₀ 1 ∉ Ω 1 := by
    rw [hΩ1, hz]
    intro h
    have h1 := h μ₀
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    change ((L : ZMod (towerSize L N 1)) + 1 + L).val < 2 * L at h1
    have e : (L : ZMod (towerSize L N 1)) + 1 + L =
        ((2 * L + 1 : ℕ) : ZMod (towerSize L N 1)) := by
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)] at h1
    omega
  have hinner0 : levelInnerSites L N 1 Ω ((0 : Fin (1 + 1)) : ℕ) = ∅ := by
    rw [levelInnerSites, image_eq_empty, filter_eq_empty_iff]
    intro x _ h
    have h0 : ((0 : Fin (1 + 1)) : ℕ) = 0 := rfl
    rw [h0] at h
    have := Multiscale.layer_le 1 Ω x
    omega
  have hguard : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    calc 2 * (coarsePlaquetteRadius ι L + 1) ≤ N := by omega
      _ = 1 * N := (one_mul N).symm
      _ ≤ L * N := Nat.mul_le_mul hL le_rfl
  refine ⟨N, inferInstance, Ω, hΩ, hguard, ⟨x₁, hx1⟩, ⟨z, hz0, hz1⟩, ⟨0, h01⟩,
    ⟨⟨towerIndex L N 1 0 0, μ₀⟩, mem_retainedBonds.2 ⟨Or.inl ?_, ?_, ?_⟩⟩,
    ⟨⟨z, μ₀⟩, mem_retainedBonds.2 ⟨Or.inl ?_, ?_, ?_⟩⟩, (univ : Finset ι).toList,
    nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ)⟩
  · exact (mem_levelSites_towerIndex_iff hΩ (i := 0) (Nat.zero_le 1) 0).2
      ⟨h00, hlayer1 0 h01⟩
  · rw [hinner0]
    exact notMem_empty _
  · rw [hinner0]
    exact notMem_empty _
  · have h := (mem_levelSites_towerIndex_iff hΩ (i := 1) le_rfl z).2 ⟨hz0, hlayer0 z hz1⟩
    rw [towerIndex_self] at h
    exact h
  · intro h
    rw [← towerIndex_self (L := L) (N := N) (k := 1) z] at h
    exact absurd ((mem_levelInnerSites_towerIndex_iff hΩ (i := 1) le_rfl z).1 h).2
      (by rw [hlayer0 z hz1]; omega)
  · intro h
    have h2 : towerIndex L N 1 1 (z + Pi.single μ₀ 1) ∈ levelInnerSites L N 1 Ω 1 := by
      rw [towerIndex_self]
      exact h
    exact absurd ((mem_levelInnerSites_towerIndex_iff hΩ (i := 1) le_rfl _).1 h2).2
      (by rw [hlayer0 _ hze1]; omega)

end Witness

section Rate

/-- **CMP 102b (73), the counted form, with `D` holomorphic on its ball** (review RV107, edit E3;
the companion of `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`, at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): for every
`(B₀, δ₀)` at which the flat `H` has the kernel bound of the first line of (161) on the domain
sequences of separation `ϱ ≥ ϱH`, and every `δ ∈ (0, δ₀)`, there are `a > 0`, `K₄ ≥ 0` and `ϱ₀`
such that at every `A′` of the layered ball of radius `a` the linearising map
`D = towerFlatLinearizingMap` is holomorphic (`AnalyticAt ℂ`, hence differentiable: the `fderiv`
of (73) is a genuine derivative) and has the bound (73) at the rate `δ`. The radius is the
minimum of that of `…_of_kernel` and the radius `a₃` of `towerFlatLinearizingMap_spec`, on whose
ball `D` is holomorphic (`IsLayeredChart.linearizingMap_spec`). A REDUCTION to (161), as
`…_of_kernel`. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel_analyticAt [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) (hδδ₀ : δ < δ₀) :
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
          AnalyticAt ℂ (towerFlatLinearizingMap A L K N Ω o) A' ∧
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨a, ha, K₄, hK₄, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel (A := A) hL hB₀ hH hδ hδδ₀
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱs, -, S⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨min a a₃, lt_min ha ha₃, K₄, hK₄, max ϱ₀ ϱs,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' ↦ ⟨?_, ?_⟩⟩
  · exact (S ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1 A'
      (mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _)))
  · exact H ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A'
      (hA'.trans_le (min_le_left _ _))

/-- **CMP 102b (73) at the rate `δ₀ / 2` on a domain sequence with a non-vacuous separation**
(rulings 3 of BAL-P4 r11 and 1 of r12; review RV107, edit E3; at the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed): with the constants `B₀`, `δ₀`,
`ϱH` of (161) as in `exists_norm_fderiv_towerFlatLinearizingMap_single_le_half`, there are
`a > 0`, `K₄ ≥ 0` and `ϱ₀` such that for EVERY `ϱ ≥ ϱ₀` there are a torus and a domain sequence
of depth `1` and separation `ϱ` (`towerFlatLinearizingMap_spec_hypotheses_separated`) with a site
outside `Ω₀` and a site of `Ω₁` — so the separation clause is not vacuous —, a site of
`Ω₀ ∖ Ω₁`, retained rows of both levels, the guard `2 (R + 1) ≤ L N` and a complete axial order,
on which at every `A′` of the layered ball of radius `a` the linearising map is holomorphic and
has the bound (73) at the rate `δ₀ / 2`. The instance of `…_of_kernel` at the constants of
`Multiscale.exists_norm_flatVariationalH_le`. Here `δ₀` is existential: since both bounds are
monotone in the rate, this closed statement follows from the `δ₀ / 4` theorem and (161), and does
not by itself say that the rate is one half of the rate of (161); `…_of_kernel` does. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
          (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
          ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
            B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x)
                (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                  else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                    (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∃ N : ℕ, ∃ _ : NeZero N,
          ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
            IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
            (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
            (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
            ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
          AnalyticAt ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A) (j : Fin (1 + 1))
            (c : retainedBonds L N 1 Ω j),
            ‖fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site /
                Multiscale.layerScale L 1 Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ₀ / 2 * Multiscale.layerDist (𝕋 (towerSize L N 1)) (L : ℝ) 1 Ω
                (if Multiscale.layer 1 Ω (towerCorner L N 1 j c.1.site) = 1 - j then
                  towerCorner L N 1 j c.1.site
                else towerCorner L N 1 j c.1.site + (L ^ (1 - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N 1)))
                (Multiscale.layerCorner L 1 Ω l.site))) * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, a, ha, K₄, hK₄, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le_half (ι := ι) (A := A) hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱs, -, S⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, min a a₃, lt_min ha ha₃, K₄, hK₄, max ϱ₀ ϱs,
    fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', fun A' hA' ↦
    ⟨(S ϱ ((le_max_right _ _).trans hϱ) N 1 1 Ω hΩ hNg o ho ho').1 A'
      (mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _))),
     H ϱ ((le_max_left _ _).trans hϱ) N 1 1 Ω hΩ hNg o ho ho' A'
      (hA'.trans_le (min_le_left _ _))⟩⟩

end Rate

section Tower

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P4c ((88) lines 3–4 and (89) through `D`) on a domain sequence with a
non-vacuous separation** (rulings 3 of BAL-P4 r11 and 1 of r12; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): with the `a`, `B`, `ϱ₀`
of `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`, for EVERY `ϱ ≥ ϱ₀` the two
bounds hold on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth
`1`, a site outside `Ω₀` and a site of `Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows of both levels).
The forms are those of LABEL 3 (review RV107): `A`-valued and untraced, through `D` only. -/
theorem exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le (ι := ι) (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

/-- **CMP 102b P4c in the print's form of (89) on a domain sequence with a non-vacuous
separation** (rulings 3 of BAL-P4 r11 and 1 of r12; at the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed): with the `a`, `B`, `ϱ₀` of
`exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap`, for EVERY `ϱ ≥ ϱ₀`, on
the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated`, for every trace `τ`
the third term `B′ ↦ ½ τ ⟨H D(B′), Δ₁ H D(B′)⟩` of (80) has at `A′` the derivative
`δ ↦ τ ⟨H D(A′), Δ₁ H D′(A′) δ⟩`, bounded at `δ_l u` by `‖τ‖ B ‖A′‖³ ℓ(l)^{-3} ‖u‖`. -/
theorem exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L 1 N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L 1 N Ω) ↦ (1 / 2 : ℂ) * τ
            (∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o B')) l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o B')) ⟨b.1.1, b.1.2⟩)) ℓ A' ∧
          (∀ δ, ℓ δ = τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o A')) l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' δ)) ⟨b.1.1, b.1.2⟩)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap (ι := ι) (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

/-- **CMP 102b P6 (`𝔇*(A′) H*` on fields of size `(-3)`, the second line of (90)) on a domain
sequence with a non-vacuous separation** (rulings 3 of BAL-P4 r11 and 1 of r12; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): with the `a`,
`B`, `ϱ₀` of `exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`, for EVERY `ϱ ≥ ϱ₀` the bound
`‖Σ_{l′} F(l′) (H D′(A′)(δ_l u))(l′)‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖` holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀` and a site
of `Ω₁`, a site of `Ω₀ ∖ Ω₁`, retained rows of both levels). -/
theorem exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (F : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L 1 Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            F l' * ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
              (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                (ScaledSup.ofFun _ (Pi.single l u)))) l'‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_mul_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
