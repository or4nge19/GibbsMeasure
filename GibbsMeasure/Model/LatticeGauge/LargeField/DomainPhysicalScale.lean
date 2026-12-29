/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalBackground
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseHessian
public import GibbsMeasure.Model.LatticeGauge.FlatCubicJetKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionOperators
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality

/-!
# The physical units of a domain sequence

T. Bałaban, CMP 102 (1985) 277–309: the configurations live on the lattice `T_η` of spacing
`η = L^{-k}` (5), and the layer `j` of the domains `Ω_0 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_k` (1) carries the physical
spacing `s_j = L^j η` of its blocks. The carrier states the regularity class `𝔘_k({Ω_j}, ε₀)` of
(2) at the unit spacing, with the thresholds `ε₀ L^{-2j}` and `ε₀ L^{-3j}`
(`domainRegularSet`, `levelSpacing`). This file identifies the carrier objects with the printed
physical forms.

* `mem_domainRegularSet_plaquetteDivergence_iff_spacing`: the class (2) with Bałaban's `D⋆ ∂U`,
  read at every spacing `η > 0` in the printed form `|U(∂p) - 1| < ε₀ η² (L^j η)^{-2}`,
  `|(D^{η⋆}_U ∂U)(b)| < ε₀ η² (L^j η)^{-3}`.
* `IsDomainSequence.srcScale_truncatedDomains`: on the response tower of a domain sequence
  truncated after `k` steps the source scale of a site is the block side `L^{j(x)}` of its layer.
* `IsDomainSequence.srcScale_le_pow_linkLayer_truncatedDomains`: the block side `L^{j(b)}` of the
  layer of a link, at which (2) and the weighted norms read it, is between the source scale of its
  base site and `L` times it.
* `IsDomainSequence.norm_ofFun_covariantGradScaling_srcScale_le_linkLayer`: the covariant jet norm
  (`covariantGradScaling`) at the source weights `η L^{j(x)}`, `η L^{2 j(x)}` and at the weights of
  the print at the layers `j(b)` of the links are equivalent, with the constants `1` and `L²`.
* `norm_ofFun_covariantGradScaling_le_iff_spacing`: a ball of the covariant jet norm at the weights
  `η L^j`, `η L^{2j}` of the unit-step differences is the ball of the configuration norm `X` (115)
  of the print at the spacing `η`.
* `IsDomainSequence.linkLayer_add_single_le`: the layer of the parallel neighbour `b + e_ν` of a
  link `b` is at most the layer of `b` plus one.
* `LargeField.regionGradient_regionDivergence_regionLaplacian_spacing`: the region difference,
  divergence and Laplacian at the spacing `ξ` are `ξ⁻¹`, `ξ⁻¹`, `ξ⁻²` times those at the unit
  spacing.
* `IsDomainSequence.plaquetteLayer_eq_zero_of_not_corners_subset`: a plaquette with a corner outside
  `Ω₀` and its links have the layer `0`.
* `IsDomainSequence.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset`: the links of
  such a plaquette that meet `Ω₀` are retained bonds of the finest level, frozen by the data; with
  `mixedData_congr_of_meets` (the averages read only the links meeting `Ω₀`) the data are local at
  a first domain smaller than the torus.
* `LargeField.sum_zpow_mul_domainWilsonAction_congr_of_meets`: the action (5) at the spacing `η`
  reads only the bonds of `Ω₀`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

section Class

variable {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] (e : ι → X)
/-- **The regularity class (2) in the units of the lattice of spacing `η`** (T. Bałaban, CMP 102
(1985) 277–309, (2), p. 278: `|U(∂p) - 1| < ε₀ L^{-2j} = ε₀ η² (L^j η)^{-2}` for `p ∈ Ω_j` and
`|(D^{η⋆}_U ∂U)(b)| < ε₀ L^{-2j} (L^j η)^{-1} = ε₀ η² (L^j η)^{-3}` for `b ∈ Ω_j`). For every
spacing `η > 0` and `L ≥ 1`, a configuration lies in the carrier class `domainRegularSet` with
Bałaban's `D⋆ ∂U` at the unit spacing iff every plaquette `p` meeting `Y` has
`|U(∂p) - 1| < ε_j η² (L^j η)^{-2}` and every link `b` meeting `Y` has
`|(D^{η⋆}_U ∂U)(b)| < εl_j η² (L^j η)^{-3}`, with `D^{η⋆}` at the spacing `η`
(`plaquetteDivergence e η`) and `j` the layer of `p` or `b`: the layer `j` carries the physical
spacing `s_j = L^j η`, and the thresholds do not depend on `η`. -/
theorem mem_domainRegularSet_plaquetteDivergence_iff_spacing {L : ℕ} (hL : 0 < L) {η : ℝ}
    (hη : 0 < η) (ε εl : ℕ → ℝ) (Ω : ℕ → Finset X) (k : ℕ) (Y : Set X)
    (U : LatticeLink X ι → unitary A) :
    U ∈ domainRegularSet e (plaquetteDivergence e 1) L ε εl Ω k Y ↔
      (∀ p : LatticePlaquette X ι, p.Meets e Y →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
          ε (plaquetteLayer e k Ω p) * η ^ 2 * ((L : ℝ) ^ plaquetteLayer e k Ω p * η)⁻¹ ^ 2) ∧
      ∀ b : LatticeLink X ι, b.Meets e Y →
        ‖plaquetteDivergence e η U b‖ <
          εl (linkLayer e k Ω b) * η ^ 2 * ((L : ℝ) ^ linkLayer e k Ω b * η)⁻¹ ^ 3 := by
  have hLj (j : ℕ) : (L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL.ne')
  have h2 (c : ℝ) (j : ℕ) :
      c * η ^ 2 * ((L : ℝ) ^ j * η)⁻¹ ^ 2 = c * levelSpacing L j ^ 2 := by
    rw [levelSpacing]
    field_simp [hLj j, hη.ne']
  have h3 (c : ℝ) (j : ℕ) :
      c * η ^ 2 * ((L : ℝ) ^ j * η)⁻¹ ^ 3 * η = c * levelSpacing L j ^ 3 := by
    rw [levelSpacing]
    field_simp [hLj j, hη.ne']
  change (_ ∧ _) ↔ _
  refine and_congr (forall_congr' fun p ↦ forall_congr' fun _ ↦ by rw [h2])
    (forall_congr' fun b ↦ forall_congr' fun _ ↦ ?_)
  rw [norm_plaquetteDivergence_lt_iff e hη, h3]

end Class

section Jet

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [CStarAlgebra A] (e : ι → X)

/-- **The configuration norm `X` of the print at the spacing `η`** (T. Bałaban, CMP 102 (1985)
277–309, (115), p. 294: `|A| < ε (L^j η)^{-1}`, `|∇A| < ε (L^j η)^{-2}` on `Ω_j`, i.e.
`max {|A|_{(-1)}, |∇A|_{(-2)}} < ε`; p. 286: `|A|_{(-1)} = sup_j L^j η sup_{Ω_j} |A|`). For a
layer function `j` on the links, `L ≥ 1`, a spacing `η > 0` and a background `W`, the covariant
jet norm (`covariantGradScaling`: forward covariant differences at the unit step) with the weights
`η L^{j(b)}` on the values and `η L^{2 j(b)}` on the differences is at most `C` iff
`L^{j(b)} η ‖Y(b)‖ ≤ C` and `(L^{j(b)} η)² ‖(∇^η_{W, ν} Y)(b)‖ ≤ C` for every link `b` and
direction `ν`, where `∇^η = η⁻¹ ∇¹` is the covariant difference at the spacing `η`
(`covariantGrad e η`): the print's norm with the physical spacing `s_j = L^j η`. At
`j = linkLayer` the difference `(∇_ν Y)(b)` is read at the layer of the link `b`, the largest `j`
with `b ∈ Ω_j`, under the print's convention that `Ω_j` stands for the bonds with at least one end
point in `Ω_j` (p. 277); the norm `regionJetData` reads it instead at the larger of the layers of
`b` and of `b + e_ν`. -/
theorem norm_ofFun_covariantGradScaling_le_iff_spacing {L : ℕ} (hL : 0 < L) {η : ℝ}
    (hη : 0 < η) (j : LatticeLink X ι → ℕ) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → A) {C : ℝ} (hC : 0 ≤ C) :
    ‖ScaledSup.ofFun (covariantGradScaling e W (fun l ↦ η * (L : ℝ) ^ j l)
        (fun _ ↦ mul_pos hη (pow_pos (Nat.cast_pos.2 hL) _))
        (fun d ↦ η * ((L : ℝ) ^ j d.1) ^ 2) (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ ≤ C ↔
      (∀ l, (L : ℝ) ^ j l * η * ‖Y l‖ ≤ C) ∧
        ∀ l ν, ((L : ℝ) ^ j l * η) ^ 2 * ‖covariantGrad e η W Y ν l‖ ≤ C := by
  have hη' : η ^ 2 * η⁻¹ = η := by rw [sq, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
  have key (l : LatticeLink X ι) (ν : ι) :
      ((L : ℝ) ^ j l * η) ^ 2 * ‖covariantGrad e η W Y ν l‖ =
        η * ((L : ℝ) ^ j l) ^ 2 *
          ‖(W ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (W ⟨l.site, ν⟩ : A) - Y l‖ := by
    rw [covariantGrad_apply, norm_smul, norm_inv, Real.norm_of_nonneg hη.le]
    calc ((L : ℝ) ^ j l * η) ^ 2 *
          (η⁻¹ * ‖(W ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (W ⟨l.site, ν⟩ : A) -
            Y l‖)
        = ((L : ℝ) ^ j l) ^ 2 * (η ^ 2 * η⁻¹) *
          ‖(W ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (W ⟨l.site, ν⟩ : A) - Y l‖ := by
          ring
      _ = η * ((L : ℝ) ^ j l) ^ 2 *
          ‖(W ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (W ⟨l.site, ν⟩ : A) - Y l‖ := by
          rw [hη']
          ring
  rw [ScaledSup.norm_le_iff hC]
  refine and_congr (forall_congr' fun l ↦ ?_) ⟨fun h l ν ↦ ?_, fun h d ↦ ?_⟩
  · change η * (L : ℝ) ^ j l * ‖Y l‖ ≤ C ↔ _
    rw [mul_comm η]
  · rw [key]
    exact h (l, ν)
  · have h' := h d.1 d.2
    rw [key] at h'
    exact h'

end Jet

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype ι] [Fintype n] [DecidableEq n] (e : ι → X)

/-- **The covariant difference, divergence and Laplacian at the spacing `ξ`** (T. Bałaban, CMP
102 (1985) 277–309, (5): the configurations live on the lattice `T_η` of spacing `η`, and its
difference operators carry the factors `η⁻¹`, `η⁻¹`, `η⁻²`). The region operators at the spacing
`ξ` (`regionGradient`, `regionDivergence`, `regionLaplacian` on a set `Y`, with the zero
extension off `Y`) are `ξ⁻¹`, `ξ⁻¹` and `ξ⁻²` times those at the unit spacing, for every `ξ`
(both sides vanish at `ξ = 0`). For `ξ ≠ 0` and every `c` the weighted Laplacian satisfies
`(c ξ)² Δ^ξ f = c² Δ¹ f`: at `c = L^j` and `ξ = η` the weight `s_j² = (L^j η)²` of the physical
Laplacian is the weight `L^{2j}` of the Laplacian at the unit spacing. -/
theorem LargeField.regionGradient_regionDivergence_regionLaplacian_spacing (Y : Set X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ)
    (A : LatticeLink X ι → Matrix n n ℂ) :
    LargeField.regionGradient e Y ξ U f = ξ⁻¹ • LargeField.regionGradient e Y 1 U f ∧
      LargeField.regionDivergence e Y ξ U A = ξ⁻¹ • LargeField.regionDivergence e Y 1 U A ∧
      LargeField.regionLaplacian e Y ξ U f = (ξ ^ 2)⁻¹ • LargeField.regionLaplacian e Y 1 U f ∧
      (ξ ≠ 0 → ∀ c : ℝ, (c * ξ) ^ 2 • LargeField.regionLaplacian e Y ξ U f =
        c ^ 2 • LargeField.regionLaplacian e Y 1 U f) := by
  classical
  have h3 : LargeField.regionLaplacian e Y ξ U f =
      (ξ ^ 2)⁻¹ • LargeField.regionLaplacian e Y 1 U f := by
    funext x
    simp only [LargeField.regionLaplacian, Pi.smul_apply]
    split_ifs <;> simp only [one_pow, inv_one, one_smul, smul_zero]
  refine ⟨funext fun b ↦ ?_, funext fun x ↦ ?_, h3, fun hξ c ↦ ?_⟩
  · simp only [LargeField.regionGradient, Pi.smul_apply]
    split_ifs <;> simp only [inv_one, one_smul, smul_zero]
  · simp only [LargeField.regionDivergence, Pi.smul_apply]
    split_ifs <;> simp only [inv_one, one_smul, smul_zero]
  · rw [h3, smul_smul, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hξ), mul_one]

end Region

section Tower

open LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The source scale of a truncated domain sequence is the block side of the layer** (T.
Bałaban, CMP 102 (1985) 277–309, p. 277: `Ω_j` is a union of blocks of size `M₁ L^j η`; (5):
`η = L^{-k}`). On the response tower of a domain sequence truncated after `k ≤ K` steps
(`IsDomainSequence.toTruncatedResponseTower`), the source scale of a site `x` is `L^{j(x)}`, `j(x)`
the layer of `x` among `Ω_0 ⊃ ⋯ ⊃ Ω_k`: in the units of the finest lattice, the spacing
`s_{j(x)} = L^{j(x)} η` of the layer of `x` divided by `η`. -/
theorem IsDomainSequence.srcScale_truncatedDomains (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 1 < ϱ) {k : ℕ} (hk : k ≤ K) (x : ι → ZMod (towerSize L N K)) :
    ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ).srcScale x =
      (L : ℝ) ^ Multiscale.layer k Ω x := by
  change (L : ℝ) ^ Multiscale.layer K (truncatedDomains Ω k) x = _
  rw [layer_truncatedDomains hk, layer_truncatedDomains_self]
/-- **The layer of a link and the scale of its base site** (T. Bałaban, CMP 102 (1985) 277–309,
p. 277: a bond lies in `Ω_j` iff one of its end points does, and (1) separates `Ω_j^c` from
`Ω_{j+1}` by more than `R M₁ L^j η`). On the response tower of a domain sequence truncated after
`k ≤ K` steps, for `L ≥ 2` and separation `ϱ > 1`, the block side `L^{j(b)}` of the layer of a
link `b` (`linkLayer`: the largest `j` with an end point of `b` in `Ω_j`), at which the class (2)
and the weighted norms of the print read `b`, lies between the source scale of the base site of `b`
and `L` times it. -/
theorem IsDomainSequence.srcScale_le_pow_linkLayer_truncatedDomains
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 < ϱ) (hL : 2 ≤ L) {k : ℕ} (hk : k ≤ K)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ).srcScale l.site ≤
        (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) l ∧
      (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) l ≤
        L * ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ).srcScale
          l.site := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlay : linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
      (truncatedDomains Ω k) l = max (Multiscale.layer k Ω l.site)
        (Multiscale.layer k Ω (l.site + Pi.single l.dir 1)) := by
    simp only [linkLayer, layer_truncatedDomains_self]
  have hadj : Multiscale.layer k Ω (l.site + Pi.single l.dir 1) ≤
      Multiscale.layer k Ω l.site + 1 := by
    have h : Multiscale.layer K (truncatedDomains Ω k) (l.site + Pi.single l.dir 1) ≤
        Multiscale.layer K (truncatedDomains Ω k) l.site + 1 :=
      ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
        hϱ).layer_le_add_one_of_torusDist_le_two (x := l.site)
        (y := l.site + Pi.single l.dir 1) hL
        ((torusDist_add_single_le l.site l.dir).trans (by norm_num))
    rwa [layer_truncatedDomains hk, layer_truncatedDomains hk, layer_truncatedDomains_self,
      layer_truncatedDomains_self] at h
  rw [hΩ.srcScale_truncatedDomains hϱ hk l.site, hlay]
  refine ⟨pow_le_pow_right₀ hL1 (le_max_left _ _), ?_⟩
  rw [← pow_succ']
  exact pow_le_pow_right₀ hL1 (max_le (Nat.le_succ _) hadj)
/-- **The layer of a link and of its parallel neighbour** (T. Bałaban, CMP 102 (1985) 277–309,
p. 277: `Ω_j` stands for the bonds with at least one end point in `Ω_j`, and (1) separates
`Ω_j^c` from `Ω_{j+1}` by more than `R M₁ L^j η`). On the response tower of a domain sequence
truncated after `k ≤ K` steps, for `L ≥ 2` and `ϱ > 1`, the layer of the link `b + e_ν` (parallel
to `b`, based at `b.site + e_ν`) is at most the layer of `b` plus one, so the larger of the block
sides `L^{j(b)}` and `L^{j(b + e_ν)}` is at most `L` times `L^{j(b)}`. The covariant difference
`(∇_ν Y)(b)` reads `Y` at `b` and at `b + e_ν`: read at the layer of `b`
(`norm_ofFun_covariantGradScaling_le_iff_spacing` at `j = linkLayer`) or at the larger of the two
layers (the reading of `regionJetData`), its weight `(L^j η)²` changes by a factor at most
`L²`. -/
theorem IsDomainSequence.linkLayer_add_single_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 1 < ϱ) (hL : 2 ≤ L) {k : ℕ} (hk : k ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι) :
    linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k (truncatedDomains Ω k)
        ⟨b.site + Pi.single ν 1, b.dir⟩ ≤
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
        (truncatedDomains Ω k) b + 1 ∧
    max ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) b)
        ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) ⟨b.site + Pi.single ν 1, b.dir⟩) ≤
      L * (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
        (truncatedDomains Ω k) b := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hadj (x y : ι → ZMod (towerSize L N K)) (h : torusDist x y ≤ 2) :
      Multiscale.layer k Ω y ≤ Multiscale.layer k Ω x + 1 := by
    have h' : Multiscale.layer K (truncatedDomains Ω k) y ≤
        Multiscale.layer K (truncatedDomains Ω k) x + 1 :=
      ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
        hϱ).layer_le_add_one_of_torusDist_le_two (x := x) (y := y) hL h
    rwa [layer_truncatedDomains hk, layer_truncatedDomains hk, layer_truncatedDomains_self,
      layer_truncatedDomains_self] at h'
  have hlay (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) l =
        max (Multiscale.layer k Ω l.site) (Multiscale.layer k Ω (l.site + Pi.single l.dir 1)) := by
    simp only [linkLayer, layer_truncatedDomains_self]
  have h1 : torusDist b.site (b.site + Pi.single ν 1) ≤ 2 :=
    (torusDist_add_single_le b.site ν).trans (by norm_num)
  have h2 : torusDist (b.site + Pi.single b.dir 1)
      (b.site + Pi.single ν 1 + Pi.single b.dir 1) ≤ 2 := by
    rw [add_right_comm]
    exact (torusDist_add_single_le _ ν).trans (by norm_num)
  have hn : linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
        (truncatedDomains Ω k) ⟨b.site + Pi.single ν 1, b.dir⟩ ≤
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
        (truncatedDomains Ω k) b + 1 := by
    rw [hlay, hlay]
    exact max_le ((hadj _ _ h1).trans (Nat.add_le_add_right (le_max_left _ _) 1))
      ((hadj _ _ h2).trans (Nat.add_le_add_right (le_max_right _ _) 1))
  refine ⟨hn, max_le (le_mul_of_one_le_left (by positivity) hL1) ?_⟩
  rw [← pow_succ']
  exact pow_le_pow_right₀ hL1 hn
/-- **The configuration norm at the source scales and at the layers of the print** (T. Bałaban,
CMP 102 (1985) 277–309: `|A|_{(-1)} = sup_j L^j η sup_{Ω_j} |A|`, p. 286, and (115), p. 294:
`|A| < ε (L^j η)^{-1}`, `|∇A| < ε (L^j η)^{-2}` on `Ω_j`, i.e. `max {|A|_{(-1)}, |∇A|_{(-2)}} < ε`).
On the response tower of a domain sequence truncated after `k ≤ K` steps, `L ≥ 2`, `ϱ > 1`, at a
mesh `η > 0` and any background `W`, compare two covariant jet norms (`covariantGradScaling`,
forward covariant differences at the unit step): the one with the source weights `η L^{j(x)}` on
the values and `η L^{2 j(x)}` on the differences, `x` the base site of the link (the physical
`s_j |A|` and `s_j² |η⁻¹ ∇A|`, `s_j = L^j η`), and the one with the weights of the print,
`η L^{j(b)}` and `η L^{2 j(b)}` at the layer `j(b)` of the link `b` (`linkLayer`: `b ∈ Ω_j` iff
`j ≤ j(b)`; the differences at `b` read at the layer of `b`). The first is at most the second,
and the second at most `L²` times the first. -/
theorem IsDomainSequence.norm_ofFun_covariantGradScaling_srcScale_le_linkLayer {A : Type*}
    [CStarAlgebra A] (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 < ϱ) (hL : 2 ≤ L) {k : ℕ}
    (hk : k ≤ K) {η : ℝ} (hη : 0 < η)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        W (fun l ↦ η * ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
          hϱ).srcScale l.site)
        (fun l ↦ mul_pos hη (TruncatedResponseTower.srcScale_pos
          ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ) (NeZero.pos L)
          l.site))
        (fun d ↦ η * ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
          hϱ).srcScale d.1.site ^ 2)
        (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        W (fun l ↦ η * (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          k (truncatedDomains Ω k) l)
        (fun _ ↦ mul_pos hη (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _))
        (fun d ↦ η * ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          k (truncatedDomains Ω k) d.1) ^ 2)
        (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ ∧
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        W (fun l ↦ η * (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          k (truncatedDomains Ω k) l)
        (fun _ ↦ mul_pos hη (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _))
        (fun d ↦ η * ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          k (truncatedDomains Ω k) d.1) ^ 2)
        (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ ≤
      (L : ℝ) ^ 2 * ‖ScaledSup.ofFun (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        W (fun l ↦ η * ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
          hϱ).srcScale l.site)
        (fun l ↦ mul_pos hη (TruncatedResponseTower.srcScale_pos
          ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ) (NeZero.pos L)
          l.site))
        (fun d ↦ η * ((isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower
          hϱ).srcScale d.1.site ^ 2)
        (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ := by
  set T := (isDomainSequence_truncatedDomains hΩ k).toTruncatedResponseTower hϱ with hT
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hc : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hs := fun l ↦ hΩ.srcScale_le_pow_linkLayer_truncatedDomains hϱ hL hk l
  have hsp := fun x ↦ T.srcScale_pos (NeZero.pos L) x
  refine ⟨norm_ofFun_covariantGradScaling_le_of_le _ W _ _ _ _
    (fun l ↦ mul_le_mul_of_nonneg_left (hs l).1 hη.le)
    (fun d ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hsp d.1.site).le (hs d.1).1 2) hη.le) Y, ?_⟩
  refine (norm_ofFun_covariantGradScaling_le_of_le _ W _
    (v₁ := fun l ↦ (L : ℝ) ^ 2 * (η * T.srcScale l.site))
    (fun l ↦ mul_pos hc (mul_pos hη (hsp l.site))) _
    (w'₁ := fun d ↦ (L : ℝ) ^ 2 * (η * T.srcScale d.1.site ^ 2))
    (fun d ↦ mul_nonneg hc.le (mul_nonneg hη.le (sq_nonneg _))) (fun l ↦ ?_) (fun d ↦ ?_) Y).trans
    (norm_ofFun_covariantGradScaling_const_mul _ W hc (w := fun l ↦ η * T.srcScale l.site)
      (fun l ↦ mul_pos hη (hsp l.site)) (w' := fun d ↦ η * T.srcScale d.1.site ^ 2)
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y).le
  · have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 two_ne_zero
    calc η * (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) l
        ≤ η * (L * T.srcScale l.site) := mul_le_mul_of_nonneg_left (hs l).2 hη.le
      _ = (L : ℝ) * (η * T.srcScale l.site) := mul_left_comm _ _ _
      _ ≤ (L : ℝ) ^ 2 * (η * T.srcScale l.site) :=
        mul_le_mul_of_nonneg_right hLL (mul_pos hη (hsp l.site)).le
  · have h2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg L) _) (hs d.1).2 2
    rw [mul_pow] at h2
    calc η * ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k
          (truncatedDomains Ω k) d.1) ^ 2
        ≤ η * ((L : ℝ) ^ 2 * T.srcScale d.1.site ^ 2) := mul_le_mul_of_nonneg_left h2 hη.le
      _ = (L : ℝ) ^ 2 * (η * T.srcScale d.1.site ^ 2) := mul_left_comm _ _ _

/-- **The touching stencils at the boundary of `Ω₀` stay in the outer layer** (T. Bałaban, CMP 102
(1985) 277–309, (2), p. 278: the class reads `|U(∂p) - 1|` at every plaquette with a corner in
`Ω_j` and `D⋆ ∂U` at every bond with an end point in `Ω_j`; (5): the action reads only the
plaquettes `p ⊂ Ω₀`; (1) at `j = 0`: `Ω₀ᶜ` and `Ω₁` are more than `R M₁ η` apart). For a domain
sequence with separation `ϱ ≥ 2` and `k ≤ K`, a plaquette with a corner outside `Ω₀` (one that the
class (2) and the divergences at its links read, but the action does not) has the layer `0`, and
so has each of its links: these observations are read only at the outer layer `j = 0`, with the
thresholds of `Ω₀`, and never reach `Ω₁`. Any two corners of a plaquette are within torus distance
two, below the separation. -/
theorem IsDomainSequence.plaquetteLayer_eq_zero_of_not_corners_subset
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    plaquetteLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω p = 0 ∧
      ∀ b ∈ p.links (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))),
        linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω b = 0 := by
  have h1 : ∀ (x : ι → ZMod (towerSize L N K)) κ, torusDist x (x + Pi.single κ 1) ≤ 1 :=
    torusDist_add_single_le
  have h1' : ∀ (x : ι → ZMod (towerSize L N K)) κ, torusDist (x + Pi.single κ 1) x ≤ 1 :=
    fun x κ ↦ by
      rw [torusDist_comm]
      exact torusDist_add_single_le x κ
  have h2 : ∀ x y z : ι → ZMod (towerSize L N K), torusDist x y ≤ 1 → torusDist y z ≤ 1 →
      torusDist x z ≤ 2 := fun x y z h h' ↦
    (torusDist_triangle x y z).trans (by linarith only [h, h'])
  have h0 : ∀ x : ι → ZMod (towerSize L N K), torusDist x x ≤ 2 := fun x ↦ by
    rw [torusDist_self]
    exact zero_le_two
  have hc' : ∀ z ∈ p.corners (Pi.single · 1), z = p.site ∨ z = p.site + Pi.single p.dir1 1 ∨
      z = p.site + Pi.single p.dir2 1 ∨ z = p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 :=
    fun z hz ↦ by
      rw [corners_eq] at hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
  have hcc : ∀ c ∈ p.corners (Pi.single · 1), ∀ y ∈ p.corners (Pi.single · 1),
      torusDist c y ≤ 2 := by
    intro c hc y hy
    rcases hc' c hc with rfl | rfl | rfl | rfl <;> rcases hc' y hy with rfl | rfl | rfl | rfl
    · exact h0 _
    · exact (h1 _ _).trans one_le_two
    · exact (h1 _ _).trans one_le_two
    · exact h2 _ _ _ (h1 _ p.dir1) (h1 _ p.dir2)
    · exact (h1' _ _).trans one_le_two
    · exact h0 _
    · exact h2 _ p.site _ (h1' _ p.dir1) (h1 _ p.dir2)
    · exact (h1 _ _).trans one_le_two
    · exact (h1' _ _).trans one_le_two
    · exact h2 _ p.site _ (h1' _ p.dir2) (h1 _ p.dir1)
    · exact h0 _
    · rw [add_right_comm p.site (Pi.single p.dir1 1) (Pi.single p.dir2 1)]
      exact (h1 _ _).trans one_le_two
    · exact h2 _ (p.site + Pi.single p.dir1 1) _ (h1' _ p.dir2) (h1' _ p.dir1)
    · exact (h1' _ _).trans one_le_two
    · rw [add_right_comm p.site (Pi.single p.dir1 1) (Pi.single p.dir2 1)]
      exact (h1' _ _).trans one_le_two
    · exact h0 _
  obtain ⟨c, hc, hc0⟩ := Set.not_subset.1 hp
  have hcol := (isDomainSequence_truncatedDomains hΩ k).two_lt_torusDist_of_notMem hϱ
  have hT0 : (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K))) = Ω 0 := by
    simp [truncatedDomains]
  have hz : ∀ y ∈ p.corners (Pi.single · 1), Multiscale.layer k Ω y = 0 := by
    intro y hy
    by_contra h0
    have h' : Multiscale.layer K (truncatedDomains Ω k) y ≠ 0 := by
      rwa [layer_truncatedDomains hk, layer_truncatedDomains_self]
    have h3 := hcol c (by rw [hT0]; exact hc0) y h'
    linarith only [h3, hcc c hc y hy]
  refine ⟨Nat.le_zero.1 (max_le (max_le ?_ ?_) (max_le ?_ ?_)), fun b hb ↦ ?_⟩
  · exact (hz _ (by rw [corners_eq]; simp)).le
  · exact (hz _ (by rw [corners_eq]; simp)).le
  · exact (hz _ (by rw [corners_eq]; simp)).le
  · exact (hz _ (by rw [corners_eq]; simp)).le
  · have hb' := endpoints_mem_of_mem_domainLinks
      (show b ∈ domainLinks (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (p.corners (Pi.single · 1)) from ⟨p, Set.Subset.rfl, hb⟩)
    exact Nat.le_zero.1 (max_le (hz _ hb'.1).le (hz _ hb'.2).le)

/-- **The links of a touching plaquette that meet `Ω₀` are data of the finest level** (T.
Bałaban, CMP 102 (1985) 277–309, (3)–(4), p. 278: the data of `Λ_0 = Ω_0 ∖ Ω_1` sit on the bonds
with an end point in `Ω_0` and none in `Ω_1`; (2): the class reads every plaquette with a corner in
`Ω_j`; (1) at `j = 0`). For a domain sequence with separation `ϱ ≥ 2` and `k ≤ K`, every link
meeting `Ω₀` of a plaquette with a corner outside `Ω₀` is a retained bond of the finest level of
the domains after `k` steps, so two finest fields with the same mixed data agree on it. So the
observations that the class (2) makes at the boundary of `Ω₀`, and the action (5) does not, read
the field on the links meeting `Ω₀` only through the data. With `mixedData_congr_of_meets` (the
averages on the retained bonds read only the links meeting `Ω₀`; above the finest level only
links with both end points in `Ω₀`, `mem_zero_of_mem_levelReadLinks`) this is the locality of the
data at a first domain smaller than the torus. -/
theorem IsDomainSequence.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset
    {n : Type*} [Fintype n] [DecidableEq n]
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b ∈ p.links (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
    (hb0 : b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    b ∈ retainedBonds L N K (truncatedDomains Ω k) (Fin.last K) ∧
      ∀ U U' : LevelField ι n L N K,
        mixedData (truncatedDomains Ω k) U = mixedData (truncatedDomains Ω k) U' →
          U b = U' b := by
  have h0 : max (Multiscale.layer k Ω b.site)
      (Multiscale.layer k Ω (b.site + Pi.single b.dir 1)) = 0 :=
    (hΩ.plaquetteLayer_eq_zero_of_not_corners_subset hϱ hk p hp).2 b hb
  have hz (x : ι → ZMod (towerSize L N K)) (hx : Multiscale.layer k Ω x = 0) :
      Multiscale.layer K (truncatedDomains Ω k) x = 0 := by
    rw [layer_truncatedDomains hk, layer_truncatedDomains_self, hx]
  have hs : Multiscale.layer K (truncatedDomains Ω k) b.site = 0 := by
    have h := le_max_left (Multiscale.layer k Ω b.site)
      (Multiscale.layer k Ω (b.site + Pi.single b.dir 1))
    rw [h0] at h
    exact hz _ (Nat.le_zero.1 h)
  have ht : Multiscale.layer K (truncatedDomains Ω k) (b.target (Pi.single · 1)) = 0 := by
    have h := le_max_right (Multiscale.layer k Ω b.site)
      (Multiscale.layer k Ω (b.site + Pi.single b.dir 1))
    rw [h0] at h
    exact hz _ (Nat.le_zero.1 h)
  have hT0 : truncatedDomains Ω k 0 = Ω 0 := truncatedDomains_of_le (Nat.zero_le k)
  have hnin {x : ι → ZMod (towerSize L N K)}
      (hx : Multiscale.layer K (truncatedDomains Ω k) x = 0) :
      x ∉ levelInnerSites L N K (truncatedDomains Ω k) (Fin.last K) := by
    intro hin
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hin
    change Multiscale.layer K (truncatedDomains Ω k) (towerIndex L N K K y) = 0 at hx
    rw [towerIndex_self] at hx
    have h := (Finset.mem_filter.1 hy).2
    simp only [Fin.val_last, Nat.sub_self, hx] at h
    omega
  have hmem : b ∈ retainedBonds L N K (truncatedDomains Ω k) (Fin.last K) := by
    rw [mem_retainedBonds]
    refine ⟨?_, hnin hs, hnin ht⟩
    rcases hb0 with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨b.site, Finset.mem_filter.2
        ⟨by rw [hT0]; exact h, by simp [hs]⟩, towerIndex_self _⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨b.target (Pi.single · 1), Finset.mem_filter.2
        ⟨by rw [hT0]; exact h, by simp [ht]⟩, towerIndex_self _⟩)
  refine ⟨hmem, fun U U' h ↦ ?_⟩
  have h' := congrFun (congrFun h (Fin.last K)) ⟨b, hmem⟩
  change finestAverage L N K U b = finestAverage L N K U' b at h'
  rwa [finestAverage_self_apply, finestAverage_self_apply] at h'

/-- **A witness of `IsDomainSequence.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset`
at a first domain smaller than the torus.** Exercises: (i) premise satisfiability, at a proper
`Ω₀`. On the torus `(ℤ/4)²` (`L = N = 2`, `K = 1`), the maximal domain sequence of `X = {0}`
(cubes of side `1`, separation `2`), the plaquette at `0` in the directions `0 < 1` and its link
`⟨0, 1⟩` satisfy all the premises together at `k = 1`; the corner `e₀` of the plaquette and the
end point `e₁` of the link lie outside `Ω₀`, and the link is a retained bond of the finest level
(the conclusion, at this instance). -/
theorem exists_mem_retainedBonds_last_of_not_corners_subset_witness :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 2 1)))
      (p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2))
      (b : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2)),
      IsDomainSequence 2 2 1 1 2 Ω ∧
        ¬ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (Fin 2 → ZMod (towerSize 2 2 1))) ∧
        b ∈ p.links (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize 2 2 1))) ∧
        b.Meets (Pi.single · 1) (Ω 0 : Set (Fin 2 → ZMod (towerSize 2 2 1))) ∧
        b.target (Pi.single · 1) ∉ Ω 0 ∧
        b ∈ retainedBonds 2 2 1 (truncatedDomains Ω 1) (Fin.last 1) := by
  have hX : ∀ x y : Fin 2 → ZMod (towerSize 2 2 1),
      (∀ μ, (x μ).val / (1 * 2 ^ 0) = (y μ).val / (1 * 2 ^ 0)) →
        x ∈ ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) →
          y ∈ ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) := by
    intro x y hxy hx
    have hxy' : x = y := funext fun μ ↦ ZMod.val_injective _ (by simpa using hxy μ)
    rwa [← hxy']
  have hΩ : IsDomainSequence 2 2 1 1 2
      (maximalDomains 2 2 1 2 ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) :=
    isDomainSequence_maximalDomains (by norm_num) hX
  have h0 : maximalDomains 2 2 1 2 ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) 0 = {0} := by
    simp [maximalDomains]
  have he₀ : (Pi.single (0 : Fin 2) 1 : Fin 2 → ZMod (towerSize 2 2 1)) ≠ 0 := by decide
  have he₁ : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2)).target
      (Pi.single · 1) ≠ 0 := by decide
  let p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2) := ⟨0, 0, 1, by decide⟩
  have hp : ¬ p.corners (Pi.single · 1) ⊆
      (maximalDomains 2 2 1 2 ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) 0 :
        Set (Fin 2 → ZMod (towerSize 2 2 1))) := by
    intro h
    have hc : (0 : Fin 2 → ZMod (towerSize 2 2 1)) + Pi.single (0 : Fin 2) 1 ∈
        p.corners (Pi.single · 1) := by
      rw [corners_eq]
      exact Or.inr (Or.inl rfl)
    have h' := h hc
    rw [h0, zero_add, Finset.coe_singleton, Set.mem_singleton_iff] at h'
    exact he₀ h'
  have hb : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2)) ∈
      p.links (fun μ ↦ (Pi.single μ 1 : Fin 2 → ZMod (towerSize 2 2 1))) :=
    LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))
  have hb0 : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2)).Meets
      (Pi.single · 1) (maximalDomains 2 2 1 2 ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) 0 :
        Set (Fin 2 → ZMod (towerSize 2 2 1))) :=
    Or.inl (Finset.mem_coe.2 (by rw [h0]; exact Finset.mem_singleton_self _))
  have ht : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2)).target
      (Pi.single · 1) ∉
        maximalDomains 2 2 1 2 ({0} : Finset (Fin 2 → ZMod (towerSize 2 2 1))) 0 := by
    rw [h0, Finset.mem_singleton]
    exact he₁
  exact ⟨_, p, _, hΩ, hp, hb, hb0, ht,
    (hΩ.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset (n := Fin 1) le_rfl le_rfl
      p hp hb hb0).1⟩

end Tower

section Action

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The action (5) at the spacing `η` reads only the bonds of `Ω₀`** (T. Bałaban, CMP 102 (1985)
277–309, (5), p. 278: `A^η(U) = ∑_{p ⊂ Ω₀} η^{d-4} [1 - Re tr U(∂p)]`, and p. 277: `Ω₀` stands for
the bonds with at least one end point in `Ω₀`). For every spacing `η` and two configurations `U`,
`U'` that agree on the links meeting `Ω₀`, the source's action of `U` on `Ω₀` at the spacing `η` is
`η^{d-4}` times the carrier's `domainWilsonAction Ω₀ U'`: the values off the bonds of `Ω₀` (fixed
by a frozen exterior, `extendFromDomain`) are not read by the action, while the class (2) reads
the plaquettes touching `Ω₀` (`IsDomainSequence.plaquetteLayer_eq_zero_of_not_corners_subset`:
at the outer layer only). -/
theorem LargeField.sum_zpow_mul_domainWilsonAction_congr_of_meets {m : ℕ} (η : ℝ)
    (Ω₀ : Set (ι → ZMod (towerSize L N m))) {U U' : LevelField ι n L N m}
    (h : ∀ l, l.Meets (Pi.single · 1) Ω₀ → U l = U' l) :
    (open Classical in ∑ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      if p.corners (Pi.single · 1) ⊆ Ω₀ then η ^ ((Fintype.card ι : ℤ) - 4) *
        normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p)
      else 0) = η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U' := by
  rw [sum_zpow_mul_eq_zpow_mul_domainWilsonAction,
    domainWilsonAction_congr Ω₀ fun l hl ↦ h l (domainLinks_subset_setOf_meets hl)]

end Action

end LatticeGauge

/-- info:
'LatticeGauge.mem_domainRegularSet_plaquetteDivergence_iff_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_domainRegularSet_plaquetteDivergence_iff_spacing

/-- info:
'LatticeGauge.IsDomainSequence.srcScale_truncatedDomains'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.srcScale_truncatedDomains

/-- info:
'LatticeGauge.IsDomainSequence.srcScale_le_pow_linkLayer_truncatedDomains'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.srcScale_le_pow_linkLayer_truncatedDomains

/-- info:
'LatticeGauge.IsDomainSequence.norm_ofFun_covariantGradScaling_srcScale_le_linkLayer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.norm_ofFun_covariantGradScaling_srcScale_le_linkLayer

/-- info:
'LatticeGauge.norm_ofFun_covariantGradScaling_le_iff_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_ofFun_covariantGradScaling_le_iff_spacing

/-- info:
'LatticeGauge.IsDomainSequence.linkLayer_add_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.linkLayer_add_single_le

/-- info:
'LatticeGauge.LargeField.regionGradient_regionDivergence_regionLaplacian_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.regionGradient_regionDivergence_regionLaplacian_spacing

/-- info:
'LatticeGauge.IsDomainSequence.plaquetteLayer_eq_zero_of_not_corners_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.plaquetteLayer_eq_zero_of_not_corners_subset

/-- info:
'LatticeGauge.LargeField.sum_zpow_mul_domainWilsonAction_congr_of_meets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.sum_zpow_mul_domainWilsonAction_congr_of_meets

/-- info:
'LatticeGauge.IsDomainSequence.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.mem_retainedBonds_last_truncatedDomains_of_not_corners_subset

/-- info:
'LatticeGauge.exists_mem_retainedBonds_last_of_not_corners_subset_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_mem_retainedBonds_last_of_not_corners_subset_witness

namespace LatticeGauge.LargeField

variable {X ι n : Type*} [AddCommGroup X] [Fintype ι] [Fintype n] [DecidableEq n] (e : ι → X)

/-- Transpose of the physical covariant gradient with independent site and bond volumes.
Multiply the one-form by the bond volume before taking the unit-step divergence, then
divide by the site volume and the spacing. The region operators keep their inner-link
and zero-extension conventions. -/
theorem sum_smul_trace_regionGradient_mul [Fintype X] (Y : Set X) (η : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ)
    (A : LatticeLink X ι → Matrix n n ℂ) {μ : X → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (ν : LatticeLink X ι → ℝ) :
    ∑ b, ν b • (regionGradient e Y η U f b * A b).trace =
      ∑ x, μ x • (f x * ((μ x)⁻¹ • η⁻¹ •
        regionDivergence e Y 1 U (fun b ↦ ν b • A b) x)).trace := by
  have h := sum_trace_regionGradient_mul e Y η U f (fun b ↦ ν b • A b)
  rw [(regionGradient_regionDivergence_regionLaplacian_spacing e Y η U f
    (fun b ↦ ν b • A b)).2.1] at h
  simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul] at h ⊢
  simp_rw [smul_inv_smul₀ (hμ _)]
  exact h

/-- The order-three force weight for a Dirichlet Laplacian. In bare coordinates the
input field is `f = η A`, and the block spacing at a site is `c x * η`. The two powers
from the differences and the one from the field cancel even at the boundary. -/
theorem cube_smul_regionLaplacian_inv_smul (Y : Set X) {η : ℝ} (hη : η ≠ 0)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ) (c : X → ℝ) (x : X) :
    (c x * η) ^ 3 • regionLaplacian e Y η U (η⁻¹ • f) x =
      c x ^ 3 • regionLaplacian e Y 1 U f x := by
  classical
  have hlin : regionLaplacian e Y 1 U (η⁻¹ • f) x = η⁻¹ • regionLaplacian e Y 1 U f x := by
    simp only [regionLaplacian, Pi.smul_apply, one_pow, inv_one, one_smul]
    split
    · rw [smul_sub, smul_comm η⁻¹ (2 * Fintype.card ι), Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_add]
      split_ifs <;> simp only [Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    · exact (smul_zero _).symm
  have h := (regionGradient_regionDivergence_regionLaplacian_spacing e Y η U
    (η⁻¹ • f) 0).2.2.1
  rw [h, Pi.smul_apply, hlin, smul_smul, smul_smul]
  congr 1
  field_simp

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.sum_smul_trace_regionGradient_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.sum_smul_trace_regionGradient_mul

/-- info:
'LatticeGauge.LargeField.cube_smul_regionLaplacian_inv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.cube_smul_regionLaplacian_inv_smul

namespace LatticeGauge

section ReadCollar

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋" => (ι → ZMod (towerSize L N K))

/-- The averaging row of a retained bond reads in the two endpoint blocks.
Every point within the stated spare distance of either end of a read link lies
in one of the three layers around the row. The coarse bond may enter or leave
the layer. The estimate uses its endpoint in the layer as the reference site.
Apply this also to any truncation via `isDomainSequence_truncatedDomains`. -/
theorem IsDomainSequence.layer_mem_Icc_of_mem_towerBlockPairLinks
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ retainedBonds L N K Ω i)
    {l : LatticeLink 𝕋 ι} (hl : l ∈ towerBlockPairLinks L N b K)
    {z : 𝕋} {r : ℝ} (hz : torusDist l.site z ≤ r ∨ torusDist (l.target (Pi.single · 1)) z ≤ r)
    (hr : (Fintype.card ι + 1) * (L : ℝ) ^ (K - (i : ℕ)) - Fintype.card ι + r ≤
      ϱ * (L : ℝ) ^ (K - (i : ℕ) - 1)) :
    Multiscale.layer K Ω z ∈ Set.Icc (K - (i : ℕ) - 1) (K - (i : ℕ) + 1) := by
  obtain ⟨y, hy, hyz⟩ : ∃ y : 𝕋, (towerIndex L N K i y = b.site ∨
      towerIndex L N K i y = b.target (Pi.single · 1)) ∧ torusDist y z ≤ r := by
    rcases hz with h | h
    · exact ⟨_, hl.2.1, h⟩
    · exact ⟨_, hl.2.2, h⟩
  obtain ⟨u, hu, he⟩ : ∃ u ∈ levelSites L N K Ω i,
      u = b.site ∨ u = b.target (Pi.single · 1) := by
    rcases (mem_retainedBonds.1 hb).1 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨x, hx⟩ := exists_towerIndex_eq (L := L) (N := N) i.is_le u
  have hidx : Multiscale.layer K Ω x = K - (i : ℕ) :=
    ((mem_levelSites_towerIndex_iff hΩ i.is_le x).1 (by rw [hx]; exact hu)).2
  have hxy : torusDist (towerIndex L N K i x) (towerIndex L N K i y) ≤ 1 := by
    rw [hx]
    rcases he with h | h <;> rcases hy with h' | h' <;> rw [h, h']
    · rw [torusDist_self]; exact zero_le_one
    · exact torusDist_add_single_le _ _
    · rw [torusDist_comm]; exact torusDist_add_single_le _ _
    · rw [torusDist_self]; exact zero_le_one
  have hdist : torusDist x z ≤ ϱ * (L : ℝ) ^ (Multiscale.layer K Ω x - 1) := by
    rw [hidx]
    refine (torusDist_triangle x y z).trans ((add_le_add ?_ hyz).trans hr)
    refine (torusDist_le_pow_mul_torusDist_towerIndex i.is_le x y).trans ?_
    have h := mul_le_mul_of_nonneg_left hxy (pow_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (K - (i : ℕ)))
    linarith
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd0 : 0 ≤ torusDist x z :=
    (Nat.cast_nonneg _).trans (Multiscale.dist_le_torusDist x z)
  have hϱ : 0 ≤ ϱ := nonneg_of_mul_nonneg_left (hd0.trans hdist)
    (pow_pos (zero_lt_one.trans_le hL) _)
  rw [← hidx]
  exact ⟨Multiscale.sub_one_le_layer_of_torusDist_le (fun j _ hj ↦ hΩ.antitone j hj)
      (fun j _ hj ↦ hΩ.separated j hj) hdist,
    Multiscale.layer_le_add_one_of_torusDist_le (fun j _ hj ↦ hΩ.antitone j hj)
      (fun j _ hj ↦ hΩ.separated j hj) (hdist.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL (by omega)) hϱ))⟩

end ReadCollar

end LatticeGauge

namespace LatticeGauge

section PhysicalWitness

open LargeField

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 2 1))
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))

/-- At spacing one half, take site volumes one quarter and bond volumes one half.
A retained read crosses the boundary of the initial region. The Dirichlet operator
on the singleton at the base sees its full diagonal on a constant field.
Exercises: (iii) a boundary crossing with nonzero Dirichlet force and (i) joint
premise satisfiability for the transpose with unequal volumes. -/
theorem exists_regionLaplacian_towerBlockPairLinks_witness :
    ∃ (Ω : ℕ → Finset 𝕏) (b : LatticeLink 𝕏 (Fin 2)),
      IsDomainSequence 2 2 1 1 2 Ω ∧
      b ∈ retainedBonds 2 2 1 Ω (Fin.last 1) ∧
      b ∈ towerBlockPairLinks 2 2 (i := 1) b 1 ∧ b.site ∈ Ω 0 ∧ b.target δ ∉ Ω 0 ∧
      torusDist b.site (b.target δ) ≤ 1 ∧
      (Fintype.card (Fin 2) + 1) * (2 : ℝ) ^ (1 - 1 : ℕ) - Fintype.card (Fin 2) + 1 ≤
        2 * (2 : ℝ) ^ (1 - 1 - 1 : ℕ) ∧
      (1 / 2 : ℝ) ≠ 0 ∧ (∀ _ : 𝕏, (1 / 4 : ℝ) ≠ 0) ∧
      (1 / 4 : ℝ) ≠ 1 / 2 ∧
      LargeField.regionLaplacian (n := Fin 1) δ {b.site} (1 / 2) 1 1 b.site ≠ 0 := by
  obtain ⟨Ω, p, b, hΩ, -, -, hb, hout, hret⟩ :=
    exists_mem_retainedBonds_last_of_not_corners_subset_witness
  have hs : b.site ∈ Ω 0 := hb.resolve_right hout
  refine ⟨truncatedDomains Ω 1, b, isDomainSequence_truncatedDomains hΩ 1, hret, ?_, ?_, ?_,
    torusDist_add_single_le _ _, by norm_num, by norm_num, fun _ ↦ by norm_num,
    by norm_num, ?_⟩
  · exact ⟨le_rfl, Or.inl (towerIndex_self b.site), Or.inr (towerIndex_self (b.target δ))⟩
  · simpa [truncatedDomains] using hs
  · simpa [truncatedDomains] using hout
  · have hδ (μ : Fin 2) : δ μ ≠ 0 := by fin_cases μ <;> decide
    have ha (μ : Fin 2) : b.site + δ μ ≠ b.site := by simpa using hδ μ
    have hs' (μ : Fin 2) : b.site - δ μ ≠ b.site := by simpa using hδ μ
    intro he
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) he
    norm_num [LargeField.regionLaplacian, ha, hs', Matrix.smul_apply, Matrix.ofNat_apply] at h

end PhysicalWitness

end LatticeGauge

/-- info:
'LatticeGauge.IsDomainSequence.layer_mem_Icc_of_mem_towerBlockPairLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layer_mem_Icc_of_mem_towerBlockPairLinks

/-- info:
'LatticeGauge.exists_regionLaplacian_towerBlockPairLinks_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_regionLaplacian_towerBlockPairLinks_witness

namespace LatticeGauge.LargeField

/-- The Dirichlet operator on a smaller region is the compression of the operator on
any larger region, in particular on the whole lattice. Extension by zero applies to the
field before taking the difference, leaving the full diagonal at the boundary. -/
theorem regionLaplacian_eq_indicator {X ι n : Type*} [AddCommGroup X] [Fintype ι]
    [Fintype n] [DecidableEq n] (e : ι → X) {Y Z : Set X} (h : Y ⊆ Z) (η : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ) :
    regionLaplacian e Y η U f = Y.indicator (regionLaplacian e Z η U (Y.indicator f)) := by
  classical
  funext x
  by_cases hx : x ∈ Y
  · rw [Set.indicator_of_mem hx]
    simp only [regionLaplacian, hx, h hx, ↓reduceIte, Set.indicator_of_mem hx]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have key (z : X) (A B : Matrix n n ℂ) :
        (if z ∈ Y then A * f z * B else 0) =
          if z ∈ Z then A * Y.indicator f z * B else 0 := by
      by_cases hz : z ∈ Y
      · simp only [hz, h hz, ↓reduceIte, Set.indicator_of_mem]
      · simp [hz]
    rw [key, key]
  · simp [regionLaplacian, hx]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.regionLaplacian_eq_indicator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.regionLaplacian_eq_indicator
