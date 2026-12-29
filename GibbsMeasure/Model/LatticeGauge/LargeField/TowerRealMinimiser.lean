/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace

/-!
# The real half of the tower condition (iv) at regular pairs of smaller radii

T. Bałaban, CMP 109 (1987) 249, p. 262, first remark after (1.16): the pairs satisfying the
conditions (i)–(iii) with smaller constants `α₀′, α₁′` satisfy the tower condition (iv), "for
`α₀′` sufficiently small", by the estimates (1.17) (from CMP 102b Proposition 9). The tower
condition of the carrier (`TowerCondition`) has two halves: the bounds (1.16) for every **real**
axial minimiser with the data of a field equal to `U` on the links meeting `X`, and for every
**analytic continuation** along the twist tube at the twist `A′`. This file proves the real half
on a fixed torus of depth `K`, at the levels `m ≤ K`, and reduces Bałaban's remark to the
continuation half.

* `normalizedWilsonEnergy_le_norm_sub_one_sq`, `norm_sub_one_sq_le_normalizedWilsonEnergy`: the
  Wilson energy of a unitary `u` lies between `‖u - 1‖² / (2n)` and `‖u - 1‖² / 2`.
* `apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero`: **the data freeze the links of layer `0`**
  meeting `Ω 0` through either end point (CMP 102b (3) at `j = 0`; AverageLift's
  `apply_eq_of_mixedData_eq_of_layer_eq_zero` is the case of the first end point).
* `norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser`: **a minimiser for the data of a field
  `δ`-flat on `X` is `C δ`-flat on `X`**, `C = n |plaquettes| + 1`, for every domain sequence with
  `Ω₀ = X`, separation `ϱ ≥ 4` and data reading only the links meeting `X`, at constraint
  thresholds above `δ`. The competitor is `U` on the links meeting `X` and the minimiser
  elsewhere: the data freeze the minimiser on the links of layer `0` meeting `X`, so the
  competitor is the minimiser on every plaquette with all corners of layer `0`; a plaquette with a
  corner of positive layer lies in `X` (the separation), where the competitor is `U`.
* `towerBounds_of_isDomainMinimiser`: hence the bounds (1.16) on `Y` for every such minimiser.
* `towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser`: **the real half of (iv)** at a
  decomposition satisfying (i)–(iii) with a small enough `α₀′` (depending on the torus), on every
  level `m ≤ K`.
* `BalabanParameters.regularPairsInDomains_of_forall_isAxialContinuation`: **reduction of CMP 109
  p. 262** (the regular pairs at smaller radii lie in Bałaban's domains on the levels `j ≤ p` of
  the torus `(ℤ/2L^p)⁴`, `RegularPairsInDomains`) to the continuation half of (iv), the owed
  input (CMP 102b Proposition 9 with CMP 109 (1.17); Divergences row of `regularPairsInDomains`);
  witness `BalabanParameters.regularPairsInDomains_zero` (depth `0`, where the input is vacuous).
-/

@[expose] public section

open Finset Filter Topology SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Plaquettes contained in a set lie on it -/

section IsOn

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] {e : ι → X}

/-- **A plaquette contained in `Ξ` lies on `Ξ`**: its four links meet `Ξ`. -/
theorem LatticePlaquette.isOn_of_corners_subset {Ξ : Set X} {p : LatticePlaquette X ι}
    (h : p.corners e ⊆ Ξ) : p.IsOn e Ξ := by
  rw [corners_eq] at h
  exact ⟨Or.inl (h (by simp)), Or.inl (h (by simp)), Or.inl (h (by simp)), Or.inl (h (by simp))⟩

end IsOn

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### The Wilson energy near the identity -/

section Energy

omit [DecidableEq n] in
/-- The real part of the normalised trace. -/
theorem re_inv_card_mul_trace (u : Matrix n n ℂ) :
    ((Fintype.card n : ℂ)⁻¹ * u.trace).re = (Fintype.card n : ℝ)⁻¹ * (u.trace).re := by
  rw [show (Fintype.card n : ℂ)⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- **The Wilson energy is at most half the squared distance to `1`**: `1 - n⁻¹ Re tr u ≤
‖u - 1‖² / 2` (`Matrix.UnitaryGroup.card_sub_re_trace_le`). -/
theorem normalizedWilsonEnergy_le_norm_sub_one_sq [Nonempty n] (u : unitary (Matrix n n ℂ)) :
    normalizedWilsonEnergy n u ≤ ‖(u : Matrix n n ℂ) - 1‖ ^ 2 / 2 := by
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := Matrix.UnitaryGroup.card_sub_re_trace_le (𝕜 := ℂ) u
  simp only [RCLike.re_to_complex] at h
  rw [normalizedWilsonEnergy, re_inv_card_mul_trace]
  have h' : (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) - ((u : Matrix n n ℂ).trace).re) ≤
      (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * ‖(u : Matrix n n ℂ) - 1‖ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
  have e1 : (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) - ((u : Matrix n n ℂ).trace).re) =
      1 - (Fintype.card n : ℝ)⁻¹ * ((u : Matrix n n ℂ).trace).re := by
    field_simp
  have e2 : (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * ‖(u : Matrix n n ℂ) - 1‖ ^ 2 / 2) =
      ‖(u : Matrix n n ℂ) - 1‖ ^ 2 / 2 := by
    field_simp
  linarith

/-- **The squared distance to `1` is at most `2n` times the Wilson energy**: `‖u - 1‖² ≤
Re tr ((u - 1)ᴴ (u - 1)) = 2 (n - Re tr u)` (`Matrix.UnitaryGroup.two_mul_card_sub_re_trace`). -/
theorem norm_sub_one_sq_le_normalizedWilsonEnergy [Nonempty n] (u : unitary (Matrix n n ℂ)) :
    ‖(u : Matrix n n ℂ) - 1‖ ^ 2 ≤ 2 * Fintype.card n * normalizedWilsonEnergy n u := by
  have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self ((u : Matrix n n ℂ) - 1)
  have h2 := Matrix.UnitaryGroup.two_mul_card_sub_re_trace (𝕜 := ℂ) u
  simp only [RCLike.re_to_complex] at h1 h2
  rw [normalizedWilsonEnergy, re_inv_card_mul_trace]
  have e : 2 * (Fintype.card n : ℝ) *
      (1 - (Fintype.card n : ℝ)⁻¹ * ((u : Matrix n n ℂ).trace).re) =
      2 * ((Fintype.card n : ℝ) - ((u : Matrix n n ℂ).trace).re) := by
    field_simp
  rw [e, h2]
  exact h1

end Energy

/-! ### The data freeze the links of layer `0` -/

section Frozen

/-- **The data freeze the links of layer `0` meeting `Ω 0`** (CMP 102b (1985) (3) at `j = 0`):
a link with an end point in `Ω 0` and both end points of layer `0` is a retained bond of the
finest level, so two finest fields with the same mixed data agree on it. The case of a link
whose first end point lies in `Ω 0` is `apply_eq_of_mixedData_eq_of_layer_eq_zero`. -/
theorem apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U U' : LevelField ι n L N K} (h : mixedData Ω U = mixedData Ω U')
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (h0 : Multiscale.layer K Ω l.site = 0)
    (h0' : Multiscale.layer K Ω (l.target (Pi.single · 1)) = 0) : U l = U' l := by
  rcases hl with hl | hl
  · exact apply_eq_of_mixedData_eq_of_layer_eq_zero h hl h0 h0'
  have hnin {x : ι → ZMod (towerSize L N K)} (hx : Multiscale.layer K Ω x = 0) :
      x ∉ levelInnerSites L N K Ω (Fin.last K) := by
    intro hin
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hin
    change Multiscale.layer K Ω (towerIndex L N K K y) = 0 at hx
    rw [towerIndex_self] at hx
    have := (Finset.mem_filter.1 hy).2
    simp only [Fin.val_last, Nat.sub_self, hx] at this
    omega
  have hmem : l ∈ retainedBonds L N K Ω (Fin.last K) := by
    rw [mem_retainedBonds]
    refine ⟨Or.inr (Finset.mem_image.2 ⟨l.target (Pi.single · 1), Finset.mem_filter.2
      ⟨hl, by simp [h0']⟩, towerIndex_self _⟩), hnin h0, hnin h0'⟩
  have h' := congrFun (congrFun h (Fin.last K)) ⟨l, hmem⟩
  change finestAverage L N K U l = finestAverage L N K U' l at h'
  rwa [finestAverage_self_apply, finestAverage_self_apply] at h'

end Frozen

/-! ### Geometry of the separation -/

section Geometry

omit [NeZero L] [NeZero N] in
/-- **Two corners of a plaquette are at graph distance at most `2`** on the torus. -/
theorem dist_le_two_of_mem_corners {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    {q q' : ι → ZMod (towerSize L N K)} (hq : q ∈ p.corners (Pi.single · 1))
    (hq' : q' ∈ p.corners (Pi.single · 1)) :
    (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist q q'
      ≤ 2 := by
  rw [corners_eq] at hq hq'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq hq'
  exact Multiscale.dist_le_two_of_square_corners p.site p.dir1 p.dir2 hq hq'

/-- **A site within graph distance `ϱ` of a site of positive layer lies in `Ω 0`** (the
separation of the domain sequence at `j = 0`, `IsDomainSequence.layer_eq_zero_of_dist_le`). -/
theorem mem_of_dist_le_of_layer_ne_zero {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {x y : ι → ZMod (towerSize L N K)} (hy : Multiscale.layer K Ω y ≠ 0)
    (hd : ((addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ ϱ) : x ∈ Ω 0 := by
  by_contra hx
  exact hy (hΩ.layer_eq_zero_of_dist_le hx hd)

/-- **The truncated maximal domains of a union of cubes of side `M₁` form a domain sequence.** -/
theorem isDomainSequence_maximalDomainsUpTo {M₁ m : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΞ : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
      x ∈ Ξ → y ∈ Ξ) :
    IsDomainSequence L N K M₁ ϱ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) := by
  unfold maximalDomainsUpTo
  refine isDomainSequence_truncatedDomains (isDomainSequence_maximalDomains hϱ ?_) m
  intro x y hxy hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hΞ x y (by simpa using hxy) hx

end Geometry

/-! ### The minimisers for the data of a field flat on `X` -/

section Minimiser

/-- **A minimiser for the data of a field `δ`-flat on `X` is `C δ`-flat on `X`**, with
`C = n |plaquettes| + 1` (on a fixed torus): for a domain sequence with `Ω₀ = X`, separation
`ϱ ≥ 4` and data reading only the links meeting `X` (DATA-X), a `G`-valued `U` whose plaquettes on
`X` are within `δ` of `1`, with `δ` below the plaquette thresholds `ε₀ L^{-2j}` and `|ι| 2δ`
below the link thresholds `ε₀ L^{-3j}` of the class (6) at every layer `j ≤ K`, and a minimiser
`W` on the domain (`IsDomainMinimiser`, link observable Bałaban's `D⋆ ∂U`) for the data of a field
`V` equal to `U` on the links meeting `X`: every plaquette contained in `X` has
`|W(∂p) - 1| ≤ C δ`. The competitor is `U` on the links meeting `X` and `W` elsewhere; it lies in
the class (6) (on a plaquette or a link whose plaquettes have all corners of layer `0` it is `W`,
the data freezing `W` on the links of layer `0`; otherwise the plaquettes lie in `X`, where it is
`U`) and has the data of `V`, so the action of `W` on `Ω₀` is at most `|plaquettes| δ² / 2`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser [Nonempty n] {M : ℕ}
    {ε₀ ϱ δ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΩ0 : (Ω 0 : Set (ι → ZMod (towerSize L N K))) = Ξ)
    (hdata : ∀ V V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → V l = V' l) →
      mixedData Ω V = mixedData Ω V')
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hε₀ : 0 < ε₀) (hδ : 0 ≤ δ)
    (hUδ : PlaquettesNearOne (Pi.single · 1) Ξ δ (Unitary.toUnits ∘ U))
    (hδp : δ ≤ ε₀ * levelSpacing L K ^ 2)
    (hδl : Fintype.card ι * (2 * δ) < ε₀ * levelSpacing L K ^ 3)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l)
    (hW : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) (mixedData Ω V) W)
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : p.corners (Pi.single · 1) ⊆ Ξ) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        δ := by
  classical
  have hL : 1 ≤ L := NeZero.one_le
  -- the plaquettes of `U` contained in `Ξ`
  have hUp : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      q.corners (Pi.single · 1) ⊆ Ξ →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
          < δ := by
    intro q hq
    have h := hUδ q (LatticePlaquette.isOn_of_corners_subset hq)
    have e : plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) q =
        Unitary.toUnits (plaquetteHolonomy (Pi.single · 1) U q) :=
      plaquetteHolonomy_toUnits (Pi.single · 1) U q
    rwa [e, Unitary.val_toUnits_apply] at h
  -- the competitor: `U` on the links meeting `Ξ`, `W` elsewhere
  let V' : LevelField ι n L N K := fun l ↦
    if l.Meets (Pi.single · 1) Ξ then (MonoidHom.mem_range.1 (hU l)).choose else W l
  have hV'U : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V' l = U l := by
    intro l hl
    change Matrix.specialUnitaryGroup.toUnitary (V' l) = U l
    simp only [V', ite_eq_left hl]
    exact (MonoidHom.mem_range.1 (hU l)).choose_spec
  have hV'V : ∀ l, l.Meets (Pi.single · 1) Ξ → V' l = V l := fun l hl ↦
    Subtype.ext ((toUnitaryLevelField_eq_iff.1 (hV'U l hl)).trans
      (toUnitaryLevelField_eq_iff.1 (hV l hl)).symm)
  have hdW : mixedData Ω W = mixedData Ω V := hW.2.1
  have hdV' : mixedData Ω V' = mixedData Ω V := hdata V' V hV'V
  have hfrozen : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      Multiscale.layer K Ω l.site = 0 → Multiscale.layer K Ω (l.target (Pi.single · 1)) = 0 →
        V' l = W l := by
    intro l h0 h0'
    by_cases hl : l.Meets (Pi.single · 1) Ξ
    · refine (hV'V l hl).trans ?_
      exact apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero hdW.symm
        (by rw [hΩ0]; exact hl) h0 h0'
    · simp only [V', ite_eq_right hl]
  have hlay : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0) →
        ∀ l ∈ q.links (Pi.single · 1), toUnitaryLevelField V' l = toUnitaryLevelField W l :=
    fun q hq l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary
      (hfrozen l (hq _ ⟨l, hl, Or.inl rfl⟩) (hq _ ⟨l, hl, Or.inr rfl⟩))
  -- a plaquette with a corner of positive layer lies in `Ξ`
  have hdeep : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ∀ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 →
        q.corners (Pi.single · 1) ⊆ Ξ := by
    intro q y hy hy0 x hx
    rw [← hΩ0]
    refine mem_of_dist_le_of_layer_ne_zero hΩ hy0
      ((Nat.cast_le (α := ℝ).2 (dist_le_two_of_mem_corners hx hy)).trans ?_)
    norm_num
    linarith
  have hVU : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      q.corners (Pi.single · 1) ⊆ Ξ →
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V') q =
          plaquetteHolonomy (Pi.single · 1) U q :=
    fun q hq ↦ plaquetteHolonomy_congr_of_isOn hV'U (LatticePlaquette.isOn_of_corners_subset hq)
  -- the competitor lies in the class (6)
  have hW1 := hW.1
  have hmem : V' ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω
      K (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField := by
    refine Set.mem_preimage.2 ⟨fun q hq ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases h : ∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0
      · rw [plaquetteHolonomy_congr_of_links (hlay q h)]
        exact hW1.1 q hq
      · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 := by
          by_contra hc
          exact h fun x hx ↦ by_contra fun hx0 ↦ hc ⟨x, hx, hx0⟩
        have hq' := hdeep q y hy hy0
        rw [hVU q hq']
        refine (hUp q hq').trans_le (hδp.trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L K)
          (levelSpacing_anti hL (plaquetteLayer_le _ K Ω q)) 2) hε₀.le
    · by_cases h : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          l ∈ q.links (Pi.single · 1) →
            ∀ x ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω x = 0
      · rw [plaquetteDivergence_congr_of_links (Pi.single · 1) 1 fun q hq ↦ hlay q (h q hq)]
        exact hW1.2 l hl
      · obtain ⟨q, hlq, y, hy, hy0⟩ : ∃ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            l ∈ q.links (Pi.single · 1) ∧
              ∃ y ∈ q.corners (Pi.single · 1), Multiscale.layer K Ω y ≠ 0 := by
          by_contra hc
          exact h fun q hq x hx ↦ by_contra fun hx0 ↦ hc ⟨q, hq, x, hx, hx0⟩
        have hly := dist_le_two_of_mem_corners (⟨l, hlq, Or.inl rfl⟩ :
          l.site ∈ q.corners (Pi.single · 1)) hy
        have hin : ∀ r : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            r.Meets (Pi.single · 1) {l.site} → r.corners (Pi.single · 1) ⊆ Ξ := by
          intro r hr x hx
          obtain ⟨z, hz, hzl⟩ := LatticePlaquette.meets_iff_exists_mem_corners.1 hr
          rw [Set.mem_singleton_iff] at hzl
          subst hzl
          rw [← hΩ0]
          refine mem_of_dist_le_of_layer_ne_zero hΩ hy0 ?_
          have h1 := dist_le_two_of_mem_corners hx hz
          have h4 := (Multiscale.torus_connected (ι := ι) (n := towerSize L N K)).dist_triangle
            (u := x) (v := l.site) (w := y)
          have h5 : (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y ≤ 4 := by omega
          refine (Nat.cast_le (α := ℝ).2 h5).trans ?_
          norm_num
          linarith
        have hb := norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hδ
          (toUnitaryLevelField V') l fun r hr _ ↦ by
            rw [hVU r (hin r hr)]
            exact (hUp r (hin r hr)).le
        refine hb.trans_lt (hδl.trans_le ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L K)
          (levelSpacing_anti hL (linkLayer_le _ K Ω l)) 3) hε₀.le
  -- the action of the competitor on `Ω₀`
  have hact : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) V' ≤
      Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) * (δ ^ 2 / 2) := by
    unfold domainWilsonAction
    calc _ ≤ ∑ _q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, δ ^ 2 / 2 :=
          Finset.sum_le_sum fun q _ ↦ ?_
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs with hq
    · rw [hΩ0] at hq
      rw [hVU q hq]
      refine (normalizedWilsonEnergy_le_norm_sub_one_sq _).trans ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hUp q hq).le 2
      linarith
    · positivity
  have hmin : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W ≤
      domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) V' :=
    hW.2.2 V' hmem hdV'
  -- one plaquette of `W`
  have hp0 : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [hΩ0]
    exact hp
  have hle : normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
      ≤ domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W := by
    unfold domainWilsonAction
    refine le_trans ?_ (Finset.single_le_sum (fun q _ ↦ ?_) (Finset.mem_univ p))
    · rw [ite_eq_left hp0]
    · split_ifs
      exacts [normalizedWilsonEnergy_nonneg _, le_rfl]
  set E := normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
  set cP : ℝ := (Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : ℝ)
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hcP : (0 : ℝ) ≤ cP := Nat.cast_nonneg _
  have h1 := norm_sub_one_sq_le_normalizedWilsonEnergy
    (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p)
  have hE : E ≤ cP * (δ ^ 2 / 2) := (hle.trans hmin).trans hact
  have hx : Fintype.card n * cP ≤ (Fintype.card n * cP + 1) ^ 2 := by
    have := mul_nonneg hn hcP
    nlinarith
  have hsq : ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ^ 2 ≤ ((Fintype.card n * cP + 1) * δ) ^ 2 :=
    calc _ ≤ 2 * Fintype.card n * E := h1
      _ ≤ 2 * Fintype.card n * (cP * (δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (Fintype.card n * cP) * δ ^ 2 := by ring
      _ ≤ (Fintype.card n * cP + 1) ^ 2 * δ ^ 2 :=
          mul_le_mul_of_nonneg_right hx (sq_nonneg δ)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) hδ) two_ne_zero).1 hsq

/-- **The bounds (1.16) on `Y` for the minimisers for the data of a field flat on `X`**, for `Y`
whose plaquettes lie in `X` (`X ⊇` the closed star of `Y`): the plaquettes meeting `Y` are within
`C δ` of `1` (`norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser`), and the current at the
spacing `ζ` on the links meeting `Y` is at most `ζ⁻³ |ι| 2 ‖π‖ C δ` (`norm_current_le_of_meets`). -/
theorem towerBounds_of_isDomainMinimiser [Nonempty n] {M : ℕ} {ε₀ ϱ δ ζ c₁ c₂ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {Ξ Y : Set (ι → ZMod (towerSize L N K))}
    (hΩ0 : (Ω 0 : Set (ι → ZMod (towerSize L N K))) = Ξ)
    (hdata : ∀ V V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → V l = V' l) →
      mixedData Ω V = mixedData Ω V')
    (hY : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) Y →
      p.corners (Pi.single · 1) ⊆ Ξ)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hε₀ : 0 < ε₀) (hδ : 0 ≤ δ)
    (hUδ : PlaquettesNearOne (Pi.single · 1) Ξ δ (Unitary.toUnits ∘ U))
    (hδp : δ ≤ ε₀ * levelSpacing L K ^ 2)
    (hδl : Fintype.card ι * (2 * δ) < ε₀ * levelSpacing L K ^ 3)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l)
    (hW : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) (mixedData Ω V) W)
    (hζ : 0 < ζ)
    (hc₁ : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      δ < c₁)
    (hc₂ : (ζ ^ 3)⁻¹ * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        δ)))) < c₂) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) ζ c₁ c₂ Y
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) := by
  have key : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) Y →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
          δ :=
    fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isDomainMinimiser hΩ hϱ hΩ0 hdata hU hε₀ hδ
      hUδ hδp hδl hV hW (hY p hp)
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · rw [plaquetteHolonomy_toUnits, Unitary.val_toUnits_apply]
    exact (key p hp).trans_lt hc₁
  · have e : (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) =
        Unitary.toUnits ∘ toUnitaryLevelField W := rfl
    rw [e, current_toUnits]
    refine (norm_current_le_of_meets (Pi.single · 1) (Matrix.tracelessPartCLM n) hζ
      (mul_nonneg (by positivity) hδ) (toUnitaryLevelField W) l fun p h1 h2 ↦ key p ?_).trans_lt
      hc₂
    rcases hl with hl | hl
    · exact h1.mono (Set.singleton_subset_iff.2 hl)
    · exact h2.mono (Set.singleton_subset_iff.2 hl)

end Minimiser


/-! ### The real half of the tower condition (iv) -/

section Real

/-- **Eventually as `x → 0⁺`, `A x < B`** for `B > 0`. -/
theorem eventually_mul_lt_of_pos {A B : ℝ} (hB : 0 < B) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), A * x < B := by
  have h : Tendsto (fun x : ℝ ↦ A * x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ A) (𝓝 0) (𝓝 A)).mul tendsto_id
  exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hB)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- The arithmetic of the current bound: `L^{3m} Q ξ² < α₀ (L^m ξ)²` for `m ≤ K`, `L^K Q < α₀`. -/
theorem current_lt_of_pow_mul_lt {m : ℕ} (hL1 : 1 ≤ L) (hmK : m ≤ K) {Q α₀ ξ : ℝ}
    (hQ0 : 0 ≤ Q) (hξ : 0 < ξ) (h4 : (L : ℝ) ^ K * Q < α₀) :
    (levelSpacing L m ^ 3)⁻¹ * (Q * ξ ^ 2) < α₀ * ((L : ℝ) ^ m * ξ) ^ 2 := by
  have hs : (levelSpacing L m ^ 3)⁻¹ = ((L : ℝ) ^ m) ^ 3 := by
    rw [levelSpacing, inv_pow, inv_inv]
  have hLm : (L : ℝ) ^ m * Q < α₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast hL1) hmK) hQ0) h4
  have hL0 : (0 : ℝ) < (L : ℝ) ^ m := pow_pos (by exact_mod_cast hL1) m
  have e1 : (levelSpacing L m ^ 3)⁻¹ * (Q * ξ ^ 2) =
      ((L : ℝ) ^ m) ^ 2 * ξ ^ 2 * ((L : ℝ) ^ m * Q) := by
    rw [hs]
    ring
  have e2 : α₀ * ((L : ℝ) ^ m * ξ) ^ 2 = ((L : ℝ) ^ m) ^ 2 * ξ ^ 2 * α₀ := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hLm (by positivity)

/-- **The real half of the tower condition (iv)** (CMP 109 (1.16), "the same bounds hold for
`U`"; the estimates (1.17) at the real data, on a fixed torus): at a decomposition `𝐔 =
exp (i ξ A′) U` satisfying (i)–(iii) on `X` (the sites of the cubes `X_c` of level `j`) with a
radius `α₀′` small enough for the torus (the four smallness conditions; `C = n |plaquettes| + 1`),
for separation `ϱ ≥ max(L, 4)` and big blocks `M₁` dividing the cubes `M L^j`, on every level
`m ≤ K` every real axial minimiser of the maximal subsequence `{Ω₀, …, Ω_m}` of `X` with the data
of a field equal to `U` on the links meeting `X` satisfies the bounds (1.16) on `X̃^{-2}`:
plaquettes within `α₀ ξ²` of `1`, current at the spacing `L^{-m}` below `α₀ (L^m ξ)²`. -/
theorem towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiser ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (mixedData (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V)
      W) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞdef
  have hΞ : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
      x ∈ Ξ → y ∈ Ξ := by
    obtain ⟨c, hc⟩ := hM
    intro x y hxy hx
    have hidx : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y =
        cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x := by
      funext μ
      simp only [cubeIndex, hc, ← Nat.div_div_eq_div_mul, hxy μ]
    change cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y ∈
      (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    rw [hidx]
    exact hx
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hL1 : 1 ≤ L := NeZero.one_le
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (NeZero.pos L) j
  have hξ1 : levelSpacing L j ≤ 1 := by
    have h := levelSpacing_anti hL1 (Nat.zero_le j)
    simpa [levelSpacing] using h
  have hξ2 : levelSpacing L j ^ 2 ≤ 1 := pow_le_one₀ hξ.le hξ1
  have hδ : 0 ≤ α₀' * levelSpacing L j ^ 2 := mul_nonneg hα₀' (sq_nonneg _)
  have hδ1 : α₀' * levelSpacing L j ^ 2 ≤ α₀' := mul_le_of_le_one_right hα₀' hξ2
  refine towerBounds_of_isDomainMinimiser (isDomainSequence_maximalDomainsUpTo hϱ0 hΞ) hϱ
    (coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m)
    (fun V V' h ↦ mixedData_maximalDomainsUpTo_congr hϱL hΞ m h)
    (fun p hp ↦ LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _))))
    hd.1 hε₀ hδ hd.2.2.1.1 (hδ1.trans h1) ?_ hV hW.1 (levelSpacing_pos (NeZero.pos L) m) ?_ ?_
  · refine lt_of_le_of_lt ?_ h2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ1 zero_le_two)
      (Nat.cast_nonneg _)
  · have := mul_lt_mul_of_pos_right h3 (pow_pos hξ 2)
    linarith
  · convert current_lt_of_pow_mul_lt hL1 hmK (by positivity) hξ h4 using 2
    ring

end Real

end LargeField

/-! ### Reduction of CMP 109 p. 262 to the continuation half -/

namespace BalabanParameters

/-- **Reduction of CMP 109 p. 262** (`RegularPairsInDomains`: the regular pairs at smaller radii
lie in Bałaban's domains on the levels `j ≤ p` of the torus `(ℤ/2L^p)⁴`) **to the continuation
half of the tower condition (iv)** (`hb`, the owed input: for all small `α₀′`, at every
decomposition satisfying (i)–(iii) at `α₀′, α₁′` on a level `j ≤ p`, every analytic continuation
`U_m(V)` along the twist tube satisfies the bounds (1.16) at the twist `A′`; CMP 102b Proposition 9
with CMP 109 (1.17); Divergences row of `regularPairsInDomains`). The real half is proved
(`towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser`, at `α₀′` small for the
torus), for `ε₀, α₀ > 0`, `c_G ≥ 0`, `L ≤ R₁`, `4 ≤ R₁`, `M₁ ≤ M` and `0 < α₁′ ≤ α₁`. -/
theorem regularPairsInDomains_of_forall_isAxialContinuation (𝔭 : BalabanParameters)
    {N L p : ℕ} [NeZero L] [NeZero N] (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomains N L p := by
  have hC1 : 1 ≤ (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ) := by
    have : (0 : ℝ) ≤ Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) := by positivity
    linarith
  have hs : 0 < levelSpacing L p := levelSpacing_pos (NeZero.pos L) p
  obtain ⟨α₀', hb', hpos, h1, h2, h3, h4⟩ := (hb.and (eventually_mem_nhdsWithin.and
    ((LargeField.eventually_mul_lt_of_pos (A := 1) (by positivity :
      0 < 𝔭.ε₀ * levelSpacing L p ^ 2)).and
    ((LargeField.eventually_mul_lt_of_pos (A := Fintype.card (Fin 4) * 2) (by positivity :
      0 < 𝔭.ε₀ * levelSpacing L p ^ 3)).and
    ((LargeField.eventually_mul_lt_of_pos (A := (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)) hα₀).and
    (LargeField.eventually_mul_lt_of_pos (A := (L : ℝ) ^ p * (Fintype.card (Fin 4) *
      (2 * (‖Matrix.tracelessPartCLM (Fin N)‖ * (Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)))))
      hα₀)))))).exists
  have hpos' : 0 < α₀' := hpos
  have hle : α₀' ≤ 𝔭.α₀ := by
    have := le_mul_of_one_le_left hpos'.le hC1
    linarith
  refine ⟨α₀', α₁', hpos', hα₁', fun j hj Xc P hP ↦ ?_⟩
  obtain ⟨u, hu, U, A', hd⟩ := hP
  unfold analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  have hbb : 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * α₀' ≤ 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * 𝔭.α₀ :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨u, hu, U, A', hd.mono subset_rfl hle hα₁ hle le_rfl hbb, fun m hm1 hmj ↦
    ⟨fun F hF ↦ hb' j hj Xc U A' _ hd m hm1 hmj F hF, fun V hV W hW ↦ ?_⟩⟩
  have hM : L ^ 𝔭.m₁' ∣ L ^ 𝔭.m' * L ^ j := (pow_dvd_pow L hm₁).trans (dvd_mul_right _ _)
  refine LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiser hε₀ hϱL hϱ hM
    (hmj.trans hj) hpos'.le (by linarith) (by linarith) (by linarith) ?_ hd hV hW
  linarith

/-- **Witness of `RegularPairsInDomains`** (its hypotheses are consistent; the owed input `hb` of
`regularPairsInDomains_of_forall_isAxialContinuation` is vacuous at `p = 0`): on the torus of
depth `0` the only level is `j = 0`, where the tower condition (iv) has no level `1 ≤ m ≤ j`, so
the regular pairs at the radii `α₀, α₁` lie in Bałaban's domains. -/
theorem regularPairsInDomains_zero (𝔭 : BalabanParameters) {N L : ℕ} [NeZero L]
    (hα₀ : 0 < 𝔭.α₀) (hα₁ : 0 < 𝔭.α₁) : 𝔭.RegularPairsInDomains N L 0 := by
  refine ⟨𝔭.α₀, 𝔭.α₁, hα₀, hα₁, fun j hj Xc P hP ↦ ?_⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  obtain ⟨u, hu, U, A', hd⟩ := hP
  unfold analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  exact ⟨u, hu, U, A', hd, fun m hm1 hmj ↦ absurd (hm1.trans hmj) (by omega)⟩

end BalabanParameters

end LatticeGauge
