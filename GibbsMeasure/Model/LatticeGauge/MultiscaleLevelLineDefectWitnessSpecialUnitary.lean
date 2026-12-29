/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitCounterexample
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# A curved `SU(n)` background in the plaquette class of the multiscale geometry

The hypothesis on the field of the block-spin theorems at the cubes of the print and of their
abstract forms (`IsUniformAveragingFrame`) is the variable-scale plaquette class
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`. The compiled non-flat instance
`Multiscale.exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one` is a central
background: its field takes values in `U(κ)` (a phase times the identity), not in `SU(n)`. This
file supplies a curved background at `SU(n)` for at least two colours. The two one-link host
lemmas hold for every group read through `φ : G →* unitary B`; the background is composed only at
`SU(n)`, where `1` is not isolated:

* `norm_plaquetteHolonomy_ite_sub_one_le`, `plaquetteHolonomy_ite_eq`: for every group `G`,
  homomorphism `φ : G →* unitary B` and lattice, the **one-link field** (`g` on one link `l₀`,
  `1` elsewhere) has every plaquette within `4 ‖φ g - 1‖` of `1`
  (`norm_coe_squareHolonomy_sub_one_le`), and its holonomy at the plaquette whose first link is
  `l₀` is `g` when the step in the second direction is not `0`;
* `Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial`: `1` is not isolated in
  `SU(n)` on at least two coordinates (the rank-`2` statement
  `Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt` at every rank), by the traceless
  generator `diag (eᵢ - eⱼ)` and its sine probe
  (`Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one`);
* `Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one`: **the `SU(n)`
  analogue of the central witness**: on `(ℤ/M)^ι`, `M ≥ 2`, for at least two colours and every
  `κ₀ > 0`, an `SU(n)`-field with every plaquette within `κ₀ ℓ(p)⁻²` of `1` (read through
  `SU(n) →* U(n)`) and its plaquette at the origin in a given plane not `1`.

The curvature of the one-link field sits on the plaquettes through `l₀`. No flux quantization is
asked, and the hypotheses are weaker than those of the central witness (`κ₀ > 0` and `M ≥ 2` in
place of `4π (L^k)² ≤ κ₀ M²` and `M ≥ 3`).

Searched (`command grep`, ruling 627, over the 27 roots of the lane's search script: every
`ports/GibbsMeasure-*` worktree, lgt, pinned Mathlib): an `SU(n)` statement `0 < ‖g - 1‖` at a
general rank (0 hits); `exists_norm_sub_one_pos_lt` (only the rank-`2` statement and its copies);
a one-link (`Pi.mulSingle`) field with its plaquettes (0 hits); the carrier's one-link
`SU(2)` field built inside the proof of `exists_cube_nonflat_mixedCurvature_instance`
(`BlockAverageClassMixedCurvatureOnDefined`) is the special case `n = 2` of the two host lemmas.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`1` is not isolated in `SU(n)`** on at least two coordinates: for every `r > 0` there is
`g ∈ SU(n)` with `0 < ‖g - 1‖ < r` (`g = exp (i t t₀)` with `t₀ = diag (eᵢ - eⱼ)` traceless of
norm at most `1` and `t = min r 1 / 2`; the probe of
`Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one` reads `sin t > 0` at `g - 1`,
and `‖g - 1‖ ≤ ‖t t₀‖ ≤ t` by `Unitary.norm_expUnitary_sub_one_le`). -/
theorem exists_norm_sub_one_pos_lt_of_nontrivial [Nontrivial n] {r : ℝ} (hr : 0 < r) :
    ∃ g : specialUnitaryGroup n ℂ, 0 < ‖(g : Matrix n n ℂ) - 1‖ ∧
      ‖(g : Matrix n n ℂ) - 1‖ < r := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨t₀, htr, hnorm, φ, hφ, hφt⟩ := exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one hij
  set t : ℝ := min r 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htr' : t < r := by
    have := min_le_left r 1
    linarith
  have htπ : t < Real.pi := by
    have := min_le_right r 1
    linarith [Real.two_le_pi]
  have hmem : ((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈
      specialUnitaryGroup n ℂ := by
    rw [selfAdjoint.expUnitary_coe]
    refine exp_I_smul_mem_specialUnitaryGroup (t • t₀).2 ?_
    rw [selfAdjoint.val_smul, trace_smul, htr, smul_zero]
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · change 0 < ‖((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have h1 := φ.le_opNorm
      (((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)
    rw [hφt t, Real.norm_eq_abs, abs_of_pos hs] at h1
    have h3 : ‖φ‖ * ‖((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤
        ‖((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hφ
    exact lt_of_lt_of_le hs (h1.trans h3)
  · change ‖((selfAdjoint.expUnitary (t • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r
    refine (Unitary.norm_expUnitary_sub_one_le (t • t₀)).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖t₀‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hnorm ht0.le
      _ < r := by linarith

end Matrix.specialUnitaryGroup

namespace LatticeGauge

section OneLink

variable {X ι G B : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Group G]
  [CStarAlgebra B]

/-- **The plaquettes of a one-link field are within four link defects of `1`**: for a group
homomorphism `φ : G →* unitary B`, the field equal to `g` on one link `l₀` and to `1` elsewhere
has every plaquette within `4 ‖φ g - 1‖` of `1`, read through `φ`
(`norm_coe_squareHolonomy_sub_one_le`). -/
theorem norm_plaquetteHolonomy_ite_sub_one_le (φ : G →* unitary B) (e : ι → X)
    (l₀ : LatticeLink X ι) (g : G) (p : LatticePlaquette X ι) :
    ‖((φ (plaquetteHolonomy e (fun l ↦ if l = l₀ then g else 1) p) : unitary B) : B) - 1‖ ≤
      4 * ‖((φ g : unitary B) : B) - 1‖ := by
  have hl : ∀ l : LatticeLink X ι, ‖((φ (if l = l₀ then g else 1) : unitary B) : B) - 1‖ ≤
      ‖((φ g : unitary B) : B) - 1‖ := by
    intro l
    split_ifs
    · exact le_rfl
    · rw [map_one, OneMemClass.coe_one, sub_self, norm_zero]
      exact norm_nonneg _
  have h := norm_coe_squareHolonomy_sub_one_le e (fun l ↦ φ (if l = l₀ then g else 1)) p.site
    p.dir1 p.dir2
  have hmap : φ (plaquetteHolonomy e (fun l ↦ if l = l₀ then g else 1) p) =
      squareHolonomy e (fun l ↦ φ (if l = l₀ then g else 1)) p.site p.dir1 p.dir2 := by
    simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [hmap]
  linarith [hl ⟨p.site, p.dir1⟩, hl ⟨p.site + e p.dir1, p.dir2⟩,
    hl ⟨p.site + e p.dir2, p.dir1⟩, hl ⟨p.site, p.dir2⟩]

/-- **The holonomy of a one-link field at a plaquette through its link**: if `e ν ≠ 0` and
`μ < ν`, the field equal to `g` on `⟨x, μ⟩` and to `1` elsewhere has holonomy `g` at the
plaquette `⟨x, μ, ν⟩` (its other three links are not `⟨x, μ⟩`). -/
theorem plaquetteHolonomy_ite_eq (e : ι → X) {μ ν : ι} (hμν : μ < ν) (he : e ν ≠ 0) (x : X)
    (g : G) :
    plaquetteHolonomy e (fun l ↦ if l = ⟨x, μ⟩ then g else 1) ⟨x, μ, ν, hμν⟩ = g := by
  have h2 : (⟨x + e μ, ν⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦
    hμν.ne' (congrArg LatticeLink.dir h)
  have h3 : (⟨x + e ν, μ⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦
    he (by simpa using congrArg LatticeLink.site h)
  have h4 : (⟨x, ν⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦
    hμν.ne' (congrArg LatticeLink.dir h)
  simp [plaquetteHolonomy, squareHolonomy, h2, h3, h4]

end OneLink

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A curved `SU(n)` background in the plaquette class** (the `SU(n)` analogue of
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`, whose background is central
in `U(κ)`): on `(ℤ/M)^ι`, `M ≥ 2`, for at least two colours, directions `μ₀ < ν₀`, a multiscale
depth `k` with `L ≥ 1`, any domains `Ω` and `κ₀ > 0`, there is an `SU(n)`-field with every
plaquette within `κ₀ ℓ(p)⁻²` of `1` (read through `SU(n) →* U(n)`) whose plaquette at the origin
in the plane `(μ₀, ν₀)` is not `1`. The field is `g` on the link `⟨0, μ₀⟩` and `1` elsewhere, for
`g ∈ SU(n)` with `0 < ‖g - 1‖ < κ₀ / (4 (L^k)²)`
(`Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial`): its plaquettes are within
`4 ‖g - 1‖` of `1` (`norm_plaquetteHolonomy_ite_sub_one_le`), `ℓ ≤ L^k`, and its holonomy at
`⟨0, μ₀, ν₀⟩` is `g` (`plaquetteHolonomy_ite_eq`). No flux quantization is asked. -/
theorem exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one [Nontrivial n]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} (hL : 1 ≤ L)
    (Ω : ℕ → Finset (ι → ZMod M)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ U : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ₀ / layerScale L k Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hLk : (0 : ℝ) < ((L : ℝ) ^ k) ^ 2 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  obtain ⟨g, hg0, hgr⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial
    (n := n) (r := κ₀ / (4 * ((L : ℝ) ^ k) ^ 2)) (by positivity)
  have hg1 : g ≠ 1 := fun h ↦ by
    subst h
    simp at hg0
  have : Fact (1 < M) := ⟨hM⟩
  have he : (Pi.single ν₀ (1 : ZMod M) : ι → ZMod M) ≠ 0 := fun h ↦ by
    have h' := congrFun h ν₀
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact one_ne_zero h'
  refine ⟨fun l ↦ if l = ⟨0, μ₀⟩ then g else 1, fun p ↦ ?_, ?_⟩
  · have h := norm_plaquetteHolonomy_ite_sub_one_le (Matrix.specialUnitaryGroup.toUnitary (n := n))
      (Pi.single · (1 : ZMod M)) (⟨0, μ₀⟩ : LatticeLink (ι → ZMod M) ι) g p
    refine h.trans ?_
    rw [Matrix.specialUnitaryGroup.coe_toUnitary]
    have hℓ : layerScale L k Ω p.site ^ 2 ≤ ((L : ℝ) ^ k) ^ 2 := by
      have h0 : 0 ≤ layerScale L k Ω p.site := (layerScale_pos (by omega) p.site).le
      refine pow_le_pow_left₀ h0 ?_ 2
      exact pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω p.site)
    calc 4 * ‖(g : Matrix n n ℂ) - 1‖ ≤ 4 * (κ₀ / (4 * ((L : ℝ) ^ k) ^ 2)) := by linarith
      _ = κ₀ / ((L : ℝ) ^ k) ^ 2 := by field_simp
      _ ≤ κ₀ / layerScale L k Ω p.site ^ 2 :=
          div_le_div_of_nonneg_left hκ₀.le (pow_pos (layerScale_pos (by omega) p.site) 2) hℓ
  · rw [plaquetteHolonomy_ite_eq _ hμν he 0 g]
    exact hg1

end Multiscale

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_ite_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteHolonomy_ite_sub_one_le

/-- info:
'LatticeGauge.plaquetteHolonomy_ite_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteHolonomy_ite_eq

/-- info:
'LatticeGauge.Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
