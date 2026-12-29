/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.LayerCurlNormBackground
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian

/-!
# The staple stencils of the domains and the norm (43)

T. Bałaban, CMP 99 (1985), 75, (1.139)–(1.140), and CMP 102 (1985), 277, (43): on the sets
`Ξ_j = {y | L^j ≤ L ℓ(y)}`, which contain the staple sites of every link meeting `Ω_j`, the
values, the covariant differences and the plaquettes are bounded at the scale `L^{-j}`.

* `pow_le_mul_layerScale_stencil_of_meets`: the staple sites of a link meeting `Ω_j` lie in `Ξ_j`;
* `norm_toFun_le_of_pow_le_mul_layerScale`, `norm_covariantGrad_one_le_of_pow_le_mul_layerScale`,
  `norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale`: the values, the covariant
  differences and the plaquettes on `Ξ_j` (the hypotheses of `twistField_mem_domainRegularSet`).
-/

@[expose] public section

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The staple sites of a link meeting `Ω_j` have scale at least `L^{j-1}`**: for a domain
sequence separated by `ϱ ≥ 4 L`, `j ≤ K` and a link `⟨x, μ⟩` with an end point in `Ω_j`, each of
`x`, `x + e μ`, `x ± e ν`, `x + e μ - e ν` has `L^j ≤ L ℓ`. -/
theorem pow_le_mul_layerScale_stencil_of_meets {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) {j : ℕ} (hjK : j ≤ K)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω j : Set (ι → ZMod (towerSize L N K)))) (ν : ι) :
    (L : ℝ) ^ j ≤ L * layerScale L K Ω l.site ∧
      (L : ℝ) ^ j ≤ L * layerScale L K Ω (l.site + Pi.single l.dir 1) ∧
      (L : ℝ) ^ j ≤ L * layerScale L K Ω (l.site + Pi.single ν 1) ∧
      (L : ℝ) ^ j ≤ L * layerScale L K Ω (l.site - Pi.single ν 1) ∧
      (L : ℝ) ^ j ≤ L * layerScale L K Ω (l.site + Pi.single l.dir 1 - Pi.single ν 1) := by
  have hL1 : 1 ≤ L := NeZero.one_le
  have key : ∀ z ∈ Ω j, ∀ y, torusDist z y ≤ 2 → (L : ℝ) ^ j ≤ L * layerScale L K Ω y :=
    fun z hz y hy ↦ (pow_le_layerScale_of_mem hL1 hjK hz).trans
      (layerScale_le_mul_of_torusDist_le_two hL1 hΩ.isMultiscaleGeometry.nested
        hΩ.separated_of_one_le hϱ hy)
  have h1 : ∀ (y : ι → ZMod (towerSize L N K)) (α : ι), torusDist y (y + Pi.single α 1) ≤ 1 :=
    fun y α ↦ torusDist_add_single_le y α
  have h2 : ∀ (y : ι → ZMod (towerSize L N K)) (α : ι), torusDist y (y - Pi.single α 1) ≤ 1 :=
    fun y α ↦ by
      have h := h1 (y - Pi.single α 1) α
      rw [sub_add_cancel, torusDist_comm] at h
      exact h
  rcases hl with h | h
  · have hz : l.site ∈ Ω j := h
    obtain ⟨d0, d1, d2, d3, d4⟩ := torusDist_stencil_le_two l.site l.dir ν
    exact ⟨key _ hz _ d0, key _ hz _ d1, key _ hz _ d2, key _ hz _ d3, key _ hz _ d4⟩
  · have hz : l.site + Pi.single l.dir 1 ∈ Ω j := h
    have e1 : torusDist (l.site + Pi.single l.dir 1) l.site ≤ 1 := by
      rw [torusDist_comm]
      exact h1 _ _
    have e0 : torusDist (l.site + Pi.single l.dir 1) (l.site + Pi.single l.dir 1) ≤ 2 := by
      rw [torusDist_self]
      norm_num
    have e2 : torusDist (l.site + Pi.single l.dir 1) (l.site + Pi.single ν 1) ≤ 2 := by
      linarith [torusDist_triangle (l.site + Pi.single l.dir 1) l.site (l.site + Pi.single ν 1),
        h1 l.site ν]
    have e3 : torusDist (l.site + Pi.single l.dir 1) (l.site - Pi.single ν 1) ≤ 2 := by
      linarith [torusDist_triangle (l.site + Pi.single l.dir 1) l.site (l.site - Pi.single ν 1),
        h2 l.site ν]
    have e4 : torusDist (l.site + Pi.single l.dir 1)
        (l.site + Pi.single l.dir 1 - Pi.single ν 1) ≤ 2 := by
      linarith [h2 (l.site + Pi.single l.dir 1) ν]
    exact ⟨key _ hz _ (e1.trans (by norm_num)), key _ hz _ e0, key _ hz _ e2, key _ hz _ e3,
      key _ hz _ e4⟩

/-- **The values on `Ξ_j`**: on a scaled space whose link weights are at least `ℓ`, a field `Z`
has `‖Z(l)‖ ≤ L ‖Z‖ L^{-j}` on the links with `L^j ≤ L ℓ(l.site)`. -/
theorem norm_toFun_le_of_pow_le_mul_layerScale {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Fintype P] {L n k : ℕ} [NeZero L] [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P V}
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l) (Z : ScaledSup S) {j : ℕ}
    {l : LatticeLink (ι → ZMod n) ι} (hl : (L : ℝ) ^ j ≤ L * layerScale L k Ω l.site) :
    ‖ScaledSup.toFun Z l‖ ≤ L * ‖Z‖ * ((L : ℝ) ^ j)⁻¹ := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have h1 : layerScale L k Ω l.site * ‖ScaledSup.toFun Z l‖ ≤ ‖Z‖ :=
    (mul_le_mul_of_nonneg_right (hS l) (norm_nonneg _)).trans (ScaledSup.weight_mul_norm_le Z l)
  have h2 := inv_le_mul_inv_of_le_mul (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j) hℓ hl
  calc ‖ScaledSup.toFun Z l‖ =
      (layerScale L k Ω l.site)⁻¹ * (layerScale L k Ω l.site * ‖ScaledSup.toFun Z l‖) :=
        (inv_mul_cancel_left₀ hℓ.ne' _).symm
    _ ≤ (L * ((L : ℝ) ^ j)⁻¹) * ‖Z‖ :=
        mul_le_mul h2 h1 (mul_nonneg hℓ.le (norm_nonneg _)) (by positivity)
    _ = L * ‖Z‖ * ((L : ℝ) ^ j)⁻¹ := by ring

/-- **The covariant differences on `Ξ_j`**: on the covariant jet scaling with derivative weights at
least `ℓ²`, a field `Z` has `‖∇_ν Z(l)‖ ≤ L² ‖Z‖ L^{-2j}` (at `η = 1`) on the links with
`L^j ≤ L ℓ(l.site)`. -/
theorem norm_covariantGrad_one_le_of_pow_le_mul_layerScale {A : Type*} [CStarAlgebra A]
    {L n k : ℕ} [NeZero L] [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {w : LatticeLink (ι → ZMod n) ι → ℝ}
    (hw : ∀ l, 0 < w l) {w' : LatticeLink (ι → ZMod n) ι × ι → ℝ} (hw' : ∀ d, 0 ≤ w' d)
    (hw'' : ∀ d, layerScale L k Ω d.1.site ^ 2 ≤ w' d)
    (Z : ScaledSup (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W w hw w' hw'))
    {j : ℕ} (ν : ι) {l : LatticeLink (ι → ZMod n) ι}
    (hl : (L : ℝ) ^ j ≤ L * layerScale L k Ω l.site) :
    |(1 : ℝ)| * ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 W (ScaledSup.toFun Z) ν l‖ ≤
      (L : ℝ) ^ 2 * ‖Z‖ * ((L : ℝ) ^ j)⁻¹ ^ 2 := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have h2 := inv_le_mul_inv_of_le_mul (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j) hℓ hl
  have hd := derWeight_mul_norm_le_covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
    hw hw' (ScaledSup.toFun Z) l ν
  have hg : covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 W (ScaledSup.toFun Z) ν l =
      unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) -
        ScaledSup.toFun Z l := by
    rw [covariantGrad_apply, inv_one, one_smul, unitaryConj_apply]
  have h1 : layerScale L k Ω l.site ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩)
      (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) - ScaledSup.toFun Z l‖ ≤ ‖Z‖ :=
    (mul_le_mul_of_nonneg_right (hw'' (l, ν)) (norm_nonneg _)).trans hd
  rw [abs_one, one_mul, hg]
  calc ‖unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) -
        ScaledSup.toFun Z l‖ =
      (layerScale L k Ω l.site)⁻¹ ^ 2 * (layerScale L k Ω l.site ^ 2 *
        ‖unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) -
          ScaledSup.toFun Z l‖) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hℓ.ne', one_pow, one_mul]
    _ ≤ (L * ((L : ℝ) ^ j)⁻¹) ^ 2 * ‖Z‖ :=
        mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hℓ.le) h2 2) h1
          (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (sq_nonneg _)
    _ = (L : ℝ) ^ 2 * ‖Z‖ * ((L : ℝ) ^ j)⁻¹ ^ 2 := by ring

/-- **The plaquettes on `Ξ_j`**: if `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` for every plaquette, then
`‖W(∂p) - 1‖ ≤ L² α L^{-2j}` on the plaquettes with `L^j ≤ L ℓ(p.site)`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale {A : Type*} [CStarAlgebra A]
    {L n k : ℕ} [NeZero L] [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    {j : ℕ} {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site) :
    ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ 2 * α * ((L : ℝ) ^ j)⁻¹ ^ 2 := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) p.site
  have h2 := inv_le_mul_inv_of_le_mul (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j) hℓ hp
  refine (hW p).trans ?_
  calc α / layerScale L k Ω p.site ^ 2 = α * (layerScale L k Ω p.site)⁻¹ ^ 2 := by
        rw [inv_pow, div_eq_mul_inv]
    _ ≤ α * (L * ((L : ℝ) ^ j)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hℓ.le) h2 2) hα
    _ = (L : ℝ) ^ 2 * α * ((L : ℝ) ^ j)⁻¹ ^ 2 := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.pow_le_mul_layerScale_stencil_of_meets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pow_le_mul_layerScale_stencil_of_meets

/-- info:
'LatticeGauge.Multiscale.norm_toFun_le_of_pow_le_mul_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_toFun_le_of_pow_le_mul_layerScale

/-- info:
'LatticeGauge.Multiscale.norm_covariantGrad_one_le_of_pow_le_mul_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_covariantGrad_one_le_of_pow_le_mul_layerScale

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_pow_le_mul_layerScale
