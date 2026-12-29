/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletBootstrap

/-!
# The scalar Dirichlet data of a collar of `Ω₁`

The scalar operator `Dᴴ D + Q'ᴴ W_a Q'` with Dirichlet conditions outside a set `S'` near `Ω₁`
(T. Bałaban, CMP 99 (1985), 389, `Ω₀ Δ'_a Ω₀` before (3.25)), as it enters the Dirichlet
bootstrap of `MultiscaleDomainGreenPointwise`.

* `conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero`: the cell mass couples only the
  sites of one cell;
* `of_extend_inv_multiscaleOperatorOn_mulVec`, `eq_of_extend_inv_multiscaleOperatorOn_mulVec`: the
  Dirichlet solution as the extension by zero of the inverse, and its characterisation;
* `norm_euclideanField_of_extend_inv_multiscaleOperatorOn_mulVec_le`: the bounds (27.1) of that
  matrix in the corner form, from those of `exists_norm_dirichletSolution_cellKernel_le`;
* `layer_eq_zero_of_not_mem_one`, `filter_exists_dist_le_subset`,
  `layer_eq_zero_of_not_mem_filter_exists_dist_le`, `lt_dist_of_not_mem_filter_exists_dist_le`,
  `mem_filter_exists_dist_le_of_layerCorner_eq`: the sites within distance `R` of `Ω₁`, a union of
  cells inside `S` outside which the layer is `0`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The cell mass couples only the sites of one cell**: for a cell kernel `Q'` and a diagonal
`W`, `(Q'ᴴ W Q')(p, q) = 0` when `p` and `q` lie in different cells. -/
theorem conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero
    (Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (W : (ι → ZMod n) × κ → ℂ)
    {p q : (ι → ZMod n) × κ} (hpq : layerCorner L k Ω p.1 ≠ layerCorner L k Ω q.1) :
    ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal W * cellKernelMatrix L k Ω Mk) p q = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun r _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply]
  by_cases h1 : cellKernelMatrix L k Ω Mk r p = 0
  · rw [h1, star_zero, zero_mul, zero_mul]
  · by_cases h2 : cellKernelMatrix L k Ω Mk r q = 0
    · rw [h2, mul_zero]
    · exact absurd ((cellKernelMatrix_apply_ne_zero h1).trans
        (cellKernelMatrix_apply_ne_zero h2).symm) hpq

/-- The extension by zero of the inverse of the Dirichlet operator of `S` acts as
`dirichletSolution`. -/
theorem of_extend_inv_multiscaleOperatorOn_mulVec (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (g : (ι → ZMod n) × κ → ℂ) :
    (Matrix.of fun i j ↦ Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (fun b ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ b) 0 j) 0 i) *ᵥ g =
      dirichletSolution S L k Ω U Q a g := by
  rw [Matrix.of_extend_mulVec_eq Subtype.val_injective]
  rfl

omit [LinearOrder ι] [NeZero n] in
/-- Outside `Ω₁` the layer is `0`. -/
theorem layer_eq_zero_of_not_mem_one (hgeom : IsMultiscaleGeometry L k Ω) {x : ι → ZMod n}
    (hx : x ∉ Ω 1) : layer k Ω x = 0 := by
  by_contra h
  exact hx (mem_of_le_layer hgeom.nested le_rfl (Nat.one_le_iff_ne_zero.2 h))

/-- The sites within graph distance `R` of `Ω₁` lie in `S` when `Sᶜ` is farther than `ϱ ≥ R`
from `Ω₁`. -/
theorem filter_exists_dist_le_subset {S : Finset (ι → ZMod n)} {ϱ R : ℝ} (hR : R ≤ ϱ)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋).dist x y : ℝ)) :
    univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R) ⊆ S := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (mem_filter.1 hx).2
  by_contra hxS
  exact absurd (hsepS x hxS y hy) (not_lt.2 (hxy.trans hR))

/-- Outside the sites within graph distance `R ≥ 0` of `Ω₁` the layer is `0`. -/
theorem layer_eq_zero_of_not_mem_filter_exists_dist_le (hgeom : IsMultiscaleGeometry L k Ω)
    {R : ℝ} (hR : 0 ≤ R) {x : ι → ZMod n}
    (hx : x ∉ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R)) :
    layer k Ω x = 0 := by
  refine layer_eq_zero_of_not_mem_one hgeom fun hx1 ↦ hx (mem_filter.2 ⟨mem_univ _, x, hx1, ?_⟩)
  rw [SimpleGraph.dist_self, Nat.cast_zero]
  exact hR

/-- Outside the sites within graph distance `R` of `Ω₁` the distance to `Ω₁` exceeds `R`. -/
theorem lt_dist_of_not_mem_filter_exists_dist_le {R : ℝ} {x : ι → ZMod n}
    (hx : x ∉ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R)) :
    ∀ y ∈ Ω 1, R < ((𝕋).dist x y : ℝ) := fun y hy ↦
  not_le.1 fun h ↦ hx (mem_filter.2 ⟨mem_univ _, y, hy, h⟩)

/-- The sites within graph distance `R ≥ 0` of `Ω₁` form a union of cells. -/
theorem mem_filter_exists_dist_le_of_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω)
    {R : ℝ} (hR : 0 ≤ R) {x y : ι → ZMod n}
    (hxy : layerCorner L k Ω x = layerCorner L k Ω y)
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R)) :
    y ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R) := by
  have hl : layer k Ω x = layer k Ω y := by
    rw [← layer_layerCorner hgeom.one_le hgeom.nested hgeom.block x, hxy,
      layer_layerCorner hgeom.one_le hgeom.nested hgeom.block y]
  by_cases h0 : layer k Ω y = 0
  · have hcx : layerCorner L k Ω x = x := by
      ext μ
      simp [layerCorner, hl, h0, blockCorner]
    have hcy : layerCorner L k Ω y = y := by
      ext μ
      simp [layerCorner, h0, blockCorner]
    rw [← hcy, ← hxy, hcx]
    exact hx
  · have hy1 : y ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl (Nat.one_le_iff_ne_zero.2 h0)
    refine mem_filter.2 ⟨mem_univ _, y, hy1, ?_⟩
    rw [SimpleGraph.dist_self, Nat.cast_zero]
    exact hR

/-- **The Dirichlet characterisation of the extension by zero of the inverse**: a field `v`
vanishing outside `S'` whose image under `Dᴴ D + Q'ᴴ W_a Q'` agrees with `g` on `S'` is the image
of `g` under the extension by zero of the inverse of the Dirichlet operator of `S'`. -/
theorem eq_of_extend_inv_multiscaleOperatorOn_mulVec {S' : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hB : IsUnit (multiscaleOperatorOn S' L k Ω U Q a)) (v g : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ p, p.1 ∉ S' → v p = 0)
    (hg : ∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U +
      Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * Q) *ᵥ v) p =
        g p) :
    v = (Matrix.of fun i j ↦ Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
      (fun b ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
        ((multiscaleOperatorOn S' L k Ω U Q a)⁻¹ b) 0 j) 0 i) *ᵥ g := by
  rw [of_extend_inv_multiscaleOperatorOn_mulVec]
  exact eq_dirichletSolution_of_mulVec_eq hB hv hg

/-- **The bounds (27.1) of the Dirichlet solution in the corner form**: if the solution with
Dirichlet conditions outside `S'` obeys, for sources in `S'` on the cell of a corner `c`, the
bounds of `exists_norm_dirichletSolution_cellKernel_le` with constants `B`, `δ' ≥ 0` (decay in
the layer distance to the cell), then the extension by zero of the inverse of the Dirichlet
operator obeys (27.1) at `(B e^{2 d δ'}, δ')` for every source on one cell. -/
theorem norm_euclideanField_of_extend_inv_multiscaleOperatorOn_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {S' : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a B δ' : ℝ} (hB : 0 ≤ B)
    (hδ' : 0 ≤ δ')
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, f y ≠ 0 → y.1 ∈ S') →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S' L k Ω U Q a f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S' L k Ω U Q a f) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (c' : ι → ZMod n) (hc' : layerCorner L k Ω c' = c') (g : (ι → ZMod n) × κ → ℂ) (M : ℝ)
    (hg : ∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') (hgM : ∀ z, ‖euclideanField g z‖ ≤ M)
    (x : ι → ZMod n) :
    ‖euclideanField ((Matrix.of fun i j ↦ Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
      (fun b ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
        ((multiscaleOperatorOn S' L k Ω U Q a)⁻¹ b) 0 j) 0 i) *ᵥ g) x‖ ≤
        B * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((Matrix.of fun i j ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
        (fun b ↦ Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
          ((multiscaleOperatorOn S' L k Ω U Q a)⁻¹ b) 0 j) 0 i) *ᵥ g)) (x, μ)‖ ≤
        B * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M := by
  classical
  obtain ⟨g', hg'⟩ : ∃ g' : (ι → ZMod n) × κ → ℂ, g' = fun p ↦ if p.1 ∈ S' then g p else 0 :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM x)
  have hF : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S'} ↦ g p.1) = fun p ↦ g' p.1 :=
    funext fun p ↦ by simp [hg', p.2]
  have hsol : dirichletSolution S' L k Ω U Q a g = dirichletSolution S' L k Ω U Q a g' := by
    simp only [dirichletSolution, hF]
  have hgs : (Matrix.of fun i j ↦ Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
      (fun b ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ)
        ((multiscaleOperatorOn S' L k Ω U Q a)⁻¹ b) 0 j) 0 i) *ᵥ g =
      dirichletSolution S' L k Ω U Q a g' := by
    rw [of_extend_inv_multiscaleOperatorOn_mulVec, hsol]
  have h1 : ∀ y, g' y ≠ 0 → layerCorner L k Ω y.1 = c' := fun y hy ↦ hg y fun h0 ↦ hy (by
    rw [hg']
    simp [h0])
  have h2 : ∀ y, g' y ≠ 0 → y.1 ∈ S' := fun y hy ↦ by
    by_contra hy'
    exact hy (by rw [hg']; simp [hy'])
  have h3 : ∀ z, ‖euclideanField g' z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ S'
    · have e : euclideanField g' z = euclideanField g z := by
        ext i
        simp [euclideanField, hg', hz]
      rw [e]
      exact hgM z
    · have e : euclideanField g' z = 0 := by
        ext i
        simp [euclideanField, hg', hz]
      rw [e, norm_zero]
      exact hM0
  have hdist : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c' - 2 * Fintype.card ι ≤
      infLayerDist L k Ω (cellSites L k Ω c') (cellSites_nonempty hc') x :=
    sub_two_mul_le_infLayerDist hgeom rfl (cellSites_nonempty hc')
  have hexp : Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c')
      (cellSites_nonempty hc') x)) ≤ Real.exp (2 * Fintype.card ι * δ') *
        Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hdist hδ'
    linarith
  have hD' := hD c' hc' g' M h1 h2 h3 x
  rw [hgs]
  refine ⟨hD'.1.trans ?_, fun μ ↦ (hD'.2 μ).trans ?_⟩
  · calc B * layerScale L k Ω x ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c')
          (cellSites_nonempty hc') x)) * M =
        (B * layerScale L k Ω x ^ 2 * M) * Real.exp (-(δ' * infLayerDist L k Ω
          (cellSites L k Ω c') (cellSites_nonempty hc') x)) := by ring
      _ ≤ (B * layerScale L k Ω x ^ 2 * M) * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c'))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  · calc B * layerScale L k Ω x * Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c')
          (cellSites_nonempty hc') x)) * M =
        (B * layerScale L k Ω x * M) * Real.exp (-(δ' * infLayerDist L k Ω
          (cellSites L k Ω c') (cellSites_nonempty hc') x)) := by ring
      _ ≤ (B * layerScale L k Ω x * M) * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c'))) :=
        mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (mul_nonneg hB (layerScale_pos hgeom.one_le x).le) hM0)
      _ = _ := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.of_extend_inv_multiscaleOperatorOn_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.of_extend_inv_multiscaleOperatorOn_mulVec

/-- info:
'LatticeGauge.Multiscale.layer_eq_zero_of_not_mem_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layer_eq_zero_of_not_mem_one

/-- info:
'LatticeGauge.Multiscale.filter_exists_dist_le_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.filter_exists_dist_le_subset

/-- info:
'LatticeGauge.Multiscale.layer_eq_zero_of_not_mem_filter_exists_dist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layer_eq_zero_of_not_mem_filter_exists_dist_le

/-- info:
'LatticeGauge.Multiscale.lt_dist_of_not_mem_filter_exists_dist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.lt_dist_of_not_mem_filter_exists_dist_le

/-- info:
'LatticeGauge.Multiscale.mem_filter_exists_dist_le_of_layerCorner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mem_filter_exists_dist_le_of_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.eq_of_extend_inv_multiscaleOperatorOn_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.eq_of_extend_inv_multiscaleOperatorOn_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_of_extend_inv_multiscaleOperatorOn_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_of_extend_inv_multiscaleOperatorOn_mulVec_le
