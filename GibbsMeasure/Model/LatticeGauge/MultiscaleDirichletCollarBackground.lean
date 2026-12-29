/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOnDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletCollar

/-!
# The background at a collar of `Ω₁`

The sites within graph distance `R` of `Ω₁` see the background only through the plaquettes of
`S` (each link with an end in `S`), where (3.35) of T. Bałaban, CMP 99 (1985), 389, p. 396, holds.

* `lt_torusDist_of_mem_filter_exists_dist_le`: the collar is farther than `ϱ - R` from `Sᶜ`;
* `mem_filter_pathLinks_of_mem_filter_exists_dist_le`: the plaquettes at its bonds are plaquettes
  of `S`;
* `norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter`: the colour plaquettes there;
* `norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter`: the decay map of
  `E_P = H_P - ½ Cᴴ C` there.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The sites within graph distance `R` of `Ω₁` are farther than `ϱ - R` from `Sᶜ` in the `ℓ¹`
distance, when `Sᶜ` is farther than `ϱ` from `Ω₁`. -/
theorem lt_torusDist_of_mem_filter_exists_dist_le {S : Finset (ι → ZMod n)} {ϱ R : ℝ}
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋).dist x y : ℝ)) {x : ι → ZMod n}
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R))
    {z : ι → ZMod n} (hz : z ∉ S) : ϱ - R < torusDist z x := by
  obtain ⟨y, hy, hxy⟩ := (mem_filter.1 hx).2
  have h1 := hsepS z hz y hy
  have h2' : (𝕋).dist z y ≤ (𝕋).dist z x + (𝕋).dist x y := torus_connected.dist_triangle
  have h2 : ((𝕋).dist z y : ℝ) ≤ ((𝕋).dist z x : ℝ) + ((𝕋).dist x y : ℝ) := by
    exact_mod_cast h2'
  have h3 := dist_le_torusDist z x
  linarith only [h1, h2, h3, hxy]

/-- **The plaquettes at the bonds of the collar are plaquettes of `S`**: for `R + 5 ≤ ϱ`, every
plaquette based at `x - e_μ`, `x` within graph distance `R` of `Ω₁`, has its links based in `S`. -/
theorem mem_filter_pathLinks_of_mem_filter_exists_dist_le {S : Finset (ι → ZMod n)} {ϱ R : ℝ}
    (hϱR : R + 5 ≤ ϱ) (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋).dist x y : ℝ)) {x : ι → ZMod n}
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R))
    {p : LatticePlaquette (ι → ZMod n) ι} (hp : ∃ μ, p.site = x - Pi.single μ 1) :
    p ∈ univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S := by
  obtain ⟨μ, hμ⟩ := hp
  refine mem_filter.2 ⟨mem_univ _, fun l hl ↦ Or.inl ?_⟩
  by_contra hlS
  have h1 := lt_torusDist_of_mem_filter_exists_dist_le hsepS hx hlS
  have hl4 : torusDist p.site l.site ≤ 4 :=
    (torusDist_le_of_mem_pathLinks hl).trans (by simp [squareWord])
  have hstep := torusDist_add_single_le (M := n) (x - Pi.single μ 1) μ
  rw [sub_add_cancel] at hstep
  have h2 : torusDist p.site x ≤ 1 := by
    rw [hμ]
    exact hstep
  have ht := torusDist_triangle l.site p.site x
  have hc := torusDist_comm l.site p.site
  linarith only [h1, hl4, h2, ht, hc, hϱR]

section Background

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **The colour plaquettes at the bonds of the collar**: if `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on the
plaquettes of `S` and `R + 5 ≤ ϱ`, the plaquettes of `Ad U` based at `x - e_μ`, `x` in the collar,
are within `c_b ε₁ ℓ(p)⁻²` of `1`, `c_b = 4 ∑_{i, j} ‖τ‖ ‖b_i‖ ‖b_j‖`. -/
theorem norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter
    {S : Finset (ι → ZMod n)} {ϱ R : ℝ} (hϱR : R + 5 ≤ ϱ)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋).dist x y : ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ}
    (hU : ∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {x : ι → ZMod n}
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R))
    (p : LatticePlaquette (ι → ZMod n) ι) (hp : ∃ μ, p.site = x - Pi.single μ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε₁ / layerScale L k Ω p.site ^ 2 := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hmap : plaquetteHolonomy (Pi.single · 1) (𝒰 U) p =
      selfAdjoint.adjointColour b τᵣ hτ hb (plaquetteHolonomy (Pi.single · 1) U p) := by
    simp [plaquetteHolonomy, squareHolonomy]
  rw [hmap, mul_div_assoc]
  exact (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans
    (mul_le_mul_of_nonneg_left
      (hU p (mem_filter_pathLinks_of_mem_filter_exists_dist_le hϱR hsepS hx hp)) (by positivity))

/-- **The decay map of `E_P` at the collar**: under (3.35) on the plaquettes `P` of `S`,
`R + 2 ≤ ϱ` and `4 L ≤ ϱ`, `‖g(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` gives
`‖(E_P g)(x, ν)‖ ≤ c_E N e^{-r D(r(x), c)}` at the sites `x` of the collar. -/
theorem norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)} {ϱ R : ℝ} (hϱR : R + 2 ≤ ϱ)
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋).dist x y : ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hU : ∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (c : ι → ZMod n) (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ)
    (hN : 0 ≤ N)
    (hg : ∀ z μ, ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n)
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R)) (ν : ι) :
    ‖euclideanField ((torusHessianMatrixOn b τᵣ (univ.filter fun p :
          LatticePlaquette (ι → ZMod n) ι ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U))) *ᵥ g) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
  norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay b τ htr hb U hgeom _
    (fun _ hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁ hsep hϱ hU hr hN hg x
    (fun z hz ↦ by
      have h := lt_torusDist_of_mem_filter_exists_dist_le hsepS hx hz
      linarith only [h, hϱR]) ν

end Background

/-- info:
'LatticeGauge.Multiscale.lt_torusDist_of_mem_filter_exists_dist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.lt_torusDist_of_mem_filter_exists_dist_le

/-- info:
'LatticeGauge.Multiscale.mem_filter_pathLinks_of_mem_filter_exists_dist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mem_filter_pathLinks_of_mem_filter_exists_dist_le

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter

end LatticeGauge.Multiscale
