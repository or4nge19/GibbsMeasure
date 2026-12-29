/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenDivergence
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenEndpointClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenGlobal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobalRpow

/-!
# The Green function of the `1`-forms of a domain with a derivative source, for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 3 (p. 397) and (3.47), entry 3 (p. 398), for
`G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only (p. 396), for every matrix of averages
of the `1`-forms in `IsLevelBondRowsOn S` in place of the print's averages.

* `layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay`,
  `layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter`:
  the decay map of `E_P = H_P - ½ Cᴴ C` at weight one;
* `exists_componentwise_extend_inv_multiscaleOperatorW_on_conjTranspose_le`: the componentwise
  Dirichlet solution `G_s Dᴴ J_ν` with its bound in the corner distance;
* `exists_forall_le_norm_extend_inv_conjTranspose_le_of_isLevelBondRowsOn`: the third inequality
  of (3.42) at every smaller rate, the premise (a′) named;
* `exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn`: (3.42), third
  inequality;
* `exists_norm_extend_inv_conjTranspose_le_rpow_of_isLevelBondRowsOn`: (3.47), third inequality.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Defect

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  {n : ℕ} [NeZero n]

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The decay map of `E_P` at weight one**: under the hypotheses of
`norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay`, a field with
`‖g(z, μ)‖ ≤ N ℓ(z) e^{-r D(r(z), c)}` has
`ℓ(x) ‖(E_P g)(x, ν)‖ ≤ e_P L e^{r (2 d + 2 L)} N e^{-r D(r(x), c)}` at every site `x` more than
`2` from `Sᶜ`. -/
theorem layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {g : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hg : ∀ z μ, ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (hx : ∀ z ∉ S, 2 < torusDist z x) (ν : ι) :
    layerScale L k Ω x * ‖euclideanField ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ g) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * L *
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx0 : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hDt : ∀ p q s, layerDist 𝕋 (L : ℝ) k Ω p s ≤
      layerDist 𝕋 (L : ℝ) k Ω p q + layerDist 𝕋 (L : ℝ) k Ω q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  have hcorner (z : ι → ZMod n) :
      layerDist 𝕋 (L : ℝ) k Ω z (layerCorner L k Ω z) ≤ Fintype.card ι := by
    rw [layerDist_comm hL0']
    exact layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have hsup : ⨆ y : {y : (ι → ZMod n) × ι // torusDist x y.1 ≤ 2}, ‖euclideanField g y.1‖ ≤
      N * ((L : ℝ) * layerScale L k Ω x) *
        (Real.exp (r * (2 * Fintype.card ι + 2 * L)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) := by
    refine Real.iSup_le (fun y ↦ ?_) (by positivity)
    obtain ⟨⟨z, μ⟩, hz⟩ := y
    have hz' : torusDist x z ≤ 2 * (L : ℝ) ^ layer k Ω x :=
      hz.trans (by linarith only [one_le_pow₀ (n := layer k Ω x) hL1])
    obtain ⟨-, hlay, hD⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep (r₀ := 2)
      zero_le_two (by linarith only [hϱ]) hz'
    have hℓ : layerScale L k Ω z ≤ L * layerScale L k Ω x := by
      rw [layerScale, layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hlay
    have hDz : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) (layerCorner L k Ω z) ≤
        2 * Fintype.card ι + 2 * L := by
      have h1 := hDt (layerCorner L k Ω x) x (layerCorner L k Ω z)
      have h2 := hDt x z (layerCorner L k Ω z)
      have h3 := layerDist_layerCorner_le (n := n) hgeom.one_le hgeom.nested hgeom.block x
      have h4 := hcorner z
      linarith only [h1, h2, h3, h4, hD]
    have hexp : Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (hDt (layerCorner L k Ω x) (layerCorner L k Ω z) c) hr
      have h2 := mul_le_mul_of_nonneg_left hDz hr
      rw [mul_add] at h1
      linarith only [h1, h2]
    calc ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := hg z μ
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hℓ hN) hexp (Real.exp_pos _).le
          (by positivity)
  have hK : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) / layerScale L k Ω x ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)) (by positivity)
  have h1 := (norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far b τ htr hb W
    L k Ω P hP hκ₁ hgeom.one_le hgeom.nested hsep hϱ hW g (x, ν) hx).trans
    (mul_le_mul_of_nonneg_left hsup hK)
  refine (mul_le_mul_of_nonneg_left h1 hx0.le).trans (le_of_eq ?_)
  field_simp

/-- **The decay map of `E_P` at weight one on the collar of `Ω₁`**: the bound of
`layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay` at the
sites within graph distance `R` of `Ω₁`, for `P` the plaquettes of `S`, `R + 2 ≤ ϱ` and `Sᶜ`
farther than `ϱ` from `Ω₁`. -/
theorem layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} {ϱ R : ℝ} (hϱR : R + 2 ≤ ϱ) (hϱ : 4 * (L : ℝ) ≤ ϱ)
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
    (hg : ∀ z μ, ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n)
    (hx : x ∈ univ.filter (fun x : ι → ZMod n ↦ ∃ y ∈ Ω 1, ((𝕋).dist x y : ℝ) ≤ R)) (ν : ι) :
    layerScale L k Ω x * ‖euclideanField ((torusHessianMatrixOn b τᵣ (univ.filter fun p :
          LatticePlaquette (ι → ZMod n) ι ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U))) *ᵥ g) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * L *
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
  layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay b τ htr hb U
    hgeom _ (fun _ hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁ hsep hϱ hU hr hN hg
    x (fun z hz ↦ by
      have h := lt_torusDist_of_mem_filter_exists_dist_le hsepS hx hz
      linarith only [h, hϱR]) ν

/-- **The componentwise Dirichlet solution with a derivative source**: if the principal submatrix
`A_{S'}` of `B_W = multiscaleOperatorW U Q W` on the sites of `S'` is a unit and, in every
direction `ν`, the extension `u_ν` by `0` of `A_{S'}⁻¹ (D P_{S'})ᴴ J_ν` obeys
`‖u_ν(x)‖ ≤ B ℓ(x) e^{-δ ρ_c(x)} H` (`ρ_c` the layer distance to the cell of the corner `c`), then
for `0 ≤ r ≤ δ` the field `R((z, ν), i) = u_ν(z, i)` vanishes on the bonds based outside `S'`,
solves `(Dᴴ D + Qᴴ W Q) R_ν = Dᴴ J_ν` at the sites of `S'` and obeys
`‖R(z, ν)‖ ≤ B e^{2 d δ} H ℓ(z) e^{-r D(r(z), c)}` (`sub_le_infLayerDist_cellSites`). -/
theorem exists_componentwise_extend_inv_multiscaleOperatorW_on_conjTranspose_le
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {W : (ι → ZMod n) → ℝ}
    {S' : Finset (ι → ZMod n)}
    (hU : IsUnit ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S'} {x : (ι → ZMod n) × κ // x.1 ∈ S'} ℂ))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {B δ H r : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hrδ : r ≤ δ) (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ)
    (hJ : ∀ ν x, ‖euclideanField (Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S'} {x : (ι → ZMod n) × κ // x.1 ∈ S'} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ fun s ↦ J (ν, s))) 0) x‖ ≤
      B * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) * H) :
    ∃ R : ((ι → ZMod n) × ι) × κ → ℂ, (∀ b, b.1.1 ∉ S' → R b = 0) ∧
      (∀ ν, ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U +
          Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
            fun s ↦ R ((s.1, ν), s.2)) p = ((torusDiffMatrix U)ᴴ *ᵥ fun s ↦ J (ν, s)) p) ∧
      ∀ z ν, ‖euclideanField R (z, ν)‖ ≤ B * Real.exp (2 * Fintype.card ι * δ) * H *
        layerScale L k Ω z * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
  refine ⟨fun b ↦ Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S'} {x : (ι → ZMod n) × κ // x.1 ∈ S'} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ fun s ↦ J (b.1.2, s))) 0
        (b.1.1, b.2), fun b hb ↦ ?_, fun ν p hp ↦ ?_, fun z ν ↦ ?_⟩
  · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hb (by
      have hq2 := q.2
      rw [hq] at hq2
      exact hq2)
  · have h := multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec hU
      (((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ))ᴴ *ᵥ
          fun s ↦ J (ν, s)) hp
    have hJp : (((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S'} → (ι → ZMod n) × κ))ᴴ *ᵥ
          fun s ↦ J (ν, s)) ⟨p, hp⟩ = ((torusDiffMatrix U)ᴴ *ᵥ fun s ↦ J (ν, s)) p := by
      simp only [mulVec, dotProduct, conjTranspose_apply, submatrix_apply, id]
    exact h.trans hJp
  · have hδ : 0 ≤ δ := hr.trans hrδ
    have hx := hJ ν z
    have hD := sub_le_infLayerDist_cellSites hgeom hc z
    have hDn : 0 ≤ layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c :=
      layerDist_nonneg (Nat.cast_nonneg L) _ _
    have hexp : Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
        z)) ≤ Real.exp (2 * Fintype.card ι * δ) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left hD hδ
      have h3 := mul_le_mul_of_nonneg_right hrδ hDn
      rw [mul_sub] at h2
      linarith
    have hBH : 0 ≤ B * layerScale L k Ω z * H :=
      mul_nonneg (mul_nonneg hB (layerScale_pos hgeom.one_le z).le) hH
    exact (hx.trans_eq (by ring : _ = B * layerScale L k Ω z * H * Real.exp (-(δ *
      infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)))).trans
      ((mul_le_mul_of_nonneg_left hexp hBH).trans_eq (by ring))

open scoped Matrix.Norms.L2Operator in
/-- **The third inequality of (3.42) for rows in the class, at every smaller rate**: there are
`μ₀ > 0` and `q₀ > 0`, chosen after the radius `R_q`, such that for every `μ ∈ (0, μ₀]`, every `Q`
in `IsLevelBondRowsOn S` at the print's averages of the gauge functions with `|q| ≤ q₀`, the
premise (a′) named at the torus rows `QT` as in
`exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`, and every
source `J` on the bonds based in the cell of a corner `c` with colour vectors of norm at most `H`,
`‖(G ∇*_U J)(x, ν)‖ ≤ (A₀ + A₁ v) H ℓ(x) e^{-(μ/4) D(r(x), c)}` for `G = (Δ_a↾Ω₀)⁻¹`. -/
theorem exists_forall_le_norm_extend_inv_conjTranspose_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (Rq : ℕ) :
    ∃ μ₀ q₀ : ℝ, 0 < μ₀ ∧ 0 < q₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q KQ : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a Rq q KQ
        Q →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = (Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p) →
      ∀ v : ℝ, 0 ≤ v →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν : ι),
        ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω q.1.1 : ℂ)) *
            ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                  Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
                (torusDiffMatrix (𝒰 U)).submatrix id
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                  (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                  ((torusDiffMatrix (𝒰 U)).submatrix id
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
              of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
                (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                  diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                    ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                  Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                  (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
            diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
          v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) z)) *
              √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2)) →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 U) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J)) 0)
          (x, ν)‖ ≤
        (A₀ + A₁ * v) * H * layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨C, t, hC, ht, ϱE, εE, q₀, νE, hεE, hq₀, HE⟩ :=
    exists_endpoints_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr hb (ι := ι)
      (κ := κ) hL ha Rq
  obtain ⟨c_p, δ, R, ϱG, εG, νG, hcp, hδ, hR, hεG, HG⟩ :=
    exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨Bs, δs, ϱs, hBs, hδs, HS⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha.le le_rfl hγ
  refine ⟨min (min t δ) (4 * δs), q₀, lt_min (lt_min ht hδ) (by positivity), hq₀,
    fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμδ : μ ≤ δ := hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμs : μ / 4 ≤ δs := by
    have h : μ ≤ 4 * δs := hμ₀.trans (min_le_right _ _)
    linarith only [h]
  have hκ4 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 4) :=
    (layerSumConst_pos _ _ (by omega) (by positivity)).le
  have hκ2 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 2) :=
    (layerSumConst_pos _ _ (by omega) (by positivity)).le
  have hcpL : 0 ≤ c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) :=
    mul_nonneg (mul_nonneg hcp (Nat.cast_nonneg L)) hκ4
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * L *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L))) := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by
    rw [hYdef]
    exact mul_nonneg hcpL (by positivity)
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min εE εG) (min ε₆ (1 / (2 * (Y + 1)))) :=
    ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min (lt_min hεE hεG) (lt_min hε₆ (div_pos one_pos (by linarith)))
  have hε₁E : ε₁ ≤ εE := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁G : ε₁ ≤ εG := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁Y : ε₁ * Y ≤ 1 / 2 := by
    have h1 : ε₁ ≤ 1 / (2 * (Y + 1)) := by
      rw [hε₁def]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε₁ * (2 * (Y + 1)) ≤ 1 := (le_div_iff₀ (by linarith)).1 h1
    nlinarith only [h2, hε₁, hY]
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε₁ := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad hε₁.le
  obtain ⟨cE, hcEdef⟩ : ∃ cE : ℝ, cE = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
        4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * L *
      Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L)) := ⟨_, rfl⟩
  have hcE : 0 ≤ cE := by rw [hcEdef]; positivity
  have hsmall : c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + cE) ≤
        1 / 2 := by
    have e : c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
        (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          cE) = ε₁ * Y := by
      rw [hκ₀def, hcEdef, hYdef]
      ring
    rw [e]
    exact hε₁Y
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = C * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ Fintype.card ι) *
      Fintype.card ι := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hκ2)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  obtain ⟨A₀, hA₀def⟩ : ∃ A₀ : ℝ, A₀ = 2 * (Bs * Real.exp (2 * Fintype.card ι * δs)) +
      2 * (c_p * L * layerSumConst (Fintype.card ι) L (μ / 4)) *
        ((cE + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
            Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          L * (Fintype.card ι * (2 * (2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 1)))))) *
          Z) + Z := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : ℝ,
      A₁ = 2 * (c_p * L * layerSumConst (Fintype.card ι) L (μ / 4)) * Z := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A₀ := by
    rw [hA₀def]
    have h1 : 0 ≤ cE + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          L * (Fintype.card ι * (2 * (2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 1))))) :=
      add_nonneg (add_nonneg hcE (mul_nonneg (mul_nonneg (by positivity) hκ₀)
        (Real.exp_pos _).le)) (by positivity)
    exact add_nonneg (add_nonneg (mul_nonneg zero_le_two (mul_nonneg hBs (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg zero_le_two hcpL) (mul_nonneg h1 hZ0))) hZ0
  have hA₁ : 0 ≤ A₁ := by
    rw [hA₁def]
    exact mul_nonneg (mul_nonneg zero_le_two hcpL) hZ0
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨A₀, A₁, hA₀, hA₁, max (max ϱE ϱG) (max ϱ₆ (max ϱs (max (R + 5) (max (4 * L)
    (max (rP * L + 4) (1 + 16 * Fintype.card ι * Real.log L / μ)))))), ε₁, max νE νG, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q KQ hqQ hQc QT
      hQT v hv hV c hc J hJ H hJH x ν ↦ ?_⟩
  have hϱE : ϱE ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱG : ϱG ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱs : ϱs ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hϱR : R + 5 ≤ ϱ := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := (((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := ((((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hϱ
  have hϱθ : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := ((((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱR, hR]
  have hϱL : 2 * (L : ℝ) ≤ ϱ := by linarith only [hϱ4, hL1]
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd1
  have hϱ1' : 0 < ϱ - 1 := by linarith only [hϱ1]
  have h16 : 16 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱθ])
  have hθ : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1']
    nlinarith only [h16, mul_nonneg hϱ1'.le hμ.le, hlog, hd']
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) := by
    linarith only [h16]
  have hδ' : 2 * (μ / 4) + Real.log L / (ϱ - 1) ≤ δ := by
    have h2 : Real.log L / (ϱ - 1) ≤ μ / 16 := by
      rw [div_le_iff₀ hϱ1']
      nlinarith only [h16, mul_nonneg (sub_nonneg.2 hd') hlog.le]
    linarith only [h2, hμδ, hμ]
  have hH : 0 ≤ H :=
    (norm_nonneg _).trans (hJH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hEnd := HE N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱE hsep
    F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁E (sq_nonneg _))) Q q KQ hqQ hQc
    _ rfl
  have hGg := HG N K hN hN2 ((le_max_right _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱG
    hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁G (sq_nonneg _)))
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK (hsepr hϱ6) o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge
    hnear
  have hid := torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le
    hγ
    hK6.1 (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      exact_mod_cast hϱ1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q o QT hQT 0
  simp only [sub_zero] at hid
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)))
  rw [hid, ← hId, submatrix_val_submatrix_bondOn_univ] at hEnd
  rw [hid, ← hId, submatrix_val_submatrix_bondOn_univ]
  obtain ⟨Rf, hR0, hReq, hRb⟩ :=
    exists_componentwise_extend_inv_multiscaleOperatorW_on_conjTranspose_le hgeom
      (W := cellWeight L k Ω a) hGg.1 hc hBs hH (by linarith only [hμ] : (0 : ℝ) ≤ μ / 4) hμs J
      (fun ν' z ↦ HS (towerSize L N K) k Ω ϱ hgeom hϱs hsep (𝒰 U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        hK6.1 (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)
        c (cellSites_nonempty hc) (fun s ↦ J (ν', s)) H hH (fun b' hb' ↦ hJ (ν', b') hb')
        (hJH ν') z)
  have key := norm_euclideanField_extend_inv_conjTranspose_le_of_dirichlet hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hϱ1 hϱL hsep
    (filter_exists_dist_le_subset (R := R) (by linarith only [hϱR]) hsepS)
    (fun x hx ↦ layer_eq_zero_of_not_mem_filter_exists_dist_le hgeom hR hx)
    ((isUnit_iff_isUnit_det _).1 hEnd.1) hc hC
    (fun D₀ g hg ↦ hEnd.2.2.1 (cellSites L k Ω c) (cellSites_nonempty hc) D₀ g J
      (fun r hr ↦ by unfold cellSites; exact mem_filter.2 ⟨mem_univ _, hJ r hr⟩) hg) hκ₀
    (fun x hx p hp ↦ by
      rw [hκ₀def]
      exact norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter b τ htr hb
        (by linarith only [hϱR]) hsepS hU hx p hp)
    (fun w g hw hg ↦ eq_of_extend_inv_multiscaleOperatorOn_mulVec hGg.1 w g hw hg)
    (fun p q hp hq ↦ conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero _ _
      (fun hpq ↦ hq (mem_filter_exists_dist_le_of_layerCorner_eq hgeom hR hpq hp)))
    hcp (fun c' hc' g M hg hM x' ↦ (hGg.2 c' hc' g M hg hM x').1) hv hμ hμt hV hθ hcond hδ' hcE
    (fun g N' hN' hg z hz ν' ↦
      (layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter
        b τ htr hb hgeom (by linarith only [hϱR]) hϱ4 hsep hsepS hε₁.le hU
        (by linarith only [hμ] : (0 : ℝ) ≤ μ / 4) c g N' hN' hg z hz ν').trans_eq
        (by rw [hcEdef])) hsmall hJ hJH hR0 hReq hRb x ν
  exact key.trans_eq (by rw [hA₀def, hA₁def, hZdef]; ring)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The third inequality of (3.42) for the Green function of the `1`-forms of `Ω₀`, for rows in the
class**: for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge functions,
the radius `R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀`, every source `J` on the bonds based
in the cell of a corner `c` with colour vectors of norm at most `H` has
`‖(G ∇*_U J)(x, ν)‖ ≤ C H ℓ(x) e^{-δ₀ D(r(x), c)}` for `G = (Δ_a↾Ω₀)⁻¹`, the constants chosen
after `R` and `K_Q`. -/
theorem exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 U) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J)) 0)
          (x, ν)‖ ≤
        C * H * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨μ₀, q₀, hμ₀, hq₀, HG⟩ :=
    exists_forall_le_norm_extend_inv_conjTranspose_le_of_isLevelBondRowsOn b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  obtain ⟨v, μ₃, ϱ₃, ε₃, ν₃, hv, hμ₃, hε₃, H3⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha (max R (Fintype.card ι + 1)) q₀
      (le_max_of_le_left hKQ : (0 : ℝ) ≤ max KQ 1)
  obtain ⟨A₀, A₁, hA₀, hA₁, ϱ₀, ε₁, ν₀, hε₁, HP⟩ :=
    HG (min μ₀ μ₃) (lt_min hμ₀ hμ₃) (min_le_left _ _)
  refine ⟨A₀ + A₁ * v, min μ₀ μ₃ / 4, add_nonneg hA₀ (mul_nonneg hA₁ hv),
    div_pos (lt_min hμ₀ hμ₃) four_pos, max ϱ₀ ϱ₃, min ε₁ ε₃, q₀, max ν₀ ν₃, lt_min hε₁ hε₃, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q hqQ hQc c hc
      J hJ H hJH x ν ↦ ?_⟩
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p := ⟨_, rfl⟩
  have h₀ := hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)
  have hV := H3 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ
    ((le_max_right _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    QT (block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read)
    (exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1)) h₀.near)
    (norm_block_le_of_eq_dite o _ Q QT hQT h₀.entry)
  exact HP N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_left _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    Q q KQ hqQ hQc QT hQT v hv (fun w x' ν' ↦ (hV w x' ν').trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) (Real.sqrt_nonneg _))
      (mul_nonneg hv (inv_nonneg.2 (Real.sqrt_nonneg _))))) c hc J hJ H hJH x ν

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The third inequality of (3.47) for the Green function of the `1`-forms of `Ω₀`, for rows in the
class and `γ` in a compact set**: for every `γ₁` there are `B₀ ≥ 0`, `ϱ₀`, `ε₁ > 0`, `q₀ > 0` and
`ν₀`, chosen after `R` and `K_Q`, such that for `G = T⁻¹`, every `Q` in `IsLevelBondRowsOn S` at
the print's averages with `|q| ≤ q₀` and every `γ` with `|γ| ≤ γ₁`, `‖λ(η, (x, μ))‖ ≤ F ℓ(x)^γ`
gives `‖(G ∇*_U λ)(x, ν)‖ ≤ B₀ F ℓ(x)^{1 + γ}`, i.e. `|G ∇*_U λ|_(1+γ) ≤ B₀ |λ|_(γ)` in the norms
(3.41): the third inequality of (3.42)
(`exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn`) summed over the
cells by `norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn` in each direction `η`. -/
theorem exists_norm_extend_inv_conjTranspose_le_rpow_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) (γ₁ : ℝ) :
    ∃ B₀ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < ε₁ ∧ 0 < q₀ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) (F₀ : ℝ),
      0 ≤ F₀ →
      (∀ (η : ι) (x : ι → ZMod (towerSize L N K)) (μ : ι),
        ‖euclideanField (fun s ↦ J (η, s)) (x, μ)‖ ≤ F₀ * layerScale L k Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 U) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J)) 0)
          (x, ν)‖ ≤ B₀ * F₀ * layerScale L k Ω x ^ (1 + γ) := by
  obtain ⟨C, δ₀, hC, hδ₀, ϱ₁, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn b τ htr hb
      (ι := ι) (κ := κ) hL ha R hKQ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2 / 2)
  have hc₀ : (0 : ℝ) < 1 + |γ₁| := by positivity
  refine ⟨Fintype.card ι * (C * (Real.exp (δ₀ * Fintype.card ι) * Real.exp (δ₀ * Fintype.card ι) *
      (L : ℝ) ^ (0 + 1) * (Real.exp (δ₀ / 2 / 2 * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2)) * Fintype.card ι) *
      Real.exp (2 * ((1 + |γ₁|) * Real.log L))),
    max (max ϱ₁ 2) (1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / δ₀), ε₁, q₀, ν₀,
    by positivity, hε₁, hq₀, fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S
      hS hsepS hU Q q hqQ hQc T hT γ hγ J F₀ hF₀ hJ x ν ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / δ₀ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱm : 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L ≤ (ϱ - 1) * δ₀ :=
    (div_le_iff₀ hδ₀).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hϱμ0 : 0 ≤ (ϱ - 1) * δ₀ := mul_nonneg (by linarith only [hϱ2]) hδ₀.le
  have hγl : 0 ≤ |γ₁| * Real.log L := mul_nonneg (abs_nonneg _) hlog
  have hθ : (1 + |γ₁|) * (Real.log L / (ϱ - 1)) + 0 ≤ δ₀ / 2 := by
    rw [add_zero, ← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ2])]
    linarith only [hϱm, hdlog, hlog, hγl, hϱμ0]
  have hq : ((0 + 1 : ℕ) : ℝ) * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) := by
    rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, one_mul]
    linarith only [hϱm, hdlog, hlog, hγl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog, hγl]
  have hγ₀ : |((1 : ℕ) : ℝ) + γ| ≤ 1 + |γ₁| := by
    rw [Nat.cast_one]
    exact (abs_add_le 1 γ).trans (by rw [abs_one]; linarith only [hγ, le_abs_self γ₁])
  obtain ⟨X, hX⟩ : ∃ X : Matrix (ι × (((ι → ZMod (towerSize L N K)) × ι) × κ)) (BondOn S κ) ℂ,
      X = (of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 U) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Tall, hTall⟩ : ∃ Tall : (ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      Tall = euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) ∘ₗ
        T⁻¹.mulVecLin ∘ₗ Xᴴ.mulVecLin := ⟨_, rfl⟩
  have hTallapp : ∀ (J' : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), Tall J' z = euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (T⁻¹ *ᵥ (Xᴴ *ᵥ J')) 0) z := fun J' z ↦ by
    rw [hTall]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : ι → (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
      E = fun η ↦ LinearMap.pi fun r ↦ (if r.1 = η then (1 : ℂ) else 0) •
        LinearMap.proj (R := ℂ) (φ := fun _ : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
          κ ↦ ℂ) ⟨r.2, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hEapp : ∀ (η : ι) (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ)),
      E η f r = (if r.1 = η then (1 : ℂ) else 0) • f ⟨r.2, Or.inl (mem_univ _)⟩ :=
    fun η f r ↦ by
      rw [hE]
      rfl
  have hcell : ∀ η : ι, ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f' i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f' ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) →
      ∀ z, ‖(Tall ∘ₗ E η) f' z‖ ≤ C * layerScale L k Ω z.1 ^ 1 *
        Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M := by
    intro η c hc f' hf' M hM z
    have hsupp : ∀ r, E η f' r ≠ 0 → layerCorner L k Ω r.2.1.1 = c := fun r hr ↦ by
      rw [hEapp] at hr
      exact hf' _ (right_ne_zero_of_smul hr)
    have hpt : ∀ (η' : ι) (s : ((ι → ZMod (towerSize L N K)) × ι) × κ),
        ‖E η f' (η', s)‖ ≤ ‖f' ⟨s, Or.inl (mem_univ _)⟩‖ := fun η' s ↦ by
      rw [hEapp]
      split_ifs
      · rw [one_smul]
      · rw [zero_smul, _root_.norm_zero]
        exact norm_nonneg _
    have hJH : ∀ (η' : ι) p, ‖euclideanField (fun s ↦ E η f' (η', s)) p‖ ≤ M := fun η' p ↦
      (norm_euclideanField_le_of_forall_norm_le (hpt η') p).trans (hM p)
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₁ hsep F hF U S hS hsepS hU Q q hqQ
      hQc c hc (E η f') hsupp M hJH z.1 z.2
    rw [← hT, ← hX] at h
    rw [LinearMap.comp_apply, hTallapp, pow_one]
    exact h.trans_eq (by ring)
  have hdecomp : J = ∑ η, E η (fun i ↦ J (η, i.1)) := by
    funext r
    rw [Finset.sum_apply]
    simp only [hEapp, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp
  have hsplit : Tall J (x, ν) = ∑ η, (Tall ∘ₗ E η) (fun i ↦ J (η, i.1)) (x, ν) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply]
    rfl
  have hf0 : ∀ (η : ι) (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
        J (η, i.1)) ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        F₀ * layerScale L k Ω x' ^ γ * Real.exp (-(0 * (fun _ ↦ (0 : ℝ)) x')) :=
    fun η x' ν' ↦ (hJ η x' ν').trans_eq (by simp)
  have hw0 : ∀ y y' : ι → ZMod (towerSize L N K), (fun _ ↦ (0 : ℝ)) y ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y y' + (fun _ ↦ (0 : ℝ)) y' :=
    fun y y' ↦ by
      simp only [add_zero]
      exact layerDist_nonneg (Nat.cast_nonneg L) y y'
  have hη : ∀ η : ι, ‖(Tall ∘ₗ E η) (fun i ↦ J (η, i.1)) (x, ν)‖ ≤
      C * (Real.exp (δ₀ * Fintype.card ι) * Real.exp (δ₀ * Fintype.card ι) *
        (L : ℝ) ^ (0 + 1) * (Real.exp (δ₀ / 2 / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2)) * Fintype.card ι) *
        Real.exp (2 * ((1 + |γ₁|) * Real.log L)) * F₀ * layerScale L k Ω x ^ (1 + γ) := by
    intro η
    have h := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1
      (Tall ∘ₗ E η) Prod.fst (p := 1) hC hδ₀ (hcell η) hc₀ hγ₀ le_rfl (fun _ ↦ 0) hw0 hθ hq hsum
      (fun i ↦ J (η, i.1)) hF₀ (hf0 η) (x, ν)
    refine h.trans_eq ?_
    simp only [Nat.cast_one, zero_mul, neg_zero, Real.exp_zero, mul_one]
  rw [← hTallapp, hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun η _ ↦ hη η).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end Defect

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  layerScale_mul_norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_componentwise_extend_inv_multiscaleOperatorW_on_conjTranspose_le

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_forall_le_norm_extend_inv_conjTranspose_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_extend_inv_conjTranspose_le_rpow_of_isLevelBondRowsOn

end LatticeGauge.Multiscale
