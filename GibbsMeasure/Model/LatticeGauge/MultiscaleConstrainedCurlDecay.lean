/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay

/-!
# The curl of the flat Green operator of the `1`-forms in the block Schur algebra

On the torus `(ℤ/n)^ι` with a multiscale geometry, let `d₁` be the curl on the plaquettes
`p = (x, μ < ν)` (`covariantCurlMatrix` read on the rows of `LatticePlaquette`, rs17's `d₁`) and
`∇` the componentwise first differences of a `1`-form (the operator of the second and fourth
estimates of rs17 (25.17)). This file proves the first curl bound of rs17 (25.26),
`𝒩_σ(d₁ G S⁻¹) ≤ a₁ = 2 √2 b_t e^{2 d t₀} κ_σ / √γ`, from the second estimate of (25.17).

* `covariantCurlMatrix_submatrix_plaquette_eq_mul`: `d₁ = Π ∇` at every gauge field, `Π` the signed
  incidence of the plaquettes in the components of `∇` (`(d₁ A)(x, μ, ν) = ∂_μ A_ν - ∂_ν A_μ`, from
  `covariantStep_apply_eq_torusDiffMatrix`), with `Π Πᴴ = 2`
  (`plaquetteIncidence_mul_conjTranspose`);
  hence `⟨J, d₁ v⟩ = ⟨Πᴴ J, ∇ v⟩` (`star_dotProduct_covariantCurlMatrix_submatrix_mulVec_eq`),
  `‖Πᴴ J‖² = 2 ‖J‖²` (`sum_norm_conjTranspose_plaquetteIncidence_mulVec_sq`) and `Πᴴ J` lives on the
  base sites of the support of `J` (`exists_of_conjTranspose_plaquetteIncidence_mulVec_ne_zero`):
  rs17's "each unordered curl is the difference of two entries of `∇`, `‖curl u‖ ≤ √2 ‖∇ u‖`".
* `blockNorm_curl_mul_scale_inv_le`, `blockSchurNorm_curl_mul_scale_inv_le`: the reduction of
  `𝒩_σ(d₁ G S⁻¹) ≤ √2 C e^{2 d t} κ_σ` (`2 σ ≤ t`) to the second estimate of (25.17) with constant
  `C`, the plaquettes and the bonds grouped by the cells of their base sites, and
  `exists_blockSchurNorm_curl_mul_scale_inv_le`: **rs17 (25.26), first bound**, uniformly in the
  volume, the depth, the domains and the colour type (colour-free constants, by the Kronecker
  pairs of `MultiscaleColourFree`), with the printed `a₁`.
* `curl_mul_torusDiff_eq_zero` (`d₁ d₀ = 0`), `mul_constrainedMinimizer_mul_eq`
  (`M H S_c = (M G S⁻¹) Y* Ĉ⁻¹` for every left factor `M`, (25.23) times `M S`) and
  `curl_mul_constrainedGreen_mul_scale_inv_eq`
  (`d₁ 𝔊 S⁻¹ = d₁ G S⁻¹ - (d₁ G S⁻¹) Y* Ĉ⁻¹ (Y A)`, (25.24) times `d₁ S`: the gauge term dies);
  `blockSchurNorm_mul_constrainedMinimizer_le` (any left factor),
  `blockSchurNorm_curl_mul_constrainedGreen_le`
  and `blockSchurNorm_curl_mul_constrainedGreen_le_of_bounds` at one geometry, and
  `exists_blockSchurNorm_curl_mul_constrainedGreen_le`: **rs17 (25.26), all three bounds**,
  `𝒩_σ(d₁ G S⁻¹) ≤ a₁`, `𝒩_σ(d₁ H S_c) ≤ a₁ y₀ c_I`, `𝒩_σ(d₁ 𝔊 S⁻¹) ≤ a₁ (1 + y₀² c_I a₀)`, at one
  witness set, uniformly in the volume, the depth, the domains and the colour type.

**Source strength.** `a₁ = 2 √2 b_t e^{2 d t} κ_σ / √γ` is the printed constant, `b_t` of (25.15)
and `t` the rate of (25.17); the rate is any `σ > 0` with `2 σ ≤ t` (rs17: `σ = t_C / 2 ≤ t / 8`).
In the compositions `σ` is the rate of (25.22) (`2 σ ≤ t_C`, rs17: `σ = t_C / 2`); the printed
`y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}` bounds the line mass at every `σ ≤ ν`. The input-curl bounds
that rs17 reads off after (25.26) are the adjoints, by `Matrix.l2_blockSchurNorm_conjTranspose`
(the weights are symmetric).

## References

* rs17 `solution-r7.md`, §25.5, (25.17); §25.6, (25.26).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389.
-/

@[expose] public section

open Finset Matrix RCLike
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The flat gauge field. -/
local notation "𝟙" =>
  (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The flat differences read on the `1`-form coordinates of the torus (rs17's `d₀`). -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat curl on the plaquettes read on the `1`-form coordinates of the torus (rs17's `d₁`). -/
local notation "𝒞" => Matrix.submatrix (covariantCurlMatrix (Pi.single · 1) 𝟙)
  (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((LatticePlaquette.site (Prod.fst p),
    (LatticePlaquette.dir1 (Prod.fst p), LatticePlaquette.dir2 (Prod.fst p))), Prod.snd p))
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- **The covariant step is a row of the covariant differences**: `∇_ν (x, i) = D ((x, ν), i)`. -/
theorem covariantStep_apply_eq_torusDiffMatrix
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) (x : ι → ZMod n) (i : κ)
    (y : (ι → ZMod n) × κ) :
    covariantStep (Pi.single · 1 : ι → ι → ZMod n) U ν (x, i) y =
      torusDiffMatrix U ((x, ν), i) y := by
  have h := covariantDiffMatrix_mulVec_eq (Pi.single · 1 : ι → ι → ZMod n) U ν (Pi.single y 1) x i
  simp only [mulVec_single_one] at h
  exact h.symm

variable [LinearOrder ι]

/-- **The curl on the plaquettes is a signed pair of componentwise differences**:
`(C A)(p) = (∇ A)(ν, (x, μ)) - (∇ A)(μ, (x, ν))` for the plaquette `p = (x, μ < ν)`, i.e.
`C = Π ∇` with `Π` the signed incidence of the plaquettes in the components of `∇`. -/
theorem covariantCurlMatrix_submatrix_plaquette_eq_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    (covariantCurlMatrix (Pi.single · 1) U).submatrix
        (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2)) id =
      (of fun (p : LatticePlaquette (ι → ZMod n) ι × κ) (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
          (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
            if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0) *
        of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 := by
  ext p b
  simp only [submatrix_apply, id, Matrix.mul_apply, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, covariantCurlMatrix,
    covariantStep_apply_eq_torusDiffMatrix]
  congr 1 <;> split_ifs <;> simp_all

/-- **The signed incidence of the plaquettes is a scaled isometry**: `Π Πᴴ = 2`. -/
theorem plaquetteIncidence_mul_conjTranspose :
    (of fun (p : LatticePlaquette (ι → ZMod n) ι × κ) (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
        (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
          if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0) *
      (of fun (p : LatticePlaquette (ι → ZMod n) ι × κ) (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
        (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
          if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0)ᴴ = (2 : ℂ) • 1 := by
  ext p p'
  have h12 : ∀ q q' : LatticePlaquette (ι → ZMod n) ι × κ,
      ((q.1.dir2, ((q.1.site, q.1.dir1), q.2)) : ι × (((ι → ZMod n) × ι) × κ)) ≠
        (q'.1.dir1, ((q'.1.site, q'.1.dir2), q'.2)) := fun q q' h ↦ by
    simp only [Prod.mk.injEq] at h
    exact lt_irrefl _ ((q.1.dir1_lt_dir2.trans_eq h.1).trans
      (q'.1.dir1_lt_dir2.trans_eq h.2.1.2.symm))
  have hinj1 : ∀ q q' : LatticePlaquette (ι → ZMod n) ι × κ,
      ((q.1.dir2, ((q.1.site, q.1.dir1), q.2)) : ι × (((ι → ZMod n) × ι) × κ)) =
        (q'.1.dir2, ((q'.1.site, q'.1.dir1), q'.2)) ↔ q = q' := fun q q' ↦ by
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (LatticePlaquette.ext h.2.1.1 h.2.1.2 h.1) h.2.2
    · rintro rfl; rfl
  have hinj2 : ∀ q q' : LatticePlaquette (ι → ZMod n) ι × κ,
      ((q.1.dir1, ((q.1.site, q.1.dir2), q.2)) : ι × (((ι → ZMod n) × ι) × κ)) =
        (q'.1.dir1, ((q'.1.site, q'.1.dir2), q'.2)) ↔ q = q' := fun q q' ↦ by
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (LatticePlaquette.ext h.2.1.1 h.1 h.2.1.2) h.2.2
    · rintro rfl; rfl
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, star_sub, apply_ite star, star_one,
    star_zero, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hp : p = p'
  · subst hp
    simp [h12, (h12 p p).symm]
    norm_num
  · simp [hp, hinj1, hinj2, h12, Ne.symm (h12 _ _), Ne.symm hp]


/-- **The curl paired with a plaquette field is the componentwise difference paired with its signed
incidence**: `⟨J, C v⟩ = ⟨Πᴴ J, ∇ v⟩` on the `1`-form coordinates of the torus. -/
theorem star_dotProduct_covariantCurlMatrix_submatrix_mulVec_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (J : LatticePlaquette (ι → ZMod n) ι × κ → ℂ) (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    star J ⬝ᵥ ((covariantCurlMatrix (Pi.single · 1) U).submatrix
        (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ v) =
      star ((of fun (p : LatticePlaquette (ι → ZMod n) ι × κ)
          (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
          (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
            if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0)ᴴ *ᵥ J) ⬝ᵥ
        ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦
          if r.1 = i.1.1.2 then torusDiffMatrix U r.2 (i.1.1.1, i.1.2) else 0) *ᵥ v) := by
  have h := congrArg (fun M ↦ M.submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    (covariantCurlMatrix_submatrix_plaquette_eq_mul (κ := κ) U)
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp] at h
  rw [h, submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rfl

/-- **The signed incidence doubles the square norm**: `‖Πᴴ J‖² = 2 ‖J‖²`. -/
theorem sum_norm_conjTranspose_plaquetteIncidence_mulVec_sq
    (J : LatticePlaquette (ι → ZMod n) ι × κ → ℂ) :
    ∑ r, ‖((of fun (p : LatticePlaquette (ι → ZMod n) ι × κ)
        (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
        (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
          if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0)ᴴ *ᵥ J) r‖ ^ 2 =
      2 * ∑ p, ‖J p‖ ^ 2 := by
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, star_mulVec,
    conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    plaquetteIncidence_mul_conjTranspose, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  simp

/-- **The signed incidence keeps the base sites**: `(Πᴴ J)(r) ≠ 0` only if `J` does not vanish on
a plaquette based at the base site of `r`. -/
theorem exists_of_conjTranspose_plaquetteIncidence_mulVec_ne_zero
    (J : LatticePlaquette (ι → ZMod n) ι × κ → ℂ) (r : ι × (((ι → ZMod n) × ι) × κ))
    (hr : ((of fun (p : LatticePlaquette (ι → ZMod n) ι × κ)
        (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
        (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
          if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0)ᴴ *ᵥ J) r ≠ 0) :
    ∃ p, J p ≠ 0 ∧ p.1.site = r.2.1.1 := by
  by_contra hc
  push Not at hc
  refine hr (sum_eq_zero fun p _ ↦ ?_)
  by_cases hp : J p = 0
  · rw [hp, mul_zero]
  · have hs := hc p hp
    have h1 : r ≠ (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) := fun h ↦ hs (by rw [h])
    have h2 : r ≠ (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) := fun h ↦ hs (by rw [h])
    simp [conjTranspose_apply, h1, h2]


/-- **Reduction of the blocks of `d₁ G S⁻¹` (rs17 (25.26)) to the second estimate of (25.17)**: if
`G` satisfies the second estimate of (25.17) at rate `t` with constant `C`, the blocks of
`d₁ G S⁻¹` between the plaquettes based in the cell of `y` and the bonds based in the cell of `z`
are at most `√2 C e^{2 d t} e^{-t D(y, z)}` (the curl is a signed pair of componentwise
differences, `‖Πᴴ J‖ = √2 ‖J‖`). -/
theorem blockNorm_curl_mul_scale_inv_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ (G *ᵥ f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {y z : ι → ZMod n} (hz : layerCorner L k Ω z = z) :
    blockNorm (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((covariantCurlMatrix (Pi.single · 1) 𝟙).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
      √2 * C * Real.exp (2 * Fintype.card ι * t) *
        Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  set s : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ) with hsdef
  have hsf : (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *ᵥ f = fun i ↦ s i * f i :=
    funext fun i ↦ mulVec_diagonal _ f i
  have hn : ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖s i * f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      rw [hsdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hℓ _).le),
        mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hℓ _).ne', one_pow, one_mul]
  have hf' : ∀ i, s i * f i ≠ 0 → i.1.1.1 ∈ F := fun i hi ↦
    mem_filter.2 ⟨mem_univ _, hf i (right_ne_zero_of_mul hi)⟩
  have hJ : ∀ r, ((of fun (p : LatticePlaquette (ι → ZMod n) ι × κ)
      (r : ι × (((ι → ZMod n) × ι) × κ)) ↦
      (if r = (p.1.dir2, ((p.1.site, p.1.dir1), p.2)) then (1 : ℂ) else 0) -
        if r = (p.1.dir1, ((p.1.site, p.1.dir2), p.2)) then 1 else 0)ᴴ *ᵥ g) r ≠ 0 →
      t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι) ≤
        t * infLayerDist L k Ω F hF r.2.1.1 := fun r hr ↦ by
    obtain ⟨p, hp, hps⟩ := exists_of_conjTranspose_plaquetteIncidence_mulVec_ne_zero g r hr
    refine mul_le_mul_of_nonneg_left (sub_two_mul_le_infLayerDist hgeom ?_ hF) ht
    rw [← hps]
    exact hg p hp
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hsf,
    star_dotProduct_covariantCurlMatrix_submatrix_mulVec_eq]
  refine (hG F hF _ _ _ hf' hJ).trans (le_of_eq ?_)
  rw [sum_norm_conjTranspose_plaquetteIncidence_mulVec_sq, hn, Real.sqrt_mul (by norm_num),
    show -(t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι)) =
      2 * Fintype.card ι * t + -(t * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

/-- **Reduction of rs17 (25.26), `𝒩_σ(d₁ G S⁻¹) ≤ a₁`, to the second estimate of (25.17)**: if `G`
satisfies the second estimate of (25.17) at rate `t` with constant `C`, then at every rate `σ > 0`
with `2 σ ≤ t`, under the counting condition at `σ`, the block Schur norm of `d₁ G S⁻¹` (the
plaquettes and the bonds grouped by the cells of their base sites) is at most
`√2 C e^{2 d t} κ_σ`; with `C = 2 b_t / √γ` this is `a₁ = 2 √2 b_t e^{2 d t} κ_σ / √γ`. -/
theorem blockSchurNorm_curl_mul_scale_inv_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {C t σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (hσt : 2 * σ ≤ t)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ (G *ᵥ f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((covariantCurlMatrix (Pi.single · 1) 𝟙).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      √2 * C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ :=
  blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hσ hσt hcond (by positivity)
    (fun p ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block p.1.site)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    fun _ _ _ hz ↦ blockNorm_curl_mul_scale_inv_le hgeom hC (by linarith) hG hz

omit [LinearOrder ι] in
/-- **Reduction of the blocks of `∇ G S⁻¹` to the second estimate of rs17 (25.17)**: if `G`
satisfies the second estimate of (25.17) at rate `t` with constant `C`, the blocks of `∇ G S⁻¹`
(`∇` the componentwise first differences) between the differences based in the cell of `y` and
the bonds based in the cell of `z` are at most `C e^{2 d t} e^{-t D(y, z)}`. -/
theorem blockNorm_grad_mul_scale_inv_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ (G *ᵥ f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {y z : ι → ZMod n} (hz : layerCorner L k Ω z = z) :
    blockNorm (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerCorner L k Ω r.2.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
      C * Real.exp (2 * Fintype.card ι * t) * Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  set s : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ) with hsdef
  have hsf : (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *ᵥ f = fun i ↦ s i * f i :=
    funext fun i ↦ mulVec_diagonal _ f i
  have hn : ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖s i * f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      rw [hsdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hℓ _).le),
        mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hℓ _).ne', one_pow, one_mul]
  have hf' : ∀ i, s i * f i ≠ 0 → i.1.1.1 ∈ F := fun i hi ↦
    mem_filter.2 ⟨mem_univ _, hf i (right_ne_zero_of_mul hi)⟩
  have hJ : ∀ r, g r ≠ 0 → t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι) ≤
      t * infLayerDist L k Ω F hF r.2.1.1 := fun r hr ↦
    mul_le_mul_of_nonneg_left (sub_two_mul_le_infLayerDist hgeom (hg r hr) hF) ht
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hsf]
  refine (hG F hF _ _ _ hf' hJ).trans (le_of_eq ?_)
  rw [hn, show -(t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι)) =
      2 * Fintype.card ι * t + -(t * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

omit [LinearOrder ι] in
/-- **Reduction of `𝒩_σ(∇ G S⁻¹)` to the second estimate of rs17 (25.17)**: if `G` satisfies the
second estimate of (25.17) at rate `t` with constant `C`, then at every rate `σ > 0` with
`2 σ ≤ t`, under the counting condition at `σ`, the block Schur norm of `∇ G S⁻¹` (the differences
and the bonds grouped by the cells of their base sites) is at most `C e^{2 d t} κ_σ`. -/
theorem blockSchurNorm_grad_mul_scale_inv_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {C t σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (hσt : 2 * σ ≤ t)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ (G *ᵥ f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerCorner L k Ω r.2.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ :=
  blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hσ hσt hcond (by positivity)
    (fun r ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block r.2.1.1)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    fun _ _ _ hz ↦ blockNorm_grad_mul_scale_inv_le hgeom hC (by linarith) hG hz

section Uniform

universe u

variable (ι) in
/-- **rs17 (25.26), first bound: `𝒩_σ(d₁ G S⁻¹) ≤ a₁ = 2 √2 b_t e^{2 d t} κ_σ / √γ`**, uniformly in
the volume, the depth, the domains and the colour type: under the hypotheses of
`exists_norm_inv_multiscaleOneFormOperator_endpoint_le` ((25.17), rate `t`, `b_t` of (25.15)), for
every rate `σ > 0` with `2 σ ≤ t` and the counting condition at `σ`, `G = T⁻¹`, `d₁` the curl on
the plaquettes, the plaquettes and the bonds grouped by the cells of their base sites.
**Constants are colour-free** (rs17): those of the colour-free (25.17). -/
theorem exists_blockSchurNorm_curl_mul_scale_inv_le [Nonempty ι] {L : ℕ} (hL : 1 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ σ : ℝ, 0 < σ → 2 * σ ≤ t → 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * √2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_endpoint_le ι hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 σ hσ hσt hσc ↦ ?_⟩
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith
  have hE := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω o hgeom ho ho' hsep κ Q' γ' hγ' hQ hKQ
    hker t ht ht1 htν ht2 ht3
  refine (blockSchurNorm_curl_mul_scale_inv_le hgeom hϱ1 hsep (by positivity) hσ hσt hσc
    fun F hF D₀ f J hf hJ ↦ (hE F hF D₀).2.1 f J hf hJ).trans (le_of_eq (by ring))

end Uniform

/-! ### The compositions of rs17 (25.26) -/

section Compositions

universe u

/-- The decidable equality of the coarse bonds, named: it keeps the instance of the `ℓ²` norm of the
matrices from the plaquettes to the coarse bonds below the instance size bound. -/
local instance instDecidableEqLevelBond {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} : DecidableEq (LevelBond S L k Ω) :=
  inferInstance

/-- **The flat curl of a gradient vanishes** on the `1`-form coordinates of the torus:
`d₁ d₀ = 0` (`covariantCurlMatrix_one_mul_torusDiffMatrix_one` read on the plaquettes and the
bonds of the torus). -/
theorem curl_mul_torusDiff_eq_zero : 𝒞 * 𝒟 = 0 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  rw [← submatrix_mul _ _ _ _ _ hbij, covariantCurlMatrix_one_mul_torusDiffMatrix_one]
  rfl

omit [LinearOrder ι] in
/-- **The identity behind rs17 (25.26), second bound**: for every `G` on the `1`-form coordinates
of the torus and every left factor `M` (the curl `d₁`, the first differences `∇`),
`M H S_c = (M G S⁻¹) Y* Ĉ⁻¹`, `H = G Q* (Q G Q*)⁻¹` the constrained minimiser of the
sum-normalised line sums (`S_c = W₁^{-1/2}`), `Y` the normalised line mass at coupling `1` and
`Ĉ = W₁^{1/2} (Q G Q*) W₁^{1/2}`: (25.23) multiplied by `M S`. -/
theorem mul_constrainedMinimizer_mul_eq {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hL : 0 < L) (o : List ι)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ) {m : Type*}
    (M : Matrix m (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ) :
    M * constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ)) =
    M * G * diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
      ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω 𝟙 *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL x
  have h := scale_inv_mul_constrainedMinimizer_mul_eq (k := k) (Ω := Ω) hL o G
  set S := diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) with hS
  set Si := diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) with hSi
  have hSS : S * Si = 1 := by
    rw [hS, hSi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hℓ _).ne', Complex.ofReal_one]
  set H := constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)
  set Sc := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))
  set Ym := (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω 𝟙 *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
    id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  set Ci := (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
      ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
    diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹
  calc M * H * Sc = M * (S * Si) * H * Sc := by rw [hSS, Matrix.mul_one]
    _ = M * S * (Si * H * Sc) := by simp only [Matrix.mul_assoc]
    _ = M * S * (Si * G * Si * Ymᴴ * Ci) := by rw [h]
    _ = M * (S * Si) * G * Si * Ymᴴ * Ci := by simp only [Matrix.mul_assoc]
    _ = M * G * Si * Ymᴴ * Ci := by rw [hSS, Matrix.mul_one]

/-- **The identity behind rs17 (25.26), third bound**: with `G = T⁻¹`,
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`, `R` the Landau
projection and `𝔊 = (1 - H 𝒬) G - G d₀ R d₀* G` (rs17 (7.9)):
`d₁ 𝔊 S⁻¹ = d₁ G S⁻¹ - (d₁ G S⁻¹) Y* Ĉ⁻¹ (Y A)`, `A = S⁻¹ G S⁻¹`, the gauge term of (25.24)
vanishing by `d₁ d₀ = 0` (`curl_mul_torusDiff_eq_zero`). -/
theorem curl_mul_constrainedGreen_mul_scale_inv_eq [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) :
    𝒞 * ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 𝟙 Q'
            (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
          (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ -
      (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ * 𝒟 *
        multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹) *
      diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) =
    𝒞 * (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) -
      𝒞 * (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 𝟙 *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 𝟙 *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)))) := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have h := scale_inv_mul_constrainedGreen_mul_scale_inv_eq hgeom ho ho' ha hγ hQ hKQ hker hT
  set G := (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
  set S := diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) with hS
  set Si := diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) with hSi
  have hSS : S * Si = 1 := by
    rw [hS, hSi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hℓ _).ne', Complex.ofReal_one]
  set 𝔊 := (1 - constrainedMinimizer G
      ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
      (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) * G -
    G * 𝒟 * multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ * G
  set Ym := (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω 𝟙 *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
    id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  set Ci := (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
      ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
    diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹
  set U := Si * 𝒟 * (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹
    with hUdef
  set R := multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1
  have hU : 𝒞 * S * U = 0 := by
    rw [hUdef]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc 𝒞 S Si, hSS, Matrix.mul_one, curl_mul_torusDiff_eq_zero, Matrix.zero_mul]
  calc 𝒞 * 𝔊 * Si = 𝒞 * (S * Si) * 𝔊 * Si := by rw [hSS, Matrix.mul_one]
    _ = 𝒞 * S * (Si * 𝔊 * Si) := by simp only [Matrix.mul_assoc]
    _ = 𝒞 * S * (Si * G * Si - Si * G * Si * Ymᴴ * Ci * (Ym * (Si * G * Si)) - U * R * Uᴴ) := by
        rw [h]
    _ = 𝒞 * (S * Si) * G * Si - 𝒞 * (S * Si) * G * Si * Ymᴴ * Ci * (Ym * (Si * G * Si)) -
          𝒞 * S * U * R * Uᴴ := by
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 𝒞 * G * Si - 𝒞 * G * Si * Ymᴴ * Ci * (Ym * (Si * G * Si)) := by
        rw [hSS, Matrix.mul_one, hU, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

omit [LinearOrder ι] in
/-- **rs17 (25.26), second bound, at one geometry**, for every left factor `M` (the curl `d₁`, the
first differences `∇`): under the separation `4 d L ≤ ϱ`, if `𝒩_σ(M G S⁻¹) ≤ N₁` (the rows of `M`
labelled by the corners `q`, the bonds grouped by the cells of their base sites) and
`𝒩_σ(Ĉ⁻¹) ≤ N_C` (the coarse bonds labelled by themselves with the pseudometric of their anchors),
`σ ≥ 0`, then `𝒩_σ(M H S_c) ≤ N₁ max(2 L^d, 4 d) e^{σ R_Q} N_C`; with `N₁ = a₁`, `N_C = c_I` this
is `a₁ y₀ c_I` (here with `y₀ / 2`). -/
theorem blockSchurNorm_mul_constrainedMinimizer_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {m : Type*} [Fintype m] (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ N₁ NC : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (q : m → ι → ZMod n) (M : Matrix m (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (hX : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω)) q
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (M * G * diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ N₁)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC) :
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun p : m ↦ (Sum.inl (q p) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (M * constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      N₁ * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NC := by
  rw [mul_constrainedMinimizer_mul_eq hgeom.one_le o G M]
  exact blockSchurNorm_mul_lineMass_conjTranspose_mul_le o hgeom hϱ hsep hσ q _ _ hX hC

/-- **rs17 (25.26), third bound, at one geometry**: under the separation `4 d L ≤ ϱ`, if
`𝒩_σ(d₁ G S⁻¹) ≤ N₁`, `𝒩_σ(A) ≤ N_A` (`A = S⁻¹ G S⁻¹`) and `𝒩_σ(Ĉ⁻¹) ≤ N_C`, `σ ≥ 0`, then
`𝒩_σ(d₁ 𝔊 S⁻¹) ≤ N₁ + (N₁ y N_C) (y N_A)`, `y = max(2 L^d, 4 d) e^{σ R_Q}`, for the constrained
Green operator `𝔊` of rs17 (7.9); with `N₁ = a₁`, `N_A = a₀`, `N_C = c_I` this is
`a₁ (1 + y₀² c_I a₀)` (here with `y₀ / 2`). `T` is invertible by
`posDef_multiscaleOneFormOperator_one`. -/
theorem blockSchurNorm_curl_mul_constrainedGreen_le [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ N₁ NA NC : ℝ} (hσ : 0 ≤ σ)
    (hX : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (𝒞 * (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ N₁)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (𝒞 * ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 𝟙 Q'
              (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
            (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ * 𝒟 *
          multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      N₁ + N₁ * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NC *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) := by
  rw [curl_mul_constrainedGreen_mul_scale_inv_eq hgeom ho ho' ha hγ hQ hKQ hker hT]
  refine le_trans (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)) ?_
  rw [NNReal.coe_add]
  exact add_le_add hX (blockSchurNorm_mul_lineMass_conjTranspose_mul_mul_lineMass_mul_le o hgeom
    hϱ hsep hσ (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site) _ _ _
    hX hC hA)

/-- **rs17 (25.26) at one geometry, from the second estimate of (25.17), (25.18) and (25.20)**: if
`G = T⁻¹` satisfies the second estimate of (25.17) at rate `t` with constant `C`, `𝒩_σ(A) ≤ N_A`
and the colour blocks of `Ĉ⁻¹` are at most `K e^{-ρ D(r(c), r(c'))}`, with `2 σ ≤ t`, `2 σ ≤ ρ` and
the counting condition at `σ`, then, with `N₁ = √2 C e^{2 d t} κ_σ`, `c_I = 2 d K κ_σ` and
`y = max(2 L^d, 4 d) e^{σ R_Q}`: `𝒩_σ(d₁ G S⁻¹) ≤ N₁`, `𝒩_σ(d₁ H S_c) ≤ N₁ y c_I` and
`𝒩_σ(d₁ 𝔊 S⁻¹) ≤ N₁ + (N₁ y c_I) (y N_A)`. `T` is invertible by
`posDef_multiscaleOneFormOperator_one`. -/
theorem blockSchurNorm_curl_mul_constrainedGreen_le_of_bounds [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω 𝟙 Q' a γ) (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      a)) {ϱ : ℝ} (hϱ1 : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {C t σ ρ NA K : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (hσt : 2 * σ ≤ t) (hσρ : 2 * σ ≤ ρ)
    (hσc : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hK : 0 ≤ K)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ
        ((multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *ᵥ
          f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hdec : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
        K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
          (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
            else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n))))) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (𝒞 * (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      √2 * C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦
        (Sum.inl (layerCorner L k Ω p.1.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (𝒞 * constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      √2 * C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
        (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) *
        (2 * Fintype.card ι * K * layerSumConst (Fintype.card ι) L σ) ∧
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (𝒞 * ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 𝟙 Q'
              (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
            (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹ * 𝒟 *
          multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 * (𝒟)ᴴ *
          (multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      √2 * C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ +
        √2 * C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
          (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (σ * (4 * Fintype.card ι * L + 4))) *
          (2 * Fintype.card ι * K * layerSumConst (Fintype.card ι) L σ) *
        ((((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NA) := by
  have hX := blockSchurNorm_curl_mul_scale_inv_le hgeom hϱ1 hsep hC hσ hσt hσc hG
  have hCinv := blockSchurNorm_le_of_blockNorm_anchor_le hgeom hϱ1 hsep hσ hσρ hσc hK
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
    (fun z ↦ card_filter_anchor_eq_le hgeom z) hdec
  exact ⟨hX, blockSchurNorm_mul_constrainedMinimizer_le o hgeom hϱL hsep hσ.le _
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site) 𝒞 hX hCinv,
    blockSchurNorm_curl_mul_constrainedGreen_le hgeom ho ho' ha hγ hQ hKQ hker hT hϱL hsep hσ.le
      hX hA hCinv⟩

omit [LinearOrder ι] in
/-- **`∇ G S⁻¹` and `∇ H S_c` in the block Schur algebra at one geometry**, `∇` the componentwise
first differences (the derivative bound of the flat `H` that CMP 102b §F consumes, L4 of the W94
design): for every `G` on the `1`-form coordinates of the torus satisfying the second estimate of
rs17 (25.17) at rate `t` with constant `C`, whose `Ĉ⁻¹` has colour blocks at most
`K e^{-ρ D(r(c), r(c'))}` ((25.20)), with `2 σ ≤ t`, `2 σ ≤ ρ` and the counting condition at `σ`:
`𝒩_σ(∇ G S⁻¹) ≤ N = C e^{2 d t} κ_σ` and `𝒩_σ(∇ H S_c) ≤ N y c_I`, `c_I = 2 d K κ_σ`,
`y = max(2 L^d, 4 d) e^{σ R_Q}`, `H = G Q* (Q G Q*)⁻¹`. -/
theorem blockSchurNorm_grad_mul_constrainedMinimizer_le_of_bounds {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ1 : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {C t σ ρ K : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (hσt : 2 * σ ≤ t) (hσρ : 2 * σ ≤ ρ)
    (hσc : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hK : 0 ≤ K)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ (G *ᵥ f))‖ ≤
        C * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    (hdec : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
        K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
          (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
            else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n))))) :
    (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerCorner L k Ω r.2.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦
        (Sum.inl (layerCorner L k Ω r.2.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix 𝟙 r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *
        constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
        (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (σ * (4 * Fintype.card ι * L + 4))) *
        (2 * Fintype.card ι * K * layerSumConst (Fintype.card ι) L σ) := by
  have hX := blockSchurNorm_grad_mul_scale_inv_le hgeom hϱ1 hsep hC hσ hσt hσc hG
  have hCinv := blockSchurNorm_le_of_blockNorm_anchor_le hgeom hϱ1 hsep hσ hσρ hσc hK
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
    (fun z ↦ card_filter_anchor_eq_le hgeom z) hdec
  exact ⟨hX, blockSchurNorm_mul_constrainedMinimizer_le o hgeom hϱL hsep hσ.le G
    (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerCorner L k Ω r.2.1.1) _ hX hCinv⟩

variable (ι) in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **rs17 (25.26): the curls of `G`, `H` and `𝔊` in the block Schur algebra**, uniformly in the
volume, the depth, the domains and the colour type. For `L ≥ 2` and `a > 0` there are `γ > 0`
((19.4)) and the constants `c_g, c_K, λ, λ_K, ϱ₀` of (25.1) such that, under the hypotheses of
`exists_blockSchurNorm_constrainedMinimizer_le` (rates `t`, `τ = t/2`, `σ` with `2 σ ≤ t_C`, the
counting condition at `σ`), with `G = T⁻¹`, `d₁` the curl on the plaquettes,
`H = G 𝒬* (𝒬 G 𝒬*)⁻¹`, `𝔊 = (1 - H 𝒬) G - G d₀ R d₀* G` (rs17 (7.9)),
`a₁ = 2 √2 b_t e^{2 d t} κ_σ / √γ` (`b_t` of (25.15)), `y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`,
`c_I = 4 d C_J κ_σ`, `C_J = 4 K_d + a`, and `a₀ = 2 e^{2 d t} κ_τ / γ`:
`𝒩_σ(d₁ G S⁻¹) ≤ a₁`, `𝒩_σ(d₁ H S_c) ≤ a₁ y₀ c_I` and `𝒩_σ(d₁ 𝔊 S⁻¹) ≤ a₁ (1 + y₀² c_I a₀)`. The
plaquettes are grouped by the corners of the cells of their base sites; in the second bound they
and the coarse bonds carry the pseudometric of the anchors. **Constants are colour-free** (rs17):
those of the one-colour instance at the cell sums, for every nonempty colour type `κ` and every
averaging `Q'` with the kernel of the cell sums; the three operators are `X ⊗ₖ 1_κ` (Kronecker
pairs of the curl, `G`, `H`, the line sums, the differences and the Landau projection). -/
theorem exists_blockSchurNorm_curl_mul_constrainedGreen_le [Nonempty ι] {L : ℕ}
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    ∀ σ : ℝ, 0 < σ →
      2 * σ ≤ min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (2 / γ * Real.exp (2 * Fintype.card ι * t) *
            layerSumConst (Fintype.card ι) L (t / 2))))) →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * √2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦
        (Sum.inl (layerCorner L k Ω p.1.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      ((covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * √2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
        (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) *
        (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          layerSumConst (Fintype.card ι) L σ) ∧
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        ((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1 Q'
              (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
            (levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ -
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * √2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
        (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
            layerSumConst (Fintype.card ι) L σ) *
          (2 / γ * Real.exp (2 * Fintype.card ι * t) *
            layerSumConst (Fintype.card ι) L (t / 2))) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_lineCovariance_le ι hL ha
  obtain ⟨K, ϱ₁, hK, Hcoer⟩ :=
    exists_sum_mul_norm_sq_le_gaugeFixed_one ι Unit (one_le_two.trans hL) ha
  refine ⟨γ, c_g, c_K, lam, lamK, max ϱ₀ ϱ₁, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 hτ σ hσ hσt hσc ↦ ?_⟩
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  -- the bounds of one colour at the cell sums
  have hγU : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQU : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hKU := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ)
  obtain ⟨hA, -, -, hdec, hG⟩ := H ν ϱ hν hνl hνK ((le_max_left _ _).trans hϱ) hθ hcount hϱL n k
    Ω o hgeom ho ho' h3 hsep Unit (layerCellSumMatrix o L k Ω 1) _ hγU hQU hKU (fun _ ↦ Iff.rfl) t
    ht ht1 htν ht2 ht3 hτ
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith only [hϱL, hd, hL1]
  have hσ4 : σ ≤ t / 2 / 2 / 2 := by
    have := hσt.trans (min_le_left _ _)
    linarith only [this]
  have hσ2 : σ ≤ t / 2 := by linarith only [hσ4, ht]
  have hσν : σ ≤ ν := by linarith only [hσ2, htν, ht]
  have hσt' : 2 * σ ≤ t := by linarith only [hσ4, ht]
  have hAσ := (l2_blockSchurNorm_expWeight_mono
    (fun _ _ ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _) hσ2 _ _ _).trans hA
  have hT := (posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK
    (Hcoer n k Ω o hgeom ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep) hγU hQU hKU
    (fun _ ↦ Iff.rfl)).isUnit
  have hCJ : 0 < 4 * oneFormLiftConst (Fintype.card ι) + a := by
    have := oneFormLiftConst_nonneg (Fintype.card ι)
    linarith
  obtain ⟨hX, hH, h𝔊⟩ := blockSchurNorm_curl_mul_constrainedGreen_le_of_bounds hgeom ho ho' ha.le
    hγU hQU hKU (fun _ ↦ Iff.rfl) hT hϱ1 hϱL hsep (by positivity) hσ hσt' hσt hσc
    (by positivity : (0 : ℝ) ≤ 2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) hG hAσ hdec
  -- the constants
  set a₁ := 2 * √2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
      √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
    Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ with ha₁
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) with hMdef
  set c_I := 4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
    layerSumConst (Fintype.card ι) L σ with hcI
  set a₀ := 2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have ha₁0 : 0 ≤ a₁ := by positivity
  have hcI0 : 0 ≤ c_I := by positivity
  have ha₀ : 0 ≤ a₀ := mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hN : √2 * (2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
      √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L σ = a₁ := by rw [ha₁]; ring
  have hc : 2 * (Fintype.card ι : ℝ) * (2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) *
      layerSumConst (Fintype.card ι) L σ = c_I := by rw [hcI]; ring
  have hy : M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
      2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by
    have he : Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
        Real.exp (ν * (4 * Fintype.card ι * L + 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσν (by positivity))
    have h0 : 0 ≤ M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by positivity
    exact (mul_le_mul_of_nonneg_left he hM).trans
      ((le_mul_of_one_le_left h0 one_le_two).trans_eq (by ring))
  have hy0 : 0 ≤ M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) := by positivity
  rw [hN, hc] at hH h𝔊
  rw [hN] at hX
  -- `T` of `Q'` is `T` of the cell sums, and the three operators are `X ⊗ₖ 1_κ`
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hGk := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := Unit) univ o o a)
  have hs := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (d := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (d' := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (w := fun y ↦ (((layerScale L k Ω y.1.1)⁻¹ : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hw := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ))
    (eβ' := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit))
    (d := fun r ↦ (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))
    (d' := fun r ↦ (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))
    (w := fun r ↦ (((√(levelBondWeight (Fintype.card ι) L r.1.1.1 1))⁻¹ : ℝ) : ℂ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hC := exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_of_eq
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit)))
    (f := fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
    (f' := fun p : LatticePlaquette (ι → ZMod n) ι × Unit ↦
      ((p.1.site, (p.1.dir1, p.1.dir2)), p.2))
    (f₀ := fun p : LatticePlaquette (ι → ZMod n) ι ↦ (p.site, (p.dir1, p.dir2)))
    (g := Subtype.val) (g' := Subtype.val) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hQ1 := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := Unit) univ o
  have hHk := exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hGk (exists_kronecker_one_submatrix_conjTranspose hQ1))
    (exists_kronecker_one_submatrix_inv (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul hQ1 hGk)
      (exists_kronecker_one_submatrix_conjTranspose hQ1)))
  have hHQ := exists_kronecker_one_submatrix_sub (exists_kronecker_one_submatrix_one (R := ℂ)
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))))
    (exists_kronecker_one_submatrix_mul hHk hQ1)
  have hD := exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit)))
    (f := Subtype.val) (g := Subtype.val) (f' := Subtype.val) (g' := Subtype.val)
    (f₀ := Subtype.val) (g₀ := Subtype.val)
    (eα₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eα₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hR := exists_multiscaleLandauProjection_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
    (κ' := Unit) univ o 1
  obtain ⟨X₁, hX₁, hX₁'⟩ :=
    exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hC hGk) hs
  obtain ⟨X₂, hX₂, hX₂'⟩ :=
    exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hC hHk) hw
  obtain ⟨X₃, hX₃, hX₃'⟩ := exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hC (exists_kronecker_one_submatrix_sub
      (exists_kronecker_one_submatrix_mul hHQ hGk)
      (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
        (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hGk hD) hR)
        (exists_kronecker_one_submatrix_conjTranspose hD)) hGk))) hs
  refine ⟨le_of_eq_of_le (congrArg (fun x : NNReal ↦ (x : ℝ))
      ((blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₁
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
        (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦ layerCorner L k Ω p.site)
        (q := fun y ↦ layerCorner L k Ω y.1.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
      (blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₁'
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × Unit ↦ layerCorner L k Ω p.1.site)
        (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦ layerCorner L k Ω p.site)
        (q := fun y ↦ layerCorner L k Ω y.1.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).symm)) hX,
    le_of_eq_of_le (congrArg (fun x : NNReal ↦ (x : ℝ))
      ((blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₂
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦
          (Sum.inl (layerCorner L k Ω p.1.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (Q := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦
          (Sum.inl (layerCorner L k Ω p.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (q := fun r ↦ (Sum.inr r : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
      (blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₂'
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × Unit ↦
          (Sum.inl (layerCorner L k Ω p.1.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (Q := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦
          (Sum.inl (layerCorner L k Ω p.site) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (q := fun r ↦ (Sum.inr r : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).symm))
      (hH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy ha₁0) hcI0)),
    le_of_eq_of_le (congrArg (fun x : NNReal ↦ (x : ℝ))
      ((blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₃
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × κ ↦ layerCorner L k Ω p.1.site)
        (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦ layerCorner L k Ω p.site)
        (q := fun y ↦ layerCorner L k Ω y.1.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
      (blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX₃'
        (P := fun p : LatticePlaquette (ι → ZMod n) ι × Unit ↦ layerCorner L k Ω p.1.site)
        (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
        (p := fun p : LatticePlaquette (ι → ZMod n) ι ↦ layerCorner L k Ω p.site)
        (q := fun y ↦ layerCorner L k Ω y.1.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).symm))
      (h𝔊.trans ?_)⟩
  calc a₁ + a₁ * (M * Real.exp (σ * (4 * Fintype.card ι * L + 4))) * c_I *
        (M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) * a₀)
      = a₁ * (1 + (M * Real.exp (σ * (4 * Fintype.card ι * L + 4))) ^ 2 * c_I * a₀) := by ring
    _ ≤ _ := by gcongr


variable (ι) in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **`∇ G S⁻¹` and `∇ H S_c` in the block Schur algebra**, uniformly in the volume, the depth, the
domains and the colour type (colour-free constants: those of (25.21),
`exists_blockNorm_inv_lineCovariance_le`) (`∇` the componentwise first differences; the
derivative bound of the flat `H` that CMP 102b §F consumes with (160), L4 of the W94 design): under
the hypotheses of
`exists_blockSchurNorm_curl_mul_constrainedGreen_le`, with `G = T⁻¹`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`,
`a₁' = 2 b_t e^{2 d t} κ_σ / √γ` (rs17's `a₁` of (25.26) without the `√2` of the curl),
`y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`, `c_I = 4 d C_J κ_σ`: `𝒩_σ(∇ G S⁻¹) ≤ a₁'` and
`𝒩_σ(∇ H S_c) ≤ a₁' y₀ c_I`. The differences are grouped by the corners of the cells of their base
sites; in the second bound they and the coarse bonds carry the pseudometric of the anchors. The
pointwise kernel form of CMP 102b (161) and the second-order bounds `∂*∂ H`, `Δ H` are
`exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le` and
`exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum`
(`MultiscaleConstrainedMinimizerPointwise`). -/
theorem exists_blockSchurNorm_grad_mul_constrainedMinimizer_le [Nonempty ι] {L : ℕ}
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    ∀ σ : ℝ, 0 < σ →
      2 * σ ≤ min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (2 / γ * Real.exp (2 * Fintype.card ι * t) *
            layerSumConst (Fintype.card ι) L (t / 2))))) →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerCorner L k Ω r.2.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦
        (Sum.inl (layerCorner L k Ω r.2.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *
        constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ *
        Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L σ *
        (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) *
        (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          layerSumConst (Fintype.card ι) L σ) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_lineCovariance_le ι hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 hτ σ hσ hσt hσc ↦ ?_⟩
  obtain ⟨-, -, -, hdec, hG⟩ := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω o hgeom ho ho' h3 hsep κ Q'
    γ' hγ' hQ hKQ hker t ht ht1 htν ht2 ht3 hτ
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith only [hϱL, hd, hL1]
  have hσ4 : σ ≤ t / 2 / 2 / 2 := by
    have := hσt.trans (min_le_left _ _)
    linarith only [this]
  have hσν : σ ≤ ν := by linarith only [hσ4, htν, ht]
  have hσt' : 2 * σ ≤ t := by linarith only [hσ4, ht]
  have hCJ : 0 < 4 * oneFormLiftConst (Fintype.card ι) + a := by
    have := oneFormLiftConst_nonneg (Fintype.card ι)
    linarith
  obtain ⟨hX, hH⟩ := blockSchurNorm_grad_mul_constrainedMinimizer_le_of_bounds o hgeom hϱ1 hϱL hsep
    (by positivity) hσ hσt' hσt hσc
    (by positivity : (0 : ℝ) ≤ 2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) hG hdec
  refine ⟨hX, hH.trans ?_⟩
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) with hMdef
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hy : M * Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
      2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by
    have he : Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
        Real.exp (ν * (4 * Fintype.card ι * L + 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσν (by positivity))
    have h0 : 0 ≤ M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by positivity
    exact (mul_le_mul_of_nonneg_left he hM).trans
      ((le_mul_of_one_le_left h0 one_le_two).trans_eq (by ring))
  rw [show 2 * (Fintype.card ι : ℝ) * (2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) *
      layerSumConst (Fintype.card ι) L σ = 4 * Fintype.card ι *
        (4 * oneFormLiftConst (Fintype.card ι) + a) * layerSumConst (Fintype.card ι) L σ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)

end Compositions

end LatticeGauge.Multiscale

