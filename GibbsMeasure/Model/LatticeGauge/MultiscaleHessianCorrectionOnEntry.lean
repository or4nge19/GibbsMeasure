/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionEntry

/-!
# The Hessian of a set of plaquettes beyond the full curl, entry by entry

For a set `P` of plaquettes, `E_P = H_P - ½ Cᴴ C` (`H_P` the Hessian matrix of the action of the
plaquettes of `P`, `C` the covariant curl of every square) is the part beyond the Hodge Laplacian
of the operator of a domain `S` whose plaquettes are those of `P` (T. Bałaban, CMP 102 (1985),
277, (5)). It is `Δ'_P - ½ (Cᴴ C - C_Pᴴ C_P)`: the first part is small on the plaquettes of `P`,
the second lives on the squares with a link based outside `S`, where the layers are `0`.

* `isSymm_hessianCurlDefectOn`, `norm_hessianCurlDefectOn_apply_le_of_plaquette`: the entries of
  `Δ'_P` from the plaquettes of `P` only;
* `Matrix.norm_conjTranspose_mul_self_apply_le`: the entries of `Mᴴ M` from the bound of `M`;
* `layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero`, `norm_curl_sub_curlOn_apply_le`: the curl of
  the squares outside `P` reads only sites of layer `0`, with entries at most `32 d`;
* `norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup` and
  `blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le`: the sup form and the
  block Schur bound of `E_P`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- **The entries of `Mᴴ M` from a bound of `M`**: if `∑ ‖M A‖² ≤ c ∑ ‖A‖²` for every `A`, every
entry of `Mᴴ M` has norm at most `c`. -/
theorem Matrix.norm_conjTranspose_mul_self_apply_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) {c : ℝ}
    (h : ∀ A : n → ℂ, ∑ q, ‖(M *ᵥ A) q‖ ^ 2 ≤ c * ∑ s, ‖A s‖ ^ 2) (r r' : n) :
    ‖(Mᴴ * M) r r'‖ ≤ c := by
  classical
  have hcol : ∀ s : n, ∑ q, ‖M q s‖ ^ 2 ≤ c := fun s ↦ by
    have e1 : ∀ q, (M *ᵥ Pi.single s (1 : ℂ)) q = M q s := fun q ↦ by
      rw [mulVec, dotProduct, Fintype.sum_eq_single s (fun t ht ↦ by simp [ht])]
      simp
    have e2 : ∑ t, ‖(Pi.single s (1 : ℂ) : n → ℂ) t‖ ^ 2 = 1 := by
      rw [Fintype.sum_eq_single s (fun t ht ↦ by simp [ht])]
      simp
    have h1 := h (Pi.single s 1)
    simp only [e1, e2, mul_one] at h1
    exact h1
  calc ‖(Mᴴ * M) r r'‖ = ‖∑ q, star (M q r) * M q r'‖ := by
        rw [Matrix.mul_apply]
        simp only [conjTranspose_apply]
    _ ≤ ∑ q, ‖M q r‖ * ‖M q r'‖ :=
        (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun q _ ↦ by rw [norm_mul, norm_star]))
    _ ≤ ∑ q, (‖M q r‖ ^ 2 + ‖M q r'‖ ^ 2) / 2 :=
        sum_le_sum fun q _ ↦ by nlinarith [sq_nonneg (‖M q r‖ - ‖M q r'‖)]
    _ = (∑ q, ‖M q r‖ ^ 2 + ∑ q, ‖M q r'‖ ^ 2) / 2 := by rw [← sum_add_distrib, sum_div]
    _ ≤ (c + c) / 2 := by
        gcongr
        exacts [hcol r, hcol r']
    _ = c := by ring

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- A plaquette outside the plaquettes of `S` (those whose four links have an end in `S`) has a
link based outside `S`. -/
theorem exists_mem_pathLinks_not_mem_of_not_mem_filter {S : Finset (ι → ZMod n)}
    {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : p ∉ univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) :
    ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S := by
  rw [mem_filter] at hp
  simp only [mem_univ, true_and, not_forall, not_or] at hp
  obtain ⟨l, hl, hl1, -⟩ := hp
  exact ⟨l, hl, hl1⟩

/-- **A square outside `P` is within one step of `Sᶜ`**: if every plaquette outside `P` has a
link based outside `S`, and the indicator of `P` at the square `(x, μ, ν)`, `μ ≠ ν`, is not `1`,
then a site outside `S` lies within `1` of `x`. -/
theorem exists_not_mem_torusDist_le_one_of_symmPlaquette_ne_one {S : Finset (ι → ZMod n)}
    {P : Finset (LatticePlaquette (ι → ZMod n) ι)}
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {x : ι → ZMod n} {μ ν : ι} (hμν : μ ≠ ν)
    (h : symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν ≠ 1) :
    ∃ z, z ∉ S ∧ torusDist x z ≤ 1 := by
  have hq : ∀ q : LatticePlaquette (ι → ZMod n) ι, q.site = x → q ∉ P →
      ∃ z, z ∉ S ∧ torusDist x z ≤ 1 := fun q hqx hqP ↦ by
    obtain ⟨l, hl, hl1⟩ := hP q hqP
    refine ⟨l.site, hl1, torusDist_le_one_of_eq_or (μ := q.dir1) (ν := q.dir2) ?_⟩
    rw [← hqx]
    exact site_eq_or_of_mem_pathLinks_squareWord _ q hl
  rcases lt_trichotomy μ ν with hlt | heq | hgt
  · refine hq ⟨x, μ, ν, hlt⟩ rfl fun hm ↦ h ?_
    simp only [symmPlaquette, hlt, ↓reduceDIte, hm, ↓reduceIte]
  · exact absurd heq hμν
  · refine hq ⟨x, ν, μ, hgt⟩ rfl fun hm ↦ h ?_
    simp only [symmPlaquette, not_lt.2 hgt.le, hgt, ↓reduceDIte, hm, ↓reduceIte]

/-- The curl on the squares of `P` is at most the covariant curl, row by row. -/
theorem sum_norm_covariantCurlMatrixOn_mulVec_sq_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ q, ‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) q‖ ^ 2 ≤
      ∑ q, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) q‖ ^ 2 := by
  refine sum_le_sum fun q _ ↦ ?_
  have e : (covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) q =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) q.1.1 q.1.2.1 q.1.2.2 *
        (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) q := by
    simp only [mulVec, dotProduct, covariantCurlMatrixOn, of_apply, mul_sum, mul_assoc]
  have hw01 : symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) q.1.1 q.1.2.1 q.1.2.2 = 0 ∨
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) q.1.1 q.1.2.1 q.1.2.2 = 1 := by
    rw [symmPlaquette]
    split_ifs <;> simp
  have hw : ‖symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) q.1.1 q.1.2.1 q.1.2.2‖ ≤ 1 := by
    rcases hw01 with h | h <;> rw [h] <;> simp
  rw [e, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

/-- **The entries of the curl of the squares outside `P`**: every entry of `Cᴴ C - C_Pᴴ C_P` has
norm at most `32 d`. -/
theorem norm_curl_sub_curlOn_apply_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (r r' : ((ι → ZMod n) × ι) × κ) :
    ‖((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U -
      (covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ * covariantCurlMatrixOn (Pi.single · 1) P U)
        r r'‖ ≤ 32 * Fintype.card ι := by
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 := Matrix.norm_conjTranspose_mul_self_apply_le _
    (sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul U) r r'
  have h2 := Matrix.norm_conjTranspose_mul_self_apply_le _
    (fun A ↦ (sum_norm_covariantCurlMatrixOn_mulVec_sq_le U P A).trans
      (sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul U A)) r r'
  linarith

/-- **The curl of the squares outside `P` reads only sites of layer `0`**: if every plaquette
outside `P` has a link based outside `S` and `Sᶜ` is more than `2` from `Ω 1`, then a nonzero
entry of `Cᴴ C - C_Pᴴ C_P` sits at a row of layer `0`. -/
theorem layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y) {P : Finset (LatticePlaquette (ι → ZMod n) ι)}
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {r r' : ((ι → ZMod n) × ι) × κ}
    (h : ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U -
      (covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ * covariantCurlMatrixOn (Pi.single · 1) P U)
        r r' ≠ 0) :
    layer k Ω r.1.1 = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨x, μ, ν⟩, c⟩ := q
  have hon : ∀ s, covariantCurlMatrixOn (Pi.single · 1) P U ((x, (μ, ν)), c) s =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν *
        covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) s := fun s ↦ rfl
  have hw : symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν ≠ 1 := fun h1 ↦ hq (by
    simp only [conjTranspose_apply, hon, h1, one_mul, sub_self])
  have hne : covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) r ≠ 0 := fun h0 ↦ hq (by
    simp only [conjTranspose_apply, hon, h0, mul_zero, star_zero, zero_mul, sub_self])
  have hμν : μ ≠ ν := by
    rintro rfl
    exact hne (by simp [covariantCurlMatrix])
  obtain ⟨z, hzS, hzx⟩ := exists_not_mem_torusDist_le_one_of_symmPlaquette_ne_one hP hμν hw
  have hy : torusDist x r.1.1 ≤ 1 :=
    torusDist_le_one_of_eq_or (eq_or_of_covariantCurlMatrix_apply_ne_zero _ U hne)
  by_contra h0
  have h3 := hS z hzS r.1.1 (mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 h0))
  rw [torusDist_comm] at hzx
  linarith [torusDist_triangle z x r.1.1]

section Defect

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- `Δ'_P` is symmetric: Hermitian with real entries. -/
theorem isSymm_hessianCurlDefectOn (P : Finset (LatticePlaquette (ι → ZMod n) ι)) :
    (hessianCurlDefectOn b τ htr hb W P).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rw [← (isHermitian_hessianCurlDefectOn b τ htr hb W P).apply i j, Complex.star_def]
    exact (Complex.conj_eq_iff_im.2 (im_hessianCurlDefectOn_apply b τ htr hb W P j i)).symm

/-- **The entries of `Δ'_P` from the plaquettes of `P`**: under the hypotheses of
`norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq`,
`‖Δ'_P(r, r')‖ ≤ 4 (d - 1) L² κ₁ (ℓ(r)⁻² + ℓ(r')⁻²)`, by polarisation. -/
theorem norm_hessianCurlDefectOn_apply_le_of_plaquette (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (r r' : ((ι → ZMod n) × ι) × κ) :
    ‖hessianCurlDefectOn b τ htr hb W P r r'‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        (1 / layerScale L k Ω r.1.1 ^ 2 + 1 / layerScale L k Ω r'.1.1 ^ 2) := by
  have hform (v : ((ι → ZMod n) × ι) × κ → ℂ) :
      ‖star v ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ v)‖ ≤
        ∑ p : ((ι → ZMod n) × ι) × κ, 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ /
          layerScale L k Ω p.1.1 ^ 2 * ‖v p‖ ^ 2 := by
    refine (norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq b τ htr hb W L k Ω P
      hκ₁ hL hΩ hsep hϱ hW v).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    simp only [LatticeLink.equivProd_apply, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  refine (Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le
    (isSymm_hessianCurlDefectOn b τ htr hb W P)
    (w := fun p : ((ι → ZMod n) × ι) × κ ↦ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      κ₁ / layerScale L k Ω p.1.1 ^ 2) hform r r').trans (le_of_eq ?_)
  ring

/-- `E_P = H_P - ½ Cᴴ C` is Hermitian. -/
theorem isHermitian_torusHessianMatrixOn_sub_curl (P : Finset (LatticePlaquette (ι → ZMod n) ι)) :
    (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W))).IsHermitian := by
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact (isHermitian_torusHessianMatrixOn b τ W P).sub
    ((isHermitian_conjTranspose_mul_self _).smul hc)

/-- **`E_P = H_P - ½ Cᴴ C` has range two**: its entry between two links whose base sites are more
than `2` apart is `0`. -/
theorem torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (r r' : ((ι → ZMod n) × ι) × κ)
    (h : 2 < torusDist r.1.1 r'.1.1) :
    (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W))) r r' = 0 :=
  torusHessianMatrixOfFamily_sub_curl_apply_eq_zero_of_two_lt_torusDist (⇑b) τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) W P (𝒰 W) r r' h

/-- **The sup form of `E_P = H_P - ½ Cᴴ C`**: if every plaquette outside `P` has a link based
outside `S`, `Sᶜ` is more than `2` from `Ω 1` and `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` on `P`, then for
`R ≥ 2`, `‖(E_P v)(x)‖ ≤ e_P ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`, with
`e_P = (4 (d - 1) L² (1 + L²) κ₁ + 16 d) · #κ · d · e 4^d 2^d`. -/
theorem norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y) (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {κ₁ ϱ R : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hR : 2 ≤ R)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ v) x‖ ≤
      (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ +
          16 * Fintype.card ι) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖ := by
  have hx0 : 0 < layerScale L k Ω x.1 := layerScale_pos (by omega) x.1
  have hx1 : 1 ≤ layerScale L k Ω x.1 := one_le_layerScale hL x.1
  have hk : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ :=
    mul_nonneg (by positivity) hκ₁
  have hc : 0 ≤ (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ +
      16 * Fintype.card ι) / layerScale L k Ω x.1 ^ 2 :=
    div_nonneg (add_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)) (by positivity)
  have hent (y : (ι → ZMod n) × ι) (i j : κ) :
      ‖(torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) (x, i) (y, j)‖ ≤
        (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ +
          16 * Fintype.card ι) / layerScale L k Ω x.1 ^ 2 := by
    by_cases hy : torusDist x.1 y.1 ≤ 2
    · have e : (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 W))) (x, i) (y, j) =
          hessianCurlDefectOn b τ htr hb W P (x, i) (y, j) - ((1 / 2 : ℝ) : ℂ) *
            (((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 W) -
              (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
                covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) (x, i) (y, j)) := by
        simp only [hessianCurlDefectOn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e]
      have h1 := norm_hessianCurlDefectOn_apply_le_of_plaquette b τ htr hb W L k Ω P hκ₁ hL hΩ
        hsep hϱ hW (x, i) (y, j)
      have h2 : 1 / layerScale L k Ω y.1 ^ 2 ≤ (L : ℝ) ^ 2 * 1 / layerScale L k Ω x.1 ^ 2 :=
        div_layerScale_sq_le_of_torusDist_le hL hΩ hsep (r := 2) (by norm_num)
          (by linarith only [hϱ]) (hy.trans (by linarith only [hx1])) zero_le_one
      have h3 : ‖((1 / 2 : ℝ) : ℂ) *
          (((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 W) -
            (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
              covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) (x, i) (y, j))‖ ≤
          16 * Fintype.card ι / layerScale L k Ω x.1 ^ 2 := by
        by_cases hX : (((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 W) -
            (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
              covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) (x, i) (y, j)) = 0
        · rw [hX, mul_zero, norm_zero]
          positivity
        · have h0 := layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero hΩ hS hP (𝒰 W) hX
          have hℓ : layerScale L k Ω x.1 = 1 := by
            rw [layerScale, h0, pow_zero]
          have h4 := norm_curl_sub_curlOn_apply_le (𝒰 W) P (x, i) (y, j)
          rw [hℓ, one_pow, div_one, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
              (1 / layerScale L k Ω x.1 ^ 2 + (L : ℝ) ^ 2 * 1 / layerScale L k Ω x.1 ^ 2) +
            16 * Fintype.card ι / layerScale L k Ω x.1 ^ 2 :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hk)) h3
        _ = _ := by ring
    · rw [torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist b τ htr hb W P (x, i)
        (y, j) (not_le.1 hy), norm_zero]
      exact hc
  refine (norm_euclideanField_mulVec_le_iSup_of_local _ v x (ρ := 2) (by norm_num) hc
    (fun y hy i j ↦ torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist b τ htr hb W
      P (x, i) (y, j) hy) hent
    (fun y ↦ ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1) fun y hy ↦ ?_).trans (le_of_eq ?_)
  · have h1 := dist_le_torusDist y.1 x.1
    rw [torusDist_comm] at h1
    have h2 : R ≤ R * layerScale L k Ω x.1 := le_mul_of_one_le_right (by linarith only [hR]) hx1
    linarith only [h1, hy, hR, h2]
  · ring

/-- **The block Schur norm of `ℓ E_P ℓ`**: under the hypotheses of
`norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup` on a multiscale geometry
separated by `ϱ > 1`, at a rate `σ > 0` with `2 d log L ≤ (σ / 2) (ϱ - 1)`, the block Schur norm
of `ℓ E_P ℓ` is at most `L √#κ e_P e^{2 σ (2 L + 2 d)} κ_σ`. -/
theorem blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y) (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {κ₁ ϱ σ : ℝ} (hκ₁ : 0 ≤ κ₁) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
        (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *
          diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤
      L * √(Fintype.card κ) *
          ((4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ +
              16 * Fintype.card ι) *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))) *
        Real.exp (2 * σ * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L σ :=
  blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1 hsep (R := 2)
    zero_le_two (by linarith only [hϱ])
    (mul_nonneg (add_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)) (by positivity))
    hσ hcond _ (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb W P)
    (fun v x ↦ norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup b τ htr hb W L k
      Ω hS P hP (R := 2) hκ₁ hgeom.one_le hgeom.nested hsep hϱ le_rfl hW v x)

end Defect

/-- info:
'Matrix.norm_conjTranspose_mul_self_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.norm_conjTranspose_mul_self_apply_le

/-- info:
'LatticeGauge.Multiscale.exists_mem_pathLinks_not_mem_of_not_mem_filter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mem_pathLinks_not_mem_of_not_mem_filter

/-- info:
'LatticeGauge.Multiscale.exists_not_mem_torusDist_le_one_of_symmPlaquette_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_not_mem_torusDist_le_one_of_symmPlaquette_ne_one

/-- info:
'LatticeGauge.Multiscale.sum_norm_covariantCurlMatrixOn_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_covariantCurlMatrixOn_mulVec_sq_le

/-- info:
'LatticeGauge.Multiscale.norm_curl_sub_curlOn_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_curl_sub_curlOn_apply_le

/-- info:
'LatticeGauge.Multiscale.layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.isSymm_hessianCurlDefectOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isSymm_hessianCurlDefectOn

/-- info:
'LatticeGauge.Multiscale.norm_hessianCurlDefectOn_apply_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_hessianCurlDefectOn_apply_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.isHermitian_torusHessianMatrixOn_sub_curl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isHermitian_torusHessianMatrixOn_sub_curl

/-- info:
'LatticeGauge.Multiscale.torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le

end LatticeGauge.Multiscale
