/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionBasic
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianBounds
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianClose
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource

/-!
# The form of the Hessian beyond the curl on the coordinates of a field

T. Bałaban, CMP 99 (1985), 389. The source's operators are on the `1`-forms of a domain `Ω₀` with
Dirichlet conditions on its complement (p. 417); here all links of the torus, at unit spacing.

* `star_dotProduct_torusHessianMatrix_mulVec`: on the coordinates `v` of a field `Y` in a basis
  `b`, `v* H v` is the Hessian of the plaquette action along `Y` (`backgroundHessian`), for every
  real functional and every basis;
* `star_dotProduct_hessianCurlDefect_mulVec`: `v* Δ' v = Δ(Y) - ∑_p re τ (T_p(Y)²)`,
  `Δ' = H - ½ Cᴴ C` ((3.10), p. 392), `T_p` the square curl;
* `norm_star_dotProduct_hessianCurlDefect_mulVec_le`: the bound of the Hessian against the square
  curl (`abs_backgroundHessian_sub_sum_covariantSquareCurl_le`) carried to `Δ'`;
* `norm_star_dotProduct_hessianCurlDefect_mulVec_le_of_plaquette`: the FORM bound of `Δ'` under the
  smallness of the plaquette defects of the field `W` itself, `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²`:
  `|v* Δ' v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ‖v_l‖²`, on the coordinates of fields (real vectors);
* `star_dotProduct_hessianCurlDefect_mulVec_eq_zero_of_flat`: the form of `Δ'` vanishes on the
  coordinates of fields when every plaquette holonomy of `W` is one.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The quadratic form after reindexing all links, for any linear synthesis map. -/
theorem dotProduct_submatrix_backgroundHessianOp (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {s : Finset (LatticeLink (ι → ZMod n) ι)}
    (φ : EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink (ι → ZMod n) ι → selfAdjoint A))
    (hs : ∀ l, l ∈ s)
    (w : ((ι → ZMod n) × ι) × κ → ℝ) :
    w ⬝ᵥ
      (((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τ P φ)).submatrix
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2))
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2)) *ᵥ
        w) =
      backgroundHessian (Pi.single · 1) W τ P
        (φ (WithLp.toLp 2 fun q ↦ w ((q.1.1.site, q.1.1.dir), q.2))) := by
  let eg : (((ι → ZMod n) × ι) × κ) ≃ (s × κ) :=
    { toFun := fun p ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2)
      invFun := fun q ↦ ((q.1.1.site, q.1.1.dir), q.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  set T := backgroundHessianOp (Pi.single · 1) W τ P φ with hT
  set M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm T with hM
  have hTM : Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ) M = T :=
    StarAlgEquiv.apply_symm_apply _ _
  change w ⬝ᵥ (M.submatrix eg eg *ᵥ w) = _
  rw [submatrix_mulVec_equiv]
  have hw' : (w ∘ eg.symm) ∘ eg = w := funext fun _ ↦ by simp
  have h1 := comp_equiv_dotProduct_comp_equiv (x := w ∘ eg.symm) (y := M *ᵥ (w ∘ eg.symm)) eg
  rw [hw'] at h1
  rw [h1]
  set u : EuclideanSpace ℝ (s × κ) := WithLp.toLp 2 (w ∘ eg.symm) with hu
  have hMu : M *ᵥ (w ∘ eg.symm) = WithLp.ofLp (T u) := by
    rw [← hTM, ofLp_toEuclideanCLM, hu, WithLp.ofLp_toLp]
  rw [hMu]
  calc (w ∘ eg.symm) ⬝ᵥ WithLp.ofLp (T u) = ⟪T u, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu, WithLp.ofLp_toLp]
    _ = backgroundHessian (Pi.single · 1) W τ P (φ u) :=
        inner_backgroundHessianOp_self (Pi.single · 1) W τ P φ u

/-- **The Hessian matrix on the coordinates of a field** (the source's operator is on a domain
with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus),
real form, for any coordinate map `φ` onto the fields of all links: on the coordinates `w` of a
field `Y` in a basis `b`, `w · (M w) = (d/dt)² ∑_p τ (1 - U_p (exp (i t Y) W)) |₀`, `M` the matrix
of `backgroundHessianOp` reindexed to the links of the torus. No orthonormality is needed. -/
theorem dotProduct_submatrix_toEuclideanCLM_symm_backgroundHessianOp_mulVec (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (b : Module.Basis κ ℝ (selfAdjoint A))
    {s : Finset (LatticeLink (ι → ZMod n) ι)}
    (φ : EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink (ι → ZMod n) ι → selfAdjoint A))
    (hs : ∀ l, l ∈ s) (hφ : ∀ u l, φ u l = ∑ i, u (⟨l, hs l⟩, i) • b i)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    (fun r : ((ι → ZMod n) × ι) × κ ↦ b.repr (Y ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τ univ φ)).submatrix
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2))
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2)) *ᵥ
        fun r ↦ b.repr (Y ⟨r.1.1, r.1.2⟩) r.2) =
      backgroundHessian (Pi.single · 1) W τ univ Y := by
  rw [dotProduct_submatrix_backgroundHessianOp τ W univ φ hs]
  congr 1
  funext l
  rw [hφ]
  exact b.sum_repr (Y l)

/-- The form of the complex matrix on real coefficients is the real second variation. -/
theorem star_dotProduct_torusHessianMatrixOfFamily_mulVec (b : κ → selfAdjoint A)
    (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (w : ((ι → ZMod n) × ι) × κ → ℝ) :
    star (fun r ↦ (w r : ℂ)) ⬝ᵥ (torusHessianMatrixOfFamily b τ P W *ᵥ fun r ↦ (w r : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W τ P
        (fun l ↦ ∑ i, w ((l.site, l.dir), i) • b i) : ℝ) : ℂ) := by
  have h := dotProduct_submatrix_backgroundHessianOp τ W P (linkLinearCombination b univ)
    (fun l ↦ mem_univ l) w
  have hφ : linkLinearCombination b univ
      (WithLp.toLp 2 fun q ↦ w ((q.1.1.site, q.1.1.dir), q.2)) =
        fun l ↦ ∑ i, w ((l.site, l.dir), i) • b i := by
    funext l
    rw [linkLinearCombination_apply, dite_eq_left (mem_univ _)]
  rw [hφ] at h
  have hstar : star (fun r ↦ (w r : ℂ)) = fun r ↦ (w r : ℂ) := by
    funext r
    simp
  rw [hstar]
  have e := congrArg (algebraMap ℝ ℂ) h
  rw [RingHom.map_dotProduct] at e
  refine Eq.trans ?_ e
  unfold torusHessianMatrixOfFamily
  congr 1
  funext i
  exact (RingHom.map_mulVec (algebraMap ℝ ℂ) _ _ i).symm

/-- **The Hessian matrix on the coordinates of a field** (the source's operator is on a domain
with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus):
for every real functional `τ` and every basis `b`, on the coordinates `v` of a field `Y`,
`v* H v = (d/dt)² ∑_p τ (1 - U_p (exp (i t Y) W)) |₀` (`backgroundHessian`). -/
theorem star_dotProduct_torusHessianMatrix_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (torusHessianMatrix b τ W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W τ univ Y : ℝ) : ℂ) := by
  unfold torusHessianMatrix
  rw [star_dotProduct_torusHessianMatrixOfFamily_mulVec]
  simp only [b.sum_repr]

namespace Multiscale

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- **The form of `Δ'` on the coordinates of a field** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): for
`b` orthonormal for the real part of `τ`, on the coordinates `v` of `Y`,
`v* Δ' v = Δ(Y) - ∑_p re τ (T_p(Y)²)`, `Δ(Y)` the Hessian of the plaquette action along `Y` and
`T_p` the square curl (`Δ = D*D + Δ'`, (3.10), p. 392). -/
theorem star_dotProduct_hessianCurlDefect_mulVec (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W τᵣ univ Y -
        ∑ p : LatticePlaquette (ι → ZMod n) ι, (τ (covariantSquareCurl (Pi.single · 1) W
          (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re : ℝ) : ℂ) := by
  rw [hessianCurlDefect, sub_mulVec, dotProduct_sub, star_dotProduct_torusHessianMatrix_mulVec,
    star_dotProduct_half_curl_mulVec_eq_sum_trace b τ htr hb W Y, Complex.ofReal_sub]

/-- **`Δ'` against the plaquette defects** (the source's operator is on a domain with Dirichlet
conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): for `b`
orthonormal for the real part of `τ`, on the coordinates `v` of `Y`,
`|v* Δ' v| ≤ ∑_p ‖W(∂p) - 1‖ (∑_{l ∈ ∂p} ‖Y_l‖_τ)²`, the bound
`abs_backgroundHessian_sub_sum_covariantSquareCurl_le` of the Hessian against the square curl. -/
theorem norm_star_dotProduct_hessianCurlDefect_mulVec_le
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ‖star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))‖ ≤
      ∑ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map fun l ↦
            Real.sqrt (τ ((Y l : A) ^ 2)).re).sum ^ 2 := by
  rw [star_dotProduct_hessianCurlDefect_mulVec, Complex.norm_real, Real.norm_eq_abs]
  have h := abs_backgroundHessian_sub_sum_covariantSquareCurl_le (Pi.single · 1) W τ htr univ Y
  simp only [sum_sqrt_trace_curlIncrements (Pi.single · 1) W τ htr Y] at h
  exact h

/-- **The form of `Δ'` vanishes at flat backgrounds** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): if
every plaquette holonomy of `W` is one, `v* Δ' v = 0` on the coordinates `v` of every field: the
Hessian is the curl part, with one trace and the half of the ordered pairs. -/
theorem star_dotProduct_hessianCurlDefect_mulVec_eq_zero_of_flat
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι, plaquetteHolonomy (Pi.single · 1) W p = 1)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      0 := by
  have h := norm_star_dotProduct_hessianCurlDefect_mulVec_le b τ htr hb W Y
  have h0 : ∑ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
        ((pathLinks (Pi.single · 1) p.site (squareWord p)).map fun l ↦
          Real.sqrt (τ ((Y l : A) ^ 2)).re).sum ^ 2 = 0 :=
    sum_eq_zero fun p _ ↦ by rw [hW p]; simp
  exact norm_le_zero_iff.1 (h.trans h0.le)

include htr in
/-- The trace form of the Hessian differs from the sum of the squared curls by at most
`8 (d - 1) L² κ₁` times the weighted trace mass. Only plaquettes of `P` enter the hypothesis.
No choice of coordinates or nondegeneracy of the trace is needed. -/
theorem abs_backgroundHessian_sub_sum_covariantSquareCurl_le_of_plaquette
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    |backgroundHessian (Pi.single · 1) W τᵣ P Y -
        ∑ p ∈ P, (τ (covariantSquareCurl (Pi.single · 1) W
          (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (τ ((Y l : A) ^ 2)).re / layerScale L k Ω l.site ^ 2 := by
  have hL0 : 0 < L := hL
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  set a : LatticeLink (ι → ZMod n) ι → ℝ := fun l ↦ Real.sqrt (τ ((Y l : A) ^ 2)).re with ha
  set g : LatticeLink (ι → ZMod n) ι → ℝ := fun l ↦ (L : ℝ) / layerScale L k Ω l.site * a l
    with hg
  have h0 : |backgroundHessian (Pi.single · 1) W τᵣ P Y -
        ∑ p ∈ P, (τ (covariantSquareCurl (Pi.single · 1) W
          (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re| ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
        ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum ^ 2 := by
    have h := abs_backgroundHessian_sub_sum_covariantSquareCurl_le (Pi.single · 1) W τ htr P Y
    simp only [sum_sqrt_trace_curlIncrements (Pi.single · 1) W τ htr Y] at h
    exact h
  have hnb (p : LatticePlaquette (ι → ZMod n) ι) (l : LatticeLink (ι → ZMod n) ι)
      (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
      layerScale L k Ω l.site ≤ L * layerScale L k Ω p.site := by
    apply layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ
    rcases site_eq_or_of_mem_pathLinks_squareWord _ p hl with h | h | h <;> rw [h]
    · rw [torusDist_self]
      norm_num
    · rw [torusDist_comm]
      exact (torusDist_add_single_le p.site p.dir1).trans (by norm_num)
    · rw [torusDist_comm]
      exact (torusDist_add_single_le p.site p.dir2).trans (by norm_num)
  have hq (p : LatticePlaquette (ι → ZMod n) ι) (l : LatticeLink (ι → ZMod n) ι)
      (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
      a l / layerScale L k Ω p.site ≤ g l := by
    have h1 := hnb p l hl
    have h2 := hℓ l.site
    have h3 := hℓ p.site
    have h4 : 0 ≤ a l := Real.sqrt_nonneg _
    rw [div_le_iff₀ h3, hg]
    calc a l = a l / layerScale L k Ω l.site * layerScale L k Ω l.site :=
          (div_mul_cancel₀ (a l) h2.ne').symm
      _ ≤ a l / layerScale L k Ω l.site * (L * layerScale L k Ω p.site) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg h4 h2.le)
      _ = (L : ℝ) / layerScale L k Ω l.site * a l * layerScale L k Ω p.site := by ring
  have hp (p : LatticePlaquette (ι → ZMod n) ι) (hpP : p ∈ P) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum ^ 2 ≤
        κ₁ * ((pathLinks (Pi.single · 1) p.site (squareWord p)).map g).sum ^ 2 := by
    have h3 := hℓ p.site
    have hsum : ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum /
        layerScale L k Ω p.site ≤
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map g).sum := by
      have hmem := hq p
      rw [pathLinks_squareWord] at hmem ⊢
      simp only [List.mem_cons, forall_eq_or_imp] at hmem
      obtain ⟨h1, h2, h3, h4, -⟩ := hmem
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [add_div, add_div, add_div]
      exact add_le_add h1 (add_le_add h2 (add_le_add h3 h4))
    have hnn : 0 ≤ ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum /
        layerScale L k Ω p.site :=
      div_nonneg (List.sum_nonneg fun _ hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact Real.sqrt_nonneg _) h3.le
    calc ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum ^ 2
        ≤ κ₁ / layerScale L k Ω p.site ^ 2 *
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum ^ 2 :=
          mul_le_mul_of_nonneg_right (hW p hpP) (sq_nonneg _)
      _ = κ₁ * (((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum /
          layerScale L k Ω p.site) ^ 2 := by ring
      _ ≤ κ₁ * ((pathLinks (Pi.single · 1) p.site (squareWord p)).map g).sum ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hsum 2) hκ₁
  have hcount := sum_sq_sum_map_pathLinks_le (Pi.single · 1) P g
    (m := 2 * (Fintype.card ι - 1)) fun l ↦
      (sum_le_sum_of_subset (subset_univ P)).trans
        (sum_count_pathLinks_squareWord (Pi.single · 1) l).le
  have hg2 (l : LatticeLink (ι → ZMod n) ι) :
      g l ^ 2 = (L : ℝ) ^ 2 * ((τ ((Y l : A) ^ 2)).re / layerScale L k Ω l.site ^ 2) := by
    have hs : Real.sqrt (τ ((Y l : A) ^ 2)).re ^ 2 = (τ ((Y l : A) ^ 2)).re :=
      Real.sq_sqrt (by
        simpa only [selfAdjoint.star_val_eq, pow_two] using
          τ.re_map_star_mul_self_nonneg (Y l : A))
    rw [hg, ha]
    simp only
    rw [mul_pow, div_pow, hs]
    ring
  calc _ ≤ ∑ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          ((pathLinks (Pi.single · 1) p.site (squareWord p)).map a).sum ^ 2 := h0
    _ ≤ ∑ p ∈ P, κ₁ * ((pathLinks (Pi.single · 1) p.site (squareWord p)).map g).sum ^ 2 :=
        sum_le_sum fun p hpP ↦ hp p hpP
    _ = κ₁ * ∑ p ∈ P, ((pathLinks (Pi.single · 1) p.site (squareWord p)).map g).sum ^ 2 := by
        rw [mul_sum]
    _ ≤ κ₁ * (4 * ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) * ∑ l, g l ^ 2) :=
        mul_le_mul_of_nonneg_left hcount hκ₁
    _ = _ := by
        simp only [hg2, ← mul_sum]
        push_cast
        ring

/-- **The FORM bound of `Δ'` under the smallness of the plaquette defects of the field itself**
(the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; here all links of the torus; on the coordinates `v` of fields, i.e. on real vectors, the
complex form is not stated here): for `b` orthonormal for the real part of `τ`, nested domains
with separation `ϱ ≥ 4 L` and `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for every plaquette (the defects of `W`
in `A`, not of its adjoint action),
`|v* Δ' v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ∑_c v(l, c)²` (`Δ = D*D + Δ'`, (3.10), p. 392). -/
theorem norm_star_dotProduct_hessianCurlDefect_mulVec_le_of_plaquette {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ‖star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))‖ ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (∑ c, b.repr (Y l) c ^ 2) / layerScale L k Ω l.site ^ 2 := by
  rw [star_dotProduct_hessianCurlDefect_mulVec, Complex.norm_real, Real.norm_eq_abs]
  have ht (l : LatticeLink (ι → ZMod n) ι) :
      (τ ((Y l : A) ^ 2)).re = ∑ c, b.repr (Y l) c ^ 2 := by
    simp only [sq]
    exact selfAdjoint.trace_mul_eq_sum_repr_mul hb (Y l) (Y l)
  simpa only [ht] using abs_backgroundHessian_sub_sum_covariantSquareCurl_le_of_plaquette
    L k Ω τ htr W univ hκ₁ hL hΩ hsep hϱ (fun p _ ↦ hW p) Y

end Multiscale

end LatticeGauge
