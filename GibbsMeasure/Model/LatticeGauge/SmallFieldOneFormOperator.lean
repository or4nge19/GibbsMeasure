/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldGaugeFixed
public import GibbsMeasure.Model.LatticeGauge.TowerLineEnergy

/-!
# The operator of the `1`-forms at a small-field background is coercive

The principal part of T. Bałaban, CMP 99 (1985), 389, (3.26), at a background `U` whose
plaquettes are within `α₀ η²` of `1`: the operator `T_U = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q` of the `1`-forms
(`Multiscale.multiscaleOneFormOperator` of the uniform geometry at the colour field `Ad U` in the
coordinates of a trace-orthonormal basis `b`, the averaging `Q'` the average of gauge functions
`Q'_i(U)` read at the corners of the cells, `Q = m^d · toMatrix Q^B_i(U)` the line sums)
satisfies `m⁻² ‖v‖² ≤ K₀ (1 + a⁻¹) Re ⟨v, T_U v⟩`, `m = L^{K-i}`, and is invertible (rs17 (19.4)
at the background; harvest O-1 = N1.1 in the encoding of the operator). `T_U` is (3.26) with the
Hessian `Δ(U)` of (3.10) replaced by its principal part `½ Cᴴ C` (the exterior curl): the
correction `Δ′(U)` is omitted (rs17 (43.7)); the coercivity of (3.26) itself is
`exists_forall_le_backgroundHessian_of_plaquette` (`SmallFieldGaugeFixed`).

* `exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`: **(19.4) at
  the background**, `κ₀`, `K₀` depending on `d`, `L`, `τ`, `b` only;
  `exists_posDef_multiscaleOneFormOperator`: **`T_U` is positive definite and invertible** (the
  hypothesis of `exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec`).
* The proof is the coercivity in the holonomy-curl form `exists_forall_le_gaugeFixed_of_plaquette`
  carried to `T_U`:
  - **complexification** (`Matrix.norm_mulVec_sq_eq_of_im_eq_zero`,
    `Matrix.re_map_ofReal_mulVec`, …): `T_U` has real entries in the coordinates of `b`
    (`torusDiffMatrix_adjointColour_eq`: `D = -X`, `X` the matrix of the gauge directions;
    `laplacianOn_adjointColour_eq`: `Δ_U = XᵀX`; `im_covariantCurlMatrix_adjointColour_mulVec`);
  - **the Landau projection is the real orthogonal projection**
    (`Multiscale.multiscaleLandauProjection_mulVec_ofReal`, from
    `Matrix.sub_mulVec_dotProduct_eq_zero_of_projection`), once `G'` and `Q' G'² Q'*` exist
    (`Multiscale.isUnit_multiscaleOperatorOn_of_poincare` from the Poincaré inequality on
    `ker Q'_i(U)`, `Multiscale.isUnit_cornerGreenSq_of_surjective` from its right inverse); the
    averaging `Q'` reads each cell only on its sites (`towerGaugeAverage_corner_supp`), vanishes
    on the real and imaginary parts of `ker Q'_i(U)`
    (`averageOn_towerGaugeAverage_mulVec_eq_zero_iff`) and is onto
    (`surjective_averageOn_towerGaugeAverage`);
  - **the holonomy curl and the colour curl** (`covariantCurlC_eq_add_unitaryConjLinear`,
    `sum_trace_covariantCurlC_le_covariantCurlMatrix`): `C_p = T_p + (Ad_P - 1) q`, so
    `∑_p τ (C_p²) ≤ ‖C_{Ad U} Y‖² + 32 d² ‖τ‖ (∑_a ‖b_a‖²) B² |Y|²`, absorbed for `α₀` small;
  - **the averaging energy** `∑ W ‖Q Y‖² = a m^{d-4} |Q^B_i(U) Y|²`
    (`sum_levelBondWeight_mul_norm_towerLineSum_sq_eq_zpow`).

Staged here (homes at a quiet batch): the `Matrix` complexification lemmas and
`sub_mulVec_dotProduct_eq_zero_of_projection` (`LandauDefect`),
`re_star_dotProduct_multiscaleOneFormOperator_univ_eq` (`MultiscaleOneFormGreen`), the
`Multiscale` real-Landau section (`MultiscaleLandau`), `levelSiteBasis_repr_apply`
(`CurvatureTowerSplit`), `covariantCurlC_eq_add_unitaryConjLinear` (`CurlAdjointCurl`).
-/
@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace Matrix

/-! ### Matrices with real entries on complex vectors; the real orthogonal projection -/

section Complexify

variable {m n : Type*} [Fintype n]

/-- **A complex matrix sending the real vectors to real vectors** splits the squared norm of its
image into the parts of the real and imaginary parts of the vector. -/
theorem norm_mulVec_sq_eq_of_im_eq_zero (M : Matrix m n ℂ)
    (hM : ∀ x : n → ℝ, ∀ i, ((M *ᵥ fun j ↦ (x j : ℂ)) i).im = 0) (v : n → ℂ) (i : m) :
    ‖(M *ᵥ v) i‖ ^ 2 = ‖(M *ᵥ fun j ↦ ((v j).re : ℂ)) i‖ ^ 2 +
      ‖(M *ᵥ fun j ↦ ((v j).im : ℂ)) i‖ ^ 2 := by
  have hv : v = (fun j ↦ ((v j).re : ℂ)) + Complex.I • fun j ↦ ((v j).im : ℂ) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  have ha := hM (fun j ↦ (v j).re) i
  have hc := hM (fun j ↦ (v j).im) i
  have e : (M *ᵥ v) i = (M *ᵥ fun j ↦ ((v j).re : ℂ)) i +
      Complex.I * (M *ᵥ fun j ↦ ((v j).im : ℂ)) i := by
    conv_lhs => rw [hv]
    rw [mulVec_add, mulVec_smul]
    rfl
  rw [e, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, ha, hc]
  ring

/-- The squared norm of a complex vector is that of its real part plus that of its imaginary
part. -/
theorem sum_norm_sq_eq_re_add_im (v : n → ℂ) :
    ∑ j, ‖v j‖ ^ 2 = (fun j ↦ (v j).re) ⬝ᵥ (fun j ↦ (v j).re) +
      (fun j ↦ (v j).im) ⬝ᵥ (fun j ↦ (v j).im) := by
  simp only [dotProduct, ← Finset.sum_add_distrib, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]

/-- The real part of a real matrix on a complex vector is the matrix on the real part. -/
theorem re_map_ofReal_mulVec (M : Matrix m n ℝ) (v : n → ℂ) (i : m) :
    ((M.map Complex.ofRealHom *ᵥ v) i).re = (M *ᵥ fun j ↦ (v j).re) i := by
  simp only [mulVec, dotProduct, map_apply, Complex.re_sum, Complex.ofRealHom_eq_coe,
    Complex.re_ofReal_mul]

/-- The imaginary part of a real matrix on a complex vector is the matrix on the imaginary
part. -/
theorem im_map_ofReal_mulVec (M : Matrix m n ℝ) (v : n → ℂ) (i : m) :
    ((M.map Complex.ofRealHom *ᵥ v) i).im = (M *ᵥ fun j ↦ (v j).im) i := by
  simp only [mulVec, dotProduct, map_apply, Complex.im_sum, Complex.ofRealHom_eq_coe,
    Complex.im_ofReal_mul]

/-- A real matrix on a real vector. -/
theorem map_ofReal_mulVec_ofReal (M : Matrix m n ℝ) (x : n → ℝ) :
    (M.map Complex.ofRealHom *ᵥ fun j ↦ (x j : ℂ)) = fun i ↦ ((M *ᵥ x) i : ℂ) := by
  funext i
  exact (RingHom.map_mulVec Complex.ofRealHom M x i).symm

end Complexify

section RealProjection

variable {n Λ B : Type*} [Fintype n] [Fintype Λ]

/-- **The projection of the gauge-fixed form is orthogonal**: if `R` fixes the Laplacians
`DᵀD μ` of `ker T` and kills their orthogonal complement, then `v - R v` is orthogonal to them,
for every `v` (`R v` is the orthogonal projection of `v`). -/
theorem sub_mulVec_dotProduct_eq_zero_of_projection (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (R : Matrix Λ Λ ℝ)
    (hRN : ∀ μ, T *ᵥ μ = 0 → R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ))
    (hkill : ∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (v μ : Λ → ℝ) (hμ : T *ᵥ μ = 0) : (v - R *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0 := by
  classical
  set N : Submodule ℝ (Λ → ℝ) := LinearMap.ker (Matrix.toLin' T) with hN
  have hNm (ν : Λ → ℝ) : ν ∈ N ↔ T *ᵥ ν = 0 := by
    rw [hN, LinearMap.mem_ker, Matrix.toLin'_apply]
  have hmem (ν : Λ → ℝ) (hν : T *ᵥ ν = 0) :
      Dᵀ *ᵥ (D *ᵥ ν) ∈ N.map (Matrix.toLin' (Dᵀ * D)) :=
    Submodule.mem_map.2 ⟨ν, (hNm ν).2 hν, by rw [Matrix.toLin'_apply, mulVec_mulVec]⟩
  obtain ⟨p, hp, hperp⟩ :=
    exists_mem_forall_sub_dotProduct_eq_zero (N.map (Matrix.toLin' (Dᵀ * D))) v
  obtain ⟨μ', hμ', rfl⟩ := Submodule.mem_map.1 hp
  rw [hNm] at hμ'
  rw [Matrix.toLin'_apply, ← mulVec_mulVec] at hperp
  have h1 : R *ᵥ (v - Dᵀ *ᵥ (D *ᵥ μ')) = 0 :=
    hkill _ fun ν hν ↦ hperp _ (hmem ν hν)
  rw [mulVec_sub, hRN μ' hμ', sub_eq_zero] at h1
  rw [h1]
  exact hperp _ (hmem μ hμ)

end RealProjection

end Matrix

namespace LatticeGauge.Multiscale

/-! ### The Landau projection of a real averaging -/

section RealLandau

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [DecidableEq κ] in
/-- Sums over the sites of the torus as the domain `univ`. -/
theorem sum_subtype_univ_eq {M : Type*} [AddCommMonoid M] (f : (ι → ZMod n) × κ → M) :
    ∑ g : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}, f g.1 = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv
    (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) fun x ↦ mem_univ x.1)
    _ _ fun _ ↦ rfl

omit [DecidableEq κ] in
/-- The real part of a real Laplacian on the torus. -/
theorem re_submatrix_map_ofReal_mulVec (M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℝ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (g : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}) :
    (((M.map Complex.ofRealHom).submatrix Subtype.val Subtype.val *ᵥ l) g).re =
      (M *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).re) g.1 := by
  simp only [mulVec, dotProduct, submatrix_apply, map_apply, Complex.re_sum,
    Complex.ofRealHom_eq_coe, Complex.re_ofReal_mul]
  exact sum_subtype_univ_eq (fun q ↦ M g.1 q * (l ⟨q, mem_univ _⟩).re)

omit [DecidableEq κ] in
/-- The imaginary part of a real Laplacian on the torus. -/
theorem im_submatrix_map_ofReal_mulVec (M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℝ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (g : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}) :
    (((M.map Complex.ofRealHom).submatrix Subtype.val Subtype.val *ᵥ l) g).im =
      (M *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).im) g.1 := by
  simp only [mulVec, dotProduct, submatrix_apply, map_apply, Complex.im_sum,
    Complex.ofRealHom_eq_coe, Complex.im_ofReal_mul]
  exact sum_subtype_univ_eq (fun q ↦ M g.1 q * (l ⟨q, mem_univ _⟩).im)

/-- **The Landau projection of a real averaging with a real Laplacian is the real orthogonal
projection** (T. Bałaban, CMP 99 (1985), 389, (3.21)–(3.25), in real coordinates): on the torus,
if the covariant Laplacian is `XᵀX` in real coordinates, the averaging `Q'` vanishes exactly on
the vectors whose real and imaginary parts lie in `ker T`, `G'` and `Q' G'² Q'*` are invertible,
and `R` fixes `XᵀX (ker T)`, maps into it and kills its orthogonal complement, then `R(U)` acts
on the real vectors as `R`. -/
theorem multiscaleLandauProjection_mulVec_ofReal (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q a)) {V B : Type*} [Fintype V]
    (X : Matrix V ((ι → ZMod n) × κ) ℝ) (T : Matrix B ((ι → ZMod n) × κ) ℝ)
    (R : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℝ)
    (hΔ : laplacianOn univ U =
      ((Xᵀ * X).map Complex.ofRealHom).submatrix Subtype.val Subtype.val)
    (hker : ∀ l, averageOn univ L k Ω Q *ᵥ l = 0 ↔
      T *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).re) = 0 ∧ T *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).im) = 0)
    (hRN : ∀ μ, T *ᵥ μ = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hRM : ∀ f, ∃ μ, T *ᵥ μ = 0 ∧ Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hkill : ∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (z : (ι → ZMod n) × κ → ℝ) :
    multiscaleLandauProjection univ L k Ω U Q a *ᵥ (fun x ↦ (z x.1 : ℂ)) =
      fun x ↦ ((R *ᵥ z) x.1 : ℂ) := by
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  have hP := isStarProjection_multiscaleLandauProjection univ hK
  set P := multiscaleLandauProjection univ L k Ω U Q a with hPdef
  have hfix : P *ᵥ (fun x ↦ ((R *ᵥ z) x.1 : ℂ)) = fun x ↦ ((R *ᵥ z) x.1 : ℂ) := by
    obtain ⟨μ, hμ, hμR⟩ := hRM z
    refine (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ hS hB hK _).2
      ⟨fun x ↦ (μ x.1 : ℂ), (hker _).2 ⟨by simpa using hμ, by
        simp only [Complex.ofReal_im]
        exact mulVec_zero T⟩, ?_⟩
    funext g
    refine Complex.ext ?_ ?_
    · rw [hΔ, re_submatrix_map_ofReal_mulVec, Complex.ofReal_re, ← hμR, mulVec_mulVec]
      simp
    · rw [hΔ, im_submatrix_map_ofReal_mulVec, Complex.ofReal_im]
      simp only [Complex.ofReal_im]
      rw [show (fun _ : (ι → ZMod n) × κ ↦ (0 : ℝ)) = 0 from rfl, mulVec_zero]
      rfl
  have hperp : P *ᵥ (fun x ↦ ((z - R *ᵥ z) x.1 : ℂ)) = 0 := by
    set w : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ :=
      fun x ↦ ((z - R *ᵥ z) x.1 : ℂ) with hw
    obtain ⟨u, hu⟩ : ∃ u, u = P *ᵥ w := ⟨_, rfl⟩
    have hPh : Pᴴ = P := hP.isSelfAdjoint
    have huu : P *ᵥ u = u := by rw [hu, mulVec_mulVec, hP.isIdempotentElem.eq]
    obtain ⟨l, hl, hlu⟩ :=
      (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ hS hB hK u).1 huu
    obtain ⟨h1, h2⟩ := (hker l).1 hl
    have horth (μ : (ι → ZMod n) × κ → ℝ) (hμ : T *ᵥ μ = 0) :
        ((Xᵀ * X) *ᵥ μ) ⬝ᵥ (z - R *ᵥ z) = 0 := by
      rw [dotProduct_comm, ← mulVec_mulVec]
      exact Matrix.sub_mulVec_dotProduct_eq_zero_of_projection X T R hRN hkill z μ hμ
    have hw0 : star u ⬝ᵥ w = 0 := by
      rw [← hlu]
      refine Complex.ext ?_ ?_
      · simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, hw,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hΔ, re_submatrix_map_ofReal_mulVec]
        rw [sum_subtype_univ_eq (fun q ↦ ((Xᵀ * X) *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).re) q *
          (z - R *ᵥ z) q)]
        exact horth _ h1
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, RCLike.star_def, hw,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, hΔ, im_submatrix_map_ofReal_mulVec,
          Complex.zero_im]
        rw [sum_subtype_univ_eq (fun q ↦ -((Xᵀ * X) *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).im) q *
          (z - R *ᵥ z) q)]
        rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
        simp only [neg_mul, neg_neg]
        exact horth _ h2
    have hself : star u ⬝ᵥ u = 0 := by
      calc star u ⬝ᵥ u = star u ⬝ᵥ (P *ᵥ w) := by rw [hu]
        _ = star (P *ᵥ u) ⬝ᵥ w := by
          rw [star_mulVec, hPh, ← dotProduct_mulVec]
        _ = 0 := by rw [huu, hw0]
    rw [← hu]
    exact dotProduct_star_self_eq_zero.1 hself
  have hz : (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
      (z x.1 : ℂ)) = (fun x ↦ ((R *ᵥ z) x.1 : ℂ)) + fun x ↦ ((z - R *ᵥ z) x.1 : ℂ) := by
    funext x
    simp
  rw [hz, mulVec_add, hfix, hperp, add_zero]

/-- **`Q' G'² Q'*` is invertible for a surjective averaging** whenever `G'` is: the adjoint of a
surjective averaging is injective. -/
theorem isUnit_cornerGreenSq_of_surjective (S : Finset (ι → ZMod n))
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hA : Function.Surjective (averageOn S L k Ω Q).mulVec) :
    IsUnit (cornerGreenSq S L k Ω U Q a) := by
  set A := averageOn S L k Ω Q
  set G' := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  have hH := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L) (k := k)
    (Ω := Ω) S).inv
  have hG : Function.Injective G'.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det _).1 hB)))
  have hQ : Function.Injective (Aᴴ).mulVec := fun v w h ↦ by
    obtain ⟨l, hl⟩ := hA (v - w)
    have h0 : Aᴴ *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
    have hs : star (v - w) ⬝ᵥ (v - w) = 0 := by
      calc star (v - w) ⬝ᵥ (v - w) = star (v - w) ⬝ᵥ (A *ᵥ l) := by rw [hl]
        _ = star (Aᴴ *ᵥ (v - w)) ⬝ᵥ l := by
          rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
        _ = 0 := by rw [h0, star_zero, zero_dotProduct]
    exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 hs)
  have hX : Function.Injective (G' * Aᴴ).mulVec := fun v w h ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    exact hQ (hG h)
  have e : (G' * Aᴴ)ᴴ * (G' * Aᴴ) = cornerGreenSq S L k Ω U Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, cornerGreenSq]
    simp only [Matrix.mul_assoc]
    rfl
  rw [← e]
  exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit

omit [DecidableEq κ] in
/-- The energy of a real Laplacian on a complex vector of the torus:
`Re ⟨l, XᵀX l⟩ = |X Re l|² + |X Im l|²`. -/
theorem re_star_dotProduct_submatrix_map_ofReal_mulVec {V : Type*} [Fintype V]
    (X : Matrix V ((ι → ZMod n) × κ) ℝ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    RCLike.re (star l ⬝ᵥ (((Xᵀ * X).map Complex.ofRealHom).submatrix Subtype.val Subtype.val *ᵥ
        l)) =
      (X *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).re) ⬝ᵥ (X *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).re) +
        (X *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).im) ⬝ᵥ (X *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).im) := by
  have hsq (u : (ι → ZMod n) × κ → ℝ) : u ⬝ᵥ ((Xᵀ * X) *ᵥ u) = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [← hsq, ← hsq]
  simp only [dotProduct, Pi.star_apply, RCLike.re_to_complex, Complex.re_sum, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, re_submatrix_map_ofReal_mulVec,
    im_submatrix_map_ofReal_mulVec, neg_mul, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  exact sum_subtype_univ_eq (fun q ↦ (l ⟨q, mem_univ _⟩).re *
      ((Xᵀ * X) *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).re) q +
    (l ⟨q, mem_univ _⟩).im * ((Xᵀ * X) *ᵥ fun q ↦ (l ⟨q, mem_univ _⟩).im) q)

/-- **`G'` exists for a real averaging with a Poincaré inequality on its kernel** (T. Bałaban,
CMP 99 (1985), 389, `G'(U)` before (3.25)): on the torus, if the covariant Laplacian is `XᵀX` in
real coordinates, the averaging vanishes exactly on the vectors with real and imaginary parts in
`ker T`, and `|μ|² ≤ c |X μ|²` on `ker T`, then `Ω₀ (Δ_U + Q'* a Q') Ω₀` is invertible for
`a > 0`. -/
theorem isUnit_multiscaleOperatorOn_of_poincare (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (ha : 0 < a) {V B : Type*}
    [Fintype V] (X : Matrix V ((ι → ZMod n) × κ) ℝ) (T : Matrix B ((ι → ZMod n) × κ) ℝ)
    (hΔ : laplacianOn univ U =
      ((Xᵀ * X).map Complex.ofRealHom).submatrix Subtype.val Subtype.val)
    (hker : ∀ l, averageOn univ L k Ω Q *ᵥ l = 0 ↔
      T *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).re) = 0 ∧ T *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).im) = 0)
    {c : ℝ} (hP : ∀ μ, T *ᵥ μ = 0 → μ ⬝ᵥ μ ≤ c * ((X *ᵥ μ) ⬝ᵥ (X *ᵥ μ))) :
    IsUnit (multiscaleOperatorOn univ L k Ω U Q a) := by
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  rw [← mulVec_injective_iff_isUnit, multiscaleOperatorOn_eq_add hgeom hsupp univ hS]
  set A := averageOn univ L k Ω Q with hA
  have hw (i : CornerIndex L k Ω univ κ) : 0 < cellWeight L k Ω a i.1.1 :=
    div_pos ha (pow_pos (layerScale_pos hgeom.one_le _) _)
  have hW (y : CornerIndex L k Ω univ κ → ℂ) : RCLike.re (star y ⬝ᵥ
      (cornerWeight univ L k Ω a *ᵥ y)) = ∑ i, cellWeight L k Ω a i.1.1 * ‖y i‖ ^ 2 := by
    simp only [cornerWeight, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def,
      RCLike.re_to_complex, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have key (l) (hl : (laplacianOn univ U + Aᴴ * cornerWeight univ L k Ω a * A) *ᵥ l = 0) :
      l = 0 := by
    have h0 : RCLike.re (star l ⬝ᵥ ((laplacianOn univ U + Aᴴ * cornerWeight univ L k Ω a * A) *ᵥ
        l)) = 0 := by rw [hl, dotProduct_zero, map_zero]
    have e2 : star l ⬝ᵥ ((Aᴴ * cornerWeight univ L k Ω a * A) *ᵥ l) =
        star (A *ᵥ l) ⬝ᵥ (cornerWeight univ L k Ω a *ᵥ (A *ᵥ l)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [add_mulVec, dotProduct_add, map_add, hΔ, re_star_dotProduct_submatrix_map_ofReal_mulVec,
      e2, hW] at h0
    set xr := fun q ↦ (l ⟨q, mem_univ _⟩).re
    set xi := fun q ↦ (l ⟨q, mem_univ _⟩).im
    have h1 := dotProduct_self_nonneg (X *ᵥ xr)
    have h2 := dotProduct_self_nonneg (X *ᵥ xi)
    have h3 : 0 ≤ ∑ i, cellWeight L k Ω a i.1.1 * ‖(A *ᵥ l) i‖ ^ 2 :=
      sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
    have hAl : A *ᵥ l = 0 := by
      funext i
      have hz := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)).1
        (by linarith) i (mem_univ i)
      rw [mul_eq_zero, or_iff_right (hw i).ne', sq_eq_zero_iff, norm_eq_zero] at hz
      exact hz
    obtain ⟨hTr, hTi⟩ := (hker l).1 hAl
    have hr : xr = 0 := dotProduct_self_eq_zero.1 (le_antisymm (by
      have := hP xr hTr
      rw [dotProduct_self_eq_zero.1 (by linarith : (X *ᵥ xr) ⬝ᵥ (X *ᵥ xr) = 0)] at this
      simpa using this) (dotProduct_self_nonneg _))
    have hi : xi = 0 := dotProduct_self_eq_zero.1 (le_antisymm (by
      have := hP xi hTi
      rw [dotProduct_self_eq_zero.1 (by linarith : (X *ᵥ xi) ⬝ᵥ (X *ᵥ xi) = 0)] at this
      simpa using this) (dotProduct_self_nonneg _))
    funext g
    refine Complex.ext ?_ ?_
    · exact congrFun hr g.1
    · exact congrFun hi g.1
  intro v w h
  exact sub_eq_zero.1 (key _ (by rw [mulVec_sub, h, sub_self]))

omit [NeZero n] in
/-- **The energy of the operator of the `1`-forms of the torus** (the equality behind
`re_star_dotProduct_multiscaleOneFormOperator_univ_le`):
`Re ⟨v, T v⟩ = ½ ‖C v‖² + ‖R Dᴴ v‖² + ∑ W ‖Q v‖²` at every field, averaging and line sums. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_univ_eq [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)) =
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ v) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v)) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ v) r‖ ^ 2 := by
  have hP := isStarProjection_multiscaleLandauProjection' univ U Q' a (L := L) (k := k) (Ω := Ω)
  rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective,
    extend_val_bondOn_univ]
  exact re_star_dotProduct_half_gaugeFixed_mulVec
    ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U) Q
    (fun r : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
    hP.isSelfAdjoint hP.isIdempotentElem.eq v

end RealLandau

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-! ### The covariant differences at `Ad U` -/

section Differences

/-- **The covariant differences at `Ad U`** on the coordinates of a gauge function `ω`: minus the
gauge directions, `(D ω)(x, μ) = Ad U(x, μ) ω(x + e_μ) - ω(x) = -(D(U) ω)(x, μ)`. -/
theorem torusDiffMatrix_adjointColour_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (ω : (ι → ZMod n) → selfAdjoint A)
    (x : ι → ZMod n) (μ : ι) (α : κ) :
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
        fun r ↦ ((b.repr (ω r.1) r.2 : ℝ) : ℂ)) ((x, μ), α) =
      -((b.repr (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) α : ℝ) : ℂ) := by
  rw [covariantDiffMatrix_mulVec_eq, sub_mulVec, one_mulVec, Pi.sub_apply,
    transportShift_adjointColour_mulVec b hτ hb U μ ω x α]
  have h : gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩ =
      ω x - selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (ω (x + Pi.single μ 1)) := by
    ext
    rw [coe_gaugeDirection_apply, AddSubgroupClass.coe_sub,
      selfAdjoint.coe_unitaryConjLinear_apply]
    rfl
  rw [h, map_sub, Finsupp.coe_sub, Pi.sub_apply]
  push_cast
  ring

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The covariant differences at `Ad U` are minus the matrix of the gauge directions**:
`D = -X` entrywise, `X` read on the links as pairs (site, direction). -/
theorem torusDiffMatrix_adjointColour_eq (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) =
      -(((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
          (Pi.single g.1 (b g.2))) r).submatrix
        (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).symm id).map Complex.ofRealHom) := by
  ext ⟨⟨x, μ⟩, α⟩ g
  have hg : (Pi.single g (1 : ℂ) : (ι → ZMod (towerSize L N K)) × κ → ℂ) =
      fun r ↦ ((b.repr ((Pi.single g.1 (b g.2) : (ι → ZMod (towerSize L N K)) →
        selfAdjoint A) r.1) r.2 : ℝ) : ℂ) := by
    funext r
    by_cases h1 : r.1 = g.1
    · by_cases h2 : r.2 = g.2
      · have : r = g := Prod.ext h1 h2
        subst this
        simp
      · have hr : r ≠ g := fun h ↦ h2 (by rw [h])
        rw [Pi.single_eq_of_ne hr, h1, Pi.single_eq_same, b.repr_self,
          Finsupp.single_eq_of_ne h2]
        simp
    · have hr : r ≠ g := fun h ↦ h1 (by rw [h])
      rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne h1]
      simp
  have h := torusDiffMatrix_adjointColour_mulVec b hτ hb U (Pi.single g.1 (b g.2)) x μ α
  rw [← hg, mulVec_single_one] at h
  have h' : torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) ((x, μ), α) g =
      -((b.repr (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2)) ⟨x, μ⟩) α : ℝ) : ℂ) :=
    h
  rw [h']
  simp [levelBasis_repr_apply]

/-- **The covariant Laplacian at `Ad U` is `XᵀX`** in real coordinates, on the torus. -/
theorem laplacianOn_adjointColour_eq (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    laplacianOn univ (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) =
      (((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
          (Pi.single g.1 (b g.2))) r)ᵀ *
        Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
          (Pi.single g.1 (b g.2))) r).map Complex.ofRealHom).submatrix Subtype.val
        Subtype.val := by
  set X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ :=
    Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
      (Pi.single g.1 (b g.2))) r with hX
  rw [laplacianOn, torusDiffMatrix_adjointColour_eq b hτ hb U, ← hX]
  congr 1
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [← conjTranspose_map _ (fun _ ↦ by simp), ← Matrix.map_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_submatrix, submatrix_mul_equiv]
  rfl

end Differences

/-! ### The average of gauge functions at `U` as the averaging of the operator -/

section GaugeAverage

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- The coordinates of `levelSiteBasis`. -/
theorem levelSiteBasis_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A)) (i : ℕ)
    (f : (ι → ZMod (towerSize L N i)) → selfAdjoint A) (g : (ι → ZMod (towerSize L N i)) × κ) :
    (levelSiteBasis (L := L) (N := N) b i).repr f g = b.repr (f g.1) g.2 := by
  simp [levelSiteBasis]

/-- **The average of gauge functions at `U` reads each cell only on its sites**: the entry of the
matrix of `Q'_i(U)` at a site `s` of level `i` and a fine site `y` vanishes unless `y` lies in
the cell of `s` (`towerGaugeAverage_apply_eq_zero_of_cell`). -/
theorem toMatrix_towerGaugeAverage_apply_eq_zero (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (s : (ι → ZMod (towerSize L N i)) × κ) (y : (ι → ZMod (towerSize L N K)) × κ)
    (hy : towerIndex L N K i y.1 ≠ s.1) :
    LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
      (towerGaugeAverage contourFamily U i) s y = 0 := by
  rw [LinearMap.toMatrix_apply, levelSiteBasis_apply, levelSiteBasis_repr_apply,
    towerGaugeAverage_apply_eq_zero_of_cell isContourChoice_contourFamily U hi s.1
      (fun x hx ↦ Pi.single_eq_of_ne (fun h ↦ hy (by rw [← h]; exact hx)) _), map_zero,
    Finsupp.coe_zero,
    Pi.zero_apply]

/-- **The average of gauge functions at `U` as the averaging of the cells**: the row of the
corner `c` of a cell of level `i` (`blockCorner L (K - i) c = c`) is the row of the site
`towerIndex c` of the matrix of `Q'_i(U)`, the other rows vanish; it reads each cell only on its
sites. -/
theorem towerGaugeAverage_corner_supp (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (hQ' : Q' = Matrix.of fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
      ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
        (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ) else 0)
    (r y : (ι → ZMod (towerSize L N K)) × κ) (h : Q' r y ≠ 0) :
    layerCorner L (K - i) (fun _ ↦ univ) y.1 = r.1 := by
  subst hQ'
  rw [layerCorner_const_univ]
  simp only [of_apply] at h
  split_ifs at h with hc
  · by_contra hne
    refine h ?_
    rw [toMatrix_towerGaugeAverage_apply_eq_zero b U hi _ y fun he ↦ hne ?_, Complex.ofReal_zero]
    rw [((towerIndex_eq_iff hi).1 he), hc]
  · exact (h rfl).elim

/-- **The averaging at a corner** is the matrix of `Q'_i(U)` at the site of level `i` of the
corner. -/
theorem averageOn_towerGaugeAverage_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (hQ' : Q' = Matrix.of fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
      ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
        (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ) else 0)
    (l : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ)
    (r : CornerIndex L (K - i) (fun _ ↦ univ) univ κ) :
    (averageOn univ L (K - i) (fun _ ↦ univ) Q' *ᵥ l) r =
      ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
        (towerGaugeAverage contourFamily U i)).map Complex.ofRealHom *ᵥ
          fun q ↦ l ⟨q, mem_univ _⟩) (towerIndex L N K i r.1.1, r.1.2) := by
  have hc : Multiscale.blockCorner L (K - i) r.1.1 = r.1.1 := by
    have := r.2.1
    rwa [layerCorner_const_univ] at this
  subst hQ'
  simp only [averageOn, mulVec, dotProduct, submatrix_apply, of_apply, hc, ↓reduceIte,
    map_apply]
  exact Multiscale.sum_subtype_univ_eq (fun q ↦ (Complex.ofRealHom
    (LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
      (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1.1, r.1.2) q)) *
        l ⟨q, mem_univ _⟩)

/-- **The kernel of the averaging** is the vectors whose real and imaginary parts are in the
kernel of the matrix of `Q'_i(U)`. -/
theorem averageOn_towerGaugeAverage_mulVec_eq_zero_iff (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (hQ' : Q' = Matrix.of fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
      ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
        (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ) else 0)
    (l : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) :
    averageOn univ L (K - i) (fun _ ↦ univ) Q' *ᵥ l = 0 ↔
      LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).re) = 0 ∧
        LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) *ᵥ (fun q ↦ (l ⟨q, mem_univ _⟩).im) = 0 := by
  constructor
  · intro h
    have hs (s : (ι → ZMod (towerSize L N i)) × κ) :
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i)).map Complex.ofRealHom *ᵥ
            fun q ↦ l ⟨q, mem_univ _⟩) s = 0 := by
      have := congrFun h ⟨(towerCorner L N K i s.1, s.2), by
        rw [layerCorner_const_univ]
        exact blockCorner_towerCorner hi s.1, mem_univ _⟩
      rw [averageOn_towerGaugeAverage_mulVec b U Q' hQ', towerIndex_towerCorner hi] at this
      exact this
    refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩
    · rw [← Matrix.re_map_ofReal_mulVec, hs s, Complex.zero_re]
      rfl
    · rw [← Matrix.im_map_ofReal_mulVec, hs s, Complex.zero_im]
      rfl
  · rintro ⟨h1, h2⟩
    funext r
    rw [averageOn_towerGaugeAverage_mulVec b U Q' hQ']
    refine Complex.ext ?_ ?_
    · rw [Matrix.re_map_ofReal_mulVec, h1]
      rfl
    · rw [Matrix.im_map_ofReal_mulVec, h2]
      rfl

/-- **The averaging is onto** if the matrix of `Q'_i(U)` has a right inverse. -/
theorem surjective_averageOn_towerGaugeAverage (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (hQ' : Q' = Matrix.of fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
      ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
        (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ) else 0)
    (J : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N i)) × κ) ℝ)
    (hJ : LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
      (towerGaugeAverage contourFamily U i) * J = 1) :
    Function.Surjective (averageOn univ L (K - i) (fun _ ↦ univ) Q').mulVec := by
  intro u
  set g : (ι → ZMod (towerSize L N i)) × κ → ℂ := fun s ↦ u ⟨(towerCorner L N K i s.1, s.2), by
    rw [layerCorner_const_univ]
    exact blockCorner_towerCorner hi s.1, mem_univ _⟩ with hg
  refine ⟨fun x ↦ (J.map Complex.ofRealHom *ᵥ g) x.1, funext fun r ↦ ?_⟩
  have hc : Multiscale.blockCorner L (K - i) r.1.1 = r.1.1 := by
    have := r.2.1
    rwa [layerCorner_const_univ] at this
  rw [averageOn_towerGaugeAverage_mulVec b U Q' hQ']
  change ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
    (towerGaugeAverage contourFamily U i)).map Complex.ofRealHom *ᵥ
      (J.map Complex.ofRealHom *ᵥ g)) _ = _
  rw [mulVec_mulVec, ← Matrix.map_mul, hJ, Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec, hg]
  exact congrArg u (Subtype.ext (Prod.ext (towerCorner_towerIndex_of_blockCorner hi hc) rfl))

end GaugeAverage

/-! ### The holonomy curl and the exterior curl at `Ad U` -/

section Curl

omit [Fintype ι] in
/-- **The holonomy curl is the exterior curl plus the plaquette transport of a staple**:
`C_p(Y) = T_p(Y) + (Ad_P - 1) q`, `T_p(Y) = Ad U(x, μ) Y(x + e_μ, ν) - Y(x, ν) -
(Ad U(x, ν) Y(x + e_ν, μ) - Y(x, μ))`, `q = -(Y(x, ν) + Ad U(x, ν) Y(x + e_ν, μ))`
(`covariantCurlC_sub_covariantExtCurl`). -/
theorem covariantCurlC_eq_add_unitaryConjLinear {n : ℕ}
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p =
      ((selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir1⟩)
          (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩ -
        (selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir2⟩)
          (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) +
        (selfAdjoint.unitaryConjLinear (plaquetteHolonomy (Pi.single · 1) U p)
            (-(Y ⟨p.site, p.dir2⟩ + selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir2⟩)
              (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩))) -
          -(Y ⟨p.site, p.dir2⟩ + selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir2⟩)
              (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩))) : selfAdjoint A) : A) := by
  have h := covariantCurlC_sub_covariantExtCurl (Pi.single · (1 : ZMod n)) U
    (fun l ↦ (Y l : A)) p
  rw [covariantExtCurl_apply, covariantSquareCurl_apply, sub_eq_iff_eq_add] at h
  rw [h]
  simp only [AddMemClass.coe_add, NegMemClass.coe_neg, AddSubgroupClass.coe_sub,
    selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
  noncomm_ring

omit [Fintype ι] in
/-- **The curl energy of a plaquette**: `τ (C_p²) ≤ 2 |T_p|²_b + 16 ‖τ‖ B² (‖Y(x, ν)‖² +
‖Y(x + e_ν, μ)‖²)` if the holonomy of the plaquette is within `B` of `1`. -/
theorem trace_covariantCurlC_mul_self_le (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ}
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (p : LatticePlaquette (ι → ZMod n) ι) {B : ℝ}
    (hB : ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ B) :
    τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) ≤
      2 * ∑ α, b.repr (selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir1⟩)
          (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩ -
        (selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir2⟩)
          (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) - Y ⟨p.site, p.dir1⟩)) α ^ 2 +
      16 * ‖τ‖ * B ^ 2 * (‖(Y ⟨p.site, p.dir2⟩ : A)‖ ^ 2 +
        ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ ^ 2) := by
  set T : selfAdjoint A := selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir1⟩)
      (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) - Y ⟨p.site, p.dir2⟩ -
    (selfAdjoint.unitaryConjLinear (U ⟨p.site, p.dir2⟩)
      (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) - Y ⟨p.site, p.dir1⟩) with hT
  set q : selfAdjoint A := -(Y ⟨p.site, p.dir2⟩ + selfAdjoint.unitaryConjLinear
    (U ⟨p.site, p.dir2⟩) (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)) with hq
  set E : selfAdjoint A :=
    selfAdjoint.unitaryConjLinear (plaquetteHolonomy (Pi.single · 1) U p) q - q with hE
  have hC : covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p =
      ((T + E : selfAdjoint A) : A) :=
    covariantCurlC_eq_add_unitaryConjLinear U Y p
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hEA : (E : A) = unitaryConj (plaquetteHolonomy (Pi.single · 1) U p) (q : A) - (q : A) := by
    rw [hE, AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
  have hqn : ‖(q : A)‖ ≤ ‖(Y ⟨p.site, p.dir2⟩ : A)‖ +
      ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ := by
    rw [hq, NegMemClass.coe_neg, norm_neg, AddMemClass.coe_add,
      selfAdjoint.coe_unitaryConjLinear_apply]
    refine (norm_add_le _ _).trans_eq ?_
    rw [← unitaryConj_apply, norm_unitaryConj_apply]
  have hEn : ‖(E : A)‖ ≤ 2 * B * (‖(Y ⟨p.site, p.dir2⟩ : A)‖ +
      ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖) := by
    rw [hEA]
    refine (norm_unitaryConj_sub_le _ _).trans ?_
    rw [mul_assoc, mul_assoc (2 : ℝ) B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hB hqn (norm_nonneg _) hB0)
      (by norm_num : (0 : ℝ) ≤ 2)
  have hEτ : ∑ α, b.repr E α * b.repr E α ≤ ‖τ‖ * ‖(E : A)‖ ^ 2 := by
    rw [← selfAdjoint.trace_mul_eq_sum_repr_mul hb]
    exact trace_mul_self_le_norm_sq τ _
  have hpt (α : κ) : b.repr (T + E) α * b.repr (T + E) α ≤
      2 * b.repr T α ^ 2 + 2 * (b.repr E α * b.repr E α) := by
    rw [map_add, Finsupp.coe_add, Pi.add_apply]
    nlinarith [sq_nonneg (b.repr T α - b.repr E α)]
  rw [hC, selfAdjoint.trace_mul_eq_sum_repr_mul hb]
  set a₁ := ‖(Y ⟨p.site, p.dir2⟩ : A)‖
  set a₂ := ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖
  have hE2 : ‖(E : A)‖ ^ 2 ≤ 8 * B ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hEn 2
    nlinarith [sq_nonneg (a₁ - a₂)]
  calc ∑ α, b.repr (T + E) α * b.repr (T + E) α
      ≤ ∑ α, (2 * b.repr T α ^ 2 + 2 * (b.repr E α * b.repr E α)) := sum_le_sum fun α _ ↦ hpt α
    _ = 2 * ∑ α, b.repr T α ^ 2 + 2 * ∑ α, b.repr E α * b.repr E α := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * ∑ α, b.repr T α ^ 2 + 2 * (‖τ‖ * (8 * B ^ 2 * (a₁ ^ 2 + a₂ ^ 2))) := by
        have := mul_le_mul_of_nonneg_left hE2 (norm_nonneg τ)
        linarith
    _ = _ := by ring

omit [DecidableEq κ] in
/-- The links of the torus with a shifted site in a fixed direction are at most all links. -/
theorem sum_norm_sq_add_le_sum {n : ℕ} [NeZero n] (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (c : ι → ZMod n) (μ : ι) :
    ∑ x, ‖(Y ⟨x + c, μ⟩ : A)‖ ^ 2 ≤ ∑ l, ‖(Y l : A)‖ ^ 2 := by
  rw [show ∑ x, ‖(Y ⟨x + c, μ⟩ : A)‖ ^ 2 = ∑ x, ‖(Y ⟨x, μ⟩ : A)‖ ^ 2 from
      Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ ↦ rfl,
    ← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_le_sum fun x _ ↦ single_le_sum (f := fun ν ↦ ‖(Y ⟨x, ν⟩ : A)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ μ)

/-- **The holonomy curl energy is at most the colour curl energy at `Ad U` plus the curvature
defect**: if every plaquette of `U` is within `B` of `1`,
`∑_p τ (C_p(Y)²) ≤ ‖C_{Ad U} Y‖² + 32 d² ‖τ‖ (∑_a ‖b_a‖²) B² |Y|²_b`, `C_{Ad U}` the colour curl
of the operator of the `1`-forms (`covariantCurlMatrix`, ordered pairs of directions). -/
theorem sum_trace_covariantCurlC_le_covariantCurlMatrix (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary A) {B : ℝ}
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ B)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ∑ p, τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) ≤
      ∑ q, ‖(covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
            fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 +
        32 * (Fintype.card ι : ℝ) ^ 2 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * B ^ 2 *
          ∑ l, ∑ α, b.repr (Y l) α ^ 2 := by
  set G : (ι → ZMod n) → ι → ι → ℝ := fun x μ ν ↦ ∑ α, b.repr
    (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) - Y ⟨x, ν⟩ -
      (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) - Y ⟨x, μ⟩)) α ^ 2
    with hG
  have hsymm (x : ι → ZMod n) (μ ν : ι) : G x μ ν = G x ν μ := by
    simp only [hG]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [← neg_sq, ← Pi.neg_apply (b.repr _), ← Finsupp.coe_neg, ← map_neg]
    congr 3
    abel
  have hdiag (x : ι → ZMod n) (μ : ι) : G x μ μ = 0 := by simp [hG]
  have hpairs : ∑ x, ∑ μ, ∑ ν, G x μ ν =
      2 * ∑ p : LatticePlaquette (ι → ZMod n) ι, G p.site p.dir1 p.dir2 := by
    calc ∑ x, ∑ μ, ∑ ν, G x μ ν
        = ∑ x, 2 * ∑ q : {q : ι × ι // q.1 < q.2}, G x q.1.1 q.1.2 :=
          sum_congr rfl fun x _ ↦ Abelian.sum_sum_eq_two_mul_sum_lt (G x) (hsymm x) (hdiag x)
      _ = 2 * ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x, G x q.1.1 q.1.2 := by
          rw [← mul_sum, sum_comm]
      _ = _ := by
          rw [Abelian.sum_latticePlaquette_eq (fun p : LatticePlaquette (ι → ZMod n) ι ↦
            G p.site p.dir1 p.dir2)]
  have hW : ∑ q, ‖(covariantCurlMatrix (Pi.single · 1)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 = ∑ x, ∑ μ, ∑ ν, G x μ ν :=
    sum_norm_covariantCurlMatrix_adjointColour_mulVec_sq b hτ hb U Y
  have hcard : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod, sq])
  have hlinks : ∑ p : LatticePlaquette (ι → ZMod n) ι, (‖(Y ⟨p.site, p.dir2⟩ : A)‖ ^ 2 +
      ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ ^ 2) ≤
        2 * (Fintype.card ι : ℝ) ^ 2 * ∑ l, ‖(Y l : A)‖ ^ 2 := by
    rw [Abelian.sum_latticePlaquette_eq]
    have hS : 0 ≤ ∑ l, ‖(Y l : A)‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    calc _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2}, 2 * ∑ l, ‖(Y l : A)‖ ^ 2 :=
          sum_le_sum fun q _ ↦ by
            rw [sum_add_distrib]
            have h1 := sum_norm_sq_add_le_sum Y 0 q.1.2
            have h2 := sum_norm_sq_add_le_sum Y (Pi.single q.1.2 1) q.1.1
            simp only [add_zero] at h1
            linarith
      _ = (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) * (2 * ∑ l, ‖(Y l : A)‖ ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * (2 * ∑ l, ‖(Y l : A)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hγ : ∑ l, ‖(Y l : A)‖ ^ 2 ≤ (∑ a, ‖(b a : A)‖ ^ 2) * ∑ l, ∑ α, b.repr (Y l) α ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun l _ ↦ (norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (Y l)).trans
      (le_of_eq ?_)
    simp [dotProduct, sq]
  have hc : 0 ≤ 16 * ‖τ‖ * B ^ 2 := by positivity
  calc ∑ p, τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p)
      ≤ ∑ p : LatticePlaquette (ι → ZMod n) ι, (2 * G p.site p.dir1 p.dir2 +
          16 * ‖τ‖ * B ^ 2 * (‖(Y ⟨p.site, p.dir2⟩ : A)‖ ^ 2 +
            ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ ^ 2)) :=
        sum_le_sum fun p _ ↦ trace_covariantCurlC_mul_self_le b hb U Y p (hU p)
    _ = 2 * ∑ p : LatticePlaquette (ι → ZMod n) ι, G p.site p.dir1 p.dir2 +
          16 * ‖τ‖ * B ^ 2 * ∑ p : LatticePlaquette (ι → ZMod n) ι,
            (‖(Y ⟨p.site, p.dir2⟩ : A)‖ ^ 2 +
              ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ ∑ x, ∑ μ, ∑ ν, G x μ ν + 16 * ‖τ‖ * B ^ 2 * (2 * (Fintype.card ι : ℝ) ^ 2 *
          ((∑ a, ‖(b a : A)‖ ^ 2) * ∑ l, ∑ α, b.repr (Y l) α ^ 2)) := by
        rw [hpairs]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlinks.trans ?_) hc)
        exact mul_le_mul_of_nonneg_left hγ (by positivity)
    _ = _ := by
        rw [hW]
        try ring

end Curl

/-! ### The three energies of the operator on real coordinates -/

section Energy

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- The coordinates of the field with real coordinates `z` read on the links. -/
theorem repr_levelBasis_equivFun_symm [Finite κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) :
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((b.repr (((levelBasis b K).equivFun.symm
        (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) ⟨r.1.1, r.1.2⟩) r.2 :
          ℝ) : ℂ)) = fun r ↦ (z r : ℂ) := by
  cases nonempty_fintype κ
  funext r
  rw [← levelBasis_repr_apply b _ (⟨r.1.1, r.1.2⟩, r.2), ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **The colour curl at `Ad U` sends real coordinates to real coordinates.** -/
theorem im_covariantCurlMatrix_adjointColour_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) (q : ((ι → ZMod (towerSize L N K)) ×
      (ι × ι)) × κ) :
    ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
      fun r ↦ (z r : ℂ)) q).im = 0 := by
  rw [← repr_levelBasis_equivFun_symm b z]
  obtain ⟨⟨x, μ, ν⟩, α⟩ := q
  rw [covariantCurlMatrix_adjointColour_mulVec b hτ hb U, Complex.ofReal_im]

/-- **The divergence at `Ad U` on real coordinates is minus `Xᵀ`**: `Dᴴ z = -Xᵀ z`. -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec_ofReal
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) :
    ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ *ᵥ (fun r ↦ (z r : ℂ)) =
      fun g ↦ ((-((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
        (Pi.single g.1 (b g.2))) r)ᵀ *ᵥ
          fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)) g.1 : ℝ) : ℂ) := by
  rw [torusDiffMatrix_adjointColour_eq b hτ hb U, conjTranspose_submatrix, conjTranspose_neg,
    ← conjTranspose_map _ (fun _ ↦ by simp), conjTranspose_eq_transpose_of_trivial,
    transpose_submatrix]
  funext g
  change (-(((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
    (Pi.single g.1 (b g.2))) r)ᵀ.submatrix id
      (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).symm).map Complex.ofRealHom) *ᵥ
        fun r ↦ (z r : ℂ)) g.1 = _
  rw [Matrix.neg_mulVec, Pi.neg_apply, map_ofReal_mulVec_ofReal, submatrix_mulVec_equiv,
    Equiv.symm_symm]
  push_cast
  rfl

/-- **The averaging energy at `U` in the coordinates of the block-sum average** (CMP 99 (3.16) at
the background): with the line sums `Q = m^d · toMatrix Q^B_i(U)` of the uniform geometry,
`∑_r W_r ‖(Q Y)_r‖² = a m^{d-4} |Q^B_i(U) Y|²_b`, `m = L^{K-i}`. -/
theorem sum_levelBondWeight_mul_norm_towerLineSum_sq_eq_zpow
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
    (a : ℝ) (Y : FineField ι A L N K) :
    ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r‖ ^ 2 =
      a * ((L : ℝ) ^ (K - i)) ^ ((Fintype.card ι : ℤ) - 4) *
        ((LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverage contourFamily U i) *ᵥ (levelBasis b K).equivFun Y) ⬝ᵥ
          (LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverage contourFamily U i) *ᵥ (levelBasis b K).equivFun Y)) := by
  have hm0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (by exact_mod_cast NeZero.pos L) _
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  have hlev : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ), (r.1.1.1 : ℕ) = K - i := fun r ↦
    ((isLevelBond_univ_const_univ_iff L (K - i) _ _ _).1 r.2).1
  have hpt : ∀ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
      ‖(Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r‖ ^ 2 =
      a / m ^ (Fintype.card ι + 4) * (m ^ Fintype.card ι) ^ 2 *
        b.repr (towerBlockSumAverage contourFamily U i Y
          ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 ^ 2 := fun r ↦ by
    rw [towerLineSum_mulVec b U Q hQ Y r, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      levelBondWeight, hlev r.1]
    ring
  rw [sum_congr rfl fun r _ ↦ hpt r, ← mul_sum,
    sum_towerLevelBond_eq hi (fun c α ↦ b.repr (towerBlockSumAverage contourFamily U i Y c) α ^ 2),
    toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply, dotProduct_levelBasis_equivFun]
  have hs : ∑ c, b.equivFun (towerBlockSumAverage contourFamily U i Y c) ⬝ᵥ
      b.equivFun (towerBlockSumAverage contourFamily U i Y c) =
      ∑ c, ∑ α, b.repr (towerBlockSumAverage contourFamily U i Y c) α ^ 2 := by
    simp [dotProduct, sq]
  rw [hs, zpow_sub₀ hm0.ne', zpow_natCast]
  field_simp
  ring

end Energy

/-! ### rs17 (19.4) at a small-field background -/

section Coercive

variable [Nonempty ι] {L : ℕ} [NeZero L]

/-- The arithmetic of the absorption of the curvature defect in
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`. -/
theorem coercive_absorb_arith {M Z S EC ER EQ qb w a K' cE B : ℝ} (hK' : 0 < K') (ha : 0 < a)
    (hEC : 0 ≤ EC) (hER : 0 ≤ ER) (hEQ : 0 ≤ EQ) (hZ : 0 ≤ Z)
    (hc4 : M * Z ≤ K' * (S + ER + w * qb)) (hcurl : S ≤ EC + cE * B ^ 2 * Z)
    (hQ : EQ = a * w * qb) (habs : K' * (cE * B ^ 2) ≤ 1 / 2 * M) :
    M * Z ≤ 4 * K' * (1 + a⁻¹) * (1 / 2 * EC + ER + EQ) := by
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  have hwq : w * qb = a⁻¹ * EQ := by rw [hQ]; field_simp
  have hab := mul_le_mul_of_nonneg_right habs hZ
  have h1 : M * Z ≤ 2 * K' * (EC + ER + a⁻¹ * EQ) := by
    rw [hwq] at hc4
    have := mul_le_mul_of_nonneg_left hcurl hK'.le
    nlinarith
  have e : 4 * K' * (1 + a⁻¹) * (1 / 2 * EC + ER + EQ) - 2 * K' * (EC + ER + a⁻¹ * EQ) =
      2 * K' * a⁻¹ * EC + (2 * K' + 4 * K' * a⁻¹) * ER + (4 * K' + 2 * K' * a⁻¹) * EQ := by ring
  have : 0 ≤ 2 * K' * a⁻¹ * EC + (2 * K' + 4 * K' * a⁻¹) * ER +
      (4 * K' + 2 * K' * a⁻¹) * EQ := by positivity
  linarith

omit [Nonempty ι] in
/-- **The real coordinates are bounded by the energy of the operator of the `1`-forms**
(the real part of `exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`):
from the coercivity at `U` in the holonomy-curl form with a real projection `R` (`hcoer`), the
action of the Landau projection on the real vectors as `R` (`hRc`) and the absorption of the
curvature defect (`habs`), `m⁻² |z|² ≤ 4 K' (1 + a⁻¹) (½ ‖C z‖² + ‖R(U) Dᴴ z‖² + ∑ W ‖Q z‖²)`. -/
theorem inv_sq_mul_dotProduct_le_oneFormEnergy (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
    {a : ℝ} {m : ℝ} (hmK : (L : ℝ) ^ (K - i) = m)
    (R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ)
    (hRc : ∀ z, multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a *ᵥ (fun x ↦ (z x.1 : ℂ)) =
        fun x ↦ ((R *ᵥ z) x.1 : ℂ))
    (hi : i ≤ K) (ha : 0 < a) {K' B : ℝ} (hK' : 0 < K')
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ B)
    (hcoer : ∀ x, (m ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ K' * (∑ p, τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p *
          covariantCurlC (Pi.single · 1) U (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p) +
        (R *ᵥ ((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
          (Pi.single g.1 (b g.2))) r)ᵀ *ᵥ x)) ⬝ᵥ
          (R *ᵥ ((Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
            (Pi.single g.1 (b g.2))) r)ᵀ *ᵥ x)) +
        m ^ ((Fintype.card ι : ℤ) - 4) * ((LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i) *ᵥ x) ⬝ᵥ
            (LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
              (towerBlockSumAverage contourFamily U i) *ᵥ x))))
    (habs : K' * (32 * (Fintype.card ι : ℝ) ^ 2 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * B ^ 2) ≤
      1 / 2 * (m ^ 2)⁻¹)
    (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) :
    (m ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ 4 * K' * (1 + a⁻¹) *
      (1 / 2 * ∑ q, ‖(covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ fun j ↦ (z j : ℂ)) q‖ ^ 2 +
        ∑ g, ‖(multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
            Subtype.val)ᴴ *ᵥ fun j ↦ (z j : ℂ))) g‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ fun j ↦ (z j : ℂ)) r‖ ^ 2) := by
  set X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ :=
    Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
      (Pi.single g.1 (b g.2))) r with hX
  set Rc := multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a with hRcdef
  set D' := (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) with hD'
  set C := covariantCurlMatrix (Pi.single · 1)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) with hC
  have hco := repr_levelBasis_equivFun_symm b z
  have hzz : (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)) ⬝ᵥ
      (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)) = z ⬝ᵥ z :=
    Fintype.sum_equiv (LatticeLink.equivProd.prodCongr (Equiv.refl κ)) _ _ fun _ ↦ rfl
  have hYY : ∑ l, ∑ α, b.repr ((levelBasis b K).equivFun.symm
      (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)) l) α ^ 2 = z ⬝ᵥ z := by
    rw [← hzz]
    have h := dotProduct_levelBasis_equivFun (L := L) (N := N) b K
      ((levelBasis b K).equivFun.symm
        (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)))
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    simp [dotProduct, sq]
  have hcurl := sum_trace_covariantCurlC_le_covariantCurlMatrix b hτ hb U hU
    ((levelBasis b K).equivFun.symm
      (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)))
  rw [hco, hYY] at hcurl
  have hDz : D'ᴴ *ᵥ (fun j ↦ (z j : ℂ)) = fun g ↦ (((-(Xᵀ *ᵥ
      fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) g.1 : ℝ) : ℂ) :=
    conjTranspose_torusDiffMatrix_adjointColour_mulVec_ofReal b hτ hb U z
  have hR' : ∑ g, ‖(Rc *ᵥ (D'ᴴ *ᵥ fun j ↦ (z j : ℂ))) g‖ ^ 2 =
      (R *ᵥ (Xᵀ *ᵥ fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) ⬝ᵥ
        (R *ᵥ (Xᵀ *ᵥ fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) := by
    rw [hDz, hRc (-(Xᵀ *ᵥ fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)))]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Multiscale.sum_subtype_univ_eq (fun x ↦ (R *ᵥ -(Xᵀ *ᵥ
      fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) x ^ 2)]
    simp [dotProduct, mulVec_neg, sq]
  have hQ2 := sum_levelBondWeight_mul_norm_towerLineSum_sq_eq_zpow b U hi Q hQ a
    ((levelBasis b K).equivFun.symm
      (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c)))
  rw [hco, hmK, LinearEquiv.apply_symm_apply] at hQ2
  have hc4 := hcoer (fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))
  rw [hzz] at hc4
  rw [hR']
  exact coercive_absorb_arith hK' ha (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (dotProduct_self_nonneg _) (sum_nonneg fun r _ ↦ mul_nonneg (by
      unfold levelBondWeight
      positivity) (sq_nonneg _)) (dotProduct_self_nonneg _) hc4 hcurl hQ2 habs

omit [Nonempty ι] in
/-- **The energy of a complex vector splits into its real and imaginary parts** (the complex
step of `exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`): `T_U`
has real entries in the coordinates of `b` (the colour curl and differences at `Ad U`, the line
sums, and the Landau projection acting on the real vectors as `R`), so a bound
`m⁻² |z|² ≤ c E(z)` on the real coordinates gives `m⁻² ‖v‖² ≤ c Re ⟨v, T_U v⟩`. -/
theorem inv_sq_mul_sum_norm_sq_le_of_oneFormEnergy (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
    {a : ℝ} {m : ℝ} (hmK : (L : ℝ) ^ (K - i) = m)
    (R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ)
    (hRc : ∀ z, multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a *ᵥ (fun x ↦ (z x.1 : ℂ)) =
        fun x ↦ ((R *ᵥ z) x.1 : ℂ)) {c : ℝ}
    (hreal : ∀ z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ, (m ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ c *
      (1 / 2 * ∑ q, ‖(covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ fun j ↦ (z j : ℂ)) q‖ ^ 2 +
        ∑ g, ‖(multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
            Subtype.val)ᴴ *ᵥ fun j ↦ (z j : ℂ))) g‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ fun j ↦ (z j : ℂ)) r‖ ^ 2))
    (v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) :
    (((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2 ≤
      c * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := by
  set X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ :=
    Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
      (Pi.single g.1 (b g.2))) r with hX
  set Rc := multiscaleLandauProjection univ L (K - i) (fun _ ↦ univ)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a with hRcdef
  set D' := (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) with hD'
  set C := covariantCurlMatrix (Pi.single · 1)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) with hC
  -- the energy of a complex vector splits into its real and imaginary parts
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := K - i)
    (Ω := fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' a
  set vt : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun p ↦ v ⟨p, Or.inl (mem_univ _)⟩
    with hvt
  have hv : v = fun j ↦ vt j.1 := rfl
  have hE : RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) =
      1 / 2 * ∑ q, ‖(C *ᵥ vt) q‖ ^ 2 + ∑ g, ‖(Rc *ᵥ (D'ᴴ *ᵥ vt)) g‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ vt) r‖ ^ 2 := by
    rw [hv]
    exact Multiscale.re_star_dotProduct_multiscaleOneFormOperator_univ_eq _ Q' Q a vt
  have hCre (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) (q) :
      ((C *ᵥ fun j ↦ (z j : ℂ)) q).im = 0 :=
    im_covariantCurlMatrix_adjointColour_mulVec b hτ hb U z q
  have hRDre (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) (g) :
      (((Rc * D'ᴴ) *ᵥ fun j ↦ (z j : ℂ)) g).im = 0 := by
    have hDz : D'ᴴ *ᵥ (fun j ↦ (z j : ℂ)) = fun g ↦ (((-(Xᵀ *ᵥ
        fun c ↦ z (LatticeLink.equivProd.prodCongr (Equiv.refl κ) c))) g.1 : ℝ) : ℂ) :=
      conjTranspose_torusDiffMatrix_adjointColour_mulVec_ofReal b hτ hb U z
    rw [← mulVec_mulVec, hDz, hRc, Complex.ofReal_im]
  have hQre (z : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ) (r) :
      ((Q *ᵥ fun j ↦ (z j : ℂ)) r).im = 0 := by
    rw [hQ]
    simp only [mulVec, dotProduct, of_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, mul_zero, add_zero, sum_const_zero]
  have hsC := fun q ↦ Matrix.norm_mulVec_sq_eq_of_im_eq_zero C hCre vt q
  have hsR := fun g ↦ Matrix.norm_mulVec_sq_eq_of_im_eq_zero (Rc * D'ᴴ) hRDre vt g
  have hsQ := fun r ↦ Matrix.norm_mulVec_sq_eq_of_im_eq_zero Q hQre vt r
  simp only [← mulVec_mulVec] at hsR
  have hnorm : ∑ j, ‖v j‖ ^ 2 = (fun j ↦ (vt j).re) ⬝ᵥ (fun j ↦ (vt j).re) +
      (fun j ↦ (vt j).im) ⬝ᵥ (fun j ↦ (vt j).im) := by
    rw [← Matrix.sum_norm_sq_eq_re_add_im]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      (p := fun j : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        j.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
          j.1.1 + Pi.single j.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
      fun j ↦ Or.inl (mem_univ _)) _ _ fun _ ↦ rfl
  have h1 := hreal fun j ↦ (vt j).re
  have h2 := hreal fun j ↦ (vt j).im
  beta_reduce at h1 h2
  have hs1 : ∑ q, ‖(C *ᵥ vt) q‖ ^ 2 = ∑ q, ‖(C *ᵥ fun j ↦ ((vt j).re : ℂ)) q‖ ^ 2 +
      ∑ q, ‖(C *ᵥ fun j ↦ ((vt j).im : ℂ)) q‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ ↦ hsC q
  have hs2 : ∑ g, ‖(Rc *ᵥ (D'ᴴ *ᵥ vt)) g‖ ^ 2 =
      ∑ g, ‖(Rc *ᵥ (D'ᴴ *ᵥ fun j ↦ ((vt j).re : ℂ))) g‖ ^ 2 +
        ∑ g, ‖(Rc *ᵥ (D'ᴴ *ᵥ fun j ↦ ((vt j).im : ℂ))) g‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ ↦ hsR g
  have hs3 : ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ vt) r‖ ^ 2 =
      ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ fun j ↦ ((vt j).re : ℂ)) r‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ fun j ↦ ((vt j).im : ℂ)) r‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [hsQ r, mul_add]
  rw [hmK, hnorm, hE, hs1, hs2, hs3]
  have e (c A B C D E F : ℝ) : c * (1 / 2 * (A + B) + (C + D) + (E + F)) =
      c * (1 / 2 * A + C + E) + c * (1 / 2 * B + D + F) := by ring
  rw [e]
  linarith

/-- **The operator of the `1`-forms at a small-field background is coercive** (rs17 (19.4) at the
background; harvest O-1 = N1.1; the principal part of T. Bałaban, CMP 99 (1985), 389, (3.26)):
for `L ≥ 2` and a
basis `b` orthonormal for a cyclic `τ`, there are `κ₀ > 0` and `K₀ > 0`, depending on `d`, `L`,
`τ`, `b` only, such that for the volumes `2 ((2 d + 3) L + 1) ≤ L N`, every `U` whose plaquettes
are within `α₀ η²` of `1` with `α₀ ≤ κ₀`, `η = L^{-K}`, every level `i ≤ K` and `a > 0`, the
operator `T_U = multiscaleOneFormOperator univ L (K - i) univ (Ad U) Q' Q a` of the uniform
geometry, `Q'` the average of gauge functions `Q'_i(U)` at the corners of the cells and
`Q = m^d · toMatrix Q^B_i(U)` the line sums, satisfies `m⁻² ‖v‖² ≤ K₀ (1 + a⁻¹) Re ⟨v, T_U v⟩`,
`m = L^{K-i}`. The Landau projection of `Q'` is the real orthogonal projection of
`exists_forall_le_gaugeFixed_of_plaquette` (`Multiscale.multiscaleLandauProjection_mulVec_ofReal`),
the holonomy curl is the colour curl up to the curvature
(`sum_trace_covariantCurlC_le_covariantCurlMatrix`), and the defect is absorbed. -/
theorem exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        (((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2 ≤
          K₀ * (1 + a⁻¹) * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i)
            (fun _ ↦ univ) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := by
  classical
  obtain ⟨κ₁, hκ₁, K', hK', H⟩ := exists_forall_le_gaugeFixed_of_plaquette (ι := ι) hL hτ hb
  obtain ⟨κ₂, hκ₂, J₀, J₁, HJ⟩ :=
    exists_matrix_rightInverse_towerGaugeAverage_of_levelPlaquette (A := A) (ι := ι) hL hb
      (isContourChoice_contourFamily (ι := ι))
  obtain ⟨κP, hκP, HP⟩ :=
    exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette (A := A)
      (ι := ι) hL hτ hb (isContourChoice_contourFamily (ι := ι))
  set c₀ : ℝ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set cE : ℝ := 32 * (Fintype.card ι : ℝ) ^ 2 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) with hcE
  have hcE0 : 0 ≤ cE := by positivity
  refine ⟨min (min κ₁ (min (κ₂ / 2) (κP / 2))) (min (1 / (3 * c₀)) (min 1 (1 / (2 * K' * cE + 1)))),
    lt_min (lt_min hκ₁ (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (lt_min one_pos (by positivity))), 4 * K', by positivity,
    fun N K _ hN U α₀ hα₀ hκ hU i hi Q' Q hQ' hQ a ha v ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ K, i = K - k := ⟨K - i, Nat.sub_le _ _, (Nat.sub_sub_self hi).symm⟩
  have hik : K - k ≤ K := Nat.sub_le _ _
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  -- the hypotheses at the levels (Proposition 2 of CMP 98 along the tower)
  have hκ432 : c₀ * α₀ ≤ 1 / 3 := by
    have h := hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right L (by omega)) 1))
      hN
  have hpl : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        ((L : ℝ) ^ 2) ^ (K - j) * (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) := fun j hj p ↦ by
    refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ432 hU hj p).trans
      (le_of_eq ?_)
    have e : ((L : ℝ) ^ 2) ^ (K - j) = ((L : ℝ) ^ (K - j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    ring
  have hLK : ((L : ℝ) ^ K) ≠ 0 := pow_ne_zero _ (by positivity)
  have hBK : 2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 * ((L : ℝ) ^ K) ^ 2 = 2 * α₀ := by field_simp
  have hκ2 : 2 * α₀ ≤ κ₂ := by
    have := hκ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hκP : 2 * α₀ ≤ κP := by
    have := hκ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  -- the objects at the level `K - k`
  set X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ :=
    Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
      (Pi.single g.1 (b g.2))) r with hX
  set P' := LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
    (towerGaugeAverage contourFamily U (K - k)) with hP'
  obtain ⟨R, hR1, hR2, hR3, hcoer⟩ := H N K hN U α₀ hα₀
    (hκ.trans ((min_le_left _ _).trans (min_le_left _ _))) hU k hk X hX _ rfl
  obtain ⟨J, hJ1, -, -⟩ := HJ N K hN' U (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) (by positivity) hpl
    (by rw [hBK]; exact hκ2) k hk
  have hPoin := HP N K hN' U (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) (by positivity) hpl
    (by rw [hBK]; exact hκP) k hk
  have hT0 (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) : P' *ᵥ μ = 0 ↔
      towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 := by
    rw [hP', toMatrix_mulVec_eq_equivFun, levelSiteBasis_equivFun_symm_apply,
      LinearEquiv.map_eq_zero_iff]
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (L := L) (N := N) (K := K) (K - k)
    (NeZero.pos L)
  have hsupp := towerGaugeAverage_corner_supp b U hik Q' hQ'
  have hΔ := laplacianOn_adjointColour_eq b hτ hb U
  have hker := averageOn_towerGaugeAverage_mulVec_eq_zero_iff b U hik Q' hQ'
  have hBu := Multiscale.isUnit_multiscaleOperatorOn_of_poincare hgeom hsupp ha X P' hΔ hker hPoin
  have hJ' : P' * (Real.sqrt (((L : ℝ) ^ Fintype.card ι) ^ k) • J) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul]
    exact hJ1
  have hKu := Multiscale.isUnit_cornerGreenSq_of_surjective univ hBu
    (surjective_averageOn_towerGaugeAverage b U hik Q' hQ' _ hJ')
  have hRc := Multiscale.multiscaleLandauProjection_mulVec_ofReal hgeom hsupp hBu hKu X P' R hΔ
    hker (fun μ hμ ↦ hR1 μ ((hT0 μ).1 hμ))
    (fun f ↦ by
      obtain ⟨μ, hμ, he⟩ := hR2 f
      exact ⟨μ, (hT0 μ).2 hμ, he⟩)
    (fun w hw ↦ hR3 w fun μ hμ ↦ hw μ ((hT0 μ).2 hμ))
  set m : ℝ := (L : ℝ) ^ k with hm
  have hm0 : 0 < m := pow_pos (by linarith) _
  have hmK : (L : ℝ) ^ (K - (K - k)) = m := by rw [Nat.sub_sub_self hk]
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  -- the absorption of the curvature defect
  have hα1 : α₀ ≤ 1 := hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hαE : α₀ * (2 * K' * cE + 1) ≤ 1 := by
    have h := hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ (by positivity)] at h
  have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLR)
  have hηm : ((L : ℝ) ^ K)⁻¹ * m ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hLR hk
  have hBm : α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 * m ≤ α₀ := by
    have h0 : 0 ≤ ((L : ℝ) ^ K)⁻¹ := by positivity
    calc α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 * m = α₀ * ((L : ℝ) ^ K)⁻¹ * (((L : ℝ) ^ K)⁻¹ * m) := by ring
      _ ≤ α₀ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hη1 hα₀) hηm (by positivity)
          (by positivity)
      _ = α₀ := by ring
  have habs : K' * (cE * (α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) ^ 2) ≤ 1 / 2 * (m ^ 2)⁻¹ := by
    have h1 : (α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) ^ 2 ≤ α₀ * (m ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      have h2 := pow_le_pow_left₀ (by positivity) hBm 2
      nlinarith
    have h3 : K' * cE * α₀ ≤ 1 / 2 := by nlinarith
    calc K' * (cE * (α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) ^ 2) ≤ K' * (cE * (α₀ * (m ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hcE0) hK'.le
      _ = K' * cE * α₀ * (m ^ 2)⁻¹ := by ring
      _ ≤ 1 / 2 * (m ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
  exact inv_sq_mul_sum_norm_sq_le_of_oneFormEnergy b hτ hb U Q' Q hQ hmK R hRc
    (inv_sq_mul_dotProduct_le_oneFormEnergy b hτ hb U Q' Q hQ hmK R hRc hik ha hK' hU hcoer
      (by rw [hcE] at habs; exact habs)) v

/-- **The operator of the `1`-forms at a small-field background is invertible** (harvest O-1 =
N1.1 in the encoding of the operator; the hypothesis `IsUnit T_U` of
`exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec`): with `κ₀` of
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`, for every `U`
whose plaquettes are within `α₀ η²` of `1`, `α₀ ≤ κ₀`, every level `i ≤ K` and `a > 0`, `T_U` with
`Q'` the average of gauge functions `Q'_i(U)` and `Q` the line sums of `Q^B_i(U)` is positive
definite, hence invertible. -/
theorem exists_posDef_multiscaleOneFormOperator (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).PosDef ∧
        IsUnit (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, H⟩ :=
    exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN U α₀ hα₀ hκ hU i hi Q' Q hQ' hQ a ha ↦ ?_⟩
  set T := multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a with hT
  have hpsd : T.PosSemidef := posSemidef_multiscaleOneFormOperator univ _ Q' Q ha.le
  have hpd : T.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦
      lt_of_le_of_ne ((posSemidef_iff_dotProduct_mulVec.1 hpsd).2 v) fun h ↦ hv ?_
    have h0 := H N K hN U α₀ hα₀ hκ hU i hi Q' Q hQ' hQ a ha v
    rw [← h, map_zero, mul_zero] at h0
    have hm : 0 < (((L : ℝ) ^ (K - i)) ^ 2)⁻¹ := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    have hs : ∑ j, ‖v j‖ ^ 2 = 0 := le_antisymm (by
      by_contra hc
      push Not at hc
      linarith [mul_pos hm hc]) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    funext j
    have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖v j‖).1 hs j (mem_univ j)
    rwa [sq_eq_zero_iff, norm_eq_zero] at this
  exact ⟨hpd, hpd.isUnit⟩

end Coercive

end LatticeGauge
