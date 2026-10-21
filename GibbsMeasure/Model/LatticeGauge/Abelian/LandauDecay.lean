/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoercive

/-!
# The Landau-gauge propagator through the axial gauge

T. Bałaban, CMP 95 (1984), Proposition 1.2, for one block step: on the torus `(ℤ/LN)^ι` blocked to
`(ℤ/N)^ι`, the Landau-gauge form `𝒜₁ = ∂*∂ + ∂R∂* + Q*Q` (`landauForm`) contains the nonlocal
projection `R` onto `Δ N(Q')`, so Combes–Thomas does not apply to it directly. The gauge
transformation between the axial and the Landau gauge expresses its inverse through local
operators and two inverses that do decay.

* **Representation** (`inv_landauForm_one_eq`): with the axial-gauge form `S = axialForm`, the
  gradient `∇ = landauGradient` of the potentials of `N(Q')`, the Gram matrix `C = Kᵀ K`
  (`landauGram`, `K = Δ|_{N(Q')}`), the coupling `B = Kᵀ ∂* E` and the gauge transformation
  `W = E - ∇ C⁻¹ B` (`axialToLandau`),
  `𝒜₁⁻¹ = W S⁻¹ Wᵀ + ∇ C⁻¹ ∇ᵀ`.
  The proof checks `𝒜₁ (W S⁻¹ Wᵀ + ∇ C⁻¹ ∇ᵀ) = 1` against the axial fields and the gradients of
  `N(Q')`, which span all fields (`exists_eq_axialExtendMatrix_mulVec_add`).
* **Poincaré inequality on `N(Q')`** (`sum_sq_le_of_eq_zero_torusBlockCenter`): a potential
  vanishing at the block centres is the axial potential of its gradient, so the Schur test gives
  `‖λ‖² ≤ c ‖∇ λ‖²`; with `‖∇ λ‖² = ⟨λ, Δ λ⟩` this gives `c⁻² ‖w‖² ≤ ⟨w, C w⟩`
  (`mul_dotProduct_le_dotProduct_landauGram_mulVec`), uniformly in `N`.
* **Decay of `C⁻¹`** (`exists_abs_inv_landauGram_apply_le`): `C` is exponentially local
  (`isExpLocal_landauGram`), so Combes–Thomas applies.

`S⁻¹` decays by `exists_abs_inv_axialForm_apply_le`. All other factors are exponentially local
(`IsExpLocal`, closed under products with the exponential sums of the torus, sums and
transposes), so

* **CMP 95 (1.110) for one block step** (`exists_abs_inv_landauForm_one_apply_le`):
  `|𝒜₁⁻¹ (l, l')| ≤ C e^{-δ d(l, l')}` with `C, δ` depending on `d` and `L` only; local operators
  on either side keep the decay (`exists_abs_mul_inv_landauForm_one_apply_le`,
  `inv_landauForm_one_mul_transpose_apply`), which covers `∇ G`, `Δ G` and `G ∇*`.

The `k`-step propagator `G_k` of CMP 95 (the bounds uniform in `k`, the Hölder bounds (1.111)–
(1.113)) and the coupling `a ≠ 1` are not treated here.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

section Representation

variable (ι L N) in
/-- The gradient of the potentials vanishing at the block centres, `∇ : N(Q') → fields`. -/
noncomputable def landauGradient :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (NonCentre ι L N) ℝ :=
  gradientMatrix ι L N * LinearMap.toMatrix' (siteExtend ι L N)

variable (ι L N) in
/-- The Gram matrix `Kᵀ K = (Δ|_{N(Q')})ᵀ Δ|_{N(Q')}` of the columns of the Landau projection. -/
noncomputable def landauGram : Matrix (NonCentre ι L N) (NonCentre ι L N) ℝ :=
  (landauBasis ι L N)ᵀ * landauBasis ι L N

variable (ι L N o) in
/-- The coupling `B = Kᵀ ∂* E` of the axial coordinates to the potentials of `N(Q')`. -/
noncomputable def landauCoupling : Matrix (NonCentre ι L N) (AxialLink L N o) ℝ :=
  (landauBasis ι L N)ᵀ * (gradientMatrix ι L N)ᵀ * axialExtendMatrix L N o

variable (ι L N o) in
/-- **The gauge transformation from the axial to the Landau gauge**: `W = E - ∇ C⁻¹ B`, with
`C = landauGram` and `B = landauCoupling`. -/
noncomputable def axialToLandau :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (AxialLink L N o) ℝ :=
  axialExtendMatrix L N o - landauGradient ι L N * (landauGram ι L N)⁻¹ * landauCoupling ι L N o

theorem landauBasis_eq_transpose_mul_landauGradient :
    landauBasis ι L N = (gradientMatrix ι L N)ᵀ * landauGradient ι L N := by
  rw [landauBasis, landauGradient, Matrix.mul_assoc]

theorem curlMatrix_mul_gradientMatrix : curlMatrix ι (L * N) * gradientMatrix ι L N = 0 := by
  rw [curlMatrix, gradientMatrix, ← LinearMap.toMatrix'_comp]
  exact (congrArg LinearMap.toMatrix' (LinearMap.ext fun χ ↦ curl_gradient χ)).trans (map_zero _)

theorem eq_zero_of_forall_mulVec_eq_zero {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  classical
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

theorem curlMatrix_mul_landauGradient : curlMatrix ι (L * N) * landauGradient ι L N = 0 := by
  rw [landauGradient, ← Matrix.mul_assoc, curlMatrix_mul_gradientMatrix, Matrix.zero_mul]

theorem blockAverageMatrix_mul_landauGradient :
    blockAverageMatrix ι L N * landauGradient ι L N = 0 := by
  refine eq_zero_of_forall_mulVec_eq_zero fun w ↦ ?_
  have h0 : siteExtend ι L N w ∘ torusBlockCenter L N = 0 :=
    funext fun z ↦ siteExtend_torusBlockCenter w z
  rw [landauGradient, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    gradientMatrix_mulVec, blockAverageMatrix_mulVec, torusBlockAverage_gradient, h0, map_zero]

theorem landauGauge_mul_landauGradient :
    landauGauge ι L N * landauGradient ι L N = landauBasis ι L N := by
  rw [landauGauge, Matrix.mul_assoc, ← landauBasis_eq_transpose_mul_landauGradient,
    landauProjection_mul_landauBasis]

theorem axialBlockAverage_eq :
    axialBlockAverage L N o = blockAverageMatrix ι L N * axialExtendMatrix L N o := by
  rw [axialBlockAverage, blockAverageMatrix, axialExtendMatrix, LinearMap.toMatrix'_comp]

theorem isSymm_inv_landauGram : (landauGram ι L N)⁻¹.IsSymm :=
  PosDef.isSymm_inv posDef_transpose_mul_landauBasis

/-- **Every field is an axial field plus the gradient of a potential of `N(Q')`.** -/
theorem exists_eq_axialExtendMatrix_mulVec_add (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∃ u w, A = axialExtendMatrix L N o *ᵥ u + landauGradient ι L N *ᵥ w := by
  obtain ⟨φ, hφ, hA⟩ := exists_axialGauge ho ho' A
  refine ⟨fun l ↦ (A - gradient (Pi.single · 1) φ) l, fun x ↦ φ x, ?_⟩
  rw [axialExtendMatrix, LinearMap.toMatrix'_mulVec, axialExtend_restrict hA, landauGradient,
    ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, siteExtend_restrict hφ, gradientMatrix_mulVec,
    sub_add_cancel]

/-- A matrix with `Eᵀ Z = 0` and `∇ᵀ Z = 0` vanishes: the axial fields and the gradients of
`N(Q')` span all fields. -/
theorem eq_zero_of_transpose_mul_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m : Type*}
    {Z : Matrix (LatticeLink (ι → ZMod (L * N)) ι) m ℝ}
    (hE : (axialExtendMatrix L N o)ᵀ * Z = 0) (hg : (landauGradient ι L N)ᵀ * Z = 0) : Z = 0 := by
  ext i j
  obtain ⟨u, w, hA⟩ := exists_eq_axialExtendMatrix_mulVec_add ho ho' (Pi.single i 1)
  have h : Pi.single i 1 ᵥ* Z = 0 := by
    rw [hA, add_vecMul, ← vecMul_transpose, ← vecMul_transpose, vecMul_vecMul, vecMul_vecMul, hE,
      hg,
      vecMul_zero, vecMul_zero, add_zero]
  have := congrFun h j
  simpa [vecMul, dotProduct, Pi.single_apply] using this

/-- **The Landau propagator in axial coordinates** (CMP 95 §1 E–F at `a = 1`): with the gauge
transformation `W = axialToLandau`, `𝒜₁⁻¹ = W S⁻¹ Wᵀ + ∇ C⁻¹ ∇ᵀ`, where `S = axialForm` is the
axial-gauge form, `C = landauGram` and `∇ = landauGradient`. All the factors are local except
`S⁻¹` and `C⁻¹`. -/
theorem inv_landauForm_one_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    (landauForm ι L N 1)⁻¹ =
      axialToLandau ι L N o * (axialForm L N o)⁻¹ * (axialToLandau ι L N o)ᵀ +
        landauGradient ι L N * (landauGram ι L N)⁻¹ * (landauGradient ι L N)ᵀ := by
  set D := curlMatrix ι (L * N)
  set Gr := gradientMatrix ι L N
  set Q := blockAverageMatrix ι L N
  set E := axialExtendMatrix L N o
  set S := axialForm L N o with hSdef
  set K := landauBasis ι L N
  set C := landauGram ι L N with hCdef
  set B := landauCoupling ι L N o with hBdef
  set g := landauGradient ι L N
  set W := axialToLandau ι L N o with hWdef
  set R := landauProjection ι L N with hRdef
  set F := landauGauge ι L N with hFdef
  set 𝒜 := landauForm ι L N 1
  have hS : S = Eᵀ * (Dᵀ * D + Qᵀ * Q) * E := by
    rw [hSdef, axialForm, axialBlockAverage_eq]
    simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, D, Q, E]
  have hSpd : S.PosDef := posDef_transpose_mul_add_transpose_mul fun y h₁ h₂ ↦
    axial_nondegenerate ho ho' (fun A h ↦ by rwa [curlMatrix_mulVec] at h) y h₁ h₂
  have hSu : IsUnit S.det := hSpd.det_pos.ne'.isUnit
  have hCu : IsUnit C.det := posDef_transpose_mul_landauBasis.det_pos.ne'.isUnit
  have hDg : D * g = 0 := curlMatrix_mul_landauGradient
  have hQg : Q * g = 0 := blockAverageMatrix_mul_landauGradient
  have hK : K = Grᵀ * g := landauBasis_eq_transpose_mul_landauGradient
  have hFF : Fᵀ * F = Gr * R * Grᵀ := transpose_landauGauge_mul_self
  have hR : R = K * C⁻¹ * Kᵀ := rfl
  have hRK : R * K = K := landauProjection_mul_landauBasis
  have hRs : Rᵀ = R := isSymm_landauProjection
  have hCs : (C⁻¹)ᵀ = C⁻¹ := isSymm_inv_landauGram
  have hFg : F * g = K := landauGauge_mul_landauGradient
  have hFt : Fᵀ = Gr * R := by
    rw [hFdef, landauGauge, transpose_mul, transpose_transpose, ← hRdef, hRs]
  have hA : 𝒜 = Dᵀ * D + Fᵀ * F + Qᵀ * Q := by
    simp only [𝒜, landauForm, one_smul, D, F, Q]
  have hBt : Bᵀ = Eᵀ * Gr * K := by
    rw [hBdef, landauCoupling, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, Matrix.mul_assoc]
  have hAg : 𝒜 * g = Gr * K := by
    rw [hA, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Dᵀ, hDg, Matrix.mul_zero,
      Matrix.mul_assoc Qᵀ, hQg, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hFg, hFt,
      Matrix.mul_assoc, hRK]
  have hAE : 𝒜 * E = (Dᵀ * D + Qᵀ * Q) * E + Gr * K * C⁻¹ * B := by
    rw [hA, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, hFF, hR, hBdef, landauCoupling]
    simp only [Matrix.mul_assoc]
    abel
  have hAW : 𝒜 * W = (Dᵀ * D + Qᵀ * Q) * E := by
    rw [hWdef, axialToLandau, Matrix.mul_sub, hAE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAg]
    abel
  set P := (Dᵀ * D + Qᵀ * Q) * E * S⁻¹ * Wᵀ + Gr * K * C⁻¹ * gᵀ with hPdef
  have hAP : 𝒜 * (W * S⁻¹ * Wᵀ + g * C⁻¹ * gᵀ) = P := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAW, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hAg]
  have hEP : Eᵀ * P = Eᵀ := by
    have hWt : Wᵀ = Eᵀ - Bᵀ * C⁻¹ * gᵀ := by
      rw [hWdef, axialToLandau, transpose_sub, transpose_mul, transpose_mul, hCs,
        Matrix.mul_assoc]
    rw [hPdef, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hS, mul_nonsing_inv _ hSu, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hBt, hWt, sub_add_cancel]
  have hgP : gᵀ * P = gᵀ := by
    have h1 : gᵀ * (Dᵀ * D + Qᵀ * Q) = 0 := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
        ← transpose_mul, hDg, hQg]
      simp only [transpose_zero, Matrix.zero_mul, add_zero]
    have h2 : gᵀ * Gr = Kᵀ := by rw [hK, transpose_mul, transpose_transpose]
    calc gᵀ * P = (gᵀ * (Dᵀ * D + Qᵀ * Q)) * E * S⁻¹ * Wᵀ + (gᵀ * Gr) * K * C⁻¹ * gᵀ := by
          rw [hPdef, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = C * C⁻¹ * gᵀ := by
          rw [h1, h2]
          simp only [Matrix.zero_mul, zero_add]
          rfl
      _ = gᵀ := by rw [mul_nonsing_inv _ hCu, Matrix.one_mul]
  have hP : P = 1 := by
    have := eq_zero_of_transpose_mul_eq_zero (L := L) (N := N) ho ho' (Z := P - 1)
      (by rw [Matrix.mul_sub, hEP, Matrix.mul_one, sub_self])
      (by rw [Matrix.mul_sub, hgP, Matrix.mul_one, sub_self])
    exact sub_eq_zero.1 this
  exact Matrix.inv_eq_right_inv (hAP.trans hP)

end Representation

/-! ### The Poincaré inequality on `N(Q')` -/

section Poincare

theorem card_filter_torusDist_link_le {M : ℕ} [NeZero M] (x : ι → ZMod M) (r : ℝ) :
    (#(univ.filter fun l : LatticeLink (ι → ZMod M) ι ↦ torusDist x l.site ≤ r) : ℝ) ≤
      Fintype.card ι * torusBallVolume (Fintype.card ι) r := by
  classical
  calc (#(univ.filter fun l : LatticeLink (ι → ZMod M) ι ↦ torusDist x l.site ≤ r) : ℝ)
      = ∑ l : LatticeLink (ι → ZMod M) ι, if torusDist x l.site ≤ r then (1 : ℝ) else 0 := by
        rw [sum_boole]
    _ = ∑ _μ : ι, (#(univ.filter fun y : ι → ZMod M ↦ torusDist x y ≤ r) : ℝ) := by
        rw [sum_latticeLink_eq]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.natCast_card_filter]
    _ ≤ ∑ _μ : ι, torusBallVolume (Fintype.card ι) r :=
        sum_le_sum fun _ _ ↦ card_filter_torusDist_le x r
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable (L N o) in
/-- **The axial potential as a matrix**: `(P A)(x)` is the sum of `A` along the axial path from
the centre of the block of `x` to `x`. -/
noncomputable def axialPotentialMatrix :
    Matrix (ι → ZMod (L * N)) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  LinearMap.toMatrix' (LinearMap.pi fun x ↦ pathSumₗ (Pi.single · 1)
    (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)))

theorem axialPotentialMatrix_mulVec (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    axialPotentialMatrix L N o *ᵥ A = axialPotential o A := by
  rw [axialPotentialMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem axialPotentialMatrix_apply (x : ι → ZMod (L * N)) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    axialPotentialMatrix L N o x l = pathSum (Pi.single · 1) (Pi.single l 1)
      (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) := by
  rw [axialPotentialMatrix, LinearMap.toMatrix'_apply]
  rfl

theorem abs_axialPotentialMatrix_apply_le (ho : o.Nodup) (x : ι → ZMod (L * N))
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |axialPotentialMatrix L N o x l| ≤ Fintype.card ι * L := by
  rw [axialPotentialMatrix_apply]
  refine (abs_pathSum_single_le _ _ _).trans ?_
  exact_mod_cast length_axialWord_le ho (natAbs_le_of_mem_box (torusBlockOffset_mem_box x))

theorem torusDist_le_of_axialPotentialMatrix_apply_ne_zero (ho : o.Nodup)
    {x : ι → ZMod (L * N)} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h : axialPotentialMatrix L N o x l ≠ 0) :
    torusDist l.site (torusBlockCenter L N (torusBlockIndex L N x)) ≤ Fintype.card ι * L := by
  rw [axialPotentialMatrix_apply] at h
  refine (torusDist_le_of_pathSum_single_ne_zero h).trans ?_
  exact_mod_cast length_axialWord_le ho (natAbs_le_of_mem_box (torusBlockOffset_mem_box x))

omit [Fintype ι] in
/-- The axial potential of a gradient of a potential vanishing at the centres is the potential. -/
theorem axialPotential_gradient [Finite ι] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {χ : (ι → ZMod (L * N)) → ℝ} (hχ : ∀ z, χ (torusBlockCenter L N z) = 0) :
    axialPotential o (gradient (Pi.single · 1) χ) = χ := by
  have := Fintype.ofFinite ι
  funext x
  rw [axialPotential, pathSum_gradient, pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset, hχ, sub_zero]

variable (ι L) in
/-- **The Poincaré constant of `N(Q')`**: `R C + 1` with the Schur bounds
`R = d L · d V(d L)`, `C = d L · V(2 d L)` of the axial potential matrix. -/
noncomputable def landauPoincareConstant : ℝ :=
  (Fintype.card ι * L * (Fintype.card ι * torusBallVolume (Fintype.card ι) (Fintype.card ι * L))) *
    (Fintype.card ι * L * torusBallVolume (Fintype.card ι) (2 * (Fintype.card ι * L))) + 1

omit [LinearOrder ι] [NeZero L] in
theorem landauPoincareConstant_pos : 0 < landauPoincareConstant ι L := by
  have := torusBallVolume_nonneg (Fintype.card ι) (Fintype.card ι * L)
  have := torusBallVolume_nonneg (Fintype.card ι) (2 * (Fintype.card ι * L))
  unfold landauPoincareConstant
  positivity

/-- **The Poincaré inequality on `N(Q')`**: a potential `λ` vanishing at the block centres has
`‖λ‖² ≤ c ‖∇ λ‖²`, `c = landauPoincareConstant ι L`. -/
theorem sum_sq_le_of_eq_zero_torusBlockCenter {χ : (ι → ZMod (L * N)) → ℝ}
    (hχ : ∀ z, χ (torusBlockCenter L N z) = 0) :
    ∑ x, χ x ^ 2 ≤ landauPoincareConstant ι L * ∑ l, gradient (Pi.single · 1) χ l ^ 2 := by
  set o := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ mem_toList.2 (mem_univ μ)
  set d := Fintype.card ι
  set P := axialPotentialMatrix L N o
  set R : ℝ := d * L * (d * torusBallVolume d (d * L))
  set Cs : ℝ := d * L * torusBallVolume d (2 * (d * L))
  have hdL : (0 : ℝ) ≤ d * L := by positivity
  have hR0 : 0 ≤ R := by have := torusBallVolume_nonneg d (d * L); positivity
  have hRow : ∀ x, ∑ l, ‖P x l‖ ≤ R := fun x ↦ by
    calc ∑ l, ‖P x l‖ ≤ ∑ l ∈ univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
          torusDist (torusBlockCenter L N (torusBlockIndex L N x)) l.site ≤ d * L,
          (d * L : ℝ) := by
          rw [sum_filter]
          refine sum_le_sum fun l _ ↦ ?_
          rw [Real.norm_eq_abs]
          split_ifs with h
          · exact abs_axialPotentialMatrix_apply_le ho x l
          · by_contra hne
            refine h ?_
            rw [torusDist_comm]
            exact torusDist_le_of_axialPotentialMatrix_apply_ne_zero ho fun h0 ↦ hne (by
              rw [show P x l = 0 from h0, abs_zero])
      _ = _ * (d * L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (d * torusBallVolume d (d * L)) * (d * L) :=
          mul_le_mul_of_nonneg_right (card_filter_torusDist_link_le _ _) hdL
      _ = R := by ring
  have hCol : ∀ l, ∑ x, ‖P x l‖ ≤ Cs := fun l ↦ by
    calc ∑ x, ‖P x l‖ ≤ ∑ x ∈ univ.filter fun x : ι → ZMod (L * N) ↦
          torusDist l.site x ≤ 2 * (d * L), (d * L : ℝ) := by
          rw [sum_filter]
          refine sum_le_sum fun x _ ↦ ?_
          rw [Real.norm_eq_abs]
          split_ifs with h
          · exact abs_axialPotentialMatrix_apply_le ho x l
          · by_contra hne
            refine h ?_
            have h1 := torusDist_le_of_axialPotentialMatrix_apply_ne_zero ho fun h0 ↦ hne (by
              rw [show P x l = 0 from h0, abs_zero])
            have h2 := torusDist_torusBlockCenter_le (L := L) (N := N) x
            linarith [torusDist_triangle l.site (torusBlockCenter L N (torusBlockIndex L N x)) x,
              torusDist_comm x (torusBlockCenter L N (torusBlockIndex L N x))]
      _ = _ * (d * L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ torusBallVolume d (2 * (d * L)) * (d * L) :=
          mul_le_mul_of_nonneg_right (card_filter_torusDist_le _ _) hdL
      _ = Cs := by ring
  have h := sum_norm_sq_mulVec_le_of_row_col_sum_le (𝕜 := ℝ) hR0 hRow hCol
    (gradient (Pi.single · 1) χ)
  rw [axialPotentialMatrix_mulVec, axialPotential_gradient ho ho' hχ] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hS : 0 ≤ ∑ l, gradient (Pi.single · 1) χ l ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ x, χ x ^ 2 ≤ R * Cs * ∑ l, gradient (Pi.single · 1) χ l ^ 2 := h
    _ ≤ landauPoincareConstant ι L * ∑ l, gradient (Pi.single · 1) χ l ^ 2 := by
        gcongr
        simp only [landauPoincareConstant, R, Cs, d]
        linarith

/-- **The Gram matrix of the Landau columns is coercive, uniformly in the torus size**:
`c⁻² ‖w‖² ≤ ⟨w, C w⟩ = ‖Δ λ‖²`, `λ = siteExtend w`, `c = landauPoincareConstant ι L`. -/
theorem mul_dotProduct_le_dotProduct_landauGram_mulVec (w : NonCentre ι L N → ℝ) :
    (landauPoincareConstant ι L ^ 2)⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (landauGram ι L N *ᵥ w) := by
  set χ := siteExtend ι L N w
  set c := landauPoincareConstant ι L
  have hc : 0 < c := landauPoincareConstant_pos
  set k := landauBasis ι L N *ᵥ w
  have hχ : ∀ z, χ (torusBlockCenter L N z) = 0 := siteExtend_torusBlockCenter w
  have h1 := sum_sq_le_of_eq_zero_torusBlockCenter hχ
  have hk : k = (gradientMatrix ι L N)ᵀ *ᵥ gradient (Pi.single · 1) χ := landauBasis_mulVec w
  have h2 : ∑ l, gradient (Pi.single · 1) χ l ^ 2 = ∑ x, χ x * k x := by
    have : (gradientMatrix ι L N *ᵥ χ) ⬝ᵥ (gradientMatrix ι L N *ᵥ χ) =
        χ ⬝ᵥ ((gradientMatrix ι L N)ᵀ *ᵥ (gradientMatrix ι L N *ᵥ χ)) := by
      rw [dotProduct_mulVec χ (gradientMatrix ι L N)ᵀ, vecMul_transpose]
    rw [gradientMatrix_mulVec, ← hk] at this
    simpa only [dotProduct, sq] using this
  have h3 : 0 ≤ ∑ x, (χ x - c * k x) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3' : ∑ x, (χ x - c * k x) ^ 2 =
      ∑ x, χ x ^ 2 - 2 * c * ∑ x, χ x * k x + c ^ 2 * ∑ x, k x ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun x _ ↦ by ring
    · exact sum_congr rfl fun x _ ↦ by ring
  have hww : w ⬝ᵥ w = ∑ x, χ x ^ 2 := by
    have e : ∑ a : NonCentre ι L N, w a * w a = ∑ a : NonCentre ι L N, χ a.1 ^ 2 :=
      sum_congr rfl fun a _ ↦ by simp [χ, siteExtend, a.2, sq]
    rw [dotProduct, e, ← sum_subtype (univ.filter fun x ↦ x ∉ centres ι L N) (by simp)
      (fun x ↦ χ x ^ 2)]
    refine sum_filter_of_ne fun x _ hx ↦ ?_
    by_contra h
    exact hx (by simp [χ, siteExtend, h])
  have hwC : w ⬝ᵥ (landauGram ι L N *ᵥ w) = ∑ x, k x ^ 2 := by
    rw [landauGram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, sq, k]
  rw [hww, hwC]
  set a := ∑ x, χ x ^ 2
  set b := ∑ l, gradient (Pi.single · 1) χ l ^ 2
  set q := ∑ x, k x ^ 2
  have hb : b ≤ c * q := by
    have : 2 * c * b ≤ c * b + c ^ 2 * q := by nlinarith
    nlinarith
  have ha : a ≤ c ^ 2 * q := by nlinarith
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end Poincare

/-! ### Exponential bounds for the local factors -/

section Local

variable {M : ℕ} [NeZero M]

omit [LinearOrder ι] [NeZero M] in
/-- `|(F G) i k| ≤ a b κ e^{-(min α β / 2) d(p i, r k)}` for kernels with exponential bounds
in the torus distance. -/
theorem abs_mul_apply_le_of_exp {I J K : Type*} [Fintype J] (p : I → ι → ZMod M)
    (q : J → ι → ZMod M) (r : K → ι → ZMod M) {F : Matrix I J ℝ} {G : Matrix J K ℝ}
    {a b α β κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hF : ∀ i j, |F i j| ≤ a * Real.exp (-(α * torusDist (p i) (q j))))
    (hG : ∀ j k, |G j k| ≤ b * Real.exp (-(β * torusDist (q j) (r k))))
    (hκ : ∀ i, ∑ j, Real.exp (-(min α β / 2 * torusDist (p i) (q j))) ≤ κ) (i : I) (k : K) :
    |(F * G) i k| ≤ a * b * κ * Real.exp (-(min α β / 2 * torusDist (p i) (r k))) := by
  let _ : PseudoMetricSpace (ι → ZMod M) := torusPseudoMetricSpace M
  have h := norm_mul_apply_le_of_exp (𝕜 := ℝ) p q r ha hb hα hβ
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact hF i j)
    (fun j k ↦ by rw [Real.norm_eq_abs]; exact hG j k) hκ i k
  rwa [Real.norm_eq_abs] at h

omit [LinearOrder ι] [NeZero M] in
/-- A kernel with entries at most `a`, vanishing beyond distance `ρ`, is bounded by
`a e^{δ ρ} e^{-δ d}`. -/
theorem abs_apply_le_exp_of_finiteRange {I J : Type*} (p : I → ι → ZMod M) (q : J → ι → ZMod M)
    {F : Matrix I J ℝ} {a ρ δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hF : ∀ i j, |F i j| ≤ a)
    (hρ : ∀ i j, F i j ≠ 0 → torusDist (p i) (q j) ≤ ρ) (i : I) (j : J) :
    |F i j| ≤ a * Real.exp (δ * ρ) * Real.exp (-(δ * torusDist (p i) (q j))) := by
  let _ : PseudoMetricSpace (ι → ZMod M) := torusPseudoMetricSpace M
  have h := norm_apply_le_exp_of_finiteRange (𝕜 := ℝ) p q ha hδ
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact hF i j) hρ i j
  rwa [Real.norm_eq_abs] at h

/-- **Exponential sums over the links**, uniformly in the torus size. -/
theorem sum_exp_neg_mul_torusDist_link_le (x : ι → ZMod M) {δ : ℝ} (hδ : 0 < δ) :
    ∑ l : LatticeLink (ι → ZMod M) ι, Real.exp (-(δ * torusDist x l.site)) ≤
      Fintype.card ι * (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  rw [sum_latticeLink_eq]
  calc ∑ _μ : ι, ∑ y, Real.exp (-(δ * torusDist x y))
      ≤ ∑ _μ : ι, (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι :=
        sum_le_sum fun _ _ ↦ sum_exp_neg_mul_torusDist_le x hδ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem abs_gradientMatrix_apply_le (l : LatticeLink (ι → ZMod (L * N)) ι)
    (x : ι → ZMod (L * N)) : |gradientMatrix ι L N l x| ≤ 1 := by
  rw [gradientMatrix, LinearMap.toMatrix'_apply, gradient_apply]
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

theorem torusDist_le_of_gradientMatrix_apply_ne_zero {l : LatticeLink (ι → ZMod (L * N)) ι}
    {x : ι → ZMod (L * N)} (h : gradientMatrix ι L N l x ≠ 0) : torusDist l.site x ≤ 1 := by
  rw [gradientMatrix, LinearMap.toMatrix'_apply, gradient_apply] at h
  simp only [Pi.single_apply] at h
  by_cases h1 : l.target (Pi.single · 1) = x
  · rw [← h1, torusDist_comm]
    have := torusDist_add_nsmul_single_le l.site 1 l.dir
    simpa [LatticeLink.target] using this
  · by_cases h2 : l.site = x
    · rw [h2, torusDist_self]; norm_num
    · simp [h1, h2] at h

theorem abs_siteExtendMatrix_apply_le (x : ι → ZMod (L * N)) (w : NonCentre ι L N) :
    |LinearMap.toMatrix' (siteExtend ι L N) x w| ≤ 1 := by
  rw [LinearMap.toMatrix'_apply]
  simp only [siteExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  split_ifs <;> norm_num

theorem eq_of_siteExtendMatrix_apply_ne_zero {x : ι → ZMod (L * N)} {w : NonCentre ι L N}
    (h : LinearMap.toMatrix' (siteExtend ι L N) x w ≠ 0) : x = w.1 := by
  rw [LinearMap.toMatrix'_apply] at h
  simp only [siteExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · rw [← h2]
  · exact absurd rfl h

theorem abs_axialExtendMatrix_apply_le (l : LatticeLink (ι → ZMod (L * N)) ι)
    (a : AxialLink L N o) : |axialExtendMatrix L N o l a| ≤ 1 := by
  rw [axialExtendMatrix, LinearMap.toMatrix'_apply]
  simp only [axialExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  split_ifs <;> norm_num

theorem eq_of_axialExtendMatrix_apply_ne_zero {l : LatticeLink (ι → ZMod (L * N)) ι}
    {a : AxialLink L N o} (h : axialExtendMatrix L N o l a ≠ 0) : l = a.1 := by
  rw [axialExtendMatrix, LinearMap.toMatrix'_apply] at h
  simp only [axialExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · rw [← h2]
  · exact absurd rfl h

end Local

/-! ### Decay of the inverse Gram matrix -/

section GramDecay

/-- The pseudometric of the sites off the centres: the torus distance. -/
@[instance_reducible]
noncomputable def nonCentrePseudoMetricSpace (L N : ℕ) [NeZero L] [NeZero N] :
    PseudoMetricSpace (NonCentre ι L N) :=
  @PseudoMetricSpace.induced _ _ (fun w ↦ w.1) (torusPseudoMetricSpace (L * N))

theorem sum_exp_neg_mul_torusDist_nonCentre_le (x : ι → ZMod (L * N)) {δ : ℝ} (hδ : 0 < δ) :
    ∑ w : NonCentre ι L N, Real.exp (-(δ * torusDist x w.1)) ≤
      (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  refine le_trans ?_ (sum_exp_neg_mul_torusDist_le x hδ)
  rw [← sum_subtype (univ.filter fun y ↦ y ∉ centres ι L N) (by simp)
    (fun y ↦ Real.exp (-(δ * torusDist x y)))]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem two_div_one_sub_exp_neg_pos {δ : ℝ} (hδ : 0 < δ) : 0 < 2 / (1 - Real.exp (-δ)) := by
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ)
  have : 0 < 1 - Real.exp (-δ) := by linarith
  positivity

variable {M : ℕ}

/-- **Exponentially local kernels**: `|F i j| ≤ a e^{-α d(p i, q j)}` in the torus distance. -/
def IsExpLocal {I J : Type*} (p : I → ι → ZMod M) (q : J → ι → ZMod M) (F : Matrix I J ℝ)
    (a α : ℝ) : Prop :=
  ∀ i j, |F i j| ≤ a * Real.exp (-(α * torusDist (p i) (q j)))

/-- The exponential sums `(2 / (1 - e^{-δ}))^d` of the torus. -/
noncomputable def torusExpSum (d : ℕ) (δ : ℝ) : ℝ := (2 / (1 - Real.exp (-δ))) ^ d

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem torusExpSum_nonneg (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ torusExpSum d δ := by
  have := two_div_one_sub_exp_neg_pos hδ
  unfold torusExpSum
  positivity

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem torusDist_nonneg' (x y : ι → ZMod M) : 0 ≤ torusDist x y :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

namespace IsExpLocal

variable {I J K : Type*} {p : I → ι → ZMod M} {q : J → ι → ZMod M} {r : K → ι → ZMod M}
  {F : Matrix I J ℝ} {G : Matrix J K ℝ} {a b α β : ℝ}

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem mul [Fintype J] (hF : IsExpLocal p q F a α) (hG : IsExpLocal q r G b β) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) {κ : ℝ}
    (hκ : ∀ i, ∑ j, Real.exp (-(min α β / 2 * torusDist (p i) (q j))) ≤ κ) :
    IsExpLocal p r (F * G) (a * b * κ) (min α β / 2) :=
  abs_mul_apply_le_of_exp p q r ha hb hα hβ hF hG hκ

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem transpose (hF : IsExpLocal p q F a α) : IsExpLocal q p Fᵀ a α := fun j i ↦ by
  rw [transpose_apply, torusDist_comm]
  exact hF i j

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem add {F' : Matrix I J ℝ} (hF : IsExpLocal p q F a α) (hF' : IsExpLocal p q F' b β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsExpLocal p q (F + F') (a + b) (min α β) := fun i j ↦ by
  have hd := torusDist_nonneg' (p i) (q j)
  have h1 : Real.exp (-(α * torusDist (p i) (q j))) ≤
      Real.exp (-(min α β * torusDist (p i) (q j))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hd))
  have h2 : Real.exp (-(β * torusDist (p i) (q j))) ≤
      Real.exp (-(min α β * torusDist (p i) (q j))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hd))
  calc |(F + F') i j| ≤ |F i j| + |F' i j| := abs_add_le _ _
    _ ≤ a * Real.exp (-(α * torusDist (p i) (q j))) +
        b * Real.exp (-(β * torusDist (p i) (q j))) := add_le_add (hF i j) (hF' i j)
    _ ≤ _ := by rw [add_mul]; gcongr

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem neg (hF : IsExpLocal p q F a α) : IsExpLocal p q (-F) a α := fun i j ↦ by
  rw [neg_apply, abs_neg]
  exact hF i j

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sub {F' : Matrix I J ℝ} (hF : IsExpLocal p q F a α) (hF' : IsExpLocal p q F' b β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsExpLocal p q (F - F') (a + b) (min α β) := by
  rw [sub_eq_add_neg]
  exact hF.add hF'.neg ha hb

end IsExpLocal

theorem isExpLocal_gradientMatrix :
    IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) id (gradientMatrix ι L N)
      (Real.exp 1) 1 := fun l x ↦ by
  have h := abs_apply_le_exp_of_finiteRange (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
    id zero_le_one zero_le_one abs_gradientMatrix_apply_le
    (fun _ _ h ↦ torusDist_le_of_gradientMatrix_apply_ne_zero h) l x
  simpa using h

theorem isExpLocal_siteExtendMatrix :
    IsExpLocal id (fun w : NonCentre ι L N ↦ w.1) (LinearMap.toMatrix' (siteExtend ι L N)) 1 1 :=
  fun x w ↦ by
    have h := abs_apply_le_exp_of_finiteRange id (fun w : NonCentre ι L N ↦ w.1) zero_le_one
      zero_le_one abs_siteExtendMatrix_apply_le (ρ := 0) (fun _ _ h ↦ by
        rw [id, eq_of_siteExtendMatrix_apply_ne_zero h, torusDist_self]) x w
    simpa using h

theorem isExpLocal_axialExtendMatrix :
    IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun a : AxialLink L N o ↦ a.1.site) (axialExtendMatrix L N o) 1 1 := fun l a ↦ by
  have h := abs_apply_le_exp_of_finiteRange (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
    (fun a : AxialLink L N o ↦ a.1.site) zero_le_one zero_le_one abs_axialExtendMatrix_apply_le
    (ρ := 0) (fun _ _ h ↦ by rw [eq_of_axialExtendMatrix_apply_ne_zero h, torusDist_self]) l a
  simpa using h

variable (ι) in
/-- The constant of `∇ = landauGradient`: `e · torusExpSum d (1/2)` at rate `1/2`. -/
noncomputable def landauGradientConstant : ℝ :=
  Real.exp 1 * 1 * torusExpSum (Fintype.card ι) (1 / 2)

variable (ι) in
/-- The constant of `K = landauBasis`: at rate `1/4`. -/
noncomputable def landauBasisConstant : ℝ :=
  Real.exp 1 * landauGradientConstant ι * (Fintype.card ι * torusExpSum (Fintype.card ι) (1 / 4))

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem landauGradientConstant_nonneg : 0 ≤ landauGradientConstant ι := by
  have := torusExpSum_nonneg (Fintype.card ι) (show (0 : ℝ) < 1 / 2 by norm_num)
  unfold landauGradientConstant
  positivity

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem landauBasisConstant_nonneg : 0 ≤ landauBasisConstant ι := by
  have := torusExpSum_nonneg (Fintype.card ι) (show (0 : ℝ) < 1 / 4 by norm_num)
  have := landauGradientConstant_nonneg (ι := ι)
  unfold landauBasisConstant
  positivity

theorem isExpLocal_landauGradient :
    IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun w : NonCentre ι L N ↦ w.1) (landauGradient ι L N) (landauGradientConstant ι)
        (1 / 2) := by
  have h := IsExpLocal.mul (isExpLocal_gradientMatrix (ι := ι) (L := L) (N := N))
    (isExpLocal_siteExtendMatrix (ι := ι) (L := L) (N := N)) (Real.exp_pos 1).le
    zero_le_one zero_le_one zero_le_one (κ := torusExpSum (Fintype.card ι) (1 / 2))
    (fun l ↦ by
      have := sum_exp_neg_mul_torusDist_le l.site (show (0 : ℝ) < 1 / 2 by norm_num)
      simp only [torusExpSum, id]
      convert this using 3
      norm_num)
  simpa [landauGradient, landauGradientConstant] using h

theorem isExpLocal_landauBasis :
    IsExpLocal id (fun w : NonCentre ι L N ↦ w.1) (landauBasis ι L N) (landauBasisConstant ι)
      (1 / 4) := by
  have h := IsExpLocal.mul
    (IsExpLocal.transpose (isExpLocal_gradientMatrix (ι := ι) (L := L) (N := N)))
    (isExpLocal_landauGradient (ι := ι) (L := L) (N := N))
    (Real.exp_pos 1).le landauGradientConstant_nonneg zero_le_one (by norm_num)
    (κ := Fintype.card ι * torusExpSum (Fintype.card ι) (1 / 4))
    (fun x ↦ by
      have := sum_exp_neg_mul_torusDist_link_le x (show (0 : ℝ) < 1 / 4 by norm_num)
      simp only [torusExpSum]
      convert this using 3
      norm_num)
  have e : min (1 : ℝ) (1 / 2) / 2 = 1 / 4 := by norm_num
  rw [e] at h
  simpa [landauBasis_eq_transpose_mul_landauGradient, landauBasisConstant] using h

variable (ι) in
/-- The constant of `C = landauGram`: at rate `1/8`. -/
noncomputable def landauGramConstant : ℝ :=
  landauBasisConstant ι * landauBasisConstant ι * torusExpSum (Fintype.card ι) (1 / 8)

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem landauGramConstant_nonneg : 0 ≤ landauGramConstant ι := by
  have := torusExpSum_nonneg (Fintype.card ι) (show (0 : ℝ) < 1 / 8 by norm_num)
  have := landauBasisConstant_nonneg (ι := ι)
  unfold landauGramConstant
  positivity

theorem isExpLocal_landauGram :
    IsExpLocal (fun w : NonCentre ι L N ↦ w.1) (fun w : NonCentre ι L N ↦ w.1)
      (landauGram ι L N) (landauGramConstant ι) (1 / 8) := by
  have h := IsExpLocal.mul
    (IsExpLocal.transpose (isExpLocal_landauBasis (ι := ι) (L := L) (N := N)))
    (isExpLocal_landauBasis (ι := ι) (L := L) (N := N)) landauBasisConstant_nonneg
    landauBasisConstant_nonneg (by norm_num) (by norm_num)
    (κ := torusExpSum (Fintype.card ι) (1 / 8))
    (fun w ↦ by
      have := sum_exp_neg_mul_torusDist_le w.1 (show (0 : ℝ) < 1 / 8 by norm_num)
      simp only [torusExpSum, id]
      convert this using 3
      norm_num)
  have e : min (1 / 4 : ℝ) (1 / 4) / 2 = 1 / 8 := by norm_num
  rw [e] at h
  simpa [landauGram, landauGramConstant] using h

/-- **The inverse Gram matrix of the Landau columns decays exponentially, uniformly in the torus
size** (Combes–Thomas with the Poincaré lower bound
`mul_dotProduct_le_dotProduct_landauGram_mulVec`). -/
theorem exists_abs_inv_landauGram_apply_le (L : ℕ) [NeZero L] :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N] (w w' : NonCentre ι L N),
      |(landauGram ι L N)⁻¹ w w'| ≤ C * Real.exp (-(ε * torusDist w.1 w'.1)) := by
  set c := landauPoincareConstant ι L
  have hc : 0 < c := landauPoincareConstant_pos
  set γ : ℝ := (c ^ 2)⁻¹
  have hγ : 0 < γ := by positivity
  set δ : ℝ := 1 / 8
  set cC := landauGramConstant ι
  have hcC : 0 ≤ cC := landauGramConstant_nonneg
  set κ := torusExpSum (Fintype.card ι) (δ / 4)
  have hκ0 : 0 ≤ κ := torusExpSum_nonneg _ (by norm_num)
  set ε : ℝ := min (δ / 2) (γ * δ / (8 * (cC * κ + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨2 * γ⁻¹, ε, by positivity, hε, fun N _ w w' ↦ ?_⟩
  let _ := nonCentrePseudoMetricSpace (ι := ι) L N
  have hcoer : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (landauGram ι L N *ᵥ v) :=
    mul_dotProduct_le_dotProduct_landauGram_mulVec
  have hA := posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le hcoer
  have hAc : ∀ x y : NonCentre ι L N, ‖landauGram ι L N x y‖ ≤ cC * Real.exp (-(δ * dist x y)) :=
    fun x y ↦ by rw [Real.norm_eq_abs]; exact isExpLocal_landauGram x y
  have hκ : ∀ x : NonCentre ι L N, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ := fun x ↦
    sum_exp_neg_mul_torusDist_nonCentre_le x.1 (by norm_num)
  have hεγ : 4 * ε * cC * κ / δ ≤ γ / 2 := by
    have h1 : ε ≤ γ * δ / (8 * (cC * κ + 1)) := min_le_right _ _
    have h2 : 0 ≤ cC * κ := by positivity
    have hδ : (0 : ℝ) < δ := by norm_num
    rw [div_le_iff₀ hδ]
    calc 4 * ε * cC * κ = 4 * (cC * κ) * ε := by ring
      _ ≤ 4 * (cC * κ) * (γ * δ / (8 * (cC * κ + 1))) := by gcongr
      _ ≤ γ / 2 * δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hγ hδ]
  have h := norm_inv_add_smul_one_apply_le_of_norm_apply_le (𝕜 := ℝ) hA hγ hcC (by norm_num)
    hAc hκ hε.le (min_le_left _ _) hεγ le_rfl w w'
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Real.norm_eq_abs] at h
  exact h

end GramDecay

/-! ### Decay of the Landau-gauge propagator -/

section PropagatorDecay

/-- **CMP 95 Proposition 1.2 for one block step: the Landau-gauge propagator decays
exponentially, uniformly in the torus size**: `|𝒜₁⁻¹ (l, l')| ≤ C e^{-δ d(l, l')}` with `C, δ`
depending on `d` and `L` only. -/
theorem exists_abs_inv_landauForm_one_apply_le (L : ℕ) [NeZero L] :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (l l' : LatticeLink (ι → ZMod (L * N)) ι),
      |(landauForm ι L N 1)⁻¹ l l'| ≤ C * Real.exp (-(δ * torusDist l.site l'.site)) := by
  set o := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ mem_toList.2 (mem_univ μ)
  obtain ⟨CS, εS, hCS, hεS, hS⟩ := exists_abs_inv_axialForm_apply_le o ho ho' L
  obtain ⟨CC, εC, hCC, hεC, hC⟩ := exists_abs_inv_landauGram_apply_le (ι := ι) L
  set d := Fintype.card ι
  have hE : ∀ δ : ℝ, 0 < δ → 0 ≤ torusExpSum d δ := fun δ hδ ↦ torusExpSum_nonneg d hδ
  set ag := landauGradientConstant ι
  have hag : 0 ≤ ag := landauGradientConstant_nonneg
  set aK := landauBasisConstant ι
  have haK : 0 ≤ aK := landauBasisConstant_nonneg
  set aGE : ℝ := Real.exp 1 * 1 * (d * torusExpSum d (1 / 2))
  have haGE : 0 ≤ aGE := by have := hE (1 / 2) (by norm_num); positivity
  set aB : ℝ := aK * aGE * torusExpSum d (1 / 8)
  have haB : 0 ≤ aB := by have := hE (1 / 8) (by norm_num); positivity
  set r1 : ℝ := min (1 / 2) εC / 2
  have hr1 : 0 < r1 := by positivity
  set a1 : ℝ := ag * CC * torusExpSum d r1
  have ha1 : 0 ≤ a1 := by have := hE r1 hr1; positivity
  set r2 : ℝ := min r1 (1 / 8) / 2
  have hr2 : 0 < r2 := by positivity
  set a2 : ℝ := a1 * aB * torusExpSum d r2
  have ha2 : 0 ≤ a2 := by have := hE r2 hr2; positivity
  set aW : ℝ := 1 + a2
  have haW : 0 ≤ aW := by positivity
  set rW : ℝ := min 1 r2
  have hrW : 0 < rW := lt_min one_pos hr2
  set r3 : ℝ := min rW εS / 2
  have hr3 : 0 < r3 := by positivity
  set a3 : ℝ := aW * CS * (d * torusExpSum d r3)
  have ha3 : 0 ≤ a3 := by have := hE r3 hr3; positivity
  set r4 : ℝ := min r3 rW / 2
  have hr4 : 0 < r4 := by positivity
  set a4 : ℝ := a3 * aW * (d * torusExpSum d r4)
  have ha4 : 0 ≤ a4 := by have := hE r4 hr4; positivity
  set r5 : ℝ := min r1 (1 / 2) / 2
  have hr5 : 0 < r5 := by positivity
  set a5 : ℝ := a1 * ag * torusExpSum d r5
  have ha5 : 0 ≤ a5 := by have := hE r5 hr5; positivity
  refine ⟨a4 + a5, min r4 r5, by positivity, lt_min hr4 hr5, fun N _ l l' ↦ ?_⟩
  -- the factors
  have hGr := isExpLocal_gradientMatrix (ι := ι) (L := L) (N := N)
  have hEx := isExpLocal_axialExtendMatrix (ι := ι) (L := L) (N := N) (o := o)
  have hg := isExpLocal_landauGradient (ι := ι) (L := L) (N := N)
  have hK := isExpLocal_landauBasis (ι := ι) (L := L) (N := N)
  have hSi : IsExpLocal (fun a : AxialLink L N o ↦ a.1.site) (fun a : AxialLink L N o ↦ a.1.site)
      (axialForm L N o)⁻¹ CS εS := fun a b ↦ hS N a b
  have hCi : IsExpLocal (fun w : NonCentre ι L N ↦ w.1) (fun w : NonCentre ι L N ↦ w.1)
      (landauGram ι L N)⁻¹ CC εC := fun w w' ↦ hC N w w'
  -- `∂* E`
  have hGE := IsExpLocal.mul hGr.transpose hEx (Real.exp_pos 1).le zero_le_one zero_le_one
    zero_le_one (κ := d * torusExpSum d (1 / 2)) fun x ↦ by
      have := sum_exp_neg_mul_torusDist_link_le x (show (0 : ℝ) < 1 / 2 by norm_num)
      simp only [torusExpSum, id]
      convert this using 3
      norm_num
  rw [show min (1 : ℝ) 1 / 2 = 1 / 2 by norm_num] at hGE
  -- `B = Kᵀ (∂* E)`
  have hB := IsExpLocal.mul hK.transpose hGE haK haGE (by norm_num) (by norm_num)
    (κ := torusExpSum d (1 / 8)) fun w ↦ by
      have := sum_exp_neg_mul_torusDist_le w.1 (show (0 : ℝ) < 1 / 8 by norm_num)
      simp only [torusExpSum, id]
      convert this using 3
      norm_num
  rw [show min (1 / 4 : ℝ) (1 / 2) / 2 = 1 / 8 by norm_num, ← Matrix.mul_assoc] at hB
  -- `∇ C⁻¹`
  have h1 := IsExpLocal.mul hg hCi hag hCC (by norm_num) hεC.le (κ := torusExpSum d r1)
    fun l ↦ sum_exp_neg_mul_torusDist_nonCentre_le l.site hr1
  -- `∇ C⁻¹ B`
  have h2 := IsExpLocal.mul h1 hB ha1 haB hr1.le (by norm_num) (κ := torusExpSum d r2)
    fun l ↦ sum_exp_neg_mul_torusDist_nonCentre_le l.site hr2
  -- `W`
  have hW : IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun a : AxialLink L N o ↦ a.1.site) (axialToLandau ι L N o) aW rW := by
    have := IsExpLocal.sub hEx h2 zero_le_one ha2
    rw [axialToLandau, landauCoupling]
    exact this
  -- `W S⁻¹`
  have h3 := IsExpLocal.mul hW hSi haW hCS hrW.le hεS.le (κ := d * torusExpSum d r3)
    fun l ↦ sum_exp_neg_mul_torusDist_axialLink_le l.site hr3
  -- `W S⁻¹ Wᵀ`
  have h4 := IsExpLocal.mul h3 hW.transpose ha3 haW hr3.le hrW.le (κ := d * torusExpSum d r4)
    fun l ↦ sum_exp_neg_mul_torusDist_axialLink_le l.site hr4
  -- `∇ C⁻¹ ∇ᵀ`
  have h5 := IsExpLocal.mul h1 hg.transpose ha1 hag hr1.le (by norm_num) (κ := torusExpSum d r5)
    fun l ↦ sum_exp_neg_mul_torusDist_nonCentre_le l.site hr5
  have h := IsExpLocal.add h4 h5 ha4 ha5
  rw [inv_landauForm_one_eq ho ho']
  exact h l l'


/-- **Local operators applied to the Landau-gauge propagator** (CMP 95 (1.110) for `∇ G`, `Δ G`):
for every kernel `T` with entries at most `t` vanishing beyond distance `ρ` of `p i`,
`|(T 𝒜₁⁻¹)(i, l')| ≤ C e^{-δ d(p i, l')}`, uniformly in the torus size. -/
theorem exists_abs_mul_inv_landauForm_one_apply_le (L : ℕ) [NeZero L] {t ρ : ℝ} (ht : 0 ≤ t) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N] {I : Type*}
      (p : I → ι → ZMod (L * N)) (T : Matrix I (LatticeLink (ι → ZMod (L * N)) ι) ℝ),
      (∀ i l, |T i l| ≤ t) → (∀ i l, T i l ≠ 0 → torusDist (p i) l.site ≤ ρ) →
      ∀ i l', |(T * (landauForm ι L N 1)⁻¹) i l'| ≤
        C * Real.exp (-(δ * torusDist (p i) l'.site)) := by
  obtain ⟨CG, δG, hCG, hδG, hG⟩ := exists_abs_inv_landauForm_one_apply_le (ι := ι) L
  set d := Fintype.card ι
  set r : ℝ := min 1 δG / 2
  have hr : 0 < r := by positivity
  have hE := torusExpSum_nonneg d hr
  refine ⟨t * Real.exp (1 * ρ) * CG * (d * torusExpSum d r), r, by positivity, hr,
    fun N _ I p T hT hTρ i l' ↦ ?_⟩
  have hT' : IsExpLocal p (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) T
      (t * Real.exp (1 * ρ)) 1 :=
    abs_apply_le_exp_of_finiteRange p _ ht zero_le_one hT hTρ
  have hGi : IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (landauForm ι L N 1)⁻¹ CG δG :=
    fun l l' ↦ hG N l l'
  exact IsExpLocal.mul hT' hGi (by positivity) hCG zero_le_one hδG.le
    (κ := d * torusExpSum d r) (fun i ↦ sum_exp_neg_mul_torusDist_link_le (p i) hr) i l'

/-- The Landau-gauge propagator is symmetric, so local operators on the right decay as well
(CMP 95 (1.110) for `G ∇*`): `(𝒜₁⁻¹ Tᵀ)(l, i) = (T 𝒜₁⁻¹)(i, l)`. -/
theorem inv_landauForm_one_mul_transpose_apply {L N : ℕ} [NeZero L] [NeZero N] {I : Type*}
    (T : Matrix I (LatticeLink (ι → ZMod (L * N)) ι) ℝ) (l : LatticeLink (ι → ZMod (L * N)) ι)
    (i : I) : ((landauForm ι L N 1)⁻¹ * Tᵀ) l i = (T * (landauForm ι L N 1)⁻¹) i l := by
  have hs : ((landauForm ι L N 1)⁻¹)ᵀ = (landauForm ι L N 1)⁻¹ :=
    PosDef.isSymm_inv (posDef_landauForm one_pos)
  rw [← transpose_apply (T * (landauForm ι L N 1)⁻¹), transpose_mul, hs]

end PropagatorDecay

end LatticeGauge.Abelian
