/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageDirichlet

/-!
# The gauge complement on a domain with Dirichlet conditions and the part `E`

T. Bałaban, CMP 99 (1985), 389. The operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420,
`⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩` ((3.119), p. 419), and the operator
`Δ_a = Δ + D R D* + Q* a Q` of (3.26), p. 395, are taken on a domain `Ω₀` with Dirichlet conditions
on `Ω₀ᶜ`, every operator in them with Dirichlet conditions on `Ω₀` (pp. 394, 395, 417). With
`T_S = multiscaleOneFormOperator S` (the compression of `½ Cᴴ C + D R Dᴴ + Qᴴ W Q` to the
`1`-forms of `S`, `½ Cᴴ C` the print's `D*D`) and a matrix `H` on the links in the place of `Δ`:

* `multiscaleLandauGauge_univ_eq_mul_of_isUnit_of_supp`: the Landau gauge function `G' R D*` of
  the torus is the zero extension of that of `S`;
* `torusDiffMatrix_mul_multiscaleLandauGauge_eq_of_isUnit`: `D G' R D*` of the torus is
  `D G' R D*` of `S`;
* `multiscaleOneFormOperator_add_submatrix_sub_eq`: `Δ_a↾Ω₀ = T_S + Δ'↾S`, `Δ' = H - ½ Cᴴ C`
  ((3.10), p. 392), an identity of the terms;
* `multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit`: `G⁻¹↾Ω₀`, its `Δ_π`
  built from the gauge function of `S`, is `T_S + E↾S`, `E = (1 - D 𝖵)ᴴ H (1 - D 𝖵) - ½ Cᴴ C` on
  the torus, `𝖵 = G' R D*` of the torus: `E = Δ' - Δ'_π` with `Δ'_π = Δ - Δ_π`, the form of
  (3.120), p. 419.

The first, second and fourth hold for an average `Q'` of the cells that reads the cell of corner
`c` only on its sites and is the identity on the sites of layer `0`, on a domain `S ⊇ Ω₁` at
distance more than one from `Sᶜ`, at every background at which `G'` and `Q' G'² Q'*` of `S` and of
the torus are invertible. Every identity holds for every matrix `H`; the print's `E` is the one at
`H` the Hessian matrix of the action at the background.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}

/-- **The Landau gauge function of the torus is the zero extension of the Landau gauge function of
`S`** (T. Bałaban, CMP 99 (1985), 389, (3.21)–(3.25), pp. 394–395: `λ = G' R D* A` is the
function of `N(Q')` with `Δ_U λ = R D* A`, every operator with Dirichlet conditions on `Ω₀`, and the
functions of `N(Q')` vanish on `Ω₁ᶜ`, p. 394), for an average of the cells that reads each cell on
its sites and is the identity on the layer `0`, on a domain `S ⊇ Ω₁` separated from `Sᶜ` by more
than one step, at every background `U` at which `G'` and `Q' G'² Q'*` of `S` and of the torus are
invertible: `𝖵_univ = J 𝖵_S`, `J` the zero extension of the fields of `S`. -/
theorem multiscaleLandauGauge_univ_eq_mul_of_isUnit_of_supp
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    (hBS : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hBT : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hKS : IsUnit (cornerGreenSq S L k Ω U Q a)) (hKT : IsUnit (cornerGreenSq univ L k Ω U Q a)) :
    multiscaleLandauGauge univ L k Ω U Q a =
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q a := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
  let A := {x : (ι → ZMod n) × κ // x.1 ∈ S}
  let e : T ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let J : Matrix T A ℂ := (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
    Subtype.val Subtype.val
  have hJe (v : A → ℂ) : J *ᵥ v = fun x ↦ Function.extend Subtype.val v 0 x.1 := by
    rw [show J = (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
      Subtype.val Subtype.val from rfl,
      submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, one_mulVec]
  have hΔ (v : A → ℂ) (hv : averageOn S L k Ω Q *ᵥ v = 0) :
      laplacianOn univ U *ᵥ (J *ᵥ v) = J *ᵥ (laplacianOn S U *ᵥ v) := by
    rw [hJe, hJe]
    have he : Function.extend (Subtype.val : T → _) (fun x : T ↦
        Function.extend (Subtype.val : A → _) v 0 x.1) 0 =
          Function.extend (Subtype.val : A → _) v 0 := by
      funext x
      exact Subtype.val_injective.extend_apply _ _ ⟨x, mem_univ x.1⟩
    rw [laplacianOn, submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, he]
    have hd := laplacianOn_extend_eq_of_averageOn_eq_zero_of_supp
      hgeom hS hsep hsupp hid U v hv
    exact congrArg (fun f ↦ fun x : T ↦ f x.1) hd.symm
  have hD : (torusDiffMatrix U).submatrix id (Subtype.val : T → _) * J =
      (torusDiffMatrix U).submatrix id (Subtype.val : A → _) := by
    change (torusDiffMatrix U).submatrix id e *
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix e Subtype.val = _
    rw [submatrix_mul_equiv, Matrix.mul_one]
  have hDH : Jᴴ * ((torusDiffMatrix U).submatrix id (Subtype.val : T → _))ᴴ =
      ((torusDiffMatrix U).submatrix id (Subtype.val : A → _))ᴴ := by
    rw [← conjTranspose_mul, hD]
  have hS' : ∀ x ∈ S, layerCorner L k Ω x ∈ S :=
    fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).1 hx
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  obtain ⟨hl, hlap⟩ := multiscaleLandauGauge_mulVec_spec hgeom hsupp S hS' hBS hKS v
  change multiscaleLandauGauge univ L k Ω U Q a *ᵥ v =
    (J * multiscaleLandauGauge S L k Ω U Q a) *ᵥ v
  rw [← mulVec_mulVec]
  symm
  refine eq_multiscaleLandauGauge_mulVec hgeom hsupp univ (fun _ _ ↦ mem_univ _) hBT ?_ ?_
  · rw [hJe]
    exact (averageOn_mulVec_extend_eq_zero_iff_of_supp hgeom hS hsupp _).2 hl
  · rw [hΔ _ hl, hlap, multiscaleLandauProjection_eq_extend_of_isUnit_of_supp hgeom hS hsep hsupp
      hid U a hBS hBT hKS hKT]
    change J *ᵥ _ = (J * multiscaleLandauProjection S L k Ω U Q a * Jᴴ) *ᵥ _
    rw [← hDH]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **`D G' R D*` of the torus is `D G' R D*` of `S`** (T. Bałaban, CMP 99 (1985), 389, (3.119),
p. 419: the gauge part `D G' R D* A` of a field, every operator with Dirichlet conditions on `Ω₀`,
p. 417), for an average of the cells that reads each cell on its sites and is the identity on the
layer `0`, on a domain `S ⊇ Ω₁` separated from `Sᶜ` by more than one step, at every background `U`
at which `G'` and `Q' G'² Q'*` of `S` and of the torus are invertible: the product of the covariant
differences with the Landau gauge function is the same matrix on all links. -/
theorem torusDiffMatrix_mul_multiscaleLandauGauge_eq_of_isUnit
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    (hBS : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hBT : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hKS : IsUnit (cornerGreenSq S L k Ω U Q a)) (hKT : IsUnit (cornerGreenSq univ L k Ω U Q a)) :
    (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) * multiscaleLandauGauge univ L k Ω U Q a =
      (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q a := by
  let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hD : (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) *
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) =
      (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) := by
    change (torusDiffMatrix U).submatrix id e *
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix e Subtype.val = _
    rw [submatrix_mul_equiv, Matrix.mul_one]
  rw [multiscaleLandauGauge_univ_eq_mul_of_isUnit_of_supp hgeom hS hsep hsupp hid U a hBS hBT hKS
    hKT, ← Matrix.mul_assoc, hD]

/-- **The print's `Δ_a↾Ω₀` with a matrix `H` in the place of the Hessian is `T_S + Δ'↾S`**
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395: `Δ_a = Δ + D R D* + Q* a Q`, the full
Hessian `Δ`, with Dirichlet conditions on `Ω₀ᶜ`; `Δ = D*D + Δ'`, (3.10), p. 392; `D*D = ½ Cᴴ C` in
the normalisation of `multiscaleOneFormOperator`): the compression to the `1`-forms of `S` of
`H + D R Dᴴ + Qᴴ W Q`, with the projection and the line sums of `S`, is `T_S` plus the compression
of `H - ½ Cᴴ C`, for every matrix `H`. An identity of the terms: the part of `Δ_a↾Ω₀` beyond `T_S`
is the compression of `Δ'`. -/
theorem multiscaleOneFormOperator_add_submatrix_sub_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    (H + (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q a *
        ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
      QSᴴ * diagonal (fun b : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * QS).submatrix
      (Subtype.val : BondOn S κ → _) Subtype.val =
    multiscaleOneFormOperator S L k Ω U Q QS a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val := by
  unfold multiscaleOneFormOperator
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  ring

/-- **The print's `G⁻¹↾Ω₀`, its `Δ_π` built on the gauge function of `S`, is `T_S + E↾S` for the
part `E` built on the torus** (T. Bałaban, CMP 99 (1985), 389: `G⁻¹ = Δ_π + D R D* + Q* a Q`,
(3.122), p. 420; `⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩`, (3.119), p. 419; every
operator with Dirichlet conditions on `Ω₀ᶜ`, p. 417, as `Δ_a↾Ω₀` of (3.26)–(3.27), p. 395), for a
matrix `H` in the place of the Hessian `Δ`, for an average of the cells that reads each cell on its
sites and is the identity on the layer `0`, on a domain `S ⊇ Ω₁` separated from `Sᶜ` by more than
one step, at every background `U` at which `G'` and `Q' G'² Q'*` of `S` and of the torus are
invertible: the compression to the `1`-forms of `S` of
`(1 - D 𝖵_S)ᴴ H (1 - D 𝖵_S) + D R_S Dᴴ + Q_Sᴴ W Q_S` is `T_S` plus the compression of
`E = (1 - D 𝖵)ᴴ H (1 - D 𝖵) - ½ Cᴴ C`, `𝖵` the Landau gauge function of the torus. At `H` the
Hessian of the action, `E` is the print's `Δ' - Δ'_π` with `Δ'_π = Δ - Δ_π` ((3.10), p. 392;
(3.120), p. 419); that `Δ'_π` is the current form of (3.120) is the print's (3.117) and is not
stated here. -/
theorem multiscaleOneFormOperator_add_submatrix_gaugeComplement_eq_of_isUnit
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {a : ℝ}
    (hBS : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hBT : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hKS : IsUnit (cornerGreenSq S L k Ω U Q a)) (hKT : IsUnit (cornerGreenSq univ L k Ω U Q a))
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    ((1 - (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q a)ᴴ * H *
      (1 - (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q a) +
      (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q a *
        ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
      QSᴴ * diagonal (fun b : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * QS).submatrix
      (Subtype.val : BondOn S κ → _) Subtype.val =
    multiscaleOneFormOperator S L k Ω U Q QS a +
      ((1 - (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          multiscaleLandauGauge univ L k Ω U Q a)ᴴ * H *
        (1 - (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          multiscaleLandauGauge univ L k Ω U Q a) -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val := by
  rw [torusDiffMatrix_mul_multiscaleLandauGauge_eq_of_isUnit hgeom hS hsep hsupp hid U a hBS hBT
    hKS hKT]
  unfold multiscaleOneFormOperator
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  ring

end LatticeGauge.Multiscale
