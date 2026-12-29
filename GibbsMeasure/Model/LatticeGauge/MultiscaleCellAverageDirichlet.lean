/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineDirichlet

/-!
# The operator of the `1`-forms on a domain is the compression of the operator of the torus

T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395: the operator `Δ_a` is taken with Dirichlet
conditions on `Ω₀ᶜ`, `Δ_a↾Ω₀ = Ω₀ Δ_a Ω₀`, every operator in it with Dirichlet conditions on `Ω₀`
(pp. 394, 417), in particular the projection `R = R(U)` of (3.21) onto `Δ_U N(Q')` in `L²(Ω₀, 𝔤)`,
whose gauge functions vanish on `Ω₁ᶜ` (p. 394). For an average `Q'` of the cells that reads the cell
of corner `c` only on its sites and is the identity on the sites of layer `0`, on a domain
`S ⊇ Ω₁` at distance more than one from `Sᶜ`, at every background `U` at which the scalar operators
`G'` and `Q' G'² Q'*` of `S` and of the torus are invertible:

* `multiscaleLandauProjection_eq_extend_of_isUnit_of_supp`: the projection `R` of the torus is the
  zero extension of the projection of `S`;
* `torusDiffMatrix_mul_multiscaleLandauProjection_eq_of_isUnit`: `D R D*` of the torus is
  `D R D*` of `S`;
* `multiscaleOneFormOperator_eq_submatrix_univ_of_supp`: the operator of `S` is the compression to
  the `1`-forms of `S` of the operator of the torus, for line sums of `S` that are the rows of line
  sums of the torus whose other rows vanish on the `1`-forms of `S`.

These are the statements of the carrier at the axial cell sum
(`multiscaleLandauProjection_layerCellSumMatrix_eq_extend_of_isUnit`,
`multiscaleOneFormOperator_one_eq_restrict_univ`) at a general average, with the same proofs.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}

omit [DecidableEq κ] in
/-- **Zero extension identifies the kernels of an average of the cells** (the print's `N(Q')`,
T. Bałaban, CMP 99 (1985), 389, (3.21), p. 394): on a domain `S` containing the positive layers,
for an average `Q'` that reads the cell of corner `c` only on its sites, `Q'` annihilates the zero
extension of `λ` on the torus iff `Q' λ = 0` on `S`. -/
theorem averageOn_mulVec_extend_eq_zero_iff_of_supp (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) :
    averageOn univ L k Ω Q *ᵥ (fun x ↦ Function.extend Subtype.val l 0 x.1) = 0 ↔
      averageOn S L k Ω Q *ᵥ l = 0 := by
  have hread := submatrix_mulVec_eq_mulVec_extend Subtype.val_injective
    (Subtype.val : CornerIndex L k Ω S κ → (ι → ZMod n) × κ) Q l
  constructor
  · intro h
    funext c
    have hc := congrFun h ⟨c.1, c.2.1, mem_univ c.1.1⟩
    rw [averageOn_univ_mulVec] at hc
    change (averageOn S L k Ω Q *ᵥ l) c = 0
    exact (congrFun hread c).trans hc
  · intro h
    funext c
    rw [averageOn_univ_mulVec]
    by_cases hc : c.1.1 ∈ S
    · exact (congrFun hread ⟨c.1, c.2.1, hc⟩).symm.trans (congrFun h ⟨c.1, c.2.1, hc⟩)
    · change ∑ y, Q c.1 y * Function.extend Subtype.val l 0 y = 0
      apply sum_eq_zero
      intro y _
      by_cases hy : y.1 ∈ S
      · have hz : Q c.1 y = 0 := by
          by_contra hn
          exact hc ((hsupp _ _ hn) ▸ (mem_iff_layerCorner_mem_of_subset hgeom hS y.1).1 hy)
        rw [hz, zero_mul]
      · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)]
        exact mul_zero _

/-- **A gauge function of the kernel vanishes at the sites of layer `0`** (the print: the
functions of `N(Q')` vanish on `Ω₁ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 394), for an average whose
row `(x, i)` at a site `x` of layer `0` is the unit row at `(x, i)`. -/
theorem apply_eq_zero_of_averageOn_univ_mulVec_eq_zero_of_layer_zero
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl : averageOn univ L k Ω Q *ᵥ l = 0) {x : ι → ZMod n} (hx : layer k Ω x = 0) (i : κ) :
    l ⟨(x, i), mem_univ x⟩ = 0 := by
  have hc : layerCorner L k Ω x = x := by
    ext μ
    simp [layerCorner, blockCorner, hx]
  have h := congrFun hl ⟨(x, i), hc, mem_univ x⟩
  rw [averageOn_univ_mulVec] at h
  simpa [mulVec, dotProduct, hid x hx i] using h

/-- **Every gauge function of the kernel on the torus is the zero extension of one on `S`**, for an
average of the cells that reads each cell on its sites and is the identity on the layer `0`, on a
domain `S` containing the positive layers (T. Bałaban, CMP 99 (1985), 389, (3.21), p. 394). -/
theorem exists_averageOn_kernel_extension_of_supp (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl : averageOn univ L k Ω Q *ᵥ l = 0) :
    ∃ lS : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω Q *ᵥ lS = 0 ∧
      (fun x ↦ l ⟨x, mem_univ x.1⟩) = Function.extend Subtype.val lS 0 := by
  let lS : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ :=
    fun x ↦ l ⟨x.1, mem_univ x.1.1⟩
  have he : (fun x ↦ l ⟨x, mem_univ x.1⟩) = Function.extend Subtype.val lS 0 := by
    funext x
    by_cases hx : x.1 ∈ S
    · exact (Subtype.val_injective.extend_apply lS 0 ⟨x, hx⟩).symm
    · rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)]
      have hx0 : layer k Ω x.1 = 0 := by
        by_contra hn
        exact hx (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
      exact apply_eq_zero_of_averageOn_univ_mulVec_eq_zero_of_layer_zero hid l hl hx0 x.2
  refine ⟨lS, ?_, he⟩
  apply (averageOn_mulVec_extend_eq_zero_iff_of_supp hgeom hS hsupp lS).1
  have he' : (fun x ↦ Function.extend Subtype.val lS 0 x.1) = l := by
    funext x
    exact (congrFun he x.1).symm
  rw [he', hl]

/-- **The covariant Laplacian commutes with zero extension on the kernel of an average of the
cells**, under one-step separation of `Sᶜ` from `Ω₁` (T. Bałaban, CMP 99 (1985), 389, (3.21),
p. 394: `R` projects onto `Δ_U N(Q')`), at every background `U`. -/
theorem laplacianOn_extend_eq_of_averageOn_eq_zero_of_supp
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hid : ∀ x : ι → ZMod n, layer k Ω x = 0 → ∀ (i : κ) (y : (ι → ZMod n) × κ),
      Q (x, i) y = if y = (x, i) then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hl : averageOn S L k Ω Q *ᵥ l = 0) :
    Function.extend Subtype.val (laplacianOn S U *ᵥ l) 0 =
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ Function.extend Subtype.val l 0 := by
  have he := (averageOn_mulVec_extend_eq_zero_iff_of_supp hgeom hS hsupp l).2 hl
  have hz (y : ι → ZMod n) (hy : y ∉ Ω 1) :
      euclideanField (Function.extend Subtype.val l 0) y = 0 := by
    have hy0 : layer k Ω y = 0 := by
      by_contra hn
      exact hy (mem_of_le_layer hgeom.nested le_rfl (by omega))
    ext i
    exact apply_eq_zero_of_averageOn_univ_mulVec_eq_zero_of_layer_zero hid _ he hy0 i
  funext x
  by_cases hx : x.1 ∈ S
  · rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
    exact congrFun (submatrix_mulVec_eq_mulVec_extend Subtype.val_injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) l) ⟨x, hx⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)]
    have hp (μ : ι) : x.1 + Pi.single μ 1 ∉ Ω 1 := fun hy ↦
      (Nat.not_lt_of_ge (dist_add_single_le_one x.1 μ)) (hsep x.1 hx _ hy)
    have hm (μ : ι) : x.1 - Pi.single μ 1 ∉ Ω 1 := by
      intro hy
      have hd : (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
          x.1 (x.1 - Pi.single μ 1) ≤ 1 := by
        have hd := dist_add_single_le_one (x.1 - Pi.single μ 1) μ
        have he : x.1 - (Pi.single μ 1 : ι → ZMod n) + Pi.single μ 1 = x.1 :=
          sub_add_cancel _ _
        rw [he] at hd
        rw [SimpleGraph.dist_comm]
        exact hd
      exact (Nat.not_lt_of_ge hd) (hsep x.1 hx _ hy)
    have hΔ : euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        Function.extend Subtype.val l 0) x.1 = 0 := by
      change euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
          Function.extend Subtype.val l 0) x.1 = 0
      rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec]
      refine sum_eq_zero fun μ _ ↦ ?_
      rw [hz _ (fun hy ↦ hx (hS hy)), hz _ (hp μ), hz _ (hm μ), smul_zero,
        map_zero, map_zero, sub_zero, sub_zero]
    exact (congrArg (fun v : EuclideanSpace ℂ κ ↦ v x.2) hΔ).symm

/-- **The Landau projection of the torus is the zero extension of the Landau projection of `S`**
(T. Bałaban, CMP 99 (1985), 389, (3.21)–(3.25), pp. 394–395: `R` is the projection in
`L²(Ω₀, 𝔤)` onto `Δ_U N(Q')`, defined with Dirichlet conditions on `Ω₀`), for an average of the
cells that reads each cell on its sites and is the identity on the layer `0`, on a domain `S ⊇ Ω₁`
separated from `Sᶜ` by more than one step, at every background `U` at which `G'` and `Q' G'² Q'*`
of `S` and of the torus are invertible. -/
theorem multiscaleLandauProjection_eq_extend_of_isUnit_of_supp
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
    let J : Matrix
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
        Subtype.val Subtype.val
    multiscaleLandauProjection univ L k Ω U Q a =
      J * multiscaleLandauProjection S L k Ω U Q a * Jᴴ := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
  let A := {x : (ι → ZMod n) × κ // x.1 ∈ S}
  let J : Matrix T A ℂ := (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
    Subtype.val Subtype.val
  let e : T ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hJ : Jᴴ * J = 1 := by
    change ((1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
      e (Subtype.val : A → _))ᴴ *
        (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
          e (Subtype.val : A → _) = 1
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul]
    ext x y
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hJe (v : A → ℂ) : J *ᵥ v =
      fun x ↦ Function.extend Subtype.val v 0 x.1 := by
    rw [show J = (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
      Subtype.val Subtype.val from rfl,
      submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, one_mulVec]
  have hΔ (v : A → ℂ)
      (hv : averageOn S L k Ω Q *ᵥ v = 0) :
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
  have hfixS := multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S
    (fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).1 hx) hBS hKS
  have hfixT := multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hBT hKT
  apply eq_mul_mul_conjTranspose_of_isStarProjection
    (isStarProjection_multiscaleLandauProjection univ hKT)
    (isStarProjection_multiscaleLandauProjection S hKS) hJ
  intro f
  constructor
  · intro hf
    obtain ⟨l, hl, hlf⟩ := (hfixT f).1 hf
    obtain ⟨lS, hlS, he⟩ := exists_averageOn_kernel_extension_of_supp
      hgeom hS hsupp hid l hl
    have hel : J *ᵥ lS = l := by
      rw [hJe]
      funext x
      exact (congrFun he x.1).symm
    refine ⟨laplacianOn S U *ᵥ lS, (hfixS _).2 ⟨lS, hlS, rfl⟩, ?_⟩
    rw [← hΔ lS hlS, hel, hlf]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨lS, hlS, rfl⟩ := (hfixS w).1 hw
    apply (hfixT _).2
    refine ⟨J *ᵥ lS, ?_, hΔ lS hlS⟩
    rw [hJe]
    exact (averageOn_mulVec_extend_eq_zero_iff_of_supp hgeom hS hsupp lS).2 hlS

/-- **`D R D*` of the torus is `D R D*` of `S`** (T. Bałaban, CMP 99 (1985), 389, (3.26),
p. 395, the gauge-fixing term of `Δ_a↾Ω₀`), for an average of the cells that reads each cell on
its sites and is the identity on the layer `0`, on a domain `S ⊇ Ω₁` separated from `Sᶜ` by more
than one step, at every background `U` at which `G'` and `Q' G'² Q'*` of `S` and of the torus are
invertible. -/
theorem torusDiffMatrix_mul_multiscaleLandauProjection_eq_of_isUnit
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
    (torusDiffMatrix U).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω U Q a *
        ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ =
      (torusDiffMatrix U).submatrix id Subtype.val *
        multiscaleLandauProjection S L k Ω U Q a *
        ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
  let e : T ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let J : Matrix T {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
    (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix Subtype.val Subtype.val
  have hD : (torusDiffMatrix U).submatrix id (Subtype.val : T → _) * J =
      (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) := by
    change (torusDiffMatrix U).submatrix id e *
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix e Subtype.val = _
    rw [submatrix_mul_equiv, Matrix.mul_one]
  rw [multiscaleLandauProjection_eq_extend_of_isUnit_of_supp hgeom hS hsep hsupp hid U a
    hBS hBT hKS hKT]
  change _ * (J * _ * Jᴴ) * _ = _
  have hDH := congrArg Matrix.conjTranspose hD
  rw [conjTranspose_mul] at hDH
  calc
    _ = ((torusDiffMatrix U).submatrix id (Subtype.val : T → _) * J) *
        multiscaleLandauProjection S L k Ω U Q a *
        (Jᴴ * ((torusDiffMatrix U).submatrix id (Subtype.val : T → _))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD, hDH]

/-- **The operator of the `1`-forms on a domain is the compression of the operator of the torus**
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395: `Δ_a↾Ω₀ = Ω₀ Δ_a Ω₀`, every operator in
`Δ_a` with Dirichlet conditions on `Ω₀`, pp. 394, 417): on a domain `S ⊇ Ω₁` separated from `Sᶜ`
by more than one step, for an average `Q'` of the cells that reads the cell of corner `c` only on
its sites and is the identity on the sites of layer `0`, at a background `U` at which `G'` and
`Q' G'² Q'*` of `S` and of the torus are invertible, and for line sums `Q_S` that are the rows on
the bonds of the levels of `S` of line sums `Q` of the torus whose other rows vanish on the
`1`-forms of `S`: the operator of `S` is the compression of the operator of the torus to the
`1`-forms of `S`. The curl part does not see the boundary, the gauge-fixing part is
`torusDiffMatrix_mul_multiscaleLandauProjection_eq_of_isUnit`, the averaging part is compared row
by row. -/
theorem multiscaleOneFormOperator_eq_submatrix_univ_of_supp (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S)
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
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQ : QS = QT.submatrix (fun r : LevelBond S L k Ω × κ ↦
      ((⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω), r.2)) id)
    (hQT : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ, QT r p.1 = 0) :
    multiscaleOneFormOperator S L k Ω U Q QS a =
      (multiscaleOneFormOperator univ L k Ω U Q QT a).submatrix
        (fun b : BondOn S κ ↦ (⟨b.1, Or.inl (mem_univ _)⟩ : BondOn univ κ))
        (fun b : BondOn S κ ↦ (⟨b.1, Or.inl (mem_univ _)⟩ : BondOn univ κ)) := by
  subst hQ
  have hMeq : ((QT.submatrix (fun r : LevelBond S L k Ω × κ ↦
        ((⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
          LevelBond (univ : Finset (ι → ZMod n)) L k Ω), r.2)) id)ᴴ *
        diagonal (fun c : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L c.1.1.1.1 a : ℝ) : ℂ)) *
        QT.submatrix (fun r : LevelBond S L k Ω × κ ↦
          ((⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
            LevelBond (univ : Finset (ι → ZMod n)) L k Ω), r.2)) id).submatrix
          (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _) =
      (QTᴴ * diagonal (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L c.1.1.1.1 a : ℝ) : ℂ)) * QT).submatrix
          (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _) := by
    ext p q
    rw [submatrix_apply, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, submatrix_apply, id_eq]
    refine Fintype.sum_of_injective (fun r : LevelBond S L k Ω × κ ↦
      ((⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω), r.2)) (fun r r' h ↦ ?_) _ _
      (fun r hr ↦ ?_) (fun r ↦ rfl)
    · have h1 := congrArg (fun z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦ z.1.1) h
      have h2 := congrArg (fun z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦ z.2) h
      exact Prod.ext (Subtype.ext h1) h2
    · have hn : ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 :=
        fun hb ↦ hr ⟨(⟨r.1.1, hb⟩, r.2), rfl⟩
      rw [hQT r hn q, mul_zero]
  unfold multiscaleOneFormOperator
  rw [torusDiffMatrix_mul_multiscaleLandauProjection_eq_of_isUnit hgeom hS hsep hsupp hid U a hBS
    hBT hKS hKT]
  simp only [submatrix_add]
  exact congrArg (fun Z ↦ _ + Z) hMeq

end LatticeGauge.Multiscale
