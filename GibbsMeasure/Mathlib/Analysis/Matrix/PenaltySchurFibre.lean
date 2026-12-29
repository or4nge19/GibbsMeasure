/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Kronecker
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur

/-!
# The penalty Schur complement on an abstract fibre

Fields on a finite index set `ι` with values in a finite-dimensional inner-product space `g` over
`𝕜 = ℝ` or `ℂ` (a Lie algebra with an invariant inner product among them) form
`PiLp 2 (fun _ : ι ↦ g)`, `‖f‖² = ∑ᵢ ‖f i‖²`. An orthonormal basis `B : OrthonormalBasis s 𝕜 g`
identifies them isometrically with `EuclideanSpace 𝕜 (ι × s)` through the orthonormal basis
`(Pi.orthonormalBasis fun _ ↦ B).reindex (Equiv.sigmaEquivProd ι s)` (no new definition), whose
coordinates are `(i, a) ↦ B.repr (f i) a` (`Pi.orthonormalBasis_reindex_sigmaEquivProd_repr`). A
scalar kernel `K : Matrix κ ι 𝕜` acts on the fields by `K ⊗ id_g`, `c ↦ ∑ᵢ K c i • f i`. With
`⟨u, w⟩ = star u ⬝ᵥ w`:

* `Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul`: **`K ⊗ id_g` is `K ⊗ₖ 1_s` in the
  coordinates** (by `Matrix.kronecker_one_mulVec_apply`);
* `Matrix.norm_toLp_sum_smul_sq_le`: **the fibre keeps the contraction**, basis-free — if
  `‖K x‖² ≤ c ‖x‖²` for the scalar fields, then `‖(K ⊗ id_g) f‖² ≤ c ‖f‖²` for every
  finite-dimensional fibre;
* `Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_conj` transports the harmonic
  coercivity bound through linear isometric equivalences: for `b,μ>0`, `c≥0`, a `μ`-accretive
  abstract fine linear operator and a coordinate average with squared-norm bound `c`, the
  transported coarse operator satisfies `(b⁻¹+cμ⁻¹)⁻¹‖v‖²≤Re⟪v,Dv⟫`.
* `Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one`: **the
  coercivity on the abstract fibre** — the case of the fibre coordinates and `Q = K ⊗ₖ 1_s`;
* `Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one_fin_two`: the
  witness with the fibre `𝕜²`, the pair average `½ (1, 1)` and `A = μ`, constant `(b⁻¹ + μ⁻¹/2)⁻¹`.
-/

@[expose] public section

noncomputable section

open Finset RCLike
open scoped Kronecker InnerProductSpace Matrix

variable {𝕜 g s : Type*} [RCLike 𝕜] [NormedAddCommGroup g] [InnerProductSpace 𝕜 g] [Fintype s]
  {ι κ : Type*}

/-- **The fibre coordinates**: in the orthonormal basis
`(Pi.orthonormalBasis fun _ ↦ B).reindex (Equiv.sigmaEquivProd ι s)` of `PiLp 2 (fun _ : ι ↦ g)`,
the coordinate of `f` at `(i, a)` is `B.repr (f i) a`. -/
theorem Pi.orthonormalBasis_reindex_sigmaEquivProd_repr [Fintype ι] (B : OrthonormalBasis s 𝕜 g)
    (f : PiLp 2 (fun _ : ι ↦ g)) (i : ι) (a : s) :
    ((Pi.orthonormalBasis fun _ : ι ↦ B).reindex (Equiv.sigmaEquivProd ι s)).repr f (i, a) =
      B.repr (f i) a := by
  exact (OrthonormalBasis.repr_reindex _ _ _ _).trans
    (Pi.orthonormalBasis_repr (fun _ : ι ↦ B) (WithLp.ofLp f) ⟨i, a⟩)

/-- **`K ⊗ id_g` is `K ⊗ₖ 1_s` in the fibre coordinates**: the coordinates of the field
`c ↦ ∑ᵢ K c i • f i` are `K ⊗ₖ 1` applied to the coordinates of `f`. -/
theorem Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul [Fintype ι] [Fintype κ]
    [DecidableEq s] (B : OrthonormalBasis s 𝕜 g) (K : Matrix κ ι 𝕜) (f : PiLp 2 (fun _ : ι ↦ g)) :
    ((Pi.orthonormalBasis fun _ : κ ↦ B).reindex (Equiv.sigmaEquivProd κ s)).repr
        (WithLp.toLp 2 fun c ↦ ∑ i, K c i • f i) =
      WithLp.toLp 2 ((K ⊗ₖ (1 : Matrix s s 𝕜)) *ᵥ WithLp.ofLp
        (((Pi.orthonormalBasis fun _ : ι ↦ B).reindex (Equiv.sigmaEquivProd ι s)).repr f)) := by
  ext ⟨c, a⟩
  rw [Pi.orthonormalBasis_reindex_sigmaEquivProd_repr]
  simp only [Matrix.kronecker_one_mulVec_apply, Pi.orthonormalBasis_reindex_sigmaEquivProd_repr]
  simp only [OrthonormalBasis.repr_apply_apply, inner_sum, inner_smul_right, Matrix.mulVec,
    dotProduct]

namespace Matrix

/-- **The fibre keeps the contraction**: if `‖K x‖² ≤ c ‖x‖²` for the scalar fields, then
`‖(K ⊗ id_g) f‖² ≤ c ‖f‖²` for the fields with values in every finite-dimensional
inner-product space `g`. -/
theorem norm_toLp_sum_smul_sq_le [FiniteDimensional 𝕜 g] [Fintype ι] [Fintype κ]
    {K : Matrix κ ι 𝕜} {c : ℝ}
    (hK : ∀ x, re (star (K *ᵥ x) ⬝ᵥ (K *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (f : PiLp 2 (fun _ : ι ↦ g)) :
    ‖(WithLp.toLp 2 fun c' ↦ ∑ i, K c' i • f i : PiLp 2 (fun _ : κ ↦ g))‖ ^ 2 ≤ c * ‖f‖ ^ 2 := by
  have hB := Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul (stdOrthonormalBasis 𝕜 g)
    K f
  have hy := re_star_dotProduct_kronecker_one_mulVec_le hK (WithLp.ofLp
    (((Pi.orthonormalBasis fun _ : ι ↦ stdOrthonormalBasis 𝕜 g).reindex
      (Equiv.sigmaEquivProd ι _)).repr f))
  rw [← LinearIsometryEquiv.norm_map ((Pi.orthonormalBasis fun _ : κ ↦
      stdOrthonormalBasis 𝕜 g).reindex (Equiv.sigmaEquivProd κ _)).repr, hB,
    ← LinearIsometryEquiv.norm_map ((Pi.orthonormalBasis fun _ : ι ↦
      stdOrthonormalBasis 𝕜 g).reindex (Equiv.sigmaEquivProd ι _)).repr f,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← re_star_dotProduct_self,
    ← re_star_dotProduct_self]
  exact hy

/-- **The penalty Schur complement in isometric coordinates**: for linear isometries
`eE : E ≃ₗᵢ EuclideanSpace 𝕜 ι'`, `eF : F ≃ₗᵢ EuclideanSpace 𝕜 κ'`, a fine operator `A` on `E` with
`μ ‖x‖² ≤ Re ⟪x, A x⟫`, `μ > 0`, an average with `‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and `b > 0`, the
coarse operator `D = penaltySchur A_e Q b` of the matrix `A_e` of `eE A eE⁻¹` has
`(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟪v, eF⁻¹ D eF v⟫` for every `v : F`. -/
theorem inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_conj {E F ι' κ' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
    (eE : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι') (eF : F ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 κ') {A : E →ₗ[𝕜] E}
    {Q : Matrix κ' ι' 𝕜} {b μ c : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hA : ∀ x, μ * ‖x‖ ^ 2 ≤ re ⟪x, A x⟫_𝕜)
    (hQ : ∀ x, re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * re (star x ⬝ᵥ x)) (v : F) :
    (b⁻¹ + c * μ⁻¹)⁻¹ * ‖v‖ ^ 2 ≤
      re ⟪v, eF.symm (toEuclideanLin (penaltySchur
        (toEuclideanLin.symm (eE.toLinearEquiv.conj A)) Q b) (eF v))⟫_𝕜 := by
  set M := toEuclideanLin.symm (eE.toLinearEquiv.conj A) with hMdef
  have hM : toEuclideanLin M = eE.toLinearEquiv.conj A := LinearEquiv.apply_symm_apply _ _
  have hAM : ∀ z, μ * re (star z ⬝ᵥ z) ≤ re (star z ⬝ᵥ (M *ᵥ z)) := by
    intro z
    have h1 : WithLp.toLp 2 (M *ᵥ z) = eE (A (eE.symm (WithLp.toLp 2 z))) := by
      calc WithLp.toLp 2 (M *ᵥ z) = toEuclideanLin M (WithLp.toLp 2 z) :=
            (toLpLin_apply 2 2 M (WithLp.toLp 2 z)).symm
        _ = eE.toLinearEquiv.conj A (WithLp.toLp 2 z) := by rw [hM]
        _ = eE (A (eE.symm (WithLp.toLp 2 z))) := LinearEquiv.conj_apply_apply _ _ _
    have h2 : re (star z ⬝ᵥ (M *ᵥ z)) =
        re ⟪eE.symm (WithLp.toLp 2 z), A (eE.symm (WithLp.toLp 2 z))⟫_𝕜 := by
      rw [← LinearIsometryEquiv.inner_map_map eE, LinearIsometryEquiv.apply_symm_apply, ← h1,
        EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    have h3 : ‖eE.symm (WithLp.toLp 2 z)‖ ^ 2 = re (star z ⬝ᵥ z) := by
      simp only [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2, re_star_dotProduct_self]
    rw [h2, ← h3]
    exact hA _
  have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ hc hAM hQ
    (WithLp.ofLp (eF v))
  have hv : ‖v‖ ^ 2 = re (star (WithLp.ofLp (eF v)) ⬝ᵥ WithLp.ofLp (eF v)) := by
    rw [← LinearIsometryEquiv.norm_map eF v, PiLp.norm_sq_eq_of_L2, re_star_dotProduct_self]
  have hD : re ⟪v, eF.symm (toEuclideanLin (penaltySchur M Q b) (eF v))⟫_𝕜 =
      re (star (WithLp.ofLp (eF v)) ⬝ᵥ (penaltySchur M Q b *ᵥ WithLp.ofLp (eF v))) := by
    rw [← LinearIsometryEquiv.inner_map_map eF, LinearIsometryEquiv.apply_symm_apply,
      toLpLin_apply 2 2, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm]
  rw [hv, hD]
  exact H

/-- **Coercivity on the abstract fibre**: for an orthonormal basis `B`
of `g`, a fine operator `A` on the fields `PiLp 2 (fun _ : ι ↦ g)` with `μ ‖f‖² ≤ Re ⟪f, A f⟫`,
`μ > 0`, a scalar kernel with `‖K x‖² ≤ c ‖x‖²`, `c ≥ 0`, and `b > 0`, the coarse operator
`penaltySchur A_B (K ⊗ₖ 1_s) b` of the matrix `A_B` of `A` in the fibre coordinates, read back on
the fields `PiLp 2 (fun _ : κ ↦ g)`, has `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟪v, D v⟫`; `K ⊗ₖ 1_s` is
`K ⊗ id_g` (`Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul`). -/
theorem inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq s] (B : OrthonormalBasis s 𝕜 g)
    {A : PiLp 2 (fun _ : ι ↦ g) →ₗ[𝕜] PiLp 2 (fun _ : ι ↦ g)} {K : Matrix κ ι 𝕜} {b μ c : ℝ}
    (hb : 0 < b) (hμ : 0 < μ) (hc : 0 ≤ c) (hA : ∀ f, μ * ‖f‖ ^ 2 ≤ re ⟪f, A f⟫_𝕜)
    (hK : ∀ x, re (star (K *ᵥ x) ⬝ᵥ (K *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (v : PiLp 2 (fun _ : κ ↦ g)) :
    (b⁻¹ + c * μ⁻¹)⁻¹ * ‖v‖ ^ 2 ≤
      re ⟪v, ((Pi.orthonormalBasis fun _ : κ ↦ B).reindex (Equiv.sigmaEquivProd κ s)).repr.symm
        (toEuclideanLin (penaltySchur (toEuclideanLin.symm
          (((Pi.orthonormalBasis fun _ : ι ↦ B).reindex
            (Equiv.sigmaEquivProd ι s)).repr.toLinearEquiv.conj A)) (K ⊗ₖ (1 : Matrix s s 𝕜)) b)
          (((Pi.orthonormalBasis fun _ : κ ↦ B).reindex (Equiv.sigmaEquivProd κ s)).repr v))⟫_𝕜 :=
  inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_conj _ _ hb hμ hc hA
    (re_star_dotProduct_kronecker_one_mulVec_le hK) v

/-- **Witness** with the two-dimensional fibre `𝕜²` (`B` its standard basis), two fine sites and
one coarse site, the pair average `K = ½ (1, 1)` (`K Kᴴ = ½`) and `A = μ`: the coercivity constant
on the abstract fibre is `(b⁻¹ + μ⁻¹ / 2)⁻¹`. -/
theorem inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one_fin_two {b μ : ℝ}
    (hb : 0 < b) (hμ : 0 < μ) (v : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace 𝕜 (Fin 2))) :
    (b⁻¹ + 2⁻¹ * μ⁻¹)⁻¹ * ‖v‖ ^ 2 ≤
      re ⟪v, ((Pi.orthonormalBasis fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) 𝕜).reindex
          (Equiv.sigmaEquivProd (Fin 1) (Fin 2))).repr.symm
        (toEuclideanLin (penaltySchur (toEuclideanLin.symm
          (((Pi.orthonormalBasis fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) 𝕜).reindex
            (Equiv.sigmaEquivProd (Fin 2) (Fin 2))).repr.toLinearEquiv.conj
              ((μ : 𝕜) • LinearMap.id)))
          (((((1 / 2 : ℝ)) : 𝕜) • (!![1, 1] : Matrix (Fin 1) (Fin 2) 𝕜)) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) 𝕜)) b)
          (((Pi.orthonormalBasis fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) 𝕜).reindex
            (Equiv.sigmaEquivProd (Fin 1) (Fin 2))).repr v))⟫_𝕜 := by
  have hJ : (!![1, 1] : Matrix (Fin 1) (Fin 2) 𝕜) * (!![1, 1] : Matrix (Fin 1) (Fin 2) 𝕜)ᴴ =
      (2 : 𝕜) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply]
  have hK : ((((1 / 2 : ℝ)) : 𝕜) • (!![1, 1] : Matrix (Fin 1) (Fin 2) 𝕜)) *
      ((((1 / 2 : ℝ)) : 𝕜) • (!![1, 1] : Matrix (Fin 1) (Fin 2) 𝕜))ᴴ = (((2⁻¹ : ℝ)) : 𝕜) • 1 := by
    rw [conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, hJ,
      smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one _ hb hμ
    (by norm_num) (fun f ↦ ?_) (re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq
      (by norm_num) hK) v
  rw [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, re_ofReal_mul,
    inner_self_eq_norm_sq (𝕜 := 𝕜)]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Pi.orthonormalBasis_reindex_sigmaEquivProd_repr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pi.orthonormalBasis_reindex_sigmaEquivProd_repr

/-- info:
'Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pi.orthonormalBasis_reindex_sigmaEquivProd_repr_sum_smul

/-- info:
'Matrix.norm_toLp_sum_smul_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_toLp_sum_smul_sq_le

/-- info:
'Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_conj' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_conj

/-- info:
'Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one

/-- info:
'Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_norm_sq_le_re_inner_penaltySchur_kronecker_one_fin_two
