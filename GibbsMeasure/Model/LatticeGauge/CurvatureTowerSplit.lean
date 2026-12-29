/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerRegulated
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryComparison
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.EquivariantSplit
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgMul

/-!
# The gauge-fixed form at the constant curvature backgrounds splits along the centraliser

The links of `U_s = curvatureBackground L N K t₀ θ c s` and of its averaged fields lie in the
one-parameter group `g_φ = exp (i φ t₀)`, so the constant gauge transformations `g_φ` fix `U_s`.
Every linear object of the regulated identity at `U_s` is therefore equivariant under the
colourwise conjugation `Ad(g_φ)`, which is orthogonal in a basis `b` of `selfAdjoint A`
orthonormal for the trace `τ` (`selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self`):

* `toMatrix_compLeft`: a colourwise map has the matrix `1 ⊗ M` in the coordinates `(p, a)`
  (`levelBasis` on the links, `levelSiteBasis` on the gauge functions);
* `gaugeDirection_compLeft_unitaryConjLinear`, `towerGaugeAverage_compLeft_unitaryConjLinear`,
  `exists_towerBlockSumAverage_compLeft_unitaryConjLinear`,
  `towerLagrangian_comp_compLeft_unitaryConjLinear`: the gauge directions `D(U)`, the average of
  gauge functions `Q'_i(U)`, the block-sum average `Q^B_i(U)` and the Lagrangian commute with
  `Ad(g)` for every unitary `g` commuting with the links of the background (of every level, for
  `Q'`);
* `of_repr_gaugeDirection_mul_one_kronecker`, `toMatrix_towerGaugeAverage_mul_one_kronecker`,
  `exists_toMatrix_towerBlockSumAverage_mul_one_kronecker`, `towerHessianMatrix_mul_one_kronecker`:
  **their matrices commute with `1 ⊗ M_g`** (for the Hessian, through the invariance of the second
  derivative, `fderiv_fderiv_apply_map_eq_of_comp_eq`);
* `forall_one_kronecker_mulVec_eq_iff`: the fixed coordinates are the fields with values in the
  centraliser of `exp (i ℝ t₀)`;
* `exists_forall_le_gaugeFixed_curvatureBackground_of_centraliser`: **the gauge-fixed form at
  `U_s` splits along the centraliser**: with the equivariant Landau projection `R`
  (`Matrix.exists_projection_laplacian_commute`), the gauge-fixed bound with constant `K'` holds
  for every field once it holds for the centraliser-valued fields and for the fields
  `τ`-orthogonal to the centraliser (`Matrix.forall_le_gaugeFixed_of_fix_of_perp`).

**On the centraliser** (`Commute t₀ (Y l)`, `forall_commute_expUnitary_smul_iff`) `Ad(U_s)` acts
trivially and the linear objects are those of the flat background:

* `exists_towerBlockSumAverage_curvatureBackground_eq_one` (C1): `Q^B_i(U_s) Y = Q^B_i(1) Y` at
  every level, from the factorisation of the nonlinear block average of a centraliser-valued
  twist, `M(exp (i Y) V) = M(exp (i Y)) M(V)` (`blockAverage_twistField_eq_mul`, with
  `Unitary.argSelfAdjoint_mul_of_commute`), so the one-step coordinates agree on the lines `t Y`
  (`stepCoord_eq_one_of_commute`, `stepAverageDeriv_eq_one_of_commute`,
  `stepBlockSumAverage_eq_one_of_commute`);
* `towerGaugeAverage_curvatureBackground_eq_one` (C2), `gaugeDirection_curvatureBackground_eq_one`
  (C3): `Q'_i(U_s) ω = Q'_i(1) ω` and `D(U_s) ω = D(1) ω` for centraliser-valued `ω`.

The Hessian is not flat on the centraliser: its plaquettes carry the phases `exp (i F_p t₀)`. The
fields orthogonal to the centraliser carry the charged root spaces of `t₀`, on which `U_s` acts
as a constant `U(1)` magnetic field.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LatticeGauge

/-! ### Colourwise maps in coordinates -/

section Colour

variable {A κ P : Type*} [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [Fintype P]
  [DecidableEq P]

/-- **A colourwise map has the matrix `1 ⊗ M`** in the coordinates `(p, a)` of the fields on `P`
(`levelBasis` for `P` the links of a level), `M` the matrix of the map on `selfAdjoint A`. -/
theorem toMatrix_compLeft (b : Module.Basis κ ℝ (selfAdjoint A))
    (f : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :
    LinearMap.toMatrix ((Pi.basis fun _ : P ↦ b).reindex (Equiv.sigmaEquivProd P κ))
        ((Pi.basis fun _ : P ↦ b).reindex (Equiv.sigmaEquivProd P κ)) (f.compLeft P) =
      (1 : Matrix P P ℝ) ⊗ₖ LinearMap.toMatrix b b f := by
  ext ⟨p, a⟩ ⟨p', a'⟩
  rw [LinearMap.toMatrix_apply, kroneckerMap_apply, LinearMap.toMatrix_apply]
  simp only [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Pi.basis_apply,
    Pi.basis_repr, LinearMap.compLeft_apply, Equiv.sigmaEquivProd_symm_apply,
    Function.comp_apply]
  by_cases h : p = p'
  · subst h
    simp
  · simp [h]

omit [Fintype κ] [DecidableEq κ] in
/-- `1 ⊗ M` is orthogonal with `M`. -/
theorem transpose_one_kronecker_mul_self {M : Matrix κ κ ℝ} [Fintype κ] [DecidableEq κ]
    (hM : Mᵀ * M = 1) : ((1 : Matrix P P ℝ) ⊗ₖ M)ᵀ * ((1 : Matrix P P ℝ) ⊗ₖ M) = 1 := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, Matrix.one_mul, hM,
    one_kronecker_one]

omit [DecidableEq κ] in
/-- `1 ⊗ M` acts on each `p` by `M`. -/
theorem one_kronecker_mulVec_apply (M : Matrix κ κ ℝ) (x : P × κ → ℝ) (p : P) (a : κ) :
    ((1 : Matrix P P ℝ) ⊗ₖ M *ᵥ x) (p, a) = (M *ᵥ fun a' ↦ x (p, a')) a := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Colour

/-! ### Equivariance under the constant gauge transformations fixing the background -/

section Equivariant

variable {ι A : Type*} [CStarAlgebra A]

open selfAdjoint

omit [CStarAlgebra A] in
theorem gaugeTransform_const_of_commute {X G : Type*} [Group G] {src tgt : ι → X} {g : G}
    {W : ι → G} (hg : ∀ l, Commute g (W l)) : gaugeTransform src tgt (fun _ ↦ g) W = W := by
  funext l
  rw [gaugeTransform_apply, (hg l).eq, mul_inv_cancel_right]

/-- **The gauge directions commute with `Ad(g)`** for `g` commuting with the links. -/
theorem gaugeDirection_compLeft_unitaryConjLinear {X : Type*} [AddGroup X] (e : ι → X)
    {W : LatticeLink X ι → unitary A} {g : unitary A} (hg : ∀ l, Commute (g : A) (W l))
    (ω : X → selfAdjoint A) :
    gaugeDirection e W ((unitaryConjLinear g).compLeft X ω) =
      (unitaryConjLinear g).compLeft _ (gaugeDirection e W ω) := by
  funext l
  ext
  simp only [LinearMap.compLeft_apply, Function.comp_apply, coe_gaugeDirection_apply,
    coe_unitaryConjLinear_apply]
  have h₁ : (W l : A) * g = g * W l := (hg l).eq.symm
  have h₂ : star (g : A) * star (W l : A) = star (W l : A) * star (g : A) := by
    rw [← star_mul, ← star_mul, h₁]
  calc (g : A) * ω l.site * star (g : A) -
        (W l : A) * ((g : A) * ω (l.target e) * star (g : A)) * star (W l : A) =
      (g : A) * ω l.site * star (g : A) -
        ((W l : A) * g) * ω (l.target e) * (star (g : A) * star (W l : A)) := by noncomm_ring
    _ = (g : A) * ((ω l.site : A) - (W l : A) * ω (l.target e) * star (W l : A)) *
        star (g : A) := by rw [h₁, h₂]; noncomm_ring

theorem commute_unitary_of_commute_coe {g h : unitary A} (hgh : Commute (g : A) (h : A)) :
    Commute g h :=
  Subtype.ext (by simpa only [Submonoid.coe_mul] using hgh.eq)

/-- `Ad(u⁻¹)` undoes `Ad(u)`: `Ad(g)⁻¹ ∘ Ad(g) = 1` on the links. -/
theorem frameConjInv_const_compLeft {X : Type*} (g : unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    frameConjInv (fun _ : X ↦ g) ((unitaryConjLinear g).compLeft _ Y) = Y := by
  funext l
  ext
  rw [coe_frameConjInv_apply, LinearMap.compLeft_apply, Function.comp_apply,
    coe_unitaryConjLinear_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  have hu : star (g : A) * g = 1 := Unitary.star_mul_self_of_mem g.2
  simp only [← mul_assoc, hu, one_mul]
  rw [mul_assoc, hu, mul_one]

/-- **The average of gauge functions of one step commutes with `Ad(g)`** for `g` commuting with
the links of the background. -/
theorem stepGaugeAverage_compLeft_unitaryConjLinear [Fintype ι] [LinearOrder ι]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {g : unitary A}
    (hg : ∀ l, Commute (g : A) (V l)) (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepGaugeAverage F L M V ((unitaryConjLinear g).compLeft _ ω) =
      (unitaryConjLinear g).compLeft _ (stepGaugeAverage F L M V ω) := by
  funext z
  ext
  simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compLeft_apply,
    Function.comp_apply, coe_unitaryConjLinear_apply, contourAverage, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ (Finset.sum_congr rfl fun Γ _ ↦
    congrArg _ ?_)
  have hT := commute_pathHolonomy (Pi.single · 1) (fun l ↦ (hg l).symm)
    (torusBlockCenter L M z) Γ
  set T := ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ : unitary A) : A)
  have h₂ : star T * star (g : A) = star (g : A) * star T := by
    rw [← star_mul, ← star_mul, hT.eq]
  rw [unitaryConj_apply, unitaryConj_apply]
  calc T * ((g : A) * ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) * star (g : A)) *
        star T = (T * g) * ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) *
        (star (g : A) * star T) := by noncomm_ring
    _ = (g : A) * (T * ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) * star T) *
        star (g : A) := by rw [hT.eq, ← h₂]; noncomm_ring

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The restrictions of a constant gauge transformation are constant. -/
theorem levelGaugeN_const (g : unitary A) {i : ℕ} (hi : i ≤ K) :
    levelGaugeN A L N K (fun _ : ι → ZMod (towerSize L N K) ↦ g) i =
      fun _ : ι → ZMod (towerSize L N i) ↦ g := by
  induction hi using Nat.decreasingInduction with
  | self => exact levelGaugeN_self _
  | of_succ i hi ih =>
    funext z
    rw [levelGaugeN_succ _ hi, ih]

/-- **The average of gauge functions of every level commutes with `Ad(g)`** for `g` commuting
with the links of the averaged fields of every level. -/
theorem towerGaugeAverage_compLeft_unitaryConjLinear (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {g : unitary A}
    (hg : ∀ j l, Commute (g : A) (levelFieldN A L N K U j l)) {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    towerGaugeAverage F U i ((unitaryConjLinear g).compLeft _ ω) =
      (unitaryConjLinear g).compLeft _ (towerGaugeAverage F U i ω) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerGaugeAverage_self, LinearMap.id_apply, LinearMap.id_apply]
  | of_succ i hi ih =>
    rw [towerGaugeAverage_apply_of_lt F U hi, towerGaugeAverage_apply_of_lt F U hi, ih]
    exact stepGaugeAverage_compLeft_unitaryConjLinear F L _ (hg (i + 1)) _

variable [NeZero L]

/-- **The block-sum average of every level commutes with `Ad(g)`**, uniformly in the volume:
there is `r > 0` such that at every background whose loops of every level are within `r` of `1`,
`Q^B_i(U) (Ad(g) Y) = Ad(g) Q^B_i(U) Y` for every unitary `g` commuting with the links of `U`
(the gauge covariance `exists_coe_towerBlockSumAverage_gaugeTransform` for the constant gauge
transformation `g`, which fixes `U`). -/
theorem exists_towerBlockSumAverage_compLeft_unitaryConjLinear : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ g : unitary A, (∀ l, Commute (g : A) (U l)) →
        ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K → ∀ Y : FineField ι A L N K,
          towerBlockSumAverage F U i ((unitaryConjLinear g).compLeft _ Y) =
            (unitaryConjLinear g).compLeft _ (towerBlockSumAverage F U i Y) := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U hU g hg F i hi Y ↦ ?_⟩
  funext c
  ext
  have h := H N K U hU (fun _ ↦ g) F hi ((unitaryConjLinear g).compLeft _ Y) c
  rw [gaugeTransform_const_of_commute fun l ↦ commute_unitary_of_commute_coe (hg l),
    frameConjInv_const_compLeft, levelGaugeN_const g hi, unitaryConj_apply] at h
  rw [h, LinearMap.compLeft_apply, Function.comp_apply, coe_unitaryConjLinear_apply]

/-- **The Lagrangian with zero multipliers is invariant under `Ad(g)`** for `g` commuting with
the links of the background: `Ad(g)` acts on `exp (i Y) U` as the constant gauge transformation
`g`, and the plaquette action of a trace is gauge invariant. -/
theorem towerLagrangian_comp_compLeft_unitaryConjLinear [NeZero N] (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {g : unitary A}
    (hg : ∀ l, Commute (g : A) (U l)) (m : ℕ) :
    towerLagrangian τ P U m 0 ∘ (unitaryConjLinear g).compLeft _ = towerLagrangian τ P U m 0 := by
  funext Y
  have hU : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (fun _ ↦ g) U =
      U := gaugeTransform_const_of_commute fun l ↦ commute_unitary_of_commute_coe (hg l)
  have htw := twistField_gaugeTransform (Pi.single · 1) (fun _ ↦ g) U
    ((unitaryConjLinear g).compLeft _ Y)
  rw [hU, frameConjInv_const_compLeft] at htw
  simp only [Function.comp_apply, towerLagrangian, Pi.zero_apply, _root_.zero_apply,
    Finset.sum_const_zero, sub_zero]
  rw [htw, plaquetteAction_gaugeTransform_of_trace _ τ hτ]

end Equivariant

/-! ### The equivariant matrices -/

section Matrices

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

open selfAdjoint

/-- **The real basis of the gauge functions of level `i`**: `δ_x b_a`. Its coordinates `μ (x, a)`
are those of `x ↦ ∑_a μ (x, a) b_a`, the gauge functions of the hypotheses on `R` in
`towerLogNormaliser_eq_regulated_curvatureBackground` (`levelSiteBasis_equivFun_symm_apply`). -/
noncomputable def levelSiteBasis (i : ℕ) : Module.Basis ((ι → ZMod (towerSize L N i)) × κ) ℝ
    ((ι → ZMod (towerSize L N i)) → selfAdjoint A) :=
  (Pi.basis fun _ ↦ b).reindex (Equiv.sigmaEquivProd _ _)

omit [Fintype κ] [DecidableEq κ] in
theorem levelSiteBasis_apply (i : ℕ) (g : (ι → ZMod (towerSize L N i)) × κ) :
    levelSiteBasis (L := L) (N := N) b i g = Pi.single g.1 (b g.2) := by
  simp [levelSiteBasis]

omit [DecidableEq κ] in
theorem levelSiteBasis_equivFun_symm_apply (i : ℕ)
    (μ : (ι → ZMod (towerSize L N i)) × κ → ℝ) :
    (levelSiteBasis (L := L) (N := N) b i).equivFun.symm μ = fun x ↦ ∑ a, μ (x, a) • b a := by
  funext x
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single x]
  · simp [levelSiteBasis_apply]
  · intro y _ hy
    simp [levelSiteBasis_apply, Pi.single_eq_of_ne' hy]
  · simp

/-- `Ad(g)` on the fields of a level has the matrix `1 ⊗ M_g`. -/
theorem toMatrix_levelBasis_compLeft (i : ℕ) (f : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :
    LinearMap.toMatrix (levelBasis b i) (levelBasis b i) (f.compLeft _) =
      (1 : Matrix (LatticeLink (ι → ZMod (towerSize L N i)) ι) _ ℝ) ⊗ₖ
        LinearMap.toMatrix b b f :=
  toMatrix_compLeft b f

/-- `Ad(g)` on the gauge functions of a level has the matrix `1 ⊗ M_g`. -/
theorem toMatrix_levelSiteBasis_compLeft (i : ℕ) (f : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :
    LinearMap.toMatrix (levelSiteBasis b i) (levelSiteBasis b i) (f.compLeft _) =
      (1 : Matrix (ι → ZMod (towerSize L N i)) _ ℝ) ⊗ₖ LinearMap.toMatrix b b f :=
  toMatrix_compLeft b f

/-- The matrix `X` of the gauge directions `D(W)(δ_x b_a)` is the matrix of `D(W)`. -/
theorem of_repr_gaugeDirection_eq_toMatrix {i : ℕ}
    (W : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) :
    Matrix.of (fun r g ↦ (levelBasis b i).repr
        (gaugeDirection (Pi.single · 1) W (Pi.single g.1 (b g.2))) r) =
      LinearMap.toMatrix (levelSiteBasis b i) (levelBasis b i)
        (gaugeDirection (Pi.single · 1) W).toLinearMap := by
  ext r g
  rw [LinearMap.toMatrix_apply, levelSiteBasis_apply]
  rfl

omit [Fintype κ] in
/-- Matrices of intertwined maps intertwine. -/
theorem toMatrix_mul_eq_of_comp_eq {V W I J : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B₁ : Module.Basis I ℝ V) (B₂ : Module.Basis J ℝ W) {f : V →ₗ[ℝ] W} {C₁ : V →ₗ[ℝ] V}
    {C₂ : W →ₗ[ℝ] W} (h : f ∘ₗ C₁ = C₂ ∘ₗ f) :
    LinearMap.toMatrix B₁ B₂ f * LinearMap.toMatrix B₁ B₁ C₁ =
      LinearMap.toMatrix B₂ B₂ C₂ * LinearMap.toMatrix B₁ B₂ f := by
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, h]

/-- **`X Ad(g) = Ad(g) X`** for the matrix `X` of the gauge directions of a background whose
links commute with `g`. -/
theorem of_repr_gaugeDirection_mul_one_kronecker {i : ℕ}
    {W : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A} {g : unitary A}
    (hg : ∀ l, Commute (g : A) (W l)) :
    Matrix.of (fun r g' ↦ (levelBasis b i).repr
        (gaugeDirection (Pi.single · 1) W (Pi.single g'.1 (b g'.2))) r) *
        ((1 : Matrix (ι → ZMod (towerSize L N i)) (ι → ZMod (towerSize L N i)) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) =
      ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N i)) ι)
          (LatticeLink (ι → ZMod (towerSize L N i)) ι) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) *
        Matrix.of (fun r g' ↦ (levelBasis b i).repr
          (gaugeDirection (Pi.single · 1) W (Pi.single g'.1 (b g'.2))) r) := by
  rw [of_repr_gaugeDirection_eq_toMatrix, ← toMatrix_levelSiteBasis_compLeft,
    ← toMatrix_levelBasis_compLeft]
  exact toMatrix_mul_eq_of_comp_eq _ _
    (LinearMap.ext fun ω ↦ gaugeDirection_compLeft_unitaryConjLinear _ hg ω)

/-- **`P' Ad(g) = Ad(g) P'`** for the matrix `P'` of the average of gauge functions `Q'_i(U)`, at
a background whose averaged fields have links commuting with `g`. -/
theorem toMatrix_towerGaugeAverage_mul_one_kronecker (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {g : unitary A}
    (hg : ∀ j l, Commute (g : A) (levelFieldN A L N K U j l)) {i : ℕ} (hi : i ≤ K) :
    LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i) (towerGaugeAverage F U i) *
        ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) =
      ((1 : Matrix (ι → ZMod (towerSize L N i)) (ι → ZMod (towerSize L N i)) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) *
        LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i) (towerGaugeAverage F U i) := by
  rw [← toMatrix_levelSiteBasis_compLeft, ← toMatrix_levelSiteBasis_compLeft]
  exact toMatrix_mul_eq_of_comp_eq _ _
    (LinearMap.ext fun ω ↦ towerGaugeAverage_compLeft_unitaryConjLinear F hg hi ω)

/-- **`Q^B Ad(g) = Ad(g) Q^B`** for the matrix of the block-sum average of every level, uniformly
in the volume (`exists_towerBlockSumAverage_compLeft_unitaryConjLinear`). -/
theorem exists_toMatrix_towerBlockSumAverage_mul_one_kronecker : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ g : unitary A, (∀ l, Commute (g : A) (U l)) →
        ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K →
          LinearMap.toMatrix (levelBasis b K) (levelBasis b i) (towerBlockSumAverage F U i) *
              ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
                (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℝ) ⊗ₖ
                LinearMap.toMatrix b b (unitaryConjLinear g)) =
            ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N i)) ι)
                (LatticeLink (ι → ZMod (towerSize L N i)) ι) ℝ) ⊗ₖ
                LinearMap.toMatrix b b (unitaryConjLinear g)) *
              LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
                (towerBlockSumAverage F U i) := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_compLeft_unitaryConjLinear (ι := ι) (A := A)
    (L := L)
  refine ⟨r, hr, fun N K _ U hU g hg F i hi ↦ ?_⟩
  rw [← toMatrix_levelBasis_compLeft, ← toMatrix_levelBasis_compLeft]
  exact toMatrix_mul_eq_of_comp_eq _ _ (LinearMap.ext fun Y ↦ H N K U hU g hg F hi Y)

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- `Ad((g⁻¹)⁻¹) = Ad(g)` on the links. -/
theorem frameConjInv_const_inv {X : Type*} (g : unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    frameConjInv (fun _ : X ↦ g⁻¹) Y = (unitaryConjLinear g).compLeft _ Y := by
  funext l
  ext
  rw [coe_frameConjInv_apply, inv_inv, LinearMap.compLeft_apply, Function.comp_apply,
    coe_unitaryConjLinear_apply]

/-- **`H Ad(g) = Ad(g) H`** for the Hessian matrix with zero multipliers, at a background whose
links commute with `g`, in a basis orthonormal for the trace: the Lagrangian is `Ad(g)`-invariant
(`towerLagrangian_comp_compLeft_unitaryConjLinear`), so its second derivative is
(`fderiv_fderiv_apply_map_eq_of_comp_eq`), `ρᵀ H ρ = H` (`LinearMap.toMatrix₂_compl₁₂`), and `ρ`
is orthogonal. -/
theorem towerHessianMatrix_mul_one_kronecker (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {g : unitary A}
    (hg : ∀ l, Commute (g : A) (U l)) (m : ℕ) :
    towerHessianMatrix b τ P U m 0 *
        ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) =
      ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear g)) * towerHessianMatrix b τ P U m 0 := by
  obtain ⟨T, hTY⟩ : ∃ T : FineField ι A L N K ≃L[ℝ] FineField ι A L N K,
      ∀ Y, T Y = (unitaryConjLinear g).compLeft _ Y :=
    ⟨ContinuousLinearEquiv.equivOfInverse (frameConjInv fun _ ↦ g⁻¹) (frameConjInv fun _ ↦ g)
      (fun Y ↦ by rw [frameConjInv_const_inv, frameConjInv_const_compLeft])
      (fun Y ↦ by
        have e : frameConjInv (fun _ ↦ g) Y = (unitaryConjLinear g⁻¹).compLeft _ Y := by
          simpa only [inv_inv] using frameConjInv_const_inv g⁻¹ Y
        rw [e]
        exact frameConjInv_const_compLeft g⁻¹ Y), fun Y ↦ frameConjInv_const_inv g Y⟩
  have hT : towerLagrangian τ P U m 0 ∘ T = towerLagrangian τ P U m 0 := by
    funext Y
    rw [Function.comp_apply, hTY]
    exact congrFun (towerLagrangian_comp_compLeft_unitaryConjLinear τ hτ P hg m) Y
  have hinv := fderiv_fderiv_apply_map_eq_of_comp_eq (𝕜 := ℝ)
    (E' := LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (F' := ℝ) T hT
  obtain ⟨β, hβ⟩ : ∃ β : FineField ι A L N K →ₗ[ℝ] FineField ι A L N K →ₗ[ℝ] ℝ,
      ∀ u v, β u v = fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 u v :=
    ⟨ContinuousLinearMap.coeLM ℝ ∘ₗ
      (fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0).toLinearMap, fun _ _ ↦ rfl⟩
  have hH : towerHessianMatrix b τ P U m 0 =
      LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K) β := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, hβ]
    rfl
  have hβT : β.compl₁₂ ((unitaryConjLinear g).compLeft _) ((unitaryConjLinear g).compLeft _) =
      β := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    rw [LinearMap.compl₁₂_apply, hβ, hβ, ← hTY, ← hTY]
    exact hinv u v
  have hρ := transpose_one_kronecker_mul_self (P := LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb g)
  rw [← toMatrix_levelBasis_compLeft] at hρ ⊢
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = LinearMap.toMatrix (levelBasis b K) (levelBasis b K)
      ((unitaryConjLinear g).compLeft (LatticeLink (ι → ZMod (towerSize L N K)) ι)) := ⟨_, rfl⟩
  rw [← hρdef] at hρ ⊢
  have hsym : ρᵀ * towerHessianMatrix b τ P U m 0 * ρ = towerHessianMatrix b τ P U m 0 := by
    rw [hH, hρdef, ← LinearMap.toMatrix₂_compl₁₂, hβT]
  have hρ' : ρ * ρᵀ = 1 := mul_eq_one_comm.1 hρ
  calc towerHessianMatrix b τ P U m 0 * ρ =
        ρ * ρᵀ * towerHessianMatrix b τ P U m 0 * ρ := by rw [hρ', Matrix.one_mul]
    _ = ρ * (ρᵀ * towerHessianMatrix b τ P U m 0 * ρ) := by simp only [Matrix.mul_assoc]
    _ = ρ * towerHessianMatrix b τ P U m 0 := by rw [hsym]

end Matrices

/-! ### The split at the constant curvature backgrounds -/

section Split

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

open selfAdjoint

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- **The averaged fields of every level of `U_s` commute with the one-parameter group of `t₀`**,
for `|s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))` (`levelFieldN_curvatureBackground`). -/
theorem commute_levelFieldN_curvatureBackground {L N K : ℕ} [NeZero L] [NeZero N]
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    (φ : ℝ) (j : ℕ) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
    Commute (expUnitary (φ • t₀) : A)
      (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) j l) := by
  by_cases hj : j ≤ K
  · rw [levelFieldN_curvatureBackground hq hΘ hκπ hj]
    exact commute_coe_expUnitary_smul (commute_coe_expUnitary_smul (Commute.refl _) _).symm φ
  · rw [levelFieldN, dite_eq_right_iff.2 fun h ↦ absurd (Nat.lt_succ_iff.1 h) hj]
    exact Commute.one_right _

omit [Fintype κ] in
/-- A matrix of a linear map acts by the map in the coordinates `equivFun`. -/
theorem toMatrix_mulVec_eq_equivFun {V W I J : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype I] [DecidableEq I] [Finite J]
    (B₁ : Module.Basis I ℝ V) (B₂ : Module.Basis J ℝ W) (f : V →ₗ[ℝ] W) (x : I → ℝ) :
    LinearMap.toMatrix B₁ B₂ f *ᵥ x = B₂.equivFun (f (B₁.equivFun.symm x)) := by
  have h := LinearMap.toMatrix_mulVec_repr B₁ B₂ f (B₁.equivFun.symm x)
  rwa [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
    ← Module.Basis.equivFun_apply] at h

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- **The fixed coordinates are the centraliser-valued fields**: `(1 ⊗ M_{g_φ}) x = x` for every
`φ` iff the field of coordinates `x` takes values in the centraliser of `exp (i ℝ t₀)`, for the
basis `δ_p b_a` of the fields on a finite type `P` (`levelBasis` on the links of a level,
`levelSiteBasis` on its sites). -/
theorem forall_one_kronecker_mulVec_eq_iff {P : Type*} [Fintype P] [DecidableEq P]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (t₀ : selfAdjoint A)
    (B : Module.Basis (P × κ) ℝ (P → selfAdjoint A))
    (hB : B = (Pi.basis fun _ : P ↦ b).reindex (Equiv.sigmaEquivProd P κ)) (x : P × κ → ℝ) :
    (∀ φ : ℝ, ((1 : Matrix P P ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ x = x) ↔
      ∀ (φ : ℝ) l, Commute (expUnitary (φ • t₀) : A) (B.equivFun.symm x l) := by
  subst hB
  simp only [← toMatrix_compLeft, toMatrix_mulVec_eq_equivFun]
  refine forall_congr' fun φ ↦ ?_
  set B := (Pi.basis fun _ : P ↦ b).reindex (Equiv.sigmaEquivProd P κ)
  rw [← B.equivFun.symm.injective.eq_iff, LinearEquiv.symm_apply_apply, funext_iff]
  refine forall_congr' fun l ↦ ?_
  rw [LinearMap.compLeft_apply, Function.comp_apply, Subtype.ext_iff,
    coe_unitaryConjLinear_apply]
  set g := expUnitary (φ • t₀)
  set y := ((B.equivFun.symm x l : selfAdjoint A) : A)
  have hu : star (g : A) * g = 1 := Unitary.star_mul_self_of_mem g.2
  have hu' : (g : A) * star (g : A) = 1 := Unitary.mul_star_self_of_mem g.2
  constructor
  · intro h
    change (g : A) * y = y * g
    calc (g : A) * y = (g : A) * y * star (g : A) * g := by
          rw [mul_assoc _ (star (g : A)), hu, mul_one]
      _ = y * g := by rw [h]
  · intro h
    rw [h.eq, mul_assoc, hu', mul_one]

/-- **The gauge-fixed form at the constant curvature backgrounds splits along the centraliser of
`t₀`** (the algebraic decomposition of exit (ii), ruling 2026-10-29 §5.3): there is `κ₀ > 0` such
that on every tower, at every background `U = U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every choice of contours, every depth `k ≤ K`, the matrix `X` of the
gauge directions and the matrix `Q^B` of the block-sum average of level `K - k`, in a basis `b`
orthonormal for the trace `τ`, there is a projection `R` with the properties required by
`towerLogNormaliser_eq_regulated_curvatureBackground` (it fixes the Laplacians `XᵀX μ` of the gauge
functions with `Q'_{K-k}(U) μ = 0`, and every `R f` is one of them), orthogonal (it kills the
vectors orthogonal to those Laplacians) and commuting with `Ad(exp (i φ t₀))`, such that the
gauge-fixed bound
`γ |x|² ≤ K' (xᵀ A x + |R Xᵀ x|² + w |Q^B x|²)` holds for every field as soon as it holds for the
fields with values in the centraliser of `exp (i ℝ t₀)` and for the fields whose values are
`τ`-orthogonal to that centraliser, with the same `K'`. The Hessian `A`, `X`, `Q^B`, `Q'` and `R`
commute with the orthogonal `Ad(exp (i φ t₀))`, which fixes `U_s` and its averaged fields. -/
theorem exists_forall_le_gaugeFixed_curvatureBackground_of_centraliser (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ), k ≤ K →
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F U (K - k)) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        (∀ φ : ℝ, R * ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
            LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) =
          ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
            LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) * R) ∧
        ∀ γ w K' : ℝ,
          (∀ Y : FineField ι A L N K, (∀ (φ : ℝ) l, Commute (expUnitary (φ • t₀) : A) (Y l)) →
            γ * ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y) ≤
              K' * ((levelBasis b K).equivFun Y ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ
                  (levelBasis b K).equivFun Y) +
                (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) ⬝ᵥ
                  (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) +
                w * ((QB *ᵥ (levelBasis b K).equivFun Y) ⬝ᵥ
                  (QB *ᵥ (levelBasis b K).equivFun Y)))) →
          (∀ Y : FineField ι A L N K, (∀ l (z : selfAdjoint A),
              (∀ φ : ℝ, Commute (expUnitary (φ • t₀) : A) z) → τ ((Y l : A) * z) = 0) →
            γ * ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y) ≤
              K' * ((levelBasis b K).equivFun Y ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ
                  (levelBasis b K).equivFun Y) +
                (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) ⬝ᵥ
                  (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) +
                w * ((QB *ᵥ (levelBasis b K).equivFun Y) ⬝ᵥ
                  (QB *ᵥ (levelBasis b K).equivFun Y)))) →
          ∀ x, γ * (x ⬝ᵥ x) ≤ K' * (x ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ x) +
            (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) + w * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) := by
  obtain ⟨r, hr, HQB⟩ := exists_toMatrix_towerBlockSumAverage_mul_one_kronecker (ι := ι) (A := A)
    (L := L) b
  obtain ⟨κ₁, hκ₁, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  have hCl : 0 < Real.pi / (2 * (loopFluxConst ι L + 1)) := by
    have := loopFluxConst_nonneg (ι := ι) L
    positivity
  refine ⟨min κ₁ (Real.pi / (2 * (loopFluxConst ι L + 1))), lt_min hκ₁ hCl,
    fun N K _ t₀ θ c s Θ hq hΘ hκ U hU F k hk X hX QB hQB ↦ ?_⟩
  subst hU
  have hUr := Hl N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _))
  have hκπ := hκ.trans (min_le_right _ _)
  have hg (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A) (curvatureBackground L N K t₀ θ c s l) :=
    commute_coe_expUnitary_smul (commute_coe_expUnitary_smul (Commute.refl _) _).symm φ
  have hM (φ : ℝ) := selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb
    (expUnitary (φ • t₀))
  have hX' (φ : ℝ) := hX ▸ of_repr_gaugeDirection_mul_one_kronecker b (hg φ)
  have hQ' (φ : ℝ) := hQB ▸ HQB N K _ hUr _ (hg φ) F (Nat.sub_le K k)
  have hP (φ : ℝ) := toMatrix_towerGaugeAverage_mul_one_kronecker b F
    (commute_levelFieldN_curvatureBackground (c := c) hq hΘ hκπ φ) (Nat.sub_le K k)
  have hH (φ : ℝ) := towerHessianMatrix_mul_one_kronecker b τ hτ hb Finset.univ (hg φ) k
  obtain ⟨R, hRN, hsol, hkill, hRc⟩ := Matrix.exists_projection_laplacian_commute
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ)) hX' hP
  have hker (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
      LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ μ = 0 ↔
        towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
          (fun x ↦ ∑ a, μ (x, a) • b a) = 0 := by
    rw [toMatrix_mulVec_eq_equivFun, levelSiteBasis_equivFun_symm_apply,
      LinearEquiv.map_eq_zero_iff]
  refine ⟨R, fun μ hμ ↦ hRN μ ((hker μ).2 hμ), fun f ↦ ?_,
    fun v hv ↦ hkill v fun μ hμ ↦ hv μ ((hker μ).1 hμ), hRc, fun γ w K' hfix hperp x ↦ ?_⟩
  · obtain ⟨μ, hμ, he⟩ := hsol f
    exact ⟨μ, (hker μ).1 hμ, he⟩
  have hγ (v : levelCoordIndex ι κ L N K → ℝ) : v ⬝ᵥ ((γ • (1 : Matrix _ _ ℝ)) *ᵥ v) =
      γ * (v ⬝ᵥ v) := by
    rw [smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have key := Matrix.forall_le_gaugeFixed_of_fix_of_perp
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (G := γ • (1 : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ))
    (fun φ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]) hH hX'
    hRc hQ' K' w (fun v hv ↦ ?_) (fun v hv ↦ ?_) x
  · rwa [hγ] at key
  · rw [hγ]
    have h := hfix ((levelBasis b K).equivFun.symm v)
      ((forall_one_kronecker_mulVec_eq_iff b t₀ (levelBasis b K) rfl v).1 hv)
    rwa [LinearEquiv.apply_symm_apply] at h
  · rw [hγ]
    have hv' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a : κ) :
        b.repr ((levelBasis b K).equivFun.symm v l) a = v (l, a) := by
      rw [← levelBasis_repr_apply b _ (l, a), ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
    have h := hperp ((levelBasis b K).equivFun.symm v) fun l z hz ↦ ?_
    · rwa [LinearEquiv.apply_symm_apply] at h
    have hu := hv ((levelBasis b K).equivFun (Pi.single l z))
      ((forall_one_kronecker_mulVec_eq_iff b t₀ (levelBasis b K) rfl _).2 fun φ l' ↦ by
        rw [LinearEquiv.symm_apply_apply]
        by_cases hl : l' = l
        · subst hl
          rw [Pi.single_eq_same]
          exact hz φ
        · rw [Pi.single_eq_of_ne hl, ZeroMemClass.coe_zero]
          exact Commute.zero_right _)
    rw [selfAdjoint.trace_mul_eq_sum_repr_mul hb, ← hu, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hv', Module.Basis.equivFun_apply, levelBasis_repr_apply, Pi.single_eq_same]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Module.Basis.equivFun_apply, levelBasis_repr_apply, Pi.single_eq_of_ne hl', map_zero,
        Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h

end Split

/-! ### The centraliser: the background acts trivially -/

section Centraliser

variable {X ι A : Type*} [CStarAlgebra A]

open selfAdjoint

/-- **The centraliser of the one-parameter group of `t₀` is the commutant of `t₀`** on the
self-adjoint elements (`commute_of_unitaryConj_expUnitary_eq` at `φ = (‖t₀‖ + 1)⁻¹`). -/
theorem forall_commute_expUnitary_smul_iff {t₀ : selfAdjoint A} {a : A} (ha : IsSelfAdjoint a) :
    (∀ φ : ℝ, Commute (expUnitary (φ • t₀) : A) a) ↔ Commute (t₀ : A) a := by
  refine ⟨fun h ↦ ?_, fun h φ ↦ commute_coe_expUnitary_smul h φ⟩
  have hpos : 0 < ‖t₀‖ + 1 := by positivity
  have hφ : ‖(‖t₀‖ + 1)⁻¹ • t₀‖ < Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    calc (‖t₀‖ + 1)⁻¹ * ‖t₀‖ < 1 := by
          rw [inv_mul_lt_iff₀ hpos]
          linarith
      _ ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc := commute_of_unitaryConj_expUnitary_eq hφ ha (unitaryConj_eq_of_commute (h _))
  rw [selfAdjoint.val_smul] at hc
  have h' := hc.smul_left (‖t₀‖ + 1)
  rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h'

end Centraliser

section CentraliserBlock

variable {X ι A : Type*} [CStarAlgebra A] [Fintype ι] [DecidableEq ι]

open selfAdjoint

/-- **The block average of a centraliser-valued twist factorises**: if `Y` takes values in the
commutant of `t₀`, the links of `V` commute with that commutant, and the loops of `exp (i Y)` and
of `V` are within `1/2` of `1`, then `M(exp (i Y) V) = M(exp (i Y)) M(V)`: the transports
factorise (`pathHolonomy_mul_of_commute`), the arguments of the loops add
(`Unitary.argSelfAdjoint_mul_of_commute`), and the two exponentials commute. -/
theorem blockAverage_twistField_eq_mul [AddCommGroup X] (e : ι → X) {t₀ : selfAdjoint A}
    {V : LatticeLink X ι → unitary A}
    (hV : ∀ l (a : A), Commute (t₀ : A) a → Commute (V l : A) a)
    {Y : LatticeLink X ι → selfAdjoint A} (hY : ∀ l, Commute (t₀ : A) (Y l)) (L : ℕ) (y : X)
    (μ : ι)
    (hPl : ∀ t ∈ loopIndex L, ‖((pathHolonomy e (twistField 1 Y) y
      (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2)
    (hVl : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2) :
    blockAverage e L (twistField V Y) y μ =
      blockAverage e L (twistField 1 Y) y μ * blockAverage e L V y μ := by
  set P := twistField (1 : LatticeLink X ι → unitary A) Y with hPdef
  have hPt (l : LatticeLink X ι) : Commute (t₀ : A) (P l) := by
    simp only [hPdef, twistField, Pi.one_apply, mul_one, selfAdjoint.expUnitary_coe]
    exact ((hY l).smul_right Complex.I).exp_right
  have hTV : twistField V Y = P * V := by
    funext l
    simp [hPdef, twistField]
  have hPV (l l' : LatticeLink X ι) : Commute (P l : A) (V l') := (hV l' _ (hPt l)).symm
  have hhol (w : List (ι × Bool)) :
      pathHolonomy e (twistField V Y) y w = pathHolonomy e P y w * pathHolonomy e V y w := by
    rw [hTV]
    exact pathHolonomy_mul_of_commute e (fun l l' ↦ commute_unitary_of_commute_coe (hPV l l')) y w
  have hPholt (w : List (ι × Bool)) :
      Commute (t₀ : A) ((pathHolonomy e P y w : unitary A) : A) :=
    (commute_pathHolonomy e (fun l ↦ (hPt l).symm) y w).symm
  have hVhol (w : List (ι × Bool)) (a : A) (ha : Commute (t₀ : A) a) :
      Commute ((pathHolonomy e V y w : unitary A) : A) a :=
    commute_pathHolonomy e (fun l ↦ hV l a ha) y w
  have harg (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      Unitary.argSelfAdjoint (pathHolonomy e (twistField V Y) y (blockLoopWord L μ t.2.1 t.2.2)) =
        Unitary.argSelfAdjoint (pathHolonomy e P y (blockLoopWord L μ t.2.1 t.2.2)) +
          Unitary.argSelfAdjoint (pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2)) := by
    rw [hhol]
    have h₁ := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one
      (pathHolonomy e P y (blockLoopWord L μ t.2.1 t.2.2))
    have h₂ := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one
      (pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2))
    have hP' := hPl t ht
    have hV' := hVl t ht
    refine Unitary.argSelfAdjoint_mul_of_commute ((hVhol _ _ (hPholt _)).symm) (by linarith)
      (by linarith) ?_
    nlinarith [Real.pi_pos]
  rw [blockAverage_eq_expUnitary_sum, blockAverage_eq_expUnitary_sum,
    blockAverage_eq_expUnitary_sum, Finset.sum_congr rfl fun t ht ↦ by rw [harg t ht, smul_add],
    Finset.sum_add_distrib, hhol]
  set SA := ∑ t ∈ loopIndex L, loopWeight L t •
    Unitary.argSelfAdjoint (pathHolonomy e P y (blockLoopWord L μ t.2.1 t.2.2))
  set SB := ∑ t ∈ loopIndex L, loopWeight L t •
    Unitary.argSelfAdjoint (pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2))
  have hSB (a : A) (ha : Commute (t₀ : A) a) : Commute (SB : A) a := by
    simp only [SB, AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
    exact Commute.sum_left _ _ _ fun t _ ↦
      (Unitary.commute_coe_argSelfAdjoint (hVhol _ a ha)).smul_left _
  have hAB : Commute (SA : A) (SB : A) := by
    simp only [SA, AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
    exact Commute.sum_left _ _ _ fun t _ ↦ (Unitary.commute_coe_argSelfAdjoint
      (hSB _ (hPholt _)).symm).smul_left _
  have hBP : Commute (expUnitary SB) (pathHolonomy e P y (List.replicate L (μ, true))) := by
    refine commute_unitary_of_commute_coe ?_
    rw [selfAdjoint.expUnitary_coe]
    exact ((hSB _ (hPholt _)).smul_left Complex.I).exp_left
  rw [hAB.expUnitary_add, mul_assoc, ← mul_assoc (expUnitary SB), hBP.eq]
  simp only [mul_assoc]

end CentraliserBlock

/-! ### One step at a background commuting with the centraliser -/

section CentraliserStep

variable {X ι A : Type*} [CStarAlgebra A]

open selfAdjoint

section Path

variable [AddGroup X] (e : ι → X)

omit [AddGroup X] in
/-- A conjugate of an element commuting with `c` by a unitary commuting with `c` commutes
with `c`. -/
theorem commute_unitaryConj {u : unitary A} {z c : A} (hu : Commute (u : A) c)
    (hz : Commute z c) : Commute (unitaryConj u z) c := by
  rw [unitaryConj_apply]
  exact (hu.mul_left hz).mul_left (Unitary.commute_star_of_commute hu)

/-- The linearised transport of a field whose values commute with `c`, at a background whose
links commute with `c`, commutes with `c`. -/
theorem commute_pathHolonomyDeriv {W : LatticeLink X ι → unitary A}
    {Y : LatticeLink X ι → selfAdjoint A} {c : A} (hW : ∀ l, Commute (W l : A) c)
    (hY : ∀ l, Commute (Y l : A) c) (x : X) (w : List (ι × Bool)) :
    Commute (pathHolonomyDeriv W e Y x w) c := by
  induction w generalizing x with
  | nil => exact Commute.zero_left c
  | cons s w ih =>
    refine Commute.add_left ?_ (commute_unitaryConj (commute_stepTransport e hW x s) (ih _))
    unfold stepTransportDeriv
    split_ifs
    · exact hY _
    · exact (commute_unitaryConj (commute_coe_inv_of_commute (hW _)) (hY _)).neg_left

/-- **The linearised transport of a centraliser-valued field is flat**: at a background whose
links commute with the values of `Y`, `h_w(Y)` is the flat path sum `h_w(Y)` at `1`. -/
theorem pathHolonomyDeriv_eq_one_of_commute {W : LatticeLink X ι → unitary A}
    {Y : LatticeLink X ι → selfAdjoint A} (hWY : ∀ l l', Commute (W l : A) (Y l')) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomyDeriv W e Y x w = pathHolonomyDeriv 1 e Y x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have hrest : Commute ((stepTransport e W x s : unitary A) : A)
        (pathHolonomyDeriv 1 e Y (stepTarget e x s) w) :=
      (commute_pathHolonomyDeriv e (fun _ ↦ Commute.one_left _)
        (fun l' ↦ (commute_stepTransport e (fun l ↦ hWY l l') x s).symm) _ w).symm
    have h1 (z : A) : unitaryConj (1 : unitary A) z = z := by simp [unitaryConj_apply]
    simp only [pathHolonomyDeriv]
    rw [ih, unitaryConj_eq_of_commute hrest]
    have hone : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      unfold stepTransport
      split_ifs <;> simp
    rw [hone, h1]
    congr 1
    unfold stepTransportDeriv
    split_ifs
    · rfl
    · rw [unitaryConj_eq_of_commute (commute_coe_inv_of_commute (hWY _ _)), Pi.one_apply, inv_one,
        h1]

/-- **The gauge directions of a centraliser-valued gauge function are flat**: at a background
whose links commute with the values of `ω`, `D(W) ω = D(1) ω`. -/
theorem gaugeDirection_eq_one_of_commute {W : LatticeLink X ι → unitary A}
    {ω : X → selfAdjoint A} (hWω : ∀ l x, Commute (W l : A) (ω x)) :
    gaugeDirection e W ω = gaugeDirection e 1 ω := by
  funext l
  ext
  rw [coe_gaugeDirection_apply, coe_gaugeDirection_apply, Pi.one_apply, OneMemClass.coe_one,
    one_mul, star_one, mul_one, ← unitaryConj_apply, unitaryConj_eq_of_commute (hWω _ _)]

end Path

section Step

variable [Fintype ι] [LinearOrder ι]

/-- **A block average of a background commuting with `a` commutes with `a`.** -/
theorem commute_blockAverage_of_commute [AddCommGroup X] (e : ι → X)
    {V : LatticeLink X ι → unitary A} {a : A} (hV : ∀ l, Commute (V l : A) a) (L : ℕ) (y : X)
    (μ : ι) : Commute (blockAverage e L V y μ : A) a := by
  rw [blockAverage_eq_expUnitary_sum, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  refine Commute.mul_left (Commute.exp_left ?_) (commute_pathHolonomy e hV y _)
  refine Commute.smul_left ?_ _
  simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
  exact Commute.sum_left _ _ _ fun t _ ↦
    (Unitary.commute_coe_argSelfAdjoint (commute_pathHolonomy e hV y _)).smul_left _

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}

/-- **The contour potential of a centraliser-valued field is flat.** -/
theorem stepContourPotential_eq_one_of_commute
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {Z : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A}
    (hVZ : ∀ l l', Commute (V l : A) (Z l')) :
    stepContourPotential F L M V Z = stepContourPotential F L M 1 Z := by
  funext z
  ext
  simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk,
    pathHolonomyDeriv_eq_one_of_commute _ hVZ]

/-- **The one-step coordinate of a centraliser-valued field is flat**: if the links of `V`
commute with the commutant of `t₀`, the values of `Y` commute with `t₀`, and the loops of `V` and
of `exp (i Y)` are within `1/2` of `1`, then `stepCoord V Y = stepCoord 1 Y`
(`blockAverage_twistField_eq_mul`). -/
theorem stepCoord_eq_one_of_commute {t₀ : selfAdjoint A}
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (hV : ∀ l (a : A), Commute (t₀ : A) a → Commute (V l : A) a)
    (hVl : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} (hY : ∀ l, Commute (t₀ : A) (Y l))
    (hPl : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (twistField 1 Y) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2) :
    stepCoord L M V Y = stepCoord L M 1 Y := by
  funext c
  have h := blockAverage_twistField_eq_mul (Pi.single · 1) hV hY L (torusBlockCenter L M c.site)
    c.dir (hPl c) (hVl c)
  change Unitary.argSelfAdjoint (torusBlockAverageMap L M (twistField V Y) c *
      (torusBlockAverageMap L M V c)⁻¹) =
    Unitary.argSelfAdjoint (torusBlockAverageMap L M (twistField 1 Y) c *
      (torusBlockAverageMap L M 1 c)⁻¹)
  rw [torusBlockAverageMap_one, Pi.one_apply, inv_one, mul_one]
  simp only [torusBlockAverageMap]
  rw [h, mul_inv_cancel_right]

/-- **The one-step linearised average of a centraliser-valued field is flat**: under the
hypotheses of `stepCoord_eq_one_of_commute` on `V`, if both one-step coordinates are
differentiable at `0`, `q(V) Y = q(1) Y` for every `Y` with values commuting with `t₀` (the two
coordinates agree on the line `t Y` near `0`, where the loops of `exp (i t Y)` are near `1`). -/
theorem stepAverageDeriv_eq_one_of_commute [NeZero L] [NeZero M] {t₀ : selfAdjoint A}
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (hV : ∀ l (a : A), Commute (t₀ : A) a → Commute (V l : A) a)
    (hVl : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2)
    (hdV : DifferentiableAt ℝ (stepCoord L M V) 0)
    (hd1 : DifferentiableAt ℝ (stepCoord L M (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))
      0)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} (hY : ∀ l, Commute (t₀ : A) (Y l)) :
    stepAverageDeriv L M V Y = stepAverageDeriv L M 1 Y := by
  rw [← (hasFDerivAt_stepCoord hdV).fderiv, ← (hasFDerivAt_stepCoord hd1).fderiv]
  refine fderiv_apply_eq_of_eventually_smul (𝕜 := ℝ)
    (E' := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (F' := LatticeLink (ι → ZMod M) ι → selfAdjoint A) hdV hd1 ?_
  have htw : Continuous fun t : ℝ ↦
      twistField (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (t • Y) := by
    refine continuous_pi fun l ↦ ?_
    simp only [twistField, Pi.one_apply, mul_one, Pi.smul_apply]
    exact selfAdjoint.continuous_expUnitary.comp (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t' ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (twistField 1 (t • Y)) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t'.2.1 t'.2.2) : unitary A) : A) - 1‖ < 1 / 2 := by
    refine Filter.eventually_all.2 fun c ↦ (Filter.eventually_all_finset _).2 fun t' _ ↦ ?_
    have hc : ContinuousAt (fun t : ℝ ↦ ‖((pathHolonomy (Pi.single · 1) (twistField 1 (t • Y))
        (torusBlockCenter L M c.site) (blockLoopWord L c.dir t'.2.1 t'.2.2) : unitary A) : A) -
          1‖) 0 :=
      ((continuous_subtype_val.comp ((continuous_pathHolonomy _ _).comp htw)).sub
        continuous_const).norm.continuousAt
    refine hc.eventually (gt_mem_nhds ?_)
    simp [pathHolonomy_one]
  filter_upwards [hev] with t ht
  refine stepCoord_eq_one_of_commute hV hVl (fun l ↦ ?_) ht ▸ rfl
  rw [Pi.smul_apply, selfAdjoint.val_smul]
  exact (hY l).smul_right t

/-- **One step of the block-sum average of a centraliser-valued field is flat**: under the
hypotheses of `stepAverageDeriv_eq_one_of_commute`, `Q^B(V) Z = Q^B(1) Z` for every `Z` with
values commuting with `t₀`: the linearised average, the contour potential and the coarse gauge
directions are flat on such fields. -/
theorem stepBlockSumAverage_eq_one_of_commute [NeZero L] [NeZero M] {t₀ : selfAdjoint A}
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (hV : ∀ l (a : A), Commute (t₀ : A) a → Commute (V l : A) a)
    (hVl : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 2)
    (hdV : DifferentiableAt ℝ (stepCoord L M V) 0)
    (hd1 : DifferentiableAt ℝ (stepCoord L M (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))
      0)
    {Z : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} (hZ : ∀ l, Commute (t₀ : A) (Z l)) :
    stepBlockSumAverage F V Z = stepBlockSumAverage F 1 Z := by
  have hVZ (l l' : LatticeLink (ι → ZMod (L * M)) ι) : Commute (V l : A) (Z l') := hV l _ (hZ l')
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply,
    stepAverageDeriv_eq_one_of_commute hV hVl hdV hd1 hZ,
    stepContourPotential_eq_one_of_commute F hVZ, torusBlockAverageMap_one]
  congr 1
  refine gaugeDirection_eq_one_of_commute _ fun l x ↦ ?_
  have hΛt : Commute (t₀ : A) (stepContourPotential F L M 1 Z x : A) := by
    simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk, contourAverage]
    exact Commute.sum_right _ _ _ fun n _ ↦ (Commute.sum_right _ _ _ fun Γ _ ↦
      ((commute_pathHolonomyDeriv _ (fun _ ↦ Commute.one_left _) (fun l ↦ (hZ l).symm) _
        Γ).symm.smul_right _)).smul_right _
  exact commute_blockAverage_of_commute _ (fun l' ↦ hV l' _ hΛt) L _ _

end Step

end CentraliserStep

/-! ### The block-sum average at `U_s` on the centraliser -/

section CentraliserTower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A]

open selfAdjoint

/-- **The block-sum average of every level at `U_s` is flat on the centraliser** (step (C1) of
exit (ii)): there is `κ₀ > 0` such that on every tower, at every background `U_s` with fluxes
quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every choice of contours and every level
`i ≤ K`, `Q^B_i(U_s) Y = Q^B_i(1) Y` for every field `Y` with values commuting with `t₀`. The
averaged fields of `U_s` are exponentials of multiples of `t₀`
(`levelFieldN_curvatureBackground`), so each step is flat on such fields
(`stepBlockSumAverage_eq_one_of_commute`), and `Q^B_{i+1}(1)` keeps the values in the commutant
(`exists_towerBlockSumAverage_compLeft_unitaryConjLinear` at `U = 1`). -/
theorem exists_towerBlockSumAverage_curvatureBackground_eq_one (L : ℕ) [NeZero L] :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K →
        ∀ Y : FineField ι A L N K, (∀ l, Commute (t₀ : A) (Y l)) →
          towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) i Y =
            towerBlockSumAverage F 1 i Y := by
  obtain ⟨r₁, hr₁, Hd⟩ := exists_differentiableAt_stepCoord_levelFieldN (ι := ι) (A := A) (L := L)
  obtain ⟨r₂, hr₂, He⟩ := exists_towerBlockSumAverage_compLeft_unitaryConjLinear (ι := ι)
    (A := A) (L := L)
  set r := min r₁ (1 / 2)
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  obtain ⟨κ₁, hκ₁, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  have hCl : 0 < Real.pi / (2 * (loopFluxConst ι L + 1)) := by
    have := loopFluxConst_nonneg (ι := ι) L
    positivity
  refine ⟨min κ₁ (Real.pi / (2 * (loopFluxConst ι L + 1))), lt_min hκ₁ hCl,
    fun N K _ t₀ θ c s Θ hq hΘ hκ F i hi Y hY ↦ ?_⟩
  have hUr := Hl N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _))
  have hκπ := hκ.trans (min_le_right _ _)
  -- `Q^B(1)` keeps the values in the commutant of `t₀`
  have hcomm (j : ℕ) (hj : j ≤ K) (Z : FineField ι A L N K) (hZ : ∀ l, Commute (t₀ : A) (Z l))
      (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      Commute (t₀ : A) (towerBlockSumAverage F 1 j Z l) := by
    refine (forall_commute_expUnitary_smul_iff (towerBlockSumAverage F 1 j Z l).2).1 fun φ ↦ ?_
    have hfix : (unitaryConjLinear (expUnitary (φ • t₀))).compLeft _ Z = Z := by
      funext l'
      ext
      rw [LinearMap.compLeft_apply, Function.comp_apply, coe_unitaryConjLinear_apply,
        (commute_coe_expUnitary_smul (hZ l') φ).eq, mul_assoc,
        Unitary.mul_star_self_of_mem (expUnitary (φ • t₀)).2, mul_one]
    have h := congrFun (He N K 1 (towerLoopsNear_one hr₂) (expUnitary (φ • t₀))
      (fun _ ↦ Commute.one_right _) F hj Z) l
    rw [hfix, LinearMap.compLeft_apply, Function.comp_apply] at h
    have h' := congrArg Subtype.val h
    rw [coe_unitaryConjLinear_apply] at h'
    calc (expUnitary (φ • t₀) : A) * towerBlockSumAverage F 1 j Z l =
        (expUnitary (φ • t₀) : A) * towerBlockSumAverage F 1 j Z l *
          (star (expUnitary (φ • t₀) : A) * expUnitary (φ • t₀)) := by
          rw [Unitary.star_mul_self_of_mem (expUnitary (φ • t₀)).2, mul_one]
      _ = towerBlockSumAverage F 1 j Z l * expUnitary (φ • t₀) := by
          rw [← mul_assoc, ← h']
  induction hi using Nat.decreasingInduction with
  | self => rw [towerBlockSumAverage_self, towerBlockSumAverage_self]
  | of_succ i hiK ih =>
    rw [towerBlockSumAverage_apply_of_lt _ _ hiK, towerBlockSumAverage_apply_of_lt _ _ hiK, ih,
      levelFieldN_one]
    refine stepBlockSumAverage_eq_one_of_commute F (t₀ := t₀) (fun l a ha ↦ ?_)
      (fun c' t ht ↦ (hUr i hiK c' t ht).trans_le (min_le_right _ _))
      (Hd N K _ (fun j hj c' t ht ↦ (hUr j hj c' t ht).trans_le (min_le_left _ _)) hiK)
      ?_ (hcomm (i + 1) hiK _ hY)
    · rw [levelFieldN_curvatureBackground hq hΘ hκπ hiK]
      exact commute_coe_expUnitary_smul ha _
    · have h := Hd N K 1 (towerLoopsNear_one hr₁) hiK
      rwa [levelFieldN_one] at h

omit [Nonempty ι] in
/-- **One step of the average of centraliser-valued gauge functions is flat**: at a background
whose links commute with the values of `ω`, `Q'(V) ω = Q'(1) ω`. -/
theorem stepGaugeAverage_eq_one_of_commute (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {ω : (ι → ZMod (L * M)) → selfAdjoint A}
    (hVω : ∀ l x, Commute (V l : A) (ω x)) :
    stepGaugeAverage F L M V ω = stepGaugeAverage F L M 1 ω := by
  funext z
  ext
  simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  funext n Γ
  rw [unitaryConj_eq_of_commute (commute_pathHolonomy _ (fun l ↦ hVω l _) _ _),
    unitaryConj_eq_of_commute (commute_pathHolonomy _ (fun _ ↦ Commute.one_left _) _ _)]

omit [Nonempty ι] in
/-- **The average of gauge functions at `1` keeps the values in the commutant of `t₀`.** -/
theorem commute_towerGaugeAverage_one {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {t₀ : selfAdjoint A} {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hω : ∀ x, Commute (t₀ : A) (ω x)) {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    Commute (t₀ : A) (towerGaugeAverage F 1 i ω z) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerGaugeAverage_self]; exact hω z
  | of_succ i hiK ih =>
    rw [towerGaugeAverage_apply_of_lt F 1 hiK]
    have hl (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :
        Commute ((levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary A) (i + 1) l : unitary A) : A) (t₀ : A) := by
      rw [levelFieldN_one]
      exact Commute.one_left _
    simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, contourAverage]
    refine Commute.sum_right _ _ _ fun n _ ↦ (Commute.sum_right _ _ _ fun Γ _ ↦ ?_).smul_right _
    exact (commute_unitaryConj (commute_pathHolonomy _ hl _ _) (ih _).symm).symm.smul_right _

omit [Nonempty ι] in
/-- **The average of centraliser-valued gauge functions at `U_s` is flat** (step (C2) of exit
(ii)): for `|s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))`, `Q'_i(U_s) ω = Q'_i(1) ω` at every level
`i ≤ K` for every gauge function with values commuting with `t₀`. -/
theorem towerGaugeAverage_curvatureBackground_eq_one {L N K : ℕ} [NeZero L] [NeZero N]
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (hω : ∀ x, Commute (t₀ : A) (ω x)) :
    towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) i ω = towerGaugeAverage F 1 i ω := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerGaugeAverage_self, towerGaugeAverage_self]
  | of_succ i hiK ih =>
    rw [towerGaugeAverage_apply_of_lt _ _ hiK, towerGaugeAverage_apply_of_lt _ _ hiK, ih,
      levelFieldN_one]
    refine stepGaugeAverage_eq_one_of_commute F L _ fun l x ↦ ?_
    rw [levelFieldN_curvatureBackground hq hΘ hκπ hiK]
    exact commute_coe_expUnitary_smul (commute_towerGaugeAverage_one F hω hiK x) _

omit [Fintype ι] [Nonempty ι] in
/-- **The gauge directions of centraliser-valued gauge functions at `U_s` are flat** (step (C3)
of exit (ii)): `D(U_s) ω = D(1) ω` for every gauge function with values commuting with `t₀`. -/
theorem gaugeDirection_curvatureBackground_eq_one {L N K : ℕ} (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ)
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A} (hω : ∀ x, Commute (t₀ : A) (ω x)) :
    gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) ω =
      gaugeDirection (Pi.single · 1) 1 ω :=
  gaugeDirection_eq_one_of_commute _ fun _ x ↦ commute_coe_expUnitary_smul (hω x) _

end CentraliserTower

/-! ### Witness of the orthonormality hypothesis -/

section Witness

/-- **Witness of the hypothesis `hb`** of
`exists_forall_le_gaugeFixed_curvatureBackground_of_centraliser` for Wilson's `U(n)` action: in
the Hermitian coordinates (`Matrix.hermitianBasis`) the trace `re tr` (`reTrace`, a trace by
`reTrace_mul_comm`) is orthonormal, `re tr (b_p b_q) = δ_{pq}`. -/
theorem reTrace_hermitianBasis_mul (n : Type*) [Fintype n] [LinearOrder n] (p q : n × n) :
    reTrace n ((Matrix.hermitianBasis p : Matrix n n ℂ) * Matrix.hermitianBasis q) =
      if p = q then 1 else 0 := by
  rw [reTrace_apply, Matrix.re_trace_hermitianBasis_mul]

end Witness

end LatticeGauge
