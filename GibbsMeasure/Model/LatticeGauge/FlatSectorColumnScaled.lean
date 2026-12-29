/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatSectorColumn

/-!
# The flat symbol of the charge sector column at a multiple of `re tr`

`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks` (`FlatSectorColumn`) is
proved for the trace form `τ = re tr` and a basis orthonormal for it. YM4's Wilson convention
`A(U) = Σ_p [1 - ½ Re tr U_p]` has `τ = ½ re tr`. This file carries the statement to every
`τ = α re tr`, `α > 0` (ruling 651, fix (b), route 2: a scaling of the basis):

* `levelBasis_isUnitSMul_apply`, `gaussianStepMatrix_isUnitSMul`: the step matrices of the tower
  (hence its composed constraints and slices) do not change under a common unit scaling `u • b` of
  the basis;
* `towerHessianMatrix_isUnitSMul`: the Hessian matrix at zero multipliers is the same for
  `(u • b, τ')` and `(b, u² τ')` (the Lagrangian is linear in the trace form, its second
  derivative bilinear);
* `of_entries_isUnitSMul`: the matrix `E` of the entries of `u • b` is `u E`;
* `exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace`: **the
  flat symbol of the charge sector column is a saddle for every `τ = α re tr`, `α > 0`** (the
  column for `(√α b, re tr)` is `α C`; `Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul`);
* `half_reTrace_sqrt_two_smul_hermitianBasis`: at the print's `τ = ½ re tr` the basis
  `√2 · hermitianBasis` is orthonormal, so its trace premises hold together (`α = ½`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- The basis of the fields of a level built from the scaled basis `u • b` is the scaled
basis. -/
theorem levelBasis_isUnitSMul_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {u : ℝ}
    (hu : IsUnit u) {i : ℕ} (x : levelCoordIndex ι κ L N i) :
    levelBasis (b.isUnitSMul fun _ ↦ hu) i x = u • levelBasis b i x := by
  obtain ⟨l, a⟩ := x
  have h : levelBasis (b.isUnitSMul fun _ ↦ hu) i (l, a) = Pi.single l (u • b a) := by
    simp [levelBasis, Module.Basis.isUnitSMul_apply]
  have h' : levelBasis b i (l, a) = Pi.single l (b a) := by
    simp [levelBasis]
  rw [h, h']
  convert Pi.single_smul' l u (b a)

/-- **The step matrices do not depend on a common unit scaling of the basis**: `gaussianStepMatrix`
is the matrix of a linear map in the bases `levelBasis b` of the two levels, and the scaled bases
`levelBasis (u • b)` scale both sides by `u`. -/
theorem gaussianStepMatrix_isUnitSMul (b : Module.Basis κ ℝ (selfAdjoint A)) {u : ℝ}
    (hu : IsUnit u) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    gaussianStepMatrix (b.isUnitSMul fun _ ↦ hu) U = gaussianStepMatrix b U := by
  funext j
  unfold gaussianStepMatrix
  split_ifs with h
  · ext c y
    simp only [LinearMap.toMatrix_apply, levelBasis_repr_apply, Module.Basis.repr_isUnitSMul,
      levelBasis_isUnitSMul_apply, map_smul, Finsupp.smul_apply, Units.smul_def,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul]
    exact mul_inv_cancel_left₀ hu.ne_zero _
  · rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **The Hessian matrix at zero multipliers under the scaling `(b, τ') ↦ (u b, τ)` with
`τ = u² τ'`**: the Lagrangian at zero multipliers is the plaquette action, linear in the trace
form, and its second derivative is bilinear, so the Hessian matrix of `(u b, τ')` is that of
`(b, τ)`. -/
theorem towerHessianMatrix_isUnitSMul (b : Module.Basis κ ℝ (selfAdjoint A)) {u : ℝ}
    (hu : IsUnit u) {τ τ' : A →L[ℝ] ℝ} (hτ : ∀ x, τ x = u ^ 2 * τ' x)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ) :
    towerHessianMatrix (b.isUnitSMul fun _ ↦ hu) τ' P U m 0 = towerHessianMatrix b τ P U m 0 := by
  have hg : towerLagrangian τ' P U m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ' P (twistField U Y) := by
    funext Y
    simp only [towerLagrangian, Pi.zero_apply, zero_apply, Finset.sum_const_zero, sub_zero]
  have hL : towerLagrangian τ P U m 0 =
      (u ^ 2) • fun Y ↦ plaquetteAction (Pi.single · 1) τ' P (twistField U Y) := by
    funext Y
    simp only [towerLagrangian, plaquetteAction, hτ, Pi.zero_apply, zero_apply,
      Finset.sum_const_zero, sub_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hana : ∀ Y₀, AnalyticAt ℝ
      (fun Y ↦ plaquetteAction (Pi.single · 1) τ' P (twistField U Y)) Y₀ :=
    fun Y₀ ↦ analyticAt_plaquetteAction_twistField _ τ' P U Y₀
  have h1 : fderiv ℝ (towerLagrangian τ P U m 0) = (u ^ 2) •
      fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ' P (twistField U Y)) := by
    rw [hL]
    exact funext fun Y ↦ fderiv_const_smul (hana Y).differentiableAt (u ^ 2)
  ext i j
  simp only [towerHessianMatrix, Matrix.of_apply, hg, h1]
  rw [fderiv_const_smul (hana 0).fderiv.differentiableAt (u ^ 2)]
  simp only [levelBasis_isUnitSMul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The matrix of the entries of the scaled basis `u • b` (the `E` of the charge sector block) is
`u` times the matrix of the entries of `b`. -/
theorem of_entries_isUnitSMul {n κ X : Type*} [DecidableEq X]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {u : ℝ} (hu : IsUnit u) :
    (Matrix.of fun (x : X × (n × n)) (y : X × κ) ↦
      if x.1 = y.1 then ((b.isUnitSMul fun _ ↦ hu) y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) =
    (u : ℂ) • Matrix.of fun (x : X × (n × n)) (y : X × κ) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0 := by
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, Module.Basis.isUnitSMul_apply,
    selfAdjoint.val_smul, smul_eq_mul]
  split_ifs <;> simp [Complex.real_smul]


section Scaled

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

open scoped Matrix Matrix.Norms.L2Operator in
/-- **The flat symbol of the charge sector column is a saddle, for every positive multiple of
`re tr`** (ruling 651 fix (b)): the statement of
`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks` with `τ = α re tr`,
`α > 0`, and a basis orthonormal for `τ`; YM4's Wilson convention `1 - ½ Re tr U_p` is `α = ½`.
The basis `b' = √α b` is orthonormal for `re tr`; the step matrices, the slices and the Hessian
matrix are the same for `(b, τ)` and `(b', re tr)` (`gaussianStepMatrix_isUnitSMul`,
`towerHessianMatrix_isUnitSMul`), the entries scale by `√α` (`of_entries_isUnitSMul`), so the column
for `(b', re tr)` is `α C`; its saddle form gives that of `C`
(`Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul`). -/
theorem exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (d : n → ℝ) (p₀ : n × n) {N K k : ℕ} [NeZero N]
    (hk : k ≤ K) (hN : 3 ≤ towerSize L N (K - k)) {w : ℝ} (hw : 0 < w) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β)) →
    ∀ C, C = (Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j))) →
    ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
      (M : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
      (Z : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
      Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
        (MagneticKernel.symbT ⇑C ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
      IsUnit (M * Mᴴ).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx X hX C hC ξ
  obtain ⟨α, hα, hτα⟩ := hτ
  have hu : IsUnit (Real.sqrt α) := (Real.sqrt_pos.2 hα).ne'.isUnit
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hb' : ∀ a a', reTrace n (((b.isUnitSMul fun _ ↦ hu) a : Matrix n n ℂ) *
      (b.isUnitSMul fun _ ↦ hu) a') = if a = a' then 1 else 0 := fun a a' ↦ by
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, selfAdjoint.val_smul,
      selfAdjoint.val_smul, smul_mul_smul_comm, map_smul, reTrace_apply, smul_eq_mul, ← pow_two,
      hsq, ← hτα, hb]
  have hQ' : Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix (b.isUnitSMul fun _ ↦ hu)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) k := by
    rw [hQ, gaussianStepMatrix_isUnitSMul]
  have hS' : S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix (b.isUnitSMul fun _ ↦ hu)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k := by
    rw [hS, gaussianStepMatrix_isUnitSMul]
  have hR' : R = Matrix.fromBlocks (towerHessianMatrix (b.isUnitSMul fun _ ↦ hu) (reTrace n)
      Finset.univ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) k 0 +
      Sᵀ * S) Qᵀ (-Q) 0 := by
    rw [hR, towerHessianMatrix_isUnitSMul b hu (τ := τ) (τ' := reTrace n)
      fun y ↦ by rw [hτα, reTrace_apply, hsq]]
  have hF : ∀ (F₀ : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (levelCoordIndex ι κ L N (K - 0)) ℂ)
      (F₁ : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
        (levelCoordIndex ι κ L N (K - k)) ℂ),
      Matrix.fromBlocks ((Real.sqrt α : ℂ) • F₀) 0 0 ((Real.sqrt α : ℂ) • F₁) =
        (Real.sqrt α : ℂ) • Matrix.fromBlocks F₀ 0 0 F₁ := fun F₀ F₁ ↦ by
    rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]
  obtain ⟨A, M, Z, c, hc, hsym, hA, hAZ, hM⟩ :=
    exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks
      (b.isUnitSMul fun _ ↦ hu) (τ := reTrace n) reTrace_apply hb' ho ho' d p₀ hk hN hw Q hQ' S hS'
      R hR' _ rfl _ rfl e x hx ((α : ℂ) • X) (by
        rw [of_entries_isUnitSMul, of_entries_isUnitSMul, ← hE₀, ← hE₁, hF]
        ext a β
        rw [hX, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα.le])
      ((α : ℂ) • C) (by
        rw [hC, ← Finsupp.mapDomain_smul]
        exact congrArg (Finsupp.mapDomain _) (by ext u i j; simp)) ξ
  exact Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul _ _ hα
    ⟨A, M, Z, c, hc, by rw [← MagneticKernel.symbT_smul, ← Finsupp.coe_smul]; exact hsym, hA, hAZ,
      hM⟩

/-- **The print's normalization satisfies the trace premises of the scaled form**: YM4's Wilson
convention `A(U) = Σ_p [1 - ½ Re tr U_p]` is `τ = ½ re tr`; on `n × n` matrices the basis
`√2 · hermitianBasis` is orthonormal for it, so the premises `hτ` (with `α = ½`) and `hb` of
`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace` hold
together. Its remaining premises do not involve `τ` or the basis; at `n = Fin 2` they hold as in
`exists_reindex_symbT_blockChart_one_eq_fromBlocks_fin_two`. -/
theorem half_reTrace_sqrt_two_smul_hermitianBasis (n : Type*) [Fintype n] [LinearOrder n] :
    (∃ α > 0, ∀ x : Matrix n n ℂ, ((1 / 2 : ℝ) • reTrace n) x = α * (Matrix.trace x).re) ∧
    ∀ p q : n × n, ((1 / 2 : ℝ) • reTrace n)
      (((Matrix.hermitianBasis.isUnitSMul fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) p :
          Matrix n n ℂ) *
        (Matrix.hermitianBasis.isUnitSMul fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) q) =
      if p = q then 1 else 0 := by
  refine ⟨⟨1 / 2, by norm_num, fun x ↦ ?_⟩, fun p q ↦ ?_⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
  · simp only [FunLike.coe_smul, Pi.smul_apply, Module.Basis.isUnitSMul_apply,
      selfAdjoint.val_smul, smul_mul_smul_comm, map_smul, reTrace_hermitianBasis_mul, smul_eq_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    split_ifs <;> norm_num

end Scaled

end LatticeGauge

/-- info:
'LatticeGauge.levelBasis_isUnitSMul_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelBasis_isUnitSMul_apply

/-- info:
'LatticeGauge.gaussianStepMatrix_isUnitSMul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaussianStepMatrix_isUnitSMul

/-- info:
'LatticeGauge.towerHessianMatrix_isUnitSMul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_isUnitSMul

/-- info:
'LatticeGauge.of_entries_isUnitSMul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.of_entries_isUnitSMul

/-- info:
'LatticeGauge.exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge in
#print axioms exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace

/-- info:
'LatticeGauge.half_reTrace_sqrt_two_smul_hermitianBasis' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.half_reTrace_sqrt_two_smul_hermitianBasis
