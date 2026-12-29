/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMatrix
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical

/-!
# The Hessian and gauge-direction matrices of the Gaussian tower

The data of `Matrix.towerLogNormaliser_eq_regulated` for the tower of a background `U`, in the real
coordinates `levelBasis b` of `TowerMatrix`:

* `towerLagrangian τ P U m φ`: the Lagrangian `S(exp (i Y) U) - ∑_c φ_c (levelCoord U (K - m) Y c)`
  of the plaquette action on the constraint of depth `m`, with multipliers `φ`;
* `towerHessianMatrix b τ P U m φ`: **the Hessian matrix `A`** of the Lagrangian at `Y = 0`;
  it is symmetric (`exists_transpose_towerHessianMatrix`, the second derivative of an analytic
  function) and annihilates the gauge directions vanishing at the roots of depth `m` at a
  critical background (`exists_towerHessianMatrix_mulVec_repr_gaugeDirection`, ID-DL2 leaf (i)):
  the hypotheses `hA` and, in vector form, `hAD` of `Matrix.towerLogNormaliser_eq_regulated`;
* `towerDepthSites ι L N K k j`: the sites of depth `j < k` (roots of depth `j`, not of depth
  `j + 1`); empty for `j ≥ k` (`isEmpty_towerDepthSites`): **the coarsest level carries no
  slice**. `towerGaugeIndex k j = towerDepthSites k j × κ` is **the column type of `D`**,
  `towerGaugeIndex k 0 ⊕ Σ j : Fin k, towerGaugeIndex k (j + 1)`, the type of the rows of the
  composed slice `Matrix.towerSlice`;
* `towerGaugeMatrix b U k`: **the gauge-direction matrix `D`**, the coordinates of
  `D(U) (δ_x b_a)`; `exists_towerConstraint_mul_towerGaugeMatrix`: `Q_k D = 0` (`hQD`), the roots
  being nested (`towerRoots_subset`).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

/-! ### The Hessian matrix -/

section Hessian

variable (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
  (φ : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A →L[ℝ] ℝ)

/-- **The Lagrangian of the constraint of depth `m`** at the background `U`, with multipliers `φ`
on the coarse links: `S(exp (i Y) U) - ∑_c φ_c (levelCoord U (K - m) Y c)`. -/
noncomputable def towerLagrangian (Y : FineField ι A L N K) : ℝ :=
  plaquetteAction (Pi.single · 1) τ P (twistField U Y) - ∑ c, φ c (levelCoord U (K - m) Y c)

/-- **The Hessian matrix of the tower** at the background `U`: the second derivative of the
Lagrangian at `Y = 0` on the basis `levelBasis b K`. -/
noncomputable def towerHessianMatrix :
    Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m φ)) 0
    (levelBasis b K i) (levelBasis b K j)

/-- **The Lagrangian is analytic** at `Y = 0` when the loops of every level are within the radius
`r` of analyticity of the argument. -/
theorem exists_analyticAt_towerLagrangian : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ {m : ℕ}, m ≤ K → ∀ φ : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι →
        selfAdjoint A →L[ℝ] ℝ, AnalyticAt ℝ (towerLagrangian τ P U m φ) 0 := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint
    (P := FineField ι A L N K) (A := A)
  refine ⟨r, hr, fun U hU m hm φ ↦ ?_⟩
  have hlev := analyticAt_levelCoord U hr harg hU (Nat.sub_le K m)
  have hΛ : AnalyticAt ℝ (fun Y ↦ ∑ c, φ c (levelCoord U (K - m) Y c)) 0 := by
    refine Finset.analyticAt_fun_sum _ fun c _ ↦ ?_
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := selfAdjoint A) (F := ℝ) (φ c) _).comp
      ((analyticAt_pi_iff.1 hlev) c)
  exact (analyticAt_plaquetteAction_twistField _ τ P U 0).sub hΛ

omit [Fintype κ] [DecidableEq κ] in
/-- **The Hessian matrix is symmetric** (`hA`): the second derivative of an analytic function. -/
theorem exists_transpose_towerHessianMatrix : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ {m : ℕ}, m ≤ K → ∀ φ : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι →
        selfAdjoint A →L[ℝ] ℝ,
          (towerHessianMatrix b τ P U m φ)ᵀ = towerHessianMatrix b τ P U m φ := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_towerLagrangian (ι := ι) (A := A) (L := L) (N := N)
    (K := K) τ P
  refine ⟨r, hr, fun U hU m hm φ ↦ ?_⟩
  have hsymm := (H U hU hm φ).contDiffAt.isSymmSndFDerivAt_of_omega
  ext i j
  simp only [transpose_apply, towerHessianMatrix, of_apply]
  exact hsymm _ _

omit [DecidableEq κ] in
/-- **The Hessian matrix annihilates the gauge directions** (`hAD`, in vector form; ID-DL2 leaf
(i)): at a background whose loops are near `1` and which is a critical point of the Lagrangian of
depth `m`, `A · repr (D(U) ω) = 0` for every generator `ω` vanishing at the roots of depth `m`. -/
theorem exists_towerHessianMatrix_mulVec_repr_gaugeDirection
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ {m : ℕ}, m ≤ K → ∀ φ : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι →
        selfAdjoint A →L[ℝ] ℝ, fderiv ℝ (towerLagrangian τ P U m φ) 0 = 0 →
        ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
          (∀ x ∈ towerRoots L N K m, ω x = 0) →
          towerHessianMatrix b τ P U m φ *ᵥ
            ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) = 0 := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_analyticAt_towerLagrangian (ι := ι) (A := A) (L := L) (N := N)
    (K := K) τ P
  obtain ⟨r₂, hr₂, H₂⟩ := exists_fderiv_fderiv_lagrangian_gaugeDirection_eq_zero (ι := ι)
    (A := A) (L := L) (N := N) (K := K) τ hτ P
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun U hU m hm φ hcrit ω hω ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  have hsymm := (H₁ U hU₁ hm φ).contDiffAt.isSymmSndFDerivAt_of_omega
  have hD := H₂ U hU₂ hm φ hcrit ω hω
  set w := gaugeDirection (Pi.single · 1) U ω
  set H := fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m φ)) 0
  funext i
  have hw : w = ∑ j, (levelBasis b K).repr w j • levelBasis b K j :=
    ((levelBasis b K).sum_repr w).symm
  have e : (towerHessianMatrix b τ P U m φ *ᵥ ⇑((levelBasis b K).repr w)) i =
      H (levelBasis b K i) w := by
    conv_rhs => rw [hw]
    simp only [mulVec, dotProduct, towerHessianMatrix, of_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [e, hsymm, show H w = 0 from hD]
  rfl

end Hessian

/-! ### The column type of the gauge directions and the matrix `D` -/

section Gauge

/-- **The roots are nested**: the roots of depth `j` are roots of depth `i ≤ j`. -/
theorem towerRoots_subset {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ K) : towerRoots (ι := ι) L N K j ⊆ towerRoots L N K i := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
  have h₁ : K - j < K + 1 := by omega
  have h₂ : K - i < K + 1 := by omega
  have h := levelEmbed_comp (L := L) (N := N) K ⟨K - j, h₁⟩ ⟨K - i, h₂⟩
    (show K - j ≤ K - i by omega) z
  refine Finset.mem_image.2 ⟨levelEmbed L N (K - i) ⟨K - j, by omega⟩ z, Finset.mem_univ _, ?_⟩
  rw [levelEmbedN, dite_eq_left h₂, levelEmbedN, dite_eq_left h₁, h]

variable (ι L N K) in
/-- **The sites of depth `j` below a tower of `k` steps**: the roots of depth `j` that are not roots
of depth `j + 1`, for `j < k`; their generators are the gauge directions fixed by the slice of
depth `j`. -/
def towerDepthSites (k j : ℕ) : Type _ :=
  {x : ι → ZMod (towerSize L N K) //
    x ∈ towerRoots L N K j ∧ x ∉ towerRoots L N K (j + 1) ∧ j < k}

noncomputable instance (k j : ℕ) : Fintype (towerDepthSites ι L N K k j) :=
  Subtype.fintype _

instance (k j : ℕ) : DecidableEq (towerDepthSites ι L N K k j) :=
  Subtype.instDecidableEq

/-- **The coarsest level carries no slice**: there are no sites of depth `j ≥ k`. -/
theorem isEmpty_towerDepthSites {k j : ℕ} (h : k ≤ j) :
    IsEmpty (towerDepthSites ι L N K k j) :=
  ⟨fun x ↦ by have := x.2.2.2; omega⟩

variable (ι κ L N K) in
/-- **The column index of the gauge directions of depth `j`**: a site of depth `j` and a basis
index of `selfAdjoint A`. -/
abbrev towerGaugeIndex (k j : ℕ) : Type _ := towerDepthSites ι L N K k j × κ

/-- The site of a column of `D`. -/
def towerGaugeIndex.site {k : ℕ} :
    (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) →
      ι → ZMod (towerSize L N K)
  | .inl g => g.1.1
  | .inr g => g.2.1.1

/-- The basis index of a column of `D`. -/
def towerGaugeIndex.basisIndex {k : ℕ} :
    (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) → κ
  | .inl g => g.2
  | .inr g => g.2.2

omit [Fintype κ] [DecidableEq κ] in
/-- **The site of a column is not a root of depth `k`.** -/
theorem towerGaugeIndex.site_notMem {k : ℕ} (hk : k ≤ K)
    (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) :
    towerGaugeIndex.site g ∉ towerRoots L N K k := by
  intro hmem
  rcases g with g | ⟨j, g⟩
  · exact g.1.2.2.1 (towerRoots_subset (show 1 ≤ k by have := g.1.2.2.2; omega) hk hmem)
  · exact g.1.2.2.1 (towerRoots_subset (show j.1 + 1 + 1 ≤ k by have := g.1.2.2.2; omega) hk
      hmem)

variable (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The gauge-direction matrix `D`** of the tower of `k` steps at the background `U`: the
coordinates in `levelBasis b K` of the gauge directions `D(U) (δ_x b_a)` of the columns. -/
noncomputable def towerGaugeMatrix (k : ℕ) : Matrix (levelCoordIndex ι κ L N K)
    (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ :=
  Matrix.of fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U
    (Pi.single (towerGaugeIndex.site g) (b (towerGaugeIndex.basisIndex g)))) r

/-- **`Q_k D = 0`** (`hQD`): there is `r > 0` such that at every background whose loops of every
level are within `r` of `1`, the composed constraint of the Gaussian tower annihilates the
gauge directions of the columns. -/
theorem exists_towerConstraint_mul_towerGaugeMatrix : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ k ≤ K, Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k * towerGaugeMatrix b U k = 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_mulVec_repr_gaugeDirection (ι := ι) (A := A)
    (L := L) (N := N) (K := K) b
  refine ⟨r, hr, fun U hU k hk ↦ ?_⟩
  ext i g
  have hω : ∀ x ∈ towerRoots L N K k,
      (Pi.single (towerGaugeIndex.site g) (b (towerGaugeIndex.basisIndex g)) :
        (ι → ZMod (towerSize L N K)) → selfAdjoint A) x = 0 := fun x hx ↦
    Pi.single_eq_of_ne (fun h ↦ towerGaugeIndex.site_notMem hk g (by rw [← h]; exact hx)) _
  have h := congrFun (H U hU k hk _ hω) i
  simpa [Matrix.mul_apply, mulVec, dotProduct, towerGaugeMatrix] using h

end Gauge

end LatticeGauge
