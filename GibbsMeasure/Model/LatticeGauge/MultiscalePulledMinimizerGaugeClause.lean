/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedLiftGaugeComplement
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLift

/-!
# The gauge clause of the constrained minimiser of the pulled form on all links

T. Bałaban, CMP 102 (1985), 277, (45), p. 285: the operator `H` of the chart satisfies
`L^j η Q_j H B = B` and `R D* H B = 0`. Here `H = H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹` is the constrained
minimiser of the pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985), 389,
(3.122)–(3.126), p. 420, on all links of the torus, and the second clause holds, with the two forms
of (3.124), at every background with small plaquettes, every premise discharged.

* `landau_conjTranspose_inv_gaugeForm_submatrix_equiv`: the three products of (3.124) and of the
  second clause of (45) do not change when the link coordinates are read through an equivalence;
* `exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette`: (3.124) and
  `R D* H_π = 0` at the print's objects: the reduction
  `landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero` on the
  `1`-forms of the whole torus, with (3.115) on `N(Q')` and the invertibility of `G'` and
  `Q' G'² Q'*` from `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`, and the
  invariance of `Δ_π` from `gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero`;
* `pullbackGauge_constrainedMinimizer_gauge_clauses_curved_witness`: both clauses of (45), the first
  by `exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette`, at a curved background.

AGAINST THE PRINT, FIRST: the print's averages (3.15) at the contour family are read as the
carrier's tower block-sum averages (a READING of `Q_j(U)`); all links of the torus stand in the
place of a domain with Dirichlet conditions (CMP 99, p. 417) and the plaquette bound in the place of
(3.35); `L ≥ 3`; the Gaussian integral (3.125) is replaced by linear algebra. The loops of the
levels of the background are not assumed near `1`: (3.115) on `N(Q')` is the theorem at the
plaquette bound, in the place of the premise `TowerLoopsNear` of
`exists_landau_mul_torusDiff_conjTranspose_mul_inv_gaugeComplement_eq_zero`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15), p. 393, (3.115)–(3.126), pp. 418–420.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (45), p. 285.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The gauge clause read through an equivalence of the link coordinates**: for an equivalence
`e : σ ≃ τ` and the form `M = Δ + D R Dᴴ + Qᴴ W Q` on `τ`, the products `R Dᴴ M⁻¹ Qᴴ`,
`Q M⁻¹ D R` and `R Dᴴ H(M⁻¹, Q)` (`H = constrainedMinimizer`) are those of the form read through
`e`, with `Δ.submatrix e e`, `D.submatrix e id` and `Q.submatrix id e` in the place of `Δ`, `D`
and `Q`. -/
theorem landau_conjTranspose_inv_gaugeForm_submatrix_equiv {σ τ φ ρ : Type*} [Fintype σ]
    [Fintype τ] [Fintype φ] [Fintype ρ] [DecidableEq σ] [DecidableEq τ] [DecidableEq ρ]
    (e : σ ≃ τ) (Δ : Matrix τ τ ℂ) (D : Matrix τ φ ℂ) (R : Matrix φ φ ℂ) (Q : Matrix ρ τ ℂ)
    (W : Matrix ρ ρ ℂ) :
    R * (D.submatrix e id)ᴴ * (Δ.submatrix e e + D.submatrix e id * R * (D.submatrix e id)ᴴ +
        (Q.submatrix id e)ᴴ * W * Q.submatrix id e)⁻¹ * (Q.submatrix id e)ᴴ =
      R * Dᴴ * (Δ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ * Qᴴ ∧
    Q.submatrix id e * (Δ.submatrix e e + D.submatrix e id * R * (D.submatrix e id)ᴴ +
        (Q.submatrix id e)ᴴ * W * Q.submatrix id e)⁻¹ * D.submatrix e id * R =
      Q * (Δ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ * D * R ∧
    R * (D.submatrix e id)ᴴ * constrainedMinimizer (Δ.submatrix e e +
        D.submatrix e id * R * (D.submatrix e id)ᴴ + (Q.submatrix id e)ᴴ * W * Q.submatrix id e)⁻¹
        (Q.submatrix id e) =
      R * Dᴴ * constrainedMinimizer (Δ + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ Q := by
  have hM : Δ.submatrix e e + D.submatrix e id * R * (D.submatrix e id)ᴴ +
      (Q.submatrix id e)ᴴ * W * Q.submatrix id e =
        (Δ + D * R * Dᴴ + Qᴴ * W * Q).submatrix e e := by
    ext i j
    simp only [Matrix.add_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id_eq]
  have hRD : R * (D.submatrix e id)ᴴ = (R * Dᴴ).submatrix id e := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id_eq]
  have hCM : ∀ G : Matrix τ τ ℂ, constrainedMinimizer (G.submatrix e e) (Q.submatrix id e) =
      (constrainedMinimizer G Q).submatrix e id := by
    intro G
    have h1 : Q.submatrix id e * G.submatrix e e * (Q.submatrix id e)ᴴ = Q * G * Qᴴ := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    have h2 : G.submatrix e e * (Q.submatrix id e)ᴴ = (G * Qᴴ).submatrix e id := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
    unfold constrainedMinimizer
    rw [h1, h2]
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [hM, inv_submatrix_equiv, hRD, hCM, conjTranspose_submatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  · rw [submatrix_mul_equiv, submatrix_id_id]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the Gaussian integral (3.125) is replaced by linear algebra.

**The constrained minimiser of the pulled form is in the Landau gauge, every premise discharged**
(CMP 99 (3.124), p. 420, "RD*GQ* = 0, hence QGDR = 0", and the second clause of T. Bałaban,
CMP 102 (1985), 277, (45), p. 285, `R D* H B = 0`, for `H = H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹`,
`G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122)–(3.126)): for `L ≥ 3` and `a > 0` there are `ϱ₀`,
`ε₁ > 0` and `ν₀`, bound after `b`, `τ`, `L`, `a` and before `N`, `K`, `k`, `Ω`, `ϱ`, `W`, such
that on every multiscale geometry of depth `k ≤ K` of the tower torus with `N ≥ ν₀`, separated by
`ϱ ≥ ϱ₀`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Qb`, `Wb`, `Q'`, `D`,
`R` the print's objects of `exists_pullbackGauge_coarse_eq_of_plaquette`: `R Dᴴ G Qbᴴ = 0`,
`Qb G D R = 0` and `R Dᴴ H_π = 0`. Proof:
`landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero` on the `1`-forms
of `univ`, with `G'` and `Q' G'² Q'*` invertible and (3.115) on `N(Q')` from
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` (read on the `1`-forms of `univ`
by `submatrix_bondOn_univ_mulVec_submatrix_mulVec`) and `Δ_π D λ = 0` from
`gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero`; the `1`-forms of `univ` are all links
(`landau_conjTranspose_inv_gaugeForm_submatrix_equiv` at `Equiv.subtypeUnivEquiv`). -/
theorem exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      Rℓ * Dᴴ * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ = 0 ∧
        Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * D * Rℓ = 0 ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 := by
  obtain ⟨ϱ₁, ε₂, ν₁, hε₂, H1⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
      ha
  refine ⟨ϱ₁, ε₂, ν₁, hε₂, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ ↦ ?_⟩
  have hP := H1 N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  subst hQ' hD hRℓ hWb
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  have hWh : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)))ᴴ =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext r
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hΔh : ((gaugeComplementHessian L k Ω b τ htr hb W (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a).submatrix e e)ᴴ =
      (gaugeComplementHessian L k Ω b τ htr hb W (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a).submatrix e e :=
    (isHermitian_conjTranspose_mul_mul _ (isHermitian_torusHessianMatrix b τᵣ W)).submatrix e
  have key := landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero
    hgeom (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) (fun _ _ ↦ mem_univ _) hP.1 hP.2.1
    (Q := Qb.submatrix id e) hWh hΔh
    (D := ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val).submatrix e id) rfl rfl
    (fun l hl ↦ (submatrix_bondOn_univ_mulVec_submatrix_mulVec Qb
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))) Subtype.val l).trans (hP.2.2.1 l hl))
    (fun l hl ↦ gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero hgeom
      (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) (fun _ _ ↦ mem_univ _) hP.1 hP.2.1
      (torusHessianMatrix b τᵣ W) hl)
  have hre := landau_conjTranspose_inv_gaugeForm_submatrix_equiv e
    (gaugeComplementHessian L k Ω b τ htr hb W (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) Qb
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)))
  exact ⟨hre.1.symm.trans key.1, hre.2.1.symm.trans key.2.1, hre.2.2.symm.trans key.2.2⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the thresholds `min ε₁ ε₁'` of the two theorems (the `2 × 2` matrices, depth `K = k = 1`).

**Both clauses of (45) for the constrained minimiser of the pulled form at a curved background**:
the hypotheses of `exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette` and of
`exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette` on the background hold
together at a curved background, and there `Qb H_π = 1` and `R Dᴴ H_π = 0`, with the print's
objects as defining equalities.

Exercises: (i) premise satisfiability of the two theorems' hypotheses on the background and the
objects, jointly, at one curved background; their numeric regimes are compiled in their proofs;
(iii) non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `R ≠ 0`. -/
theorem pullbackGauge_constrainedMinimizer_gauge_clauses_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      Qb * Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 1 ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₁, ε₁, ν₁, hε₁, H1⟩ := exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₂, ε₂, ν₂, hε₂, H2⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨Ω, W, ε, -, hgeom, hsep, hε, hεs, -, -, hW, -, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν (max ν₁ ν₂) (lt_min hε₁ hε₂)
      (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  refine ⟨max ν₁ ν₂, Ω, W, ε, hcurv, hne, hgeom, hε, hW,
    fun Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ ↦ ⟨?_, ?_⟩⟩
  · exact H1 (max ν₁ ν₂ + 1) 1 ((le_max_left _ _).trans (Nat.le_succ _)) 1 Ω le_rfl hgeom ϱ₁
      le_rfl (hsep ϱ₁) W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεs.trans (min_le_left _ _)) (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
  · exact (H2 (max ν₁ ν₂ + 1) 1 ((le_max_right _ _).trans (Nat.le_succ _)) 1 Ω le_rfl hgeom ϱ₂
      le_rfl (hsep ϱ₂) W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεs.trans (min_le_right _ _)) (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).2.2

end Witness

/-- info:
'LatticeGauge.Multiscale.landau_conjTranspose_inv_gaugeForm_submatrix_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms landau_conjTranspose_inv_gaugeForm_submatrix_equiv

/-- info:
'LatticeGauge.Multiscale.exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_gauge_clauses_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pullbackGauge_constrainedMinimizer_gauge_clauses_curved_witness

end LatticeGauge.Multiscale
