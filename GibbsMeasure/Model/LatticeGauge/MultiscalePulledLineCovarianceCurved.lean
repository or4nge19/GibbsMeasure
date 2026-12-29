/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovariance

/-!
# The correction of the coarse kernel of the pulled form at the print's objects

T. Bałaban, CMP 99 (1985), 389. The coarse form of the pulled operator `G⁻¹ = Δ_π + D R D* + Q* a Q`
(below (3.122), p. 420) is `(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + Hᴴ (Δ P) N (Δ P)ᴴ H`
(`exists_pullbackGauge_coarse_eq_of_plaquette`, the coarse form of (3.126) through `G₀ = T⁻¹`). The
entries of the correction are bounded here at the print's objects: the frame family of the print's
average in the adjoint representation, the print's averages on the bonds of the levels as the rows,
the part `Δ' = H - ½ Cᴴ C` as the Hermitian part of the class of rows.

* `submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq`: the operators
  `G̃ = (1 - H Q) G` and `H diag(m)` of the class of rows at the part `Δ'`, read on the links of the
  torus, are those of `T = Δ + D R Dᴴ + Qbᴴ Wb Qb`.
* `exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect` (REDUCTION to the a priori bound of
  the solution operator and to the decay of the columns, the conclusions of the class theorems at
  the print's objects): the entries of `(Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹` decay between the anchors
  of the bonds.
* `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette` (REDUCTION to the numeric regime
  of the class theorem and to the smallness of the current): the a priori bound of the solutions of
  `u = s + Θ u` at the print's objects, the first hypothesis of the reduction above;
  `exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette` (REDUCTION to the
  numeric regime of its class theorem): the columns `𝒲ᴴ H_m e_c` at the print's objects at every
  rate `λ ≤ r₃/32`, the second hypothesis.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the smallness of the current as in the class of rows; the averages of the
`1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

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

/-- **The constrained Green operator and the density kernel of the class of rows at the part `Δ'`,
read on the links of the torus** (the operators of T. Bałaban, CMP 99 (1985), 389, (3.143) and of
`H = G Q* (Q G Q*)⁻¹` at the print's `Δ_a` of (3.111), p. 417, on all links of the torus): for the
operator of the class of rows `T_c = G⁻¹(Q) + Δ'` on the bonds of the torus (`Δ' = H - ½ Cᴴ C`,
`hessianCurlDefect`, (3.10), p. 392) and `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on its links, read through
the subtype of the bonds of `univ`, `((1 - H(T_c⁻¹) Qb) T_c⁻¹)` is `(1 - H(T⁻¹) Qb) T⁻¹` and
`H(T_c⁻¹) diag(m)` is `H(T⁻¹) diag(m)`. Proof: `T_c = T` reindexed
(`multiscaleOneFormOperator_add_submatrix_eq`), `T_c⁻¹ = T⁻¹` reindexed
(`Matrix.inv_submatrix_equiv`), `Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv` and
`Matrix.constrainedMinimizer_submatrix_equiv_left`. -/
theorem submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq {n : ℕ}
    [NeZero n] {L k : ℕ} (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) (m : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ) :
    let T := torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ +
      Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb
    let Tc := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
    ((1 - constrainedMinimizer Tc⁻¹
          (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * Tc⁻¹).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
      (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ ∧
    (constrainedMinimizer Tc⁻¹
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun c ↦ ((m c : ℝ) : ℂ))).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id =
      constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)) := by
  intro T Tc
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
  have hTc : Tc = T.submatrix e e :=
    multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a
      (torusHessianMatrix b τᵣ W)
  have hinv : Tc⁻¹ = T⁻¹.submatrix e e := by
    rw [hTc]
    exact inv_submatrix_equiv T e e
  have hQ : Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      Qb.submatrix id e := rfl
  refine ⟨?_, ?_⟩
  · rw [hinv, hQ, Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv T⁻¹ Qb e]
    ext i j
    rfl
  · rw [hinv, hQ, Matrix.constrainedMinimizer_submatrix_equiv_left T⁻¹ Qb e]
    ext i j
    rfl

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION of the bound of the correction of the coarse kernel of the pulled form
    at
the print's objects to the a priori bound of the solutions of `u = s + Θ u` and to the decay of the
columns `𝒲ᴴ H m e_c`, both in the functional form of the class theorems (they are the conclusions
of the class theorems at the print's objects, in their regimes); the print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)` of
T. Bałaban, CMP 99 (1985), 389); all links of the torus stand in the place of a domain with
Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`.

**The entries of the correction of the coarse kernel of the pulled form at the print's objects**
(the coarse form `(Q G Q*)⁻¹` of `G⁻¹ = Δ_π + D R D* + Q* a Q`, below (3.122) and (3.126),
p. 420, whose kernel (3.132), p. 422, bounds): for `L ≥ 3` and `a > 0` there are `ϱ₀`, `ε₁ > 0`
and `ν₀` (those of `exists_pullbackGauge_coarse_eq_of_plaquette`) such that on every multiscale
geometry of depth `k ≤ K` of the tower torus with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, `ϱ > 1`, at
every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Qb`, `Wb`, `Q'`, `D`, `R`, `P`, `T` the
print's objects of that theorem, `T_c = G⁻¹(Qb) + Δ'` the operator of the class of rows at the part
`Δ'`, `G̃ = (1 - H(T_c⁻¹) Qb) T_c⁻¹` and `H_m = H(T_c⁻¹) diag(L^{j})`: if every solution of
`u = s + Θ u` (functional form, `Θ` through `G̃`) obeys `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-λ D(z, c₀)}`
whenever `‖s(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, and every column `𝒲ᴴ H_m e_c` obeys
`‖(𝒲ᴴ H_m e_c)(z)‖ ≤ B_c ℓ(z)^p e^{-λ D(z, a_c)}`, then with `|2p + d| θ ≤ λ/2` and the counting
condition at `λ/2`,
`L^{j(c)} L^{j(c')} ‖((Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹)(c, c')‖ ≤ 2 B_c B_{c'} e^{2 d λ}
L^{|2p + d|} κ_{λ/2} ℓ(a_c)^{2p + d} e^{-(λ/2) D(a_c, a_{c'})}`. Proof: the coarse form (3) of
`exists_pullbackGauge_coarse_eq_of_plaquette` writes the difference as `Hᴴ (Δ P) N (Δ P)ᴴ H`;
`norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect` bounds its entries, with `G̃` and `H_m`
read on the links by `submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq`, the
Landau projection a star projection and `G'`, `Δ` Hermitian. -/
theorem exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ → 1 < ϱ →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ (p : ℤ) (lam : ℝ), 0 < lam →
      ((2 * p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2 →
      2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) →
      ∀ (anc : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ι → ZMod
          (towerSize L N K)) (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ
              → ℝ),
      (∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (Rℓ *ᵥ fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W
                  * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                      ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ (Rℓ *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩))))
                y.1)
            ⟨w, mem_univ _⟩ -
          (Rℓ *ᵥ fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) Q' Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) Q' a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (Rℓ *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) →
      (∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (z : ι → ZMod
          (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (Rℓ *ᵥ fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          B c₁ * layerScale L k Ω z ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z (anc c₁)))) →
      ∀ c c' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
        (L : ℝ) ^ (c.1.1.1.1 : ℕ) * (L : ℝ) ^ (c'.1.1.1.1 : ℕ) *
          ‖((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - (Qb * T⁻¹ * Qbᴴ)⁻¹) c c'‖ ≤
        B c * (2 * B c') * (Real.exp (2 * Fintype.card ι * lam) *
          (L : ℝ) ^ (2 * p + Fintype.card ι).natAbs * layerSumConst (Fintype.card ι) L (lam / 2) *
          layerScale L k Ω (anc c) ^ (2 * p + Fintype.card ι) *
          Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (anc c) (anc c')))) := by
  obtain ⟨ϱL, εL, νL, hεL, HL⟩ := exists_pullbackGauge_coarse_eq_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  refine ⟨ϱL, εL, νL, hεL, fun N K _ hN k Ω hkK hgeom ϱ hϱ hϱ1 hsep W hW Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP T hT p lam hlam hθ hcond anc B hapr hcol c c' ↦ ?_⟩
  have hL22 := HL N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT
  refine hL22.2.2.1.elim fun N₁ hNe ↦ ?_
  have hR1 := hL22.2.2.2 N₁ hNe
  subst hWb hQ' hD hRℓ hP hT
  have hB6 := submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq b τ htr hb Ω W
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
        (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦ (L : ℝ) ^
            (c.1.1.1.1 : ℕ))
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
        Ω W c z 𝒜)) a
  have key := norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect hgeom hϱ1 hsep p hlam hθ hcond
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) N₁
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) (torusHessianMatrix b τᵣ W) _
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ _ Qb ((1 - constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
            gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N
                  K))) κ → _)))
                      * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix
                          L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
                              a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹)
    (constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
            a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ
                  ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ)))
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦ (L : ℝ) ^
        (c.1.1.1.1 : ℕ)) hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl rfl hB6.1 hB6.2
    hNe anc B hapr hcol c c'
  rw [sub_eq_iff_eq_add'.2 hR1]
  refine le_of_eq_of_le ?_ key
  rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg L) _),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg L) _)]

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows` at `p = -1` (the
rates `ν`, `t`, `μ`, the budgets, the bootstrap smallness, `δ₁ + δ₂ < 1`, the counting and rate
conditions in the separation: regime-dependent) and to the smallness of the current
`C₁ ε_J + C₂ ε_J² e^{(r/16) d} C_G̃ ≤ 1/2`; the print's averages (3.15) at the contour family are
    read
as the carrier's tower block-sum averages (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389);
all links of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the
plaquette bound in the place of (3.35); `L ≥ 3`; the regime fixes `R = 2 (d + 1) L`, `σ = ν`,
`ν' = t/2` and `e = c_H ε`.

**The a priori bound of the solution operator of the pulled form at the print's objects** (the bound
of `N = (1 - Θ)⁻¹` of T. Bałaban, CMP 99 (1985), 389, pp. 418–419, at the print's averages and the
part `Δ'`): for `L ≥ 3` and `a > 0` there are constants, bound before the volume, the depth, the
geometry, the separation and the background, and for every comparison parameter `q₂ > 0` of the
rows there are `ε_s > 0`, `ϱ_s` and `ν_s`, such that on every multiscale geometry `(k, Ω)` of the
tower torus with `k ≤ K`, `N ≥ ν_s`, separated at `ϱ ≥ ϱ_s`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_s`, and current at most `ε_J ℓ⁻³`, in the regime above, with
`Qb` the print's averages on the bonds of the levels: every solution of `u = s + Θ u`
(`Θ = Pᴴ (Δ P) - (Δ P)ᴴ G̃ (Δ P)` in functional form, `G̃ = (1 - H(T_c⁻¹) Qb) T_c⁻¹`,
`T_c = G⁻¹(Qb) + Δ'`) with `‖s(y)‖ ≤ A ℓ(y)⁻¹ e^{-(r/32) D(y, c₀)}` has
`‖u(z)‖ ≤ 2 A ℓ(z)⁻¹ e^{-(r/32) D(z, c₀)}`. Proof: the class theorem at the frame family of the
print's average in the adjoint representation (`exists_isUniformAveragingFrame_contourFrame`,
`φ = id`), the rows from conclusions (1)-(3) of `exists_towerLevelLineSum_rows_of_plaquette` at
`q₂`, `E = Δ'` Hermitian (`isHermitian_hessianCurlDefect`) with the sup form
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`, `τ_r(a⋆) = τ_r(a)` from
`map_star_of_forall_mul_star_nonneg`, the volume from `le_towerSize_of_twelve_mul_add_le`. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cρ KQ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧
    ∃ K₀ c_p δ c_g c_K lam lamK K₀' c_g' c_K' lam' lamK' C₁ C₂ lam₀ : ℝ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧
    0 ≤ c_K' ∧ 0 < lam' ∧ 0 < lamK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2
              * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2
              * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let r : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₀))) / 2)
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ (-1 : ℤ) *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2 ha (-1)
    (by decide)).elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
      h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₀' h ↦ h.elim fun c_g' h ↦
      h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₁ hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
    K₀, c_p, δ, c_g, c_K, lam, lamK, K₀', c_g', c_K', lam', lamK', C₁, C₂, lam₀,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε₂ := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HT := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min ε₂ α₁),
    max (max (max ϱK ϱK') (max ϱ₀ ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ ν₁) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hε₂ hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 εJ hεJ hJ r F₀ CGt hrl hθJ Qb hQb
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱ₀1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hε₂1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
  have h4L : 4 * (L : ℝ) ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by linarith only [hd'])
      (Nat.cast_nonneg L)).trans hϱA₂
  have he : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ε := mul_nonneg (by positivity) hε0
  have hE1 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hT' := HT N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG
    hcondG h3θ h64 hN₁ hϱ₀1 hε₂1 εJ hεJ hJ hrl
  exact fun c₀ ↦ (hT' c₀).2 hθJ

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the numeric regime of the class theorem
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` (the rates
`ν`, `t`, `μ`, the budgets, the bootstrap smallness, `δ₁ + δ₂ < 1`, the counting and rate conditions
in the separation, `r₃/32 ≤ λ_W`: regime-dependent); the print's averages (3.15) at the contour
family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)` of T. Bałaban,
CMP 99 (1985), 389); all links of the torus stand in the place of a domain with Dirichlet conditions
(p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`; the regime fixes
`R = 2 (d + 1) L`, `σ = ν`, `ν' = t/2` and `e = c_H ε`.

**The columns of the adjoint gauge defect on the density kernel at the print's objects** (the
columns read by the coarse kernel of the pulled form of T. Bałaban, CMP 99 (1985), 389, (3.132),
at the print's averages and the part `Δ'`): for `L ≥ 3` and `a > 0` there are constants, bound
before the volume, the depth, the geometry, the separation and the background, and for every
comparison parameter `q₂ > 0` of the rows there are `ε_s > 0`, `ϱ_s` and `ν_s`, such that on every
multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_s`, separated at `ϱ ≥ ϱ_s`, at
every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_s`, and current at most `ε_J ℓ⁻³`, in
the regime above, with `Qb` the print's averages on the bonds of the levels, for every rate
`λ ≤ r₃/32`, every bond-colour `c` and every site `z`,
`‖(𝒲ᴴ H_m e_c)(z)‖ ≤ C_W ε_J K_H e^{(r₃/4) d} (L^{j(c)})^{-d} ℓ(z)⁻¹ e^{-λ D(z, a_c)}`,
`H_m = H(T_c⁻¹) diag(L^{j})`, `T_c = G⁻¹(Qb) + Δ'`, `a_c` the anchor of the bond of `c`. Proof: the
class theorem at the frame family of the print's average in the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, `φ = id`) at `g = e_c`, the rows from conclusions
(1)-(3) of `exists_towerLevelLineSum_rows_of_plaquette` at `q₂`, `E = Δ'` Hermitian with the sup
    form
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`, `τ_r(a⋆) = τ_r(a)` from
`map_star_of_forall_mul_star_nonneg`, the volume from `le_towerSize_of_twelve_mul_add_le`; the rate
is lowered from `r₃/32` to `λ`. -/
theorem exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cρ KQ cH : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧
    ∃ K₃ c_p₃ δ₃ c_g₃ c_K₃ lam₃ lamK₃ K₃' c_g₃' c_K₃' lam₃' lamK₃' CW lamW : ℝ,
    0 < K₃ ∧ 0 ≤ c_p₃ ∧ 0 < δ₃ ∧ 0 ≤ c_g₃ ∧ 0 ≤ c_K₃ ∧ 0 < lam₃ ∧ 0 < lamK₃ ∧ 0 < K₃' ∧
    0 ≤ c_g₃' ∧ 0 ≤ c_K₃' ∧ 0 < lam₃' ∧ 0 < lamK₃' ∧ 0 ≤ CW ∧ 0 < lamW ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam₃ → 4 * ν ≤ lamK₃ → 4 * ν ≤ lam₃' → 4 * ν ≤ lamK₃' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₃)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε) ≤ (4 * K₃')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε) * Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ₃ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₃ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) / 2 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let F₃ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let r₃ : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₃))) / 2)
      let KH : ℝ := 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * F₃ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (r₃ / 2))
      r₃ / 32 ≤ lamW →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ lam : ℝ, lam ≤ r₃ / 32 → ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          CW * εJ * (KH * Real.exp (r₃ / 4 * Fintype.card ι) *
            (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) * layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2
    ha).elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
      h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₃' h ↦ h.elim fun c_g₃' h ↦
      h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun CW h ↦ h.elim fun lamW h ↦ h.elim fun ϱW h ↦
      h.elim fun εW h ↦ h.elim fun νW hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ,
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), hCad, hKQ, by positivity,
    K₃, c_p₃, δ₃, c_g₃, c_K₃, lam₃, lamK₃, K₃', c_g₃', c_K₃', lam₃', lamK₃', CW, lamW,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min εK εK') (min εW α₁),
    max (max (max ϱK ϱK') (max ϱW ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max ν₀ νW) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hεK hεK') (lt_min hεW hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₃ hc hy₀ ha₃ hθC hθH hcondH εJ hεJ hJ F₃ r₃ KH hrW Qb hQb lam hlam c₁ z
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨hϱK1, hϱK'1⟩, ⟨hϱW1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨hN₀, hNW⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨hεK1, hεK'1⟩, ⟨hεW1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hR2 : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    have h2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
      rw [mul_assoc]
      omega
    exact_mod_cast h2
  have h4L : 4 * (L : ℝ) ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by linarith only [hd'])
      (Nat.cast_nonneg L)).trans hϱA₂
  have he : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ε := mul_nonneg (by positivity) hε0
  have hE1 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2
      hW v x).trans_eq (by ring)
  have hW' := HW N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) _ he (isHermitian_hessianCurlDefect b τ htr hb W) hE1 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₃ hc hy₀ ha₃ hθC hθH hcondH hNW
    hϱW1 hεW1 εJ hεJ hJ hrW
  have hg : ∀ r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ, (Pi.single c₁
      1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) r' ≠ 0 → r'.1 =
          c₁.1 := by
    intro r' hr'
    by_contra hne
    exact hr' (Pi.single_eq_of_ne (fun h ↦ hne (congrArg Prod.fst h)) 1)
  have h1 := hW' c₁.1 (Pi.single c₁ 1) hg z
  have hs : √(∑ r', ‖(Pi.single c₁ 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
      Ω × κ → ℂ) r'‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c₁ fun r' hr' ↦ by simp [Pi.single_eq_of_ne hr']]
    simp
  have hX := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  rw [hs, mul_one] at hX
  refine h1.trans (le_of_eq_of_le (by rw [hs, mul_one])
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hlam
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) hX))

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette
