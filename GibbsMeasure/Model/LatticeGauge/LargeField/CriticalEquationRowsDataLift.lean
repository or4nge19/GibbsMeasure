/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSolution
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetDataBound

/-!
# The configuration `H₁ B` of CMP 102 (101)–(103) at the rows

T. Bałaban, CMP 102 (1985), 277, (75), (99)–(103), Proposition 6: at the rows
`G x = (Qb c(x), R D⋆ c(x))` the minimiser `H₁ = constrainedMinimizer G₁ Qb` of the form
`G₁⁻¹ = (1 - P Dᴴ)ᴴ (Δ - Ξ) (1 - P Dᴴ) + D R Dᴴ + Qbᴴ Wb Qb` (`Ξ` the second jets at the
multiplier from the current) lifts to the print's `H₁ B`: `Q H₁ B = B`, `R D⋆ H₁ B = 0` and
`⟨δA′, Δ₁ H₁ B⟩ = 0`, with the bound (103) in the norm (115).

* `norm_ofFun_covariantGradScaling_sum_smul_le`: the norm (115) of a field from the pointwise
  bounds of its coordinates and of their covariant differences;
* `exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette`: `Qb H₁ = 1`, `R Dᴴ H₁ = 0`, and
  `H₁ b` is orthogonal to `ker Qb ∩ ker (R Dᴴ)` for `Δ_π - Ξ`;
* `exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows`: the form `β` of (99) is the
  bilinear form of `Δ_π - Ξ`;
* `exists_constrainedMinimizer_lift_of_rows`: `H₁ B` with the bound (103) in the norm (115).
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Lift

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The norm (115) of a field from the bounds of its coordinates**: the field
`Y(l) = ∑_a u(l, a) b_a` with `|u(x, ν)| ≤ B ℓ(x)⁻¹` and `|D_{μ'} u(·, ν)(x)| ≤ B' ℓ(x)⁻²` has
`‖Y‖ ≤ (∑_a ‖b_a‖) (L B + L² B')` in the norm of `covariantGradScaling` at the weights
`L^{j(l)}`, `L^{2 j(l)}` (`pow_linkLayer_le_mul_layerScale`). -/
theorem norm_ofFun_covariantGradScaling_sum_smul_le (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) {N K k : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hv : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField u (x, ν)‖ ≤ B * (layerScale L k Ω x)⁻¹)
    (hg : ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ
        fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u ((s.1, ν₁), s.2)) (x, μ')‖ ≤
        B' * (layerScale L k Ω x ^ 2)⁻¹) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _))
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ a, u ((l.site, l.dir), a) • (b a : A))‖ ≤
      (∑ a, ‖(b a : A)‖) * (L * B + L ^ 2 * B') :=
  norm_ofFun_covariantGradScaling_sum_smul_le_of_conjRep
    (𝔤 := selfAdjoint.submodule ℝ A) b τ hτ hb hgeom hsep hϱ W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) u hB hB' hv hg

end Lift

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

include htr hb in
/-- **The minimiser of `G₁` is the print's `H₁`** (T. Bałaban, CMP 102 (1985), 277, (101)–(102)):
in the regime of `exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette`, the minimiser
`H₁ = constrainedMinimizer G₁ Qb` of `G₁⁻¹ = (1 - P Dᴴ)ᴴ (Δ - Ξ) (1 - P Dᴴ) + D R Dᴴ + Qbᴴ Wb Qb`
has `Qb H₁ = 1`, `R Dᴴ H₁ = 0`, and `y ⬝ᵥ (Δ_π - Ξ) (H₁ b) = 0` for `Qb y = 0 = R Dᴴ y`: the
print's `Q H₁ B = B`, `R D⋆ H₁ B = 0`, `⟨δA′, Δ₁ H₁ B⟩ = 0`. Proof:
`Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec` at the Landau data of `Q'`, the positivity
of `G₁⁻¹`, and `Δ_π = (1 - P Dᴴ)ᴴ Δ (1 - P Dᴴ)` (`gaugeComplementHessian_eq_pullback`). -/
theorem exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ Bs : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < Bs ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      Qb * Matrix.constrainedMinimizer ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
          (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 1 ∧
      Rℓ * Dᴴ * Matrix.constrainedMinimizer ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
          (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
      ∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, Qb *ᵥ y = 0 → (Rℓ * Dᴴ) *ᵥ y = 0 →
        ∀ v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          y ⬝ᵥ ((gaugeComplementHessian L k Ω b τ htr hb W Q' a - Ξ) *ᵥ
            (Matrix.constrainedMinimizer ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
              (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ v)) = 0 := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₂, ε₂, Bs, ν₂, hε₂, hBs, H2⟩ :=
    exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
      ha
  refine ⟨max ϱ₀ ϱ₂, min ε₁ ε₂, Bs, max ν₀ ν₂, lt_min hε₁ hε₂, hBs,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP φm Bφ hBφ0
      hBφs hφ hφr Ξ hΞ ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K ((le_max_left _ _).trans hN) k Ω hkK hgeom ϱ
    ((le_max_left _ _).trans hϱ) hsep W (fun p ↦ (hW p).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Qb hQb
  have hT₁ := (H2 N K ((le_max_right _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_right _ _).trans hϱ)
    hsep W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ _ rfl).2.1
  obtain ⟨-, hS₀⟩ := HT _ rfl
  have hS₁ := hT₁.isUnit_det_mul_inv_mul_conjTranspose
    (Matrix.injective_vecMul_of_mul_eq_one (Matrix.mul_constrainedMinimizer hS₀))
  -- the reality of the colour field, `Q'`, `Qb`, `D`, `R` and `P`
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily k Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hDr : D.map (starRingEnd ℂ) = D := by
    subst hD
    rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
  have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
    subst hRℓ
    exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
  have hPDr : (P * Dᴴ).map (starRingEnd ℂ) = P * Dᴴ := by
    rw [hP]
    simp only [Matrix.map_mul, Matrix.map_nonsing_inv (starRingEnd ℂ),
      conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr, hRr,
      map_starRingEnd_multiscaleOperatorOn univ hU' hQ'r a]
  have hEr : (1 - P * Dᴴ).map (starRingEnd ℂ) = 1 - P * Dᴴ := by
    ext i j
    have h := congrFun (congrFun hPDr i) j
    simp only [Matrix.map_apply] at h ⊢
    rw [Matrix.sub_apply, map_sub, h, Matrix.one_apply]
    split_ifs <;> simp
  -- the Landau data of `Q'` and the minimiser of the pulled form
  subst hWb hQ' hD hRℓ hP
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hPr := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a hK
  have hM := Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD rfl (X := torusHessianMatrix b τᵣ W) (Y := Ξ)
    rfl hT₁.isHermitian.eq (hT₁.isUnit.map detMonoidHom) hS₁ hQbr hEr
  refine ⟨hM.1, hM.2.1, fun y hy hRy v ↦ ?_⟩
  rw [gaugeComplementHessian_eq_pullback]
  exact hM.2.2 y hy hRy v

include htr hb in
/-- **The form `β` of CMP 102 (99) is the bilinear form of `Δ_π - Ξ` at the rows** (T. Bałaban,
CMP 102 (1985), 277, (79), (99): `⟨A′, Δ₁ A″⟩ = ⟨A′, Δ_π A″⟩ - ⟨H C^{(2)}(A′, A″), J⟩`): there are
thresholds, chosen before the volume, such that at every background of the class (14) at
`0 ≤ α ≤ α_*`, `β(δ, x) = c(δ) ⬝ᵥ (Δ_π - Ξ) c(x)` for the second-jet matrix `Ξ` at the multiplier
from the current, `c` the coordinates in `b.ofSelfAdjoint`. Proof: the second jets in coordinates
(`exists_apply_toFun_secondJet_eq_dotProduct_of_layer`, `J` real on the columns of `H`), the
symmetry of `Δ_π` (`isSymm_gaugeComplementHessian`) and of `Ξ` (Hermitian,
`exists_towerLevelLineSum_rows_of_plaquette`, and real). -/
theorem exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
          (∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
              (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
                ⟨j, c'⟩))).re else 0 : ℝ) : ℂ)) →
          ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
              (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
            Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
                fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                  (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                    0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                      ℝ) : ℂ)) →
          ∀ δ x : ScaledSup S, β δ x =
            (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
              ((gaugeComplementHessian L K Ω b τ htr hb W Q' a - Ξ) *ᵥ
                fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) := by
  obtain ⟨α₀, hα₀, ν₂, H2⟩ :=
    exists_apply_toFun_secondJet_eq_dotProduct_of_layer (ι := ι) (A := A) b (by omega : 2 ≤ L)
  obtain ⟨_KQ, _CΞ, -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  refine ⟨min α₀ α₁, max (2 * (Fintype.card ι + 1) * L) ϱ₁, max ν₂ ν₁, lt_min hα₀ hα₁,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β φm hφm Ξ hΞ δ x
  have hL1 : 1 ≤ L := by omega
  have hα₀' : α ≤ α₀ := hαα.trans (min_le_left _ _)
  have hα1' : α ≤ α₁ := hαα.trans (min_le_right _ _)
  have hϱ2 : 2 * (Fintype.card ι + 1) * L ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hN₂ : ν₂ ≤ N := (le_max_left _ _).trans hN
  have hN₁ : ν₁ ≤ N := (le_max_right _ _).trans hN
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hα1' (sq_nonneg _))
  -- `Ξ` is Hermitian and real, hence symmetric
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have Hc := H7q N K K Ω hΩ.isMultiscaleGeometry le_rfl hN₁ ϱ hϱ₁ hΩ.separated_of_one_le
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W hWα Qb hQb
  have hherm := Hc.2.2.2.2.2 φm hreal
  rw [← hΞ] at hherm
  have hreal' : ∀ c i, starRingEnd ℂ (φm c i) = φm c i := fun c i ↦ hreal c i
  have hΞr : Ξ.map (starRingEnd ℂ) = Ξ := by
    rw [hΞ]
    ext p q
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hreal', Complex.conj_ofReal]
  have hΞs := hherm.isSymm_of_map_starRingEnd hΞr
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
  have hGs := isSymm_gaugeComplementHessian L K Ω b τ htr hb W hQ'r a
  have key : ∀ u w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (1 / 2 : ℂ) * (u ⬝ᵥ (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ w) +
        w ⬝ᵥ (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ u) -
          (u ⬝ᵥ (Ξ *ᵥ w) + w ⬝ᵥ (Ξ *ᵥ u))) =
        w ⬝ᵥ ((gaugeComplementHessian L K Ω b τ htr hb W Q' a - Ξ) *ᵥ u) := fun u w ↦ by
    rw [dotProduct_mulVec u, dotProduct_comm _ w, ← mulVec_transpose, hGs.eq,
      dotProduct_mulVec u Ξ, dotProduct_comm _ w, ← mulVec_transpose, hΞs.eq, sub_mulVec,
      dotProduct_sub]
    ring
  -- the current columns through `H` are real
  have hH₀r : H₀.map (starRingEnd ℂ) = H₀ := by
    have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
      subst hQb
      ext r p
      simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
    have hWbr : Wb.map (starRingEnd ℂ) = Wb := by
      rw [hWb, Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
      simp only [Complex.conj_ofReal]
    have hm := (map_starRingEnd_pulledInverse_and_constrainedMinimizer L K Ω b τ htr hb W hQ'r a
      hQbr hWbr).2
    subst hD hRℓ
    rw [hH₀, Matrix.map_mul, ← Matrix.submatrix_map, hm,
      Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
    simp only [map_pow, map_natCast]
  have hHs : ∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w)) :=
    toFun_retainedLift_star S b (retainedBonds L N K Ω) hH₀r
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have hJr : ∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : κ),
      (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).im = 0 := fun s i ↦ by
    have hy : star (fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩) =
        fun j c' ↦ (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩ := by
      funext j c'
      simp only [Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp only [selfAdjoint.star_val_eq, star_zero]
    have h1 := fderiv_weightedWilsonActionC_zero_star (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) hτs W (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩))
    rw [← hHs, hy] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  have hid := H2 N K Mc hN₂ ϱ Ω hΩ hϱ2 W α hα hα₀' hWp S H (fderiv ℂ Act 0) hJr φm hφm Ξ hΞ
  have hid' : ∀ x δ : ScaledSup S,
      fderiv ℂ Act 0 (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ))) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) := hid
  have hT : ∀ z, T z = ScaledSup.toFun z := fun _ ↦ rfl
  change (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ
    (fderiv ℂ Φ) 0 x δ + fderiv ℂ (fderiv ℂ Φ) 0 δ x)))) = _
  rw [hP, hP]
  simp only [map_add, hT, ScaledSup.toFun_add]
  rw [hid' x δ, hid' δ x]
  exact key _ _

open scoped Matrix.Norms.L2Operator in
/-- **The configuration `H₁ B` of CMP 102 (101)–(103) at the rows, with the bound (103) in the norm
(115)** (T. Bałaban, CMP 102 (1985), 277, (75), (101)–(103)): there are `K₁ ≥ 0` and thresholds,
chosen before the volume, such that at every background of the class (14) at `0 ≤ α ≤ α_*`, for
every datum `v` of the averages with `m_c^{-d} |v(c)| ≤ B` (the print's `|B|`, in the sum
normalisation of `Qb`, a READING as in
`exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds`) there is `H₁ B` with
`G (H₁ B) = (v, 0)` (`Q H₁ B = B`, `R D⋆ H₁ B = 0`), `β(δ, H₁ B) = 0` on `ker G`
(`⟨δA′, Δ₁ H₁ B⟩ = 0`), and `‖H₁ B‖ ≤ K₁ B`. Proof: the lift of `H₁ v`, `H₁` the minimiser of
`G₁⁻¹` at the second jets of the current
(`exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette`,
`exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows`), with the bound (103)
(`exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds`) and
`norm_ofFun_covariantGradScaling_sum_smul_le`. -/
theorem exists_constrainedMinimizer_lift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₁ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) (Bv : ℝ),
            0 ≤ Bv → (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
            ∃ HB : ScaledSup S, G HB = (v, 0) ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧ ‖HB‖ ≤ K₁ * Bv := by
  obtain ⟨B₀', Bs₃, εs₃, εJs₃, ϱs₃, νs₃, hB₀', hBs₃, hεs₃, hεJs₃, H103⟩ :=
    exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨ϱ₄, ε₄, Bs₄, ν₄, hε₄, hBs₄, HM⟩ :=
    exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨αs₅, ϱs₅, νs₅, hαs₅, HB1⟩ :=
    exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows b τ htr hb (ι := ι) (κ := κ) hL
      ha
  obtain ⟨M₁, αs₆, ϱs₆, νs₆, hM₁, hαs₆, HCM⟩ := exists_norm_currentMultiplier_le_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  have hM1p : 0 < M₁ + 1 := by linarith
  have hSb0 : 0 ≤ ∑ c, ‖(b c : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨(∑ c, ‖(b c : A)‖) * (L * B₀' + L ^ 2 * B₀'),
    min (min αs₅ αs₆) (min (min εs₃ ε₄) (min (min 1 (εJs₃ / ((‖proj‖ + 1) *
      (1 + Fintype.card ι)))) (min Bs₃ Bs₄ / (M₁ + 1)))),
    max (max ϱs₃ ϱ₄) (max ϱs₅ (max ϱs₆ 1)), max (max νs₃ ν₄) (max νs₅ νs₆), by positivity,
    lt_min (lt_min hαs₅ hαs₆) (lt_min (lt_min hεs₃ hε₄) (lt_min (lt_min one_pos
      (div_pos hεJs₃ hd1)) (div_pos (lt_min hBs₃ hBs₄) hM1p))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef v Bv hBv hv
  -- the thresholds
  simp only [le_min_iff] at hαα
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hα₅, hα₆⟩, ⟨hαε₃, hαε₄⟩, ⟨hαone, hαJ⟩, hαB⟩ := hαα
  obtain ⟨⟨hϱ₃, hϱ₄⟩, hϱ₅, hϱ₆, hϱ1⟩ := hϱ
  obtain ⟨⟨hN₃, hN₄⟩, hN₅, hN₆⟩ := hN
  have hL1 : 1 ≤ L := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  -- the background: plaquettes and current
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hW₄ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₄ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hαε₄ (sq_nonneg _))
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJs₃ := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJs₃ := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJs₃ := h2
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (by linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  -- the multiplier from the current: its class and its reality
  obtain ⟨φm, hφm⟩ : ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ) := ⟨_, fun _ _ ↦ rfl⟩
  have hclass := HCM N K Mc hN₆ ϱ Ω hΩ hϱ₆ W α hα hα₆ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS φm hφm
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have hBφ0 : 0 ≤ α * M₁ := mul_nonneg hα hM₁
  have hBφ : α * M₁ ≤ min Bs₃ Bs₄ :=
    calc α * M₁ ≤ α * (M₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hα
      _ ≤ min Bs₃ Bs₄ / (M₁ + 1) * (M₁ + 1) := mul_le_mul_of_nonneg_right hαB hM1p.le
      _ = min Bs₃ Bs₄ := div_mul_cancel₀ _ hM1p.ne'
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Pm = D * (multiscaleOperatorOn univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ := ⟨_, rfl⟩
  -- `H₁ = constrainedMinimizer G₁ Qb`: its rows, its orthogonality and the bound (103)
  have hM := HM N K hN₄ K Ω le_rfl hgeom ϱ hϱ₄ hsep W hW₄ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Pm
    hPm φm (α * M₁) hBφ0 (hBφ.trans (min_le_right _ _)) hclass hreal Ξ hΞ
  have h103 := H103 N K K Ω hgeom le_rfl hN₃ ϱ hϱ₃ hsep W α hα hαε₃ hWp _ hεJ0 hJc hJ Qb hQb Wb
    hWb Q' hQ' D hD Rℓ hRℓ Pm hPm φm (α * M₁) hBφ0 (hBφ.trans (min_le_left _ _)) hclass hreal Ξ hΞ
    v Bv hBv hv
  obtain ⟨u, hu⟩ : ∃ u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      u = Matrix.constrainedMinimizer ((1 - Pm * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
        (1 - Pm * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ v := ⟨_, rfl⟩
  have hc : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (T (ScaledSup.ofFun S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ c, u ((l.site, l.dir), c) • (b c : A))) ⟨r.1.1, r.1.2⟩) r.2) = u := by
    funext r
    have e : ∑ c, u ((r.1.1, r.1.2), c) • (b c : A) =
        ∑ c, u ((r.1.1, r.1.2), c) • b.ofSelfAdjoint c := by
      simp only [Module.Basis.ofSelfAdjoint_apply]
    change b.ofSelfAdjoint.repr (∑ c, u ((r.1.1, r.1.2), c) • (b c : A)) r.2 = u r
    rw [e, Module.Basis.repr_sum_self]
  refine ⟨ScaledSup.ofFun S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
    ∑ c, u ((l.site, l.dir), c) • (b c : A)), ?_, fun δ hδ ↦ ?_, ?_⟩
  · rw [hGdef, hc, hu, Matrix.mulVec_mulVec, hM.1, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      hM.2.1, Matrix.zero_mulVec]
  · have hδ' := (hGdef δ).symm.trans hδ
    have h1 : Qb *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T δ ⟨r.1.1, r.1.2⟩) r.2) = 0 := congrArg Prod.fst hδ'
    have h2 : (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T δ ⟨r.1.1, r.1.2⟩) r.2) = 0 := congrArg Prod.snd hδ'
    have hB := HB1 N K Mc hN₅ ϱ Ω hΩ hϱ₅ W α hα hα₅ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S
      hS P hP φm hφm Ξ hΞ δ (ScaledSup.ofFun S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ c, u ((l.site, l.dir), c) • (b c : A)))
    have hB' : β δ (ScaledSup.ofFun S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ c, u ((l.site, l.dir), c) • (b c : A))) =
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (T δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          ((gaugeComplementHessian L K Ω b τ htr hb W Q' a - Ξ) *ᵥ
            fun r ↦ b.ofSelfAdjoint.repr (T (ScaledSup.ofFun S
              (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                ∑ c, u ((l.site, l.dir), c) • (b c : A))) ⟨r.1.1, r.1.2⟩) r.2) := hB
    rw [hB', hc, hu]
    exact hM.2.2 _ h1 h2 v
  · subst hS
    have hR1 := norm_ofFun_covariantGradScaling_sum_smul_le b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb hgeom hsep hϱ1 W u (mul_nonneg hB₀' hBv)
      (mul_nonneg hB₀' hBv) (fun x ν ↦ by rw [hu]; exact h103.1 x ν)
      (fun x ν μ' ↦ by rw [hu]; exact h103.2 x ν μ')
    exact hR1.trans (le_of_eq (by ring))

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_ofFun_covariantGradScaling_sum_smul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_ofFun_covariantGradScaling_sum_smul_le

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_spec_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_apply_eq_dotProduct_gaugeComplementHessian_sub_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_constrainedMinimizer_lift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_constrainedMinimizer_lift_of_rows
