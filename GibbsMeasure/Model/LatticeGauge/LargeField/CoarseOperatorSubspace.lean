/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarseEnergyColour

/-!
# The coarse operator of the constrained minimiser on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (87)–(89), p. 291, and (137), p. 298, at a real subspace `𝔤` of the
self-adjoint elements which is invariant under the conjugations, for every `L ≥ 2`:
`Δ_π H_π = Qᴴ X` with `X = H_πᴴ H H_π`, `H` the Hessian. The print has
`X = (Q G Qᴴ)⁻¹ - w`; since `H_π` is in the Landau gauge, `X` is also the energy of `H_π`, and its
size follows from the decay of `H_π` and of its gradient.

* `Matrix.pullback_mul_constrainedMinimizer_eq`: the identity;
* `exists_pullbackGauge_mul_constrainedMinimizer_eq_subrepresentation`: the identity at `𝔤`;
* `exists_sqrt_sum_norm_sq_hessian_energy_mulVec_le_subrepresentation`: the energy of a localised
  lift;
* `exists_norm_energy_constrainedMinimizer_mulVec_le_subrepresentation`: the size of `X`;
* `exists_coarseOperator_norm_le_subrepresentation`: the bounds of `X`, of `Δ_π H_π` and of the
  rows `Q`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

/-- **The pulled form on its constrained minimiser is the energy of the minimiser**: let
`T = Sᴴ H S + F + Qᴴ w Q` be invertible with `Q T⁻¹ Qᴴ` invertible, and let the constrained
minimiser `H₁ = T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹` satisfy `F H₁ = 0` and `S H₁ = H₁`. Then `Sᴴ H S H₁ = Qᴴ X` and
`H₁ᴴ Sᴴ H S H₁ = X` with `X = H₁ᴴ H H₁`. -/
theorem Matrix.pullback_mul_constrainedMinimizer_eq {m γ : Type*} [Fintype m] [DecidableEq m]
    [Fintype γ] [DecidableEq γ] {H S F T : Matrix m m ℂ} {Q : Matrix γ m ℂ} {w : Matrix γ γ ℂ}
    (hTd : T = Sᴴ * H * S + F + Qᴴ * w * Q) (hT : IsUnit T.det) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hF : F * constrainedMinimizer T⁻¹ Q = 0)
    (hSH : S * constrainedMinimizer T⁻¹ Q = constrainedMinimizer T⁻¹ Q) :
    Sᴴ * H * S * constrainedMinimizer T⁻¹ Q =
        Qᴴ * ((constrainedMinimizer T⁻¹ Q)ᴴ * H * constrainedMinimizer T⁻¹ Q) ∧
      (constrainedMinimizer T⁻¹ Q)ᴴ * (Sᴴ * H * S) * constrainedMinimizer T⁻¹ Q =
        (constrainedMinimizer T⁻¹ Q)ᴴ * H * constrainedMinimizer T⁻¹ Q := by
  have e1 := Matrix.mul_constrainedMinimizer_inv_eq_of_eq_add hT hS hTd hF
  have e2 : (constrainedMinimizer T⁻¹ Q)ᴴ * (Sᴴ * H * S) * constrainedMinimizer T⁻¹ Q =
      (constrainedMinimizer T⁻¹ Q)ᴴ * H * constrainedMinimizer T⁻¹ Q := by
    calc _ = (S * constrainedMinimizer T⁻¹ Q)ᴴ * H * (S * constrainedMinimizer T⁻¹ Q) := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSH]
  have e3 : (constrainedMinimizer T⁻¹ Q)ᴴ * (Sᴴ * H * S) * constrainedMinimizer T⁻¹ Q =
      (Q * T⁻¹ * Qᴴ)⁻¹ - w := by
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ← conjTranspose_mul,
      Matrix.mul_constrainedMinimizer hS, conjTranspose_one, Matrix.one_mul]
  exact ⟨by rw [e1, ← e3, e2], e2⟩

/-- `H₁ᴴ M H₁` is symmetric if `M` is symmetric and `H₁` is real. -/
theorem Matrix.isSymm_conjTranspose_mul_mul_of_map_star_eq {m γ : Type*} [Fintype m]
    {M : Matrix m m ℂ} {H₁ : Matrix m γ ℂ} (hM : M.IsSymm) (hr : H₁.map (starRingEnd ℂ) = H₁) :
    (H₁ᴴ * M * H₁).IsSymm := by
  have hT : H₁ᴴ = H₁ᵀ := by
    ext i j
    exact congrFun (congrFun hr j) i
  rw [Matrix.IsSymm, hT, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
    Matrix.mul_assoc]

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

open scoped Matrix.Norms.L2Operator in
/-- **The identity (87) on a colour subspace, every `L ≥ 2`** (T. Bałaban, CMP 102 (1985), 277,
(87), p. 291): at a background of the class of (14), p. 280, with a small constant, `Δ_π` is
symmetric, the rows `Q` are real, and `Δ_π H_π = Qᴴ X` for the symmetric `X = H_πᴴ H H_π`, `H` the
Hessian. -/
theorem exists_pullbackGauge_mul_constrainedMinimizer_eq_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let Hπ := constrainedMinimizer Tπ⁻¹ Q
    Δπ.IsSymm ∧ Q.map (starRingEnd ℂ) = Q ∧ (Hπᴴ * H * Hπ).IsSymm ∧
      Δπ * Hπ = Qᴴ * (Hπᴴ * H * Hπ) := by
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨_, _, _, εs, εJs, ϱ₂, ν₂, -, -, -, hεs, hεJs, HM⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 (.id ℂ A) (fun _ _ _ ↦ rfl) hL ha
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  refine ⟨min ε₀ (min (min εs 1) (εJs / Y)), max ϱ₀ ϱ₂, max ν₀ ν₂,
    lt_min hε₀ (lt_min (lt_min hεs one_pos) (div_pos hεJs hY0)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨hα₀, ⟨hαε, hα1⟩, hαJ⟩ := hαs
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 (.id ℂ A) hW
  obtain ⟨hQr, hsymm, -, hHr, -, -, -, -, -, hRH, -⟩ :=
    HP N K Ω hΩ.isMultiscaleGeometry hN.1 ϱ hϱ.1 hΩ.separated_of_one_le W
      (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα₀ (sq_nonneg _))) Q hQ
  obtain ⟨hTp, hSu, -⟩ := HM N K K Ω hΩ.isMultiscaleGeometry le_rfl hN.2 ϱ hϱ.2
    hΩ.separated_of_one_le W α hα hαε hWp (Y * α) (by positivity) ((le_div_iff₀' hY0).1 hαJ)
    (by rw [hY]; exact hWJ) Q hQ
  intro Q' H D R Sπ Δπ Tπ Hπ
  have hRH' : R * Dᴴ * Hπ = 0 := hRH
  have hF : D * R * Dᴴ * Hπ = 0 := by
    calc D * R * Dᴴ * Hπ = D * (R * Dᴴ * Hπ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRH', Matrix.mul_zero]
  have hSH : Sπ * Hπ = Hπ := by
    have h1 : D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a * Hπ =
        D * (multiscaleOperatorOn univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ *
          (R * Dᴴ * Hπ) := by
      simp only [multiscaleLandauGauge, Matrix.mul_assoc, R, D]
    rw [Matrix.sub_mul, Matrix.one_mul, h1, hRH', Matrix.mul_zero, sub_zero]
  obtain ⟨he1, he2⟩ := Matrix.pullback_mul_constrainedMinimizer_eq (T := Tπ) rfl
    (hTp.isUnit.map detMonoidHom) hSu hF hSH
  exact ⟨hsymm, hQr, he2 ▸ isSymm_conjTranspose_mul_mul_of_map_star_eq hsymm hHr, he1⟩

/-- **The energy of a localised lift on a colour subspace**: for `λ > 0`, `C ≥ 0` there are `K₁ ≥ 0`
and `ϱ₀` such that for a multiscale geometry with separation `ϱ ≥ ϱ₀`, a background with
`|∂W(p) - 1| ≤ α ℓ(p)⁻²`, `α ≤ 1`, and every matrix `M` from the bonds of the levels to the links
with the decay `λ` and the constant `C` of `sqrt_sum_norm_sq_conjTranspose_mul_mul_mulVec_le`,
`‖(Mᴴ H M v)_c‖ ≤ K₁ m_c⁻⁴ β` if `‖v_c‖ ≤ m_c^d β`; `H` is the Hessian. -/
theorem exists_sqrt_sum_norm_sq_hessian_energy_mulVec_le_subrepresentation
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {L : ℕ} (hL : 2 ≤ L) {lam CM : ℝ} (hlam : 0 < lam)
    (hCM : 0 ≤ CM) :
    ∃ K₁ ϱ₀ : ℝ, 0 ≤ K₁ ∧ ∀ {n : ℕ} [NeZero n] (K : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L K Ω → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < K → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod n) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ 1 →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
    ∀ M : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L K Ω × κ) ℂ,
      (∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L K Ω)
        (g : LevelBond (univ : Finset (ι → ZMod n)) L K Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
        let v := (M * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L K Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g
        ∀ (x : ι → ZMod n) (ν : ι),
          ‖euclideanField v (x, ν)‖ ≤ CM * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) K Ω x (if layer K Ω u.1.1.2 = u.1.1.1 then
              u.1.1.2 else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
              √(∑ r, ‖g r‖ ^ 2) ∧
          ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ
              fun s ↦ v ((s.1, ν), s.2)) (x, μ')‖ ≤
            CM * ((layerScale L K Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) K Ω x (if layer K Ω u.1.1.2 = u.1.1.1 then
              u.1.1.2 else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
              √(∑ r, ‖g r‖ ^ 2)) →
    ∀ (v : LevelBond (univ : Finset (ι → ZMod n)) L K Ω × κ → ℂ) (β : ℝ), 0 ≤ β →
      (∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ c, √(∑ i, ‖((Mᴴ * torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ
          univ W * M) *ᵥ v) (c, i)‖ ^ 2) ≤ K₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
        4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH0 : 0 ≤ cH := by rw [hcH]; positivity
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℕ, Rr = 2 * (Fintype.card ι + 1) * L := ⟨_, rfl⟩
  have hR2 : (2 : ℝ) ≤ (Rr : ℝ) := by
    rw [hRr]
    exact_mod_cast (show 2 ≤ 2 * (Fintype.card ι + 1) * L by nlinarith)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (2 * (Fintype.card ι : ℝ) ^ 2 +
      Fintype.card ι * cH * Real.exp (lam * (Rr * L))) * CM ^ 2 *
        (Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ ((-2 : ℤ) + Fintype.card ι).natAbs *
          layerSumConst (Fintype.card ι) L (lam / 2)) *
        (L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 4))) := ⟨_, rfl⟩
  have hs1 := layerSumConst_nonneg (Fintype.card ι) L (lam / 2)
  have hs2 := layerSumConst_nonneg (Fintype.card ι) L (lam / 4)
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 16 * ((Fintype.card ι : ℝ) + 1) * Real.log L := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZl : 0 ≤ Z / lam := by positivity
  refine ⟨K₁, max (2 * ((Rr : ℝ) + 1) * L) (max (4 * L) (2 + (Z / lam + Z))), hK₁0,
    fun {n} _ K Ω hgeom ϱ hϱ hsep W α hα hα1 hWp M hM v β hβ hv c ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱR, hϱ4, hϱZ⟩ := hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hu : 0 < ϱ - 1 := by linarith
  have hu1 : Z ≤ ϱ - 1 := by linarith
  have hu2 : Z ≤ lam * (ϱ - 1) := by
    have h1 : Z / lam ≤ ϱ - 1 := by linarith
    rwa [div_le_iff₀' hlam] at h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  rw [hZ] at hu1 hu2
  have hE := fun (v : ((ι → ZMod n) × ι) × κ → ℂ)
      (x : (ι → ZMod n) × ι) ↦
    (norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup L K Ω b h𝔤 τ
      htr hb W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hα hgeom.one_le
      hgeom.nested hsep hϱ4 hR2 hWp v x).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (show _ ≤ cH by
          rw [hcH]
          calc _ = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
                (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
                  2 ^ Fintype.card ι))) * α := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) hα1) (sq_nonneg _))
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  have hnat : ((((-2 : ℤ) + Fintype.card ι).natAbs : ℕ) : ℝ) ≤ Fintype.card ι + 2 := by
    exact_mod_cast (show ((-2 : ℤ) + Fintype.card ι).natAbs ≤ Fintype.card ι + 2 by omega)
  have h := sqrt_sum_norm_sq_conjTranspose_mul_mul_mulVec_le (fun l ↦ ρ𝔤 (W l)) hgeom hϱ1 hsep
    (R := (Rr : ℝ)) (e := cH) (lam := lam) (Nat.cast_nonneg _)
    (le_trans (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hϱR) hcH0 hlam
    (by
      rw [← mul_div_assoc, div_le_iff₀ hu]
      have := mul_le_mul_of_nonneg_right hnat hlog
      nlinarith)
    (by rw [div_le_iff₀ hu]; nlinarith) (by nlinarith) _ hE
    M hCM hM hβ v hv c
  rw [hK₁]
  exact h

open scoped Matrix.Norms.L2Operator in
/-- **The size of the coarse operator on a colour subspace, every `L ≥ 2`**: in the situation of
`exists_coarseOperator_norm_le_subrepresentation`, with `X = H_πᴴ H H_π`, `‖(X v)_c‖ ≤ K m_c⁻⁴ β` if
`‖v_c‖ ≤ m_c^d β`. -/
theorem exists_norm_energy_constrainedMinimizer_mulVec_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ Kc αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Kc ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let Hπ := constrainedMinimizer Tπ⁻¹ Q
    ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) (β : ℝ),
        0 ≤ β → (∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
        ∀ c, √(∑ i, ‖((Hπᴴ * H * Hπ) *ᵥ v) (c, i)‖ ^ 2) ≤
          Kc * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
  obtain ⟨lam, C₀, C₁, εs, εJs, ϱ₂, ν₂, hlam, hC₀, hC₁, hεs, hεJs, HM⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 (.id ℂ A) (fun _ _ _ ↦ rfl) hL ha
  have hCM : 0 ≤ C₀ + C₁ * εJs := by positivity
  obtain ⟨K₁, ϱ₁, hK₁, HE⟩ := exists_sqrt_sum_norm_sq_hessian_energy_mulVec_le_subrepresentation
    (ι := ι) b τ htr hb h𝔤 hL hlam hCM
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  refine ⟨K₁, min (min εs 1) (εJs / Y), max ϱ₂ ϱ₁, ν₂, hK₁,
    lt_min (lt_min hεs one_pos) (div_pos hεJs hY0),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hαε, hα1⟩, hαJ⟩ := hαs
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 (.id ℂ A) hW
  obtain ⟨-, -, hM⟩ := HM N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ hϱ.1 hΩ.separated_of_one_le W
    α hα hαε hWp (Y * α) (by positivity) ((le_div_iff₀' hY0).1 hαJ) (by rw [hY]; exact hWJ) Q hQ
  have hCle : C₀ + C₁ * (Y * α) ≤ C₀ + C₁ * εJs :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_div_iff₀' hY0).1 hαJ) hC₁)
  refine HE K Ω hΩ.isMultiscaleGeometry ϱ hϱ.2 hΩ.separated_of_one_le W α hα hα1 hWp _
    fun u g hg x ν ↦ ?_
  have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  obtain ⟨k₁, k₂⟩ := hM u g hg x ν
  exact ⟨k₁.trans (by gcongr), fun μ' ↦ (k₂ μ').trans (by gcongr)⟩

open scoped Matrix.Norms.L2Operator in
/-- **The coarse operator of the constrained minimiser on a colour subspace, every `L ≥ 2`**
(T. Bałaban, CMP 102 (1985), 277, (87), p. 291, and (137), p. 298): `𝔤` is a real subspace of the
self-adjoint elements invariant under the conjugations. There are `K_c ≥ 0`, `α_* > 0`, `ϱ_*`,
`ν_*`, all bound before the volume, the depth, the domain sequence and the background, such that at
every background of the class of (14), p. 280, `α ≤ α_*`, with `m_c = L^{j(c)}` the scale of a bond
of the levels and `H_π` the constrained minimiser of the pulled form on `𝔤`-valued fields:
`Δ_π H_π = Qᴴ X` for a symmetric `X`; if `‖v_c‖ ≤ m_c^d β` then `‖(X v)_c‖ ≤ K_c m_c⁻⁴ β` and
`‖(Δ_π H_π v)(x)‖ ≤ K_c ℓ(x)⁻³ β`; and if `ℓ(x) ‖v(x)‖ ≤ β` then `‖(Q v)_c‖ ≤ K_c m_c^d β`. -/
theorem exists_coarseOperator_norm_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ Kc αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Kc ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    ∃ X : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      X.IsSymm ∧ Δπ.IsSymm ∧ Q.map (starRingEnd ℂ) = Q ∧
      Δπ * constrainedMinimizer Tπ⁻¹ Q = Qᴴ * X ∧
      (∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) (β : ℝ),
        0 ≤ β → (∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
        (∀ c, √(∑ i, ‖(X *ᵥ v) (c, i)‖ ^ 2) ≤ Kc * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β) ∧
        ∀ x, ‖euclideanField ((Δπ * constrainedMinimizer Tπ⁻¹ Q) *ᵥ v) x‖ ≤
          Kc * (layerScale L K Ω x.1 ^ 3)⁻¹ * β) ∧
      ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (β : ℝ), 0 ≤ β →
        (∀ x ν, layerScale L K Ω x * ‖euclideanField v (x, ν)‖ ≤ β) →
        ∀ c, √(∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) ≤
          Kc * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨K₁, α₀, ϱ₀, ν₀, hK₁0, hα₀, HX⟩ :=
    exists_norm_energy_constrainedMinimizer_mulVec_le_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL ha
  obtain ⟨α₂, ϱ₂, ν₂, hα₂, HI⟩ :=
    exists_pullbackGauge_mul_constrainedMinimizer_eq_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL ha
  obtain ⟨KQ, _, hKQ, -, HR⟩ :=
    exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b hτ hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, HR⟩ := HR 1 one_pos
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℕ, Rr = 2 * (Fintype.card ι + 1) * L := ⟨_, rfl⟩
  have hs3 := layerSumConst_nonneg (Fintype.card ι) L 1
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = KQ * (L : ℝ) ^ 3 *
      Real.exp (((Rr : ℝ) + 1) * L + Fintype.card ι) *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℝ, K₃ = KQ * L *
      Real.exp (((Fintype.card ι : ℝ) + 2) * (((Rr : ℝ) + 1) * L + Fintype.card ι)) *
        (Fintype.card ι * ((L : ℝ) ^ Fintype.card ι * layerSumConst (Fintype.card ι) L 1)) :=
    ⟨_, rfl⟩
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 16 * ((Fintype.card ι : ℝ) + 1) * Real.log L := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  refine ⟨K₁ + K₂ * K₁ + K₃, min α₀ (min α₁ α₂),
    max (max ϱ₀ (max ϱ₁ ϱ₂)) (max (2 * ((Rr : ℝ) + 1) * L) (2 + Z)),
    max ν₀ (max ν₁ ν₂), by positivity, lt_min hα₀ (lt_min hα₁ hα₂),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hϱ₀, hϱ₁, hϱ₂⟩, hϱR, hϱZ⟩ := hϱ
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hϱ1 : 1 < ϱ := by linarith
  have hu : 0 < ϱ - 1 := by linarith
  have hu1 : Z ≤ ϱ - 1 := by linarith
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  rw [hZ] at hu1
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨hr1, -, hr3, -⟩ := HR N K K Ω hgeom le_rfl hN.2.1 ϱ hϱ₁ hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W (fun p ↦ (hWp p).trans
      (div_le_div_of_nonneg_right hαs.2.1 (sq_nonneg _))) Q hQ
  have hcoarse := HX N K Mc hN.1 ϱ Ω hΩ hϱ₀ W α hα hαs.1 hW Q hQ
  obtain ⟨hsymm, hQr, hXs, he1⟩ := HI N K Mc hN.2.2 ϱ Ω hΩ hϱ₂ W α hα hαs.2.2 hW Q hQ
  intro Q' H D R Sπ Δπ Tπ
  have hsub : 0 ≤ K₂ * K₁ := mul_nonneg hK₂0 hK₁0
  refine ⟨_, hXs, hsymm, hQr, he1, fun v β hβ hv ↦ ⟨fun c ↦ ?_, fun x ↦ ?_⟩,
    fun v β hβ hv c ↦ ?_⟩
  · refine (hcoarse v β hβ hv c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (inv_nonneg.2 (by positivity))) hβ)
  · rw [he1, ← mulVec_mulVec]
    have h2 := norm_conjTranspose_mulVec_le_of_rows Q hgeom hϱ1 hsep (R := Rr) hϱR (by nlinarith)
      hKQ (fun c x hx ↦ hr1 c x (by rw [hRr] at hx; exact hx)) hr3 (β := K₁ * β) (by positivity)
      _ (fun c ↦ (hcoarse v β hβ hv c).trans_eq (by ring)) x
    rw [← hK₂] at h2
    have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x.1
    refine h2.trans ?_
    calc K₂ * (layerScale L K Ω x.1 ^ 3)⁻¹ * (K₁ * β) =
          K₂ * K₁ * (layerScale L K Ω x.1 ^ 3)⁻¹ * β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (inv_nonneg.2 (by positivity))) hβ
  · have h2 := sqrt_sum_norm_sq_mulVec_le_of_rows Q hgeom hϱ1 hsep (R := Rr) hϱR
      (by rw [div_le_iff₀ hu]; nlinarith) (by nlinarith)
      hKQ (fun c x hx ↦ hr1 c x (by rw [hRr] at hx; exact hx)) hr3 hβ v hv c
    rw [← hK₃] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) hβ)

end LatticeGauge.Multiscale
