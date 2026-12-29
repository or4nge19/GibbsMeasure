/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenLiftSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsChartRegime
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledFormGreenNormSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormSpecColour

/-!
# The operators of the critical equation on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (99)–(111), (117), pp. 293–295, at a real subspace `𝔤` of the
self-adjoint elements which is invariant under the conjugations. The configurations are `A`-valued
fields with values in the complex span of `𝔤`; they are read in the trace coordinates `τ(b_i x(l))`
of a basis of `𝔤`. A field is *constrained* when it satisfies (100), that is, its coordinates are in
the kernels of `Q` and of `R Dᴴ`, and its values are in the span. The form is that of `Δ_π`; the
operator `Δ₁` of the print contains also the part of the current.

* `exists_pullbackGauge_constrained_spec_subrepresentation`: the matrix facts at `𝔤`;
* `exists_constrainedGreen_lift_norm_le_subrepresentation`: the operator of `𝔊₀`, bounded from the
  norm of the sources to the norm of the values and covariant gradients.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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
/-- **The pulled Hessian on the constrained `𝔤`-valued fields, every `L ≥ 2`**: the statements of
`pullbackGauge_constrained_spec` for the background Hessian on `𝔤`-valued fields, at plaquettes with
`‖W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, `ε₀` bound before the volume, the depth, the geometry and the background;
and `Q` is real. -/
theorem exists_pullbackGauge_constrained_spec_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ε₀ ϱ₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧
    ∀ (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L K Ω → ν₀ ≤ N →
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < K → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L K Ω p.site ^ 2) →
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
    let P := D * (multiscaleOperatorOn univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let 𝔊₀ := (1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ
    Q.map (starRingEnd ℂ) = Q ∧
    Δπ.IsSymm ∧ (R * Dᴴ).map (starRingEnd ℂ) = R * Dᴴ ∧
    (constrainedMinimizer Tπ⁻¹ Q).map (starRingEnd ℂ) = constrainedMinimizer Tπ⁻¹ Q ∧
    Q * 𝔊₀ = 0 ∧ R * Dᴴ * 𝔊₀ = 0 ∧
    (∀ y, Q *ᵥ y = 0 → (R * Dᴴ) *ᵥ y = 0 → ∀ f, y ⬝ᵥ (Δπ *ᵥ (𝔊₀ *ᵥ f)) = y ⬝ᵥ f) ∧
    (∀ v, Q *ᵥ v = 0 → (R * Dᴴ) *ᵥ v = 0 → v ≠ 0 → 0 < star v ⬝ᵥ (Δπ *ᵥ v)) ∧
    Q * constrainedMinimizer Tπ⁻¹ Q = 1 ∧ R * Dᴴ * constrainedMinimizer Tπ⁻¹ Q = 0 ∧
    ∀ y, Q *ᵥ y = 0 → (R * Dᴴ) *ᵥ y = 0 → ∀ g,
      y ⬝ᵥ (Δπ *ᵥ (constrainedMinimizer Tπ⁻¹ Q *ᵥ g)) = 0 := by
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  refine ⟨ε₀, ϱ₀, ν₀, hε₀, fun N K _ Ω hgeom hN ϱ hϱ hsep W hW Q hQ ↦ ?_⟩
  obtain ⟨hB, hK, hQD, hpos⟩ := HP N K K Ω hgeom le_rfl hN ϱ hϱ hsep W hW Q hQ
  obtain ⟨hT, hS⟩ := hpos _ rfl
  have hr : ∀ (u : unitary A) (i j : κ), starRingEnd ℂ (((ρ𝔤 u : EuclideanSpace ℂ κ →L[ℂ]
      EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) =
        ((ρ𝔤 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun u i j ↦ by
      have h := Representation.toEuclideanUnitary_apply_single
        (Representation.subrepresentation (Unitary.conjRep ℝ A) 𝔤
          Submodule.IsUnitaryConjInvariant.le_comap) b
        (fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τᵣ)
          (fun x y ↦ congrArg Complex.re (htr x y)) hb
          (Submodule.IsUnitaryConjInvariant.le_comap u)) u i j
      exact (congrArg (starRingEnd ℂ) h).trans ((Complex.conj_ofReal _).trans h.symm)
  have hQr : Q.map (starRingEnd ℂ) = Q := by
    rw [hQ]
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  exact ⟨hQr, pullbackGauge_constrained_spec hgeom (fun c y h ↦ cellKernelMatrix_apply_ne_zero h)
    hB hK hQD hT hS (isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W) (fun l ↦ hr (W l))
    (map_starRingEnd_cellKernelMatrix L K Ω fun c z ↦
      starRingEnd_gaugeAverageKernel_apply_single_eq contourFamily K Ω W c z hr) hQr (by
        ext p q
        have h := torusHessianMatrixOfFamily_apply
          (fun i ↦ (Submodule.inclusion h𝔤 (b i) : selfAdjoint A)) τᵣ univ W p q
        exact (congrArg (starRingEnd ℂ) h).trans ((Complex.conj_ofReal _).trans h.symm))⟩

open scoped Matrix.Norms.L2Operator in
/-- **The operator of `𝔊₀` for the critical equation on a colour subspace, every `L ≥ 2`** (the
operator of T. Bałaban, CMP 102 (1985), 277, (110), (111), (117), pp. 294–295, at `Δ_π` in the place
of `Δ₁`; CMP 99 (1985), 389, Theorem 3.13, p. 426): `𝔤` is a real subspace of the self-adjoint
elements invariant under the conjugations. There are `C ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound
before the volume, the depth, the domain sequence and the background, such that at every background
of the class `𝔘_K({Ω_j}, α)` of CMP 102, (14), p. 280 (the first of its two conditions), `α ≤ α_*`,
there is an operator `𝔊₀` from the sources with the norm `sup ℓ³ ‖w‖` to the fields with the norm
`sup (L^{j(l)} ‖x‖, L^{2 j(l)} ‖∇ x‖)`, with constrained values, with
`c(δ) ⬝ Δ_π c(𝔊₀ w) = ∑_l τ(δ(l) w(l))` for the constrained `δ`, and with `‖𝔊₀ w‖ ≤ C ‖w‖`; a
constrained field orthogonal to the constrained fields for `Δ_π` is zero. The sources need not be
`𝔤`-valued. The readings against the print are those of `PulledFormGreenNormSubspace`. -/
theorem exists_constrainedGreen_lift_norm_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < αs ∧ αs ≤ 1 ∧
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
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ 𝔊₀ : ScaledSup Y →L[ℂ] ScaledSup S, (∀ w, con (𝔊₀ w)) ∧
      (∀ δ, con δ → ∀ w, c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun (𝔊₀ w))) =
        ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      (∀ x, con x → (∀ δ, con δ → c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) = 0) →
        x = 0) ∧
      ∀ w, ‖𝔊₀ w‖ ≤ C * ‖w‖ := by
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨C₀, C₁, εs, εJs, ϱs, νs, hC₀, hC₁, hεs, hεJs, HN⟩ :=
    exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0
       (.id ℂ A) (fun _ _ _ ↦ rfl) hL ha
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨C₀ + C₁ * εJs, min (min ε₀ εs) (min 1 (εJs / X)), max ϱ₀ ϱs, max ν₀ νs, by positivity,
    lt_min (lt_min hε₀ hεs) (lt_min one_pos (div_pos hεJs hX0)),
    (min_le_right _ _).trans (min_le_left _ _),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hα₀, hαε⟩, hα1, hαJ⟩ := hαs
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 (.id ℂ A) hW
  have hJ : X * α ≤ εJs := (le_div_iff₀' hX0).1 hαJ
  have hgeom := hΩ.isMultiscaleGeometry
  obtain ⟨hQr, -, hRr, -, hQG, hRG, hinv, hpos, -⟩ := HP N K Ω hgeom hN.1 ϱ hϱ.1
    hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα₀ (sq_nonneg _))) Q hQ
  have hn := HN N K K Ω hgeom le_rfl hN.2 ϱ hϱ.2 hΩ.separated_of_one_le W α hα hαε hWp (X * α)
    (by positivity) hJ (by rw [hX]; exact hWJ) Q hQ
  intro Q' H D R Sπ Δπ S Y c con
  obtain ⟨𝔊₀, h𝔊₀⟩ := exists_clm_toFun_eq_sum_mulVec_smul (V := ScaledSup Y) S (fun i ↦ (b i : A))
    ((1 - constrainedMinimizer (Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q)⁻¹ Q * Q) *
        (Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q)⁻¹ -
      D * (multiscaleOperatorOn univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R *
        (D * (multiscaleOperatorOn univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R)ᴴ)
    { toFun := fun w ↦ c (ScaledSup.toFun w)
      map_add' := fun w z ↦ funext fun p ↦ by
        simp only [c, ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add]
      map_smul' := fun s w ↦ funext fun p ↦ by
        simp only [c, ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul,
          RingHom.id_apply] }
  obtain ⟨h1, h2, h3⟩ := constrainedGreen_lift_spec_of_trace b τ htr hb h𝔤 hQr hRr hQG hRG hinv
    hpos S Y 𝔊₀ h𝔊₀
  refine ⟨𝔊₀, h1, h2, h3, fun w ↦ ?_⟩
  have h4 : ‖𝔊₀ w‖ ≤ (C₀ + C₁ * (X * α)) * ‖w‖ :=
    (congrArg (fun y ↦ ‖ScaledSup.ofFun S y‖) (funext (h𝔊₀ w))).trans_le (hn w)
  exact h4.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hC₁)) (norm_nonneg w))

end LatticeGauge.Multiscale
