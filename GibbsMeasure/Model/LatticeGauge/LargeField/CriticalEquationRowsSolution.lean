/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedSolutionCurved

/-!
# Proposition 6 of CMP 102 at the rows

T. Bałaban, CMP 102 (1985), 277, (28), (111), (115)–(121), Proposition 6: at the rows
`G x = (Qb v(x), R D⋆ v(x))`, for the operator `𝔊` of (111) (with (G1)–(G2) for the form `β`
of (99)) and the print's source `J` of (28), the equation (111) has exactly one small solution,
analytic in the offset `𝔄` of (103).

* `exists_forall_mem_ker_and_norm_le_of_rows`: the operator `𝔊` of (111), `‖𝔊‖ ≤ 2 C₀`;
* `toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current`: the source of (111) is the
  current `Im D⋆ ∂W` of (28);
* `exists_analyticOnNhd_eq_neg_dualGradient_of_rows`: Proposition 6 at the rows.
* `existsUnique_apply_eq_zero_of_rows`: the configuration `H₁ B` of (101)–(103), the offset of
  (111), exists and is unique.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

section Rows

variable {κ : Type*} [PartialOrder A] [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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

open scoped Matrix.Norms.L2Operator in
/-- **The operator `𝔊` of CMP 102 (110)–(111) at the rows, with the bound of CMP 99 Theorem 3.13**
(T. Bałaban, CMP 102 (1985), 277, (110)–(111), (117)): there are `C₀ ≥ 0` and thresholds, chosen
before the volume, such that at every background of the class (14) at `0 ≤ α ≤ α_*` there is an
operator `𝔊` from `|·|_(-3)` to the space of (43) with (G1) `G (𝔊 w) = 0`, (G2)
`β(δ, 𝔊 w) = ⟨δ, w⟩` on `ker G`, and `‖𝔊‖ ≤ 2 C₀`. Proof:
`exists_forall_mem_ker_and_forall_apply_eq_of_rows` and
`exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows`. -/
theorem exists_forall_mem_ker_and_norm_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 < αs ∧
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
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∃ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
            ‖𝔊‖ ≤ 2 * C₀ := by
  obtain ⟨αs₁, ϱs₁, νs₁, hαs₁, H1⟩ := exists_forall_mem_ker_and_forall_apply_eq_of_rows (ι := ι) b τ
    htr hb hL ha proj hproj
  obtain ⟨C₀, αs₂, ϱs₂, νs₂, hC₀, hαs₂, H2⟩ :=
    exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows (ι := ι) b τ htr hb hL ha proj
      hproj
  refine ⟨C₀, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, hC₀, lt_min hαs₁ hαs₂,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef Y₃
  obtain ⟨𝔊, hK, hβ⟩ := H1 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ)
    W α hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G
    hGdef
  exact ⟨𝔊, hK, hβ, ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (H2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
      𝔊 hK hβ)⟩

omit [DecidableEq κ] in
include htr in
/-- The Wilson source in a colour subspace is the synthesis of the trace coefficients
of the current. The current itself need not take values in the subspace. -/
theorem toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_sum
    {𝔤 : Submodule ℝ A} (B : Module.Basis κ ℝ 𝔤) [Nontrivial A]
    [FiniteDimensional ℂ A] {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (e : ι → X)
    {P₁ P₂ : Type*} [Fintype P₁] [Fintype P₂] (S : ScaledSupData ℂ (LatticeLink X ι) P₁ A)
    (Y : ScaledSupData ℂ (LatticeLink X ι) P₂ A) (W : LatticeLink X ι → unitary A) :
    ScaledSup.toFun (ScaledSup.dualGradient S Y (fun c ↦ (B c : A))
      ((fderiv ℂ (weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (fun _ ↦ 1) W) 0).comp (ScaledSup.equiv S).toContinuousLinearMap)) =
      fun l ↦ ∑ c, τ ((B c : A) * current e (ContinuousLinearMap.id ℂ A) 1 W l) • (B c : A) := by
  have hcur : current e (ContinuousLinearMap.id ℂ A) 1
      ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W) =
      current e (ContinuousLinearMap.id ℂ A) 1 W :=
    current_map (ContinuousLinearMap.id ℂ A) 1 _ (fun g ↦ by simp [Units.smul_def]) W
  funext l
  rw [ScaledSup.toFun_dualGradient]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (· • (B c : A)) ?_
  change fderiv ℂ (weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    (fun _ ↦ 1) W) 0 (Pi.single l (B c : A)) = _
  rw [fderiv_weightedWilsonActionC_zero_apply_eq_current e
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y)
      (ContinuousLinearMap.id ℂ A) one_ne_zero W _ (fun _ _ ↦ rfl), hcur,
    Complex.ofReal_one, one_pow, one_mul, Finset.sum_eq_single l
      (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', zero_mul, map_zero])
      (fun h ↦ absurd (Finset.mem_univ l) h), Pi.single_eq_same]
  rfl

include htr in
/-- If the current takes values in the complex span, the dual gradient recovers it. -/
theorem toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current_of_mem_span
    {𝔤 : Submodule ℝ A} (B : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hB : ∀ c c', (τ ((B c : A) * B c')).re = if c = c' then 1 else 0)
    [Nontrivial A]
    [FiniteDimensional ℂ A] {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (e : ι → X)
    {P₁ P₂ : Type*} [Fintype P₁] [Fintype P₂] (S : ScaledSupData ℂ (LatticeLink X ι) P₁ A)
    (Y : ScaledSupData ℂ (LatticeLink X ι) P₂ A) (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, current e (ContinuousLinearMap.id ℂ A) 1 W l ∈ Submodule.span ℂ (𝔤 : Set A)) :
    ScaledSup.toFun (ScaledSup.dualGradient S Y (fun c ↦ (B c : A))
      ((fderiv ℂ (weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (fun _ ↦ 1) W) 0).comp (ScaledSup.equiv S).toContinuousLinearMap)) =
      current e (ContinuousLinearMap.id ℂ A) 1 W :=
  (toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_sum τ htr B e S Y W).trans
    (funext fun l ↦ PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := B) h𝔤
      (fun i j ↦ htr (B i) (B j)) hB (hW l))

include htr hb in
/-- **The print's `J` of CMP 102 (28) in the equation (111)**: the dual gradient along the colour
basis of `J = 𝒜′(0)` (the linear term of the action, (26)–(27)) is the current
`𝐉(W) = Im D⋆ ∂W` (at unit spacing, `current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence`):
`∇J(l) = ∑_c J(δ_l b_c) b_c = ∑_c τ(b_c 𝐉(l)) b_c = 𝐉(l)`. -/
theorem toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current [Nontrivial A]
    [FiniteDimensional ℂ A] {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (e : ι → X)
    {P₁ P₂ : Type*} [Fintype P₁] [Fintype P₂] (S : ScaledSupData ℂ (LatticeLink X ι) P₁ A)
    (Y : ScaledSupData ℂ (LatticeLink X ι) P₂ A) (W : LatticeLink X ι → unitary A) :
    ScaledSup.toFun (ScaledSup.dualGradient S Y (fun c ↦ (b c : A))
      ((fderiv ℂ (weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (fun _ ↦ 1) W) 0).comp (ScaledSup.equiv S).toContinuousLinearMap)) =
      current e (ContinuousLinearMap.id ℂ A) 1 W :=
  toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current_of_mem_span τ htr
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl hb e S Y W
    (fun _ ↦ Submodule.eq_top_iff'.mp span_selfAdjoint _)

omit [DecidableEq κ] in
include htr in
/-- The source bound is uniform in the volume and in the choice of domain sequence.
The constant accounts for the operator norm of the trace projection in the ambient
C⋆-norm. Orthogonality in the trace norm would not give contractivity in this norm. -/
theorem exists_norm_dualGradient_fderiv_weightedWilsonActionC_le
    {𝔤 : Submodule ℝ A} (B : Module.Basis κ ℝ 𝔤) [Nontrivial A] [FiniteDimensional ℂ A] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L N K : ℕ) [NeZero L] [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ 1 →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
        let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
          ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
            (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
            (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
        ‖ScaledSup.dualGradient S Y (fun c ↦ (B c : A))
          ((fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).comp
              (ScaledSup.equiv S).toContinuousLinearMap)‖ ≤ C * α := by
  let π : A →L[ℂ] A := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i, τ ((B i : A) * x) • (B i : A)
      map_add' := by
        intros
        simp only [mul_add, map_add, add_smul, sum_add_distrib]
      map_smul' := by
        intros
        simp only [mul_smul_comm, map_smul, RingHom.id_apply,
          Finset.smul_sum, smul_assoc] }
  refine ⟨(‖π‖ + 1) * (1 + Fintype.card ι), by positivity,
    fun L N K _ _ Ω W α hα hα1 hW P _ S ↦ ?_⟩
  intro Y
  let e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
  have hm := LargeField.domainRegularSet_plaquetteDivergence_subset_current e hα π
    (C := ‖π‖ + 1) (by linarith) (by positivity) hW
  have hc := norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
    (εl := fun _ ↦ (‖π‖ + 1) * (α * (1 + Fintype.card ι * α)))
    (c := (‖π‖ + 1) * (α * (1 + Fintype.card ι * α))) (NeZero.pos L) (by positivity)
    (fun _ _ ↦ le_rfl) hm
  refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun d ↦ d.elim⟩
  rw [toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_sum τ htr B e S Y W]
  have hid : π (current e (ContinuousLinearMap.id ℂ A) 1 W l) = current e π 1 W l := by
    simp only [current, one_pow, inv_one, one_smul, map_sum, ContinuousLinearMap.id_apply]
  change layerScale L K Ω l.site ^ 3 * ‖π (current e (ContinuousLinearMap.id ℂ A) 1 W l)‖ ≤ _
  rw [hid, mul_comm]
  have hl := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
  refine ((le_div_iff₀ (pow_pos hl 3)).1 (hc l)).trans ?_
  rw [mul_right_comm _ (1 + (Fintype.card ι : ℝ)), mul_assoc]
  gcongr
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hα1

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 6 of CMP 102 at the rows, for the operator `𝔊` of (111) and the print's `J`**
(T. Bałaban, CMP 102 (1985), 277, (28), (111), (115)–(121), Proposition 6): there are `B₀ > 0` and
`C_J ≥ 0` such that for constants `C₁, B₃ > 0` with `C_J ≤ C₁ B₃` there are `a₄ > 0` and
thresholds, chosen before the volume, such that at every background of the class (14) at
`0 ≤ α ≤ α_*`: every operator `𝔊` with (G1)–(G2) for `β` (the operator of (110)–(111),
`exists_forall_mem_ker_and_forall_apply_eq_of_rows`) has `‖𝔊‖ ≤ B₀` (CMP 99, Theorem 3.13); the
source `J` of (111) is the current `Im D⋆ ∂W` of (28) with `|J|_(-3) ≤ C_J α`; and for every
`ε₁ ≥ α`, `ε₁ > 0`, and `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄`, for every `𝔄` with `‖𝔄‖ < 2 d L B₀ C₁ ε₁` (the
bounds (103) of `H₁ B`) the equation (111) has exactly one solution `A₁(𝔄)` with `‖A₁‖ < ε₄`, it
has `‖A₁(𝔄)‖ < 3 B₀ C₁ B₃ ε₁`, and `𝔄 ↦ A₁(𝔄)` is analytic. Proof:
`exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows`,
`toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current` and
`exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad` at `B₀ = 2 C₀ + 1`. -/
theorem exists_analyticOnNhd_eq_neg_dualGradient_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ CJ : ℝ, 0 < B₀ ∧ 0 ≤ CJ ∧ ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ → CJ ≤ C₁ * B₃ →
    ∃ a₄ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₄ ∧ 0 < αs ∧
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
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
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
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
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
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            ‖𝔊‖ ≤ B₀ ∧
            ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
              ((fderiv ℂ Act 0).comp T)) =
                (fun l ↦ (imaginaryPart (plaquetteDivergence (Pi.single · 1) 1 W l) : A)) ∧
            ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖ ≤
              CJ * α ∧
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
            ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
              AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
              ∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
                ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
                𝒜₁ 𝔄 + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
                ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                  A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃
                      (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄 := by
  obtain ⟨C₀, αs₄, ϱs₄, νs₄, hC₀, hαs₄, H4⟩ :=
    exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows b τ htr hb (ι := ι) (κ := κ) hL
      ha proj hproj
  have hB₀ : 0 < 2 * C₀ + 1 := by linarith
  refine ⟨2 * C₀ + 1, 2 * (1 + Fintype.card ι), hB₀, by positivity,
    fun C₁ B₃ hC₁ hB₃ hCJ ↦ ?_⟩
  obtain ⟨a₄, αs₅, ϱs₅, νs₅, ha₄, hαs₅, H6⟩ :=
    exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj hB₀ hC₁ hB₃
  refine ⟨a₄, min αs₄ (min αs₅ 1), max ϱs₄ ϱs₅, max νs₄ νs₅, ha₄,
    lt_min hαs₄ (lt_min hαs₅ one_pos),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊
  have hα₄ : α ≤ αs₄ := hαα.trans (min_le_left _ _)
  have hα₅ : α ≤ αs₅ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : 1 ≤ L := by omega
  -- the bound of `𝔊`
  have h4 := H4 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hα₄
    hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊 h𝔊K h𝔊
  have hnorm : ‖𝔊‖ ≤ 2 * C₀ + 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) h4).trans (by linarith)
  -- the print's `J`: the current, and its bound
  have hJ₀ : ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
      ((fderiv ℂ Act 0).comp T)) = current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (ContinuousLinearMap.id ℂ A) 1 W :=
    toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current b τ htr hb
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) S Y₃ W
  have hJid : ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
      ((fderiv ℂ Act 0).comp T)) =
        (fun l ↦ (imaginaryPart (plaquetteDivergence (Pi.single · 1) 1 W l) : A)) := by
    rw [hJ₀]
    funext l
    rw [current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence _ one_ne_zero, one_pow, inv_one,
      one_smul]
  have hCπ0 : 0 < ‖ContinuousLinearMap.id ℂ A‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) := by
    positivity
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα (ContinuousLinearMap.id ℂ A)
    (C := ‖ContinuousLinearMap.id ℂ A‖ + 1) (by linarith) hCπ0 hW
  have hJl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (ContinuousLinearMap.id ℂ A)
        1 W l‖ ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) /
          layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0
      (fun _ _ ↦ le_rfl) hWc
  have hcJ : (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤
      2 * (1 + Fintype.card ι) * α := by
    have hid : ‖ContinuousLinearMap.id ℂ A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : 1 + Fintype.card ι * α ≤ 1 + Fintype.card ι := by
      have h := mul_le_mul_of_nonneg_left hαone hd
      linarith
    calc (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ 2 * (α * (1 + Fintype.card ι)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1 hα) (by positivity) (by norm_num)
      _ = 2 * (1 + Fintype.card ι) * α := by ring
  have hJb : ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖ ≤
      2 * (1 + Fintype.card ι) * α := by
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun d ↦ d.elim⟩
    rw [hJ₀]
    have hl := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
    have h1 := hJl l
    rw [le_div_iff₀ (pow_pos hl 3)] at h1
    calc layerScale L K Ω l.site ^ 3 * ‖current (fun μ ↦ (Pi.single μ 1 :
          ι → ZMod (towerSize L N K))) (ContinuousLinearMap.id ℂ A) 1 W l‖
        ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) := by
          rw [mul_comm]; exact h1
      _ ≤ 2 * (1 + Fintype.card ι) * α := hcJ
  -- Proposition 6 at `B₀ = 2 C₀ + 1`
  have H := H6 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    hα₅ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP 𝔊 hnorm
  refine ⟨hnorm, hJid, hJb, fun ε₁ ε₄ hε₁ hαε hε₄ hε₄' ↦ H (ScaledSup.dualGradient S Y₃
    (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)) ε₁ ε₄ hε₁ ?_ hε₄ hε₄'⟩
  calc ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖
      ≤ 2 * (1 + Fintype.card ι) * α := hJb
    _ ≤ C₁ * B₃ * α := mul_le_mul_of_nonneg_right hCJ hα
    _ ≤ C₁ * B₃ * ε₁ := mul_le_mul_of_nonneg_left hαε (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- **The configuration `H₁ B` of CMP 102 (101)–(103) at the rows**: in the regime of
`exists_forall_mem_ker_and_forall_apply_eq_of_rows`, every class of the rows has exactly one
representative `β`-orthogonal to the tangent space: for every `X` there is exactly one `HB` with
`G HB = G X` and `β(δ, HB) = 0` for `G δ = 0` (the print's `H₁ B`, `Q H₁ B = B`, `R D⋆ H₁ B = 0`,
`⟨δA′, Δ₁ H₁ B⟩ = 0`, at the data `B = Q X`). Existence: `X - 𝔊 ∇β(·, X)` with the operator `𝔊` of
(111) and the dual gradient (`sum_trace_mul_toFun_dualGradient`); uniqueness: the nondegeneracy
`exists_eq_zero_of_forall_apply_eq_zero_of_rows`. The bound (103) of `H₁ B` is not stated here. -/
theorem existsUnique_apply_eq_zero_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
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
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ X : ScaledSup S, ∃! HB : ScaledSup S, G HB = G X ∧ ∀ δ, G δ = 0 → β δ HB = 0 := by
  refine (exists_eq_zero_of_forall_apply_eq_zero_of_rows (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun αs₁ h₁ ↦ h₁.elim fun ϱs₁ h₁ ↦ h₁.elim fun νs₁ h₁ ↦ ?_
  refine (exists_forall_mem_ker_and_forall_apply_eq_of_rows (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun αs₂ h₂ ↦ h₂.elim fun ϱs₂ h₂ ↦ h₂.elim fun νs₂ h₂ ↦ ?_
  refine ⟨min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min h₁.1 h₂.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef X
  have hnd := h₁.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := h₂.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    ((le_max_right _ _).trans hϱ) W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
  obtain ⟨βL, hβL⟩ : ∃ βL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, βL δ x = β δ x :=
    ⟨LinearMap.mk₂ ℂ β
      (fun m₁ m₂ n ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ScaledSup.dualGradient S (ScaledSupData.ofScale
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L K Ω l.site)
      (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
        ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)
      (fun c ↦ (b c : A)) (LinearMap.toContinuousLinearMap (βL.flip X)) := ⟨_, rfl⟩
  have hG₀ : G (X - 𝔊 w) = G X := by rw [map_sub, h𝔊K w, sub_zero]
  have hβ₀ : ∀ δ, G δ = 0 → β δ (X - 𝔊 w) = 0 := fun δ hδ ↦ by
    have h1 : β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l) := h𝔊 δ hδ w
    have h2 := sum_trace_mul_toFun_dualGradient b τ htr hb S (ScaledSupData.ofScale
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L K Ω l.site)
      (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
        ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)
      (LinearMap.toContinuousLinearMap (βL.flip X)) δ
    rw [← hw, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, hβL] at h2
    rw [← hβL, map_sub, hβL, hβL, h1, h2, sub_self]
  refine ⟨X - 𝔊 w, ⟨hG₀, hβ₀⟩, fun HB' hHB' ↦ sub_eq_zero.1 (hnd _ ?_ fun δ hδ ↦ ?_)⟩
  · rw [map_sub, hHB'.1, hG₀, sub_self]
  · change β δ (HB' - (X - 𝔊 w)) = 0
    rw [← hβL, map_sub, hβL, hβL, hHB'.2 δ hδ, hβ₀ δ hδ, sub_self]

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_forall_mem_ker_and_norm_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_forall_mem_ker_and_norm_le_of_rows

/-- info:
'LatticeGauge.Multiscale.toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current

/-- info:
'LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_of_rows

/-- info:
'LatticeGauge.Multiscale.existsUnique_apply_eq_zero_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.existsUnique_apply_eq_zero_of_rows
