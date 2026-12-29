/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TrueHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsProjection

/-!
# The source of (128) and the bound (136) at the chart of the lift

T. Bałaban, CMP 102 (1985), 277, (127)–(136), pp. 297–298, at the objects and readings of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad` (Proposition 4 at the lift): the
source `f = ∇𝔉(A′) - Δ v(A′)` of the critical equation (128), `𝔉(B) = 𝒜(T (B - H D(B)))` the
functional with `Δ` (the print's `J - Δ^{(2)} A′ + V′(A′)`), is `O(α + ‖A′‖)` in `|·|_{(-3)}` on the
Landau gauge (76); this discharges the premise `|f|_{(-3)} ≤ B_f` of the reduction of (136).

## Main results

* `exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau`: `‖𝔉′(A′) δ_l u - Δ (A′) (δ_l u)‖ ≤
  C (α + ‖A′‖) ℓ(l)⁻³ ‖u‖`.
* `exists_norm_euclideanField_criticalSource_le_of_landau`: `|f|_{(-3)} ≤ C_f (α + ‖A′‖)`.
* `exists_norm_covariantLaplacian_le_of_critical_of_landau`: (136) without the
  premise on `f`, a reduction to (128).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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

include htr in
/-- **The current at one link**: in the class (14) at `α`, `‖J (δ_l u)‖ ≤ ‖τ‖ α ℓ(l)⁻³ ‖u‖`,
`J = 𝒜′(0)`. -/
theorem norm_fderiv_weightedWilsonActionC_zero_single_le [Nontrivial A]
    {n : ℕ} [NeZero n] {L K : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {α : ℝ} (hα : 0 ≤ α)
    {W : LatticeLink (ι → ZMod n) ι → unitary A}
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ) (l : LatticeLink (ι → ZMod n) ι) (u : A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 (Pi.single l u)‖ ≤
      ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
        (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  refine (norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet _
    (fun x y ↦ htr x y) hL hα (fun _ _ ↦ le_rfl) hW _).trans_eq ?_
  rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', norm_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ l) h), Pi.single_eq_same]
  ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- A trace pairing with a field supported on one link: `‖∑_{l'} J (δ_l u (l') Y(l'))‖ ≤
‖J‖ ‖u‖ ‖Y(l)‖`. -/
theorem norm_sum_apply_single_mul_le {X : Type*} [Fintype X] [DecidableEq X] (J : A →L[ℂ] ℂ)
    (l : X) (u : A) (Y : X → A) :
    ‖∑ l', J ((Pi.single l u : X → A) l' * Y l')‖ ≤ ‖J‖ * ‖u‖ * ‖Y l‖ := by
  rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', zero_mul, map_zero])
    (fun h ↦ absurd (Finset.mem_univ l) h), Pi.single_eq_same, mul_assoc]
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

/-- For nonnegative data, four terms bounded by `C₄ s² X`, `τ α X`, `τ α K₀ s X` and `C s² X`, with
`α ≤ α_m` and `s ≤ r₀`, sum to at most `(τ (1 + α_m K₀) + (C₄ + C) r₀) (α + s) X`. -/
theorem add_add_add_le_mul_add_of_le {v j q e τn C₄ C K₀ αm r₀ α s X : ℝ} (hτn : 0 ≤ τn)
    (hC₄ : 0 ≤ C₄) (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (hα : 0 ≤ α) (hαm : α ≤ αm) (hs : 0 ≤ s)
    (hsr : s ≤ r₀) (hX : 0 ≤ X) (hv : v ≤ C₄ * s ^ 2 * X) (hj : j ≤ τn * α * X)
    (hq : q ≤ τn * (α * K₀ * s) * X) (he : e ≤ C * s ^ 2 * X) :
    v + j + q + e ≤ (τn * (1 + αm * K₀) + (C₄ + C) * r₀) * (α + s) * X := by
  have h1 : s ^ 2 * X ≤ r₀ * s * X :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right hsr hs) hX
  have h2 : α * K₀ * s ≤ αm * K₀ * (α + s) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hαm hK₀) (le_add_of_nonneg_left hα) hs
      (mul_nonneg (hα.trans hαm) hK₀)
  have h3 : τn * (α * K₀ * s) * X ≤ τn * (αm * K₀ * (α + s)) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hτn) hX
  have h4 : C₄ * (s ^ 2 * X) ≤ C₄ * (r₀ * s * X) := mul_le_mul_of_nonneg_left h1 hC₄
  have h5 : C * (s ^ 2 * X) ≤ C * (r₀ * s * X) := mul_le_mul_of_nonneg_left h1 hC
  have h6 : 0 ≤ τn * s * X := mul_nonneg (mul_nonneg hτn hs) hX
  have h7 : 0 ≤ (C₄ + C) * r₀ * α * X :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hC₄ hC) (hs.trans hsr)) hα) hX
  have key : (τn * (1 + αm * K₀) + (C₄ + C) * r₀) * (α + s) * X =
      τn * α * X + τn * (αm * K₀ * (α + s)) * X + C₄ * (r₀ * s * X) + C * (r₀ * s * X) +
        τn * s * X + (C₄ + C) * r₀ * α * X := by ring
  have e1 : C₄ * s ^ 2 * X = C₄ * (s ^ 2 * X) := by ring
  have e2 : C * s ^ 2 * X = C * (s ^ 2 * X) := by ring
  rw [key]
  rw [e1] at hv
  rw [e2] at he
  linarith only [hv, hj, hq, he, h3, h4, h5, h6, h7]

omit [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] in
/-- A symmetric form tested on the coordinates of a field supported on one link `l`:
`‖z ⬝ M v(δ_l u)‖ ≤ C_b ‖u‖ ‖(M z)(l)‖` when the coordinates of `b` are at most `C_b` times the
norm. -/
theorem norm_dotProduct_mulVec_repr_single_le_of_isSymm {n : ℕ} [NeZero n]
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} (hM : M.IsSymm)
    (z : ((ι → ZMod n) × ι) × κ → ℂ) {Cb : ℝ}
    (hrepr : ∀ y : A, √(∑ i, ‖b.ofSelfAdjoint.repr y i‖ ^ 2) ≤ Cb * ‖y‖)
    (l : LatticeLink (ι → ZMod n) ι) (u : A) :
    ‖z ⬝ᵥ (M *ᵥ fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr
      ((Pi.single l u : LatticeLink (ι → ZMod n) ι → A) ⟨r.1.1, r.1.2⟩) r.2)‖ ≤
      Cb * ‖u‖ * ‖euclideanField (M *ᵥ z) (l.site, l.dir)‖ := by
  rw [hM.dotProduct_mulVec_comm]
  refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne (p := (l.site, l.dir))
    fun q hq ↦ ?_).trans ?_
  · have hql : (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod n) ι) ≠ l :=
      fun h ↦ hq (by rw [← h])
    simp only [Pi.single_eq_of_ne hql, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · have hl : (⟨l.site, l.dir⟩ : LatticeLink (ι → ZMod n) ι) = l := rfl
    have hu : √(∑ i, ‖b.ofSelfAdjoint.repr ((Pi.single l u : LatticeLink (ι → ZMod n) ι → A)
        ⟨(l.site, l.dir).1, (l.site, l.dir).2⟩) i‖ ^ 2) ≤ Cb * ‖u‖ := by
      simp only [hl, Pi.single_eq_same]
      exact hrepr u
    rw [← norm_euclideanField_eq_sqrt_sum]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

/-- **The source of (128) at one link, at the chart of the lift** (T. Bałaban, CMP 102 (1985), 277,
(127)–(133) with (28), (3.137) of CMP 99 and (97)–(98); the readings of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad`): with the constants chosen before the
volume, on every domain sequence at every background of the class (14) at `0 ≤ α ≤ α_*`, for `A′`
in the ball of radius `r₀` of the norm (43) with `R D* v(A′) = 0` (76),
`‖𝔉′(A′) δ_l u - Δ (T A′) (δ_l u)‖ ≤ C (α + ‖A′‖) ℓ(l)⁻³ ‖u‖`, `𝔉(B) = 𝒜(T (B - H D(B)))`,
`Δ = 𝒜″(0)`. Proof: `fderiv_comp_sub_sub_hessian_eq_of_landau` and the bounds of `V_π′` (98),
`J` (28), the second jet (3.137) and `Δ'_π H D(A′)` (139). -/
theorem exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau [Nonempty ι] [Nonempty κ]
    [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ Cs αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 ≤ Cs ∧ 0 < αs ∧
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
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) = 0 →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A' (ScaledSup.ofFun S (Pi.single l u)) -
            fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0
              (T A') (T (ScaledSup.ofFun S (Pi.single l u)))‖ ≤
            Cs * (α + ‖A'‖) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨_r₈, a₃, α₈, C₄, ϱ₈, ν₈, _hr₈, ha₃, hα₈, hC₄, H98⟩ :=
    exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨K₀, αΞ, ϱΞ, νΞ, hK₀, hαΞ, HΞ⟩ :=
    exists_currentSecondJet_trace_and_norm_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  obtain ⟨K₈, r₃, ε₄, εJ₄, ϱ₄, ν₄, hK₈, hr₃, hε₄, hεJ₄, H4⟩ :=
    exists_norm_hessianGaugeDefect_linearizingMap_le_sq b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h ↦ h.elim fun _B₀ h ↦ h.elim fun _B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hrc, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₀, hα₀, ρΦ, hρΦ, _M, _hM, νΦ, HΦ⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL2
  obtain ⟨ϱG, εG, νG, hεG, HG⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  obtain ⟨Cπ, hCπ⟩ : ∃ Cπ : ℝ, Cπ = ‖proj‖ + 1 := ⟨_, rfl⟩
  have hCπ0 : 0 < Cπ := by
    rw [hCπ]
    linarith [norm_nonneg proj]
  have hd1 : 0 < Cπ * (1 + Fintype.card ι) := mul_pos hCπ0 (by linarith)
  obtain ⟨εJm, hεJm⟩ : ∃ εJm : ℝ, εJm = min εJ₄ εJc := ⟨_, rfl⟩
  have hεJm0 : 0 < εJm := hεJm ▸ lt_min hεJ₄ hεJc
  obtain ⟨αm, hαm⟩ : ∃ αm : ℝ, αm = min (min α₈ (min αΞ ε₄)) (min (min εc α₀)
      (min εG (min 1 (εJm / (Cπ * (1 + Fintype.card ι)))))) := ⟨_, rfl⟩
  have hαm0 : 0 < αm := hαm ▸ lt_min (lt_min hα₈ (lt_min hαΞ hε₄))
    (lt_min (lt_min hεc hα₀) (lt_min hεG (lt_min one_pos (div_pos hεJm0 hd1))))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min a₃ (min r₃ rc) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := hr₀ ▸ lt_min ha₃ (lt_min hr₃ hrc)
  obtain ⟨τn, hτn⟩ : ∃ τn : ℝ, τn = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ :=
    ⟨_, rfl⟩
  have hτn0 : 0 ≤ τn := hτn ▸ norm_nonneg _
  refine ⟨r₀, τn * (1 + αm * K₀) + (C₄ + Cb * K₈) * r₀, αm,
    max (max ϱ₈ ϱΞ) (max (max ϱ₄ ϱc) (max ϱG (2 * ((Fintype.card ι : ℝ) + 1) * L))),
    max (max ν₈ νΞ) (max (max ν₄ νc) (max νG νΦ)), hr₀0, by positivity, hαm0,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' hLan l u
  have hT : ∀ z : ScaledSup S, T z = ScaledSup.toFun z := fun _ ↦ rfl
  -- the thresholds
  have hαle : αm ≤ min (min α₈ (min αΞ ε₄)) (min (min εc α₀)
      (min εG (min 1 (εJm / (Cπ * (1 + Fintype.card ι)))))) := hαm.le
  have hα8 : α ≤ α₈ := hαα.trans (hαle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hαX : α ≤ αΞ := hαα.trans (hαle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hα4 : α ≤ ε₄ := hαα.trans (hαle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hαc : α ≤ εc := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have hα0 : α ≤ α₀ := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have hαG : α ≤ εG := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hαone : α ≤ 1 := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hαJ : α ≤ εJm / (Cπ * (1 + Fintype.card ι)) := hαα.trans (hαle.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))))
  have hεJ0 : 0 ≤ Cπ * (α * (1 + Fintype.card ι * α)) := by positivity
  have hεJm' : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJm := by
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * (Cπ * (1 + Fintype.card ι)) ≤ εJm := (le_div_iff₀ hd1).1 hαJ
    calc Cπ * (α * (1 + Fintype.card ι * α)) ≤ Cπ * (α * (1 + Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * (Cπ * (1 + Fintype.card ι)) := by ring
      _ ≤ εJm := h2
  have hJ4 : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJ₄ :=
    hεJm'.trans (hεJm.le.trans (min_le_left _ _))
  have hJc : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJc :=
    hεJm'.trans (hεJm.le.trans (min_le_right _ _))
  have hN8 : ν₈ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNX : νΞ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN4 : ν₄ ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNc : νc ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNG : νG ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNΦ : νΦ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hϱ8 : ϱ₈ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱX : ϱΞ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱc : ϱc ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱG : ϱG ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱΦ : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hA3 : ‖A'‖ < a₃ := hA'.trans_le (hr₀.le.trans (min_le_left _ _))
  have hAr3 : A' ∈ Metric.ball (0 : ScaledSup S) r₃ :=
    mem_ball_zero_iff.2 (hA'.trans_le (hr₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hArc : A' ∈ Metric.ball (0 : ScaledSup S) rc :=
    mem_ball_zero_iff.2 (hA'.trans_le (hr₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- the plaquette and current bounds of the class (14)
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := Cπ)
    (by rw [hCπ]; linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        Cπ * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ Cπ * (α * (1 + Fintype.card ι * α)))
      (c := Cπ * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hWpG : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εG / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hαG (sq_nonneg _))
  -- the facts at the data
  have hQr : Q'.map (starRingEnd ℂ) = Q' := by
    rw [hQ']
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ _ hb contourFamily K Ω W
  have hGc := (HG N K hNG K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱG hΩ.separated_of_one_le W hWpG
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).2.2
  have hsp := HC N K Mc hNc ϱ Ω hΩ hϱc W α hα hαc hWp (Cπ * (α * (1 + Fintype.card ι * α)))
    hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have hDd : DifferentiableAt ℂ Dl A' := (hsp.2.2.2.2.1 A' hArc).differentiableAt
  have hΦan := (HΦ N K Mc hNΦ ϱ Ω hΩ hϱΦ W α hα hα0 hWp
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw).1
  have hsymΦ : IsSymmSndFDerivAt ℂ Φ 0 :=
    ((hΦan 0 (Metric.mem_ball_self hρΦ)).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec
    (LinearMap.pi fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Finsupp.lapply r.2 ∘ₗ (b.ofSelfAdjoint.repr : A →ₗ[ℂ] κ →₀ ℂ)) ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A)
          ⟨r.1.1, r.1.2⟩)
    (gaugeComplementHessian L K Ω b τ htr hb W Q' a)
  have hV := (H98 N K Mc hN8 ϱ Ω hΩ hϱ8 W α hα hα8 hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S
    hS P hP).2.2 A' hA3 l u
  obtain ⟨Ξs, hΞ1, hΞ2⟩ := HΞ N K Mc hNX ϱ Ω hΩ hϱX W α hα hαX hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
    H₀ hH₀ S hS
  have h4 : layerScale L K Ω l.site ^ 3 * ‖euclideanField
      (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (H (Dl A')) ⟨r.1.1, r.1.2⟩) r.2) (l.site, l.dir)‖ ≤ K₈ * ‖A'‖ ^ 2 :=
    H4 N K Mc hN4 ϱ Ω hΩ hϱ4 W α hα hα4 hWp (Cπ * (α * (1 + Fintype.card ι * α))) hεJ0 hJ4 hJ Qb
      hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' hAr3 l.site l.dir
  -- the Landau gauge of `A′` and of the lift
  have hLan' := hLan
  rw [hRℓ, hD] at hLan'
  have hB := one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau (fun l ↦ 𝒜 (W l)) Q' a
    hLan'
  have hGc' : multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *
      Matrix.constrainedMinimizer
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
        (0 : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ) := by
    rw [← hRℓ, ← hD]
    exact hGc
  have hH : ∀ y, (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T (H y) ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (T (H y) ⟨r.1.1, r.1.2⟩) r.2 := fun y ↦ by
    have hL : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
          multiscaleLandauGauge univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ y) ⟨r.1.1, r.1.2⟩) r.2) =
        fun r ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ y) ⟨r.1.1, r.1.2⟩) r.2 := by
      rw [hH₀]
      exact one_sub_mul_multiscaleLandauGauge_mulVec_retainedLift_eq b S
        (retainedBonds L N K Ω) (fun l ↦ 𝒜 (W l)) Q' a _ hGc' _ _ y
    rw [hT]
    exact hL
  -- the identity and the four bounds
  have hB' : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2 := by
    simp only [hT]
    exact hB
  have hid := fderiv_comp_sub_sub_hessian_eq_of_landau b τ htr hb L K Ω W hQr a T H
    (fderiv ℂ (fderiv ℂ Φ) 0) (fun x y ↦ hsymΦ x y) P hP hDd hB' hH
    (ScaledSup.ofFun S (Pi.single l u))
  rw [hid]
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have hX : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hℓ.le 3)) (norm_nonneg u)
  have hj : ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (T (ScaledSup.ofFun S (Pi.single l u)))‖ ≤
      τn * α * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
    rw [hT, ScaledSup.toFun_ofFun]
    exact (norm_fderiv_weightedWilsonActionC_zero_single_le τ htr hL1 hα hW
      l u).trans_eq (by rw [hτn]; ring)
  have hpair : ∑ l', (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) l' * ScaledSup.toFun (Ξs A') l') =
      (1 / 2 : ℂ) * fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
          (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' (ScaledSup.ofFun S (Pi.single l u)) +
            fderiv ℂ (fderiv ℂ Φ) 0 (ScaledSup.ofFun S (Pi.single l u)) A'))) :=
    hΞ1 (ScaledSup.ofFun S (Pi.single l u)) A'
  have hqe : fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' (ScaledSup.ofFun S (Pi.single l u))))) =
      ∑ l', (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) l' *
          ScaledSup.toFun (Ξs A') l') := by
    rw [hpair, hsymΦ (ScaledSup.ofFun S (Pi.single l u)) A', ← two_smul ℂ, map_smul, map_smul,
      map_smul, smul_eq_mul]
    ring
  have hw3 : layerScale L K Ω l.site ^ 3 * ‖ScaledSup.toFun (Ξs A') l‖ ≤ ‖Ξs A'‖ :=
    ScaledSup.weight_mul_norm_le (Ξs A') l
  have hΞl : ‖ScaledSup.toFun (Ξs A') l‖ ≤ α * K₀ * ‖A'‖ * (layerScale L K Ω l.site ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 3)]
    exact (mul_comm _ _).trans_le (hw3.trans (hΞ2 A'))
  have hq : ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (T (H (fderiv ℂ (fderiv ℂ Φ) 0 A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
      τn * (α * K₀ * ‖A'‖) * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
    rw [hqe]
    refine (norm_sum_apply_single_mul_le _ l u (ScaledSup.toFun (Ξs A'))).trans ?_
    rw [← hτn]
    calc τn * ‖u‖ * ‖ScaledSup.toFun (Ξs A') l‖ ≤
          τn * ‖u‖ * (α * K₀ * ‖A'‖ * (layerScale L K Ω l.site ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left hΞl (mul_nonneg hτn0 (norm_nonneg u))
      _ = τn * (α * K₀ * ‖A'‖) * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
  have hsymM : (hessianGaugeDefect L K Ω b τ htr hb W Q' a).IsSymm :=
    ((isHermitian_torusHessianMatrix b τᵣ W).isSymm_of_map_starRingEnd
      (map_starRingEnd_torusHessianMatrix b τᵣ W)).sub
      (isSymm_gaugeComplementHessian L K Ω b τ htr hb W hQr a)
  have he : ‖(fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T (H (Dl A')) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (T (ScaledSup.ofFun S (Pi.single l u)) ⟨r.1.1, r.1.2⟩) r.2)‖ ≤
      Cb * K₈ * ‖A'‖ ^ 2 * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
    simp only [hT, ScaledSup.toFun_ofFun]
    have hℓ3 := pow_pos hℓ 3
    have h4' : ‖euclideanField (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (H (Dl A')) ⟨r.1.1, r.1.2⟩) r.2) (l.site, l.dir)‖ ≤
        K₈ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hℓ3]
      exact (mul_comm _ _).trans_le h4
    refine (norm_dotProduct_mulVec_repr_single_le_of_isSymm b hsymM _ hrepr l u).trans ?_
    calc Cb * ‖u‖ * ‖euclideanField (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (H (Dl A')) ⟨r.1.1, r.1.2⟩) r.2) (l.site, l.dir)‖ ≤
          Cb * ‖u‖ * (K₈ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left h4' (mul_nonneg hCb (norm_nonneg u))
      _ = Cb * K₈ * ‖A'‖ ^ 2 * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
  have hv : _ ≤ C₄ * ‖A'‖ ^ 2 * ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
    hV.trans_eq (by ring)
  have hsum := add_add_add_le_mul_add_of_le hτn0 hC₄ (mul_nonneg hCb hK₈) hK₀ hα hαα
    (norm_nonneg A') hA'.le hX hv hj hq he
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (hsum.trans_eq ?_)
  ring

omit [Fintype ι] [PartialOrder A] [StarOrderedRing A] in
/-- The coordinates of the field `δ_l b_i` are the unit vector at `((l.site, l.dir), i)`. -/
theorem ofSelfAdjoint_repr_single_coe_eq_single {X : Type*} [DecidableEq X]
    (l : LatticeLink X ι) (i : κ) :
    (fun r : (X × ι) × κ ↦ b.ofSelfAdjoint.repr
      ((Pi.single l ((b i : selfAdjoint A) : A) : LatticeLink X ι → A) ⟨r.1.1, r.1.2⟩) r.2) =
      Pi.single ((l.site, l.dir), i) 1 := by
  funext r
  obtain ⟨⟨x, μ⟩, j⟩ := r
  by_cases hl : (⟨x, μ⟩ : LatticeLink X ι) = l
  · subst hl
    have hb' : b.ofSelfAdjoint.repr ((b i : selfAdjoint A) : A) = Finsupp.single i 1 := by
      rw [← Module.Basis.ofSelfAdjoint_apply, Module.Basis.repr_self]
    by_cases hj : j = i
    · subst hj
      simp [hb']
    · simp [hb', hj]
  · have hne : ((x, μ), j) ≠ ((l.site, l.dir), i) := fun h ↦ hl (by
      obtain ⟨h1, -⟩ := Prod.mk.inj h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact LatticeLink.ext h2 h3)
    simp only [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hne, map_zero, Finsupp.coe_zero,
      Pi.zero_apply]

/-- **`|f|_{(-3)}` for the source of (128) at the chart of the lift** (T. Bałaban, CMP 102 (1985),
277, (127)–(133)): with the constants chosen before the volume, in the setting of
`exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau`, the source `f = ∇𝔉(A′) - Δ v(A′)` of (128)
in the coordinates of `b` (`∇𝔉(A′)_{(l, i)} = 𝔉′(A′) δ_l b_i`, `Δ` the Hessian matrix; the print's
`J - Δ^{(2)} A′ + V′(A′)`) has `‖f(y)‖ ≤ C_f (α + ‖A′‖) ℓ(y)⁻³` at every link `y`. -/
theorem exists_norm_euclideanField_criticalSource_le_of_landau [Nonempty ι] [Nonempty κ]
    [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ Cf αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 ≤ Cf ∧ 0 < αs ∧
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
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) = 0 →
        ∀ y : (ι → ZMod (towerSize L N K)) × ι,
          ‖euclideanField (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
                (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                  (T (B - H (Dl B)))) A'
                (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
              (torusHessianMatrix b τᵣ W *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) r) y‖ ≤
            Cf * (α + ‖A'‖) * (layerScale L K Ω y.1 ^ 3)⁻¹ := by
  obtain ⟨r₀, Cs, αs, ϱs, νs, hr₀, hCs, hαs, H7⟩ :=
    exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = ∑ i, ‖((b i : selfAdjoint A) : A)‖ := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := hBb ▸ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine ⟨r₀, √(Fintype.card κ) * (Cs * Bb), αs, ϱs, νs, hr₀, by positivity, hαs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' hLan y
  have hT : ∀ z : ScaledSup S, T z = ScaledSup.toFun z := fun _ ↦ rfl
  have h7 := H7 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    A' hA' hLan
  have hsym : (torusHessianMatrix b τᵣ W).IsSymm :=
    (isHermitian_torusHessianMatrix b τᵣ W).isSymm_of_map_starRingEnd
      (map_starRingEnd_torusHessianMatrix b τᵣ W)
  have hw : weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W =
      wilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W :=
    funext (weightedWilsonActionC_one _ _ W)
  have hentry : ∀ i : κ, (torusHessianMatrix b τᵣ W *ᵥ
      fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) (y, i) =
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 (T A')
          (T (ScaledSup.ofFun S (Pi.single ⟨y.1, y.2⟩ ((b i : selfAdjoint A) : A)))) := fun i ↦ by
    rw [hT, hT, ScaledSup.toFun_ofFun, hw,
      fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix b τ W,
      ofSelfAdjoint_repr_single_coe_eq_single b ⟨y.1, y.2⟩ i, mulVec_single_one, Matrix.col,
      hsym.eq]
    exact dotProduct_comm _ _
  rw [norm_euclideanField_eq_sqrt_sum]
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) y.1
  have hM : 0 ≤ Cs * (α + ‖A'‖) * (layerScale L K Ω y.1 ^ 3)⁻¹ * Bb :=
    mul_nonneg (mul_nonneg (mul_nonneg hCs (add_nonneg hα (norm_nonneg _)))
      (inv_nonneg.2 (pow_nonneg hℓ.le 3))) hBb0
  have hfi : ∀ i : κ, ‖fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          (T (B - H (Dl B)))) A'
          (ScaledSup.ofFun S (Pi.single ⟨y.1, y.2⟩ ((b i : selfAdjoint A) : A))) -
        (torusHessianMatrix b τᵣ W *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) (y, i)‖ ≤
        Cs * (α + ‖A'‖) * (layerScale L K Ω y.1 ^ 3)⁻¹ * Bb := fun i ↦ by
    rw [hentry i]
    refine (h7 ⟨y.1, y.2⟩ ((b i : selfAdjoint A) : A)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hCs
      (add_nonneg hα (norm_nonneg _))) (inv_nonneg.2 (pow_nonneg hℓ.le 3)))
    rw [hBb]
    exact Finset.single_le_sum (f := fun i ↦ ‖((b i : selfAdjoint A) : A)‖)
      (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hfi i) 2)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hM]
  ring

/-- For nonnegative reals, `C (C_f t + x + y) X ≤ C (C_f + 1) (t + x + y) X`: the constant of (136)
once the bound `C_f t` of the source is inserted. -/
theorem mul_add_add_le_mul_add_add_of_nonneg {C Cf t x y X : ℝ} (hC : 0 ≤ C) (hCf : 0 ≤ Cf)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) :
    C * (Cf * t + x + y) * X ≤ C * (Cf + 1) * (t + x + y) * X := by
  have key : C * (Cf + 1) * (t + x + y) * X - C * (Cf * t + x + y) * X =
      C * (t + Cf * (x + y)) * X := by ring
  have h : 0 ≤ C * (t + Cf * (x + y)) * X := by positivity
  linarith only [key, h]

include htr hb in
/-- **(136) at the chart of the lift, with the source of (128) bounded** (T. Bałaban, CMP 102
(1985), 277, (127)–(136), pp. 297–298): a REDUCTION of (136) to (128). With the constants chosen
before the volume, on every domain sequence at every background of the class (14) at
`0 ≤ α ≤ α_*`, for `A′` in the ball of radius `r₀` of the norm (43) with `R D* x = 0` (76),
`x = v(A′)`: if `x` solves (128) on `ker Qb` with the source `f = ∇𝔉(A′) - Δ x` of the functional
`𝔉(B) = 𝒜(T (B - H D(B)))` with `Δ` (the print's `J - Δ^{(2)} A′ + V′(A′)`), and
`|x|_{(-1)}, |∇ x|_{(-2)} ≤ B_x`, `|m^{-d} Qb x| ≤ β`, then
`|Δ_{U₀} x|_{(-3)} ≤ C₃ (α + ‖A′‖ + B_x + β)`. The premise `|f|_{(-3)} ≤ B_f` of
`exists_norm_covariantLaplacian_le_of_critical_of_plaquette` is discharged by
`exists_norm_euclideanField_criticalSource_le_of_landau`. -/
theorem exists_norm_covariantLaplacian_le_of_critical_of_landau [Nonempty ι]
    [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 < αs ∧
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
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A'
            (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
          (torusHessianMatrix b τᵣ W *ᵥ x) r
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
        ∀ Bx β : ℝ, 0 ≤ Bx → 0 ≤ β →
        (∀ y : (ι → ZMod (towerSize L N K)) × ι,
          ‖euclideanField x y‖ ≤ Bx * (layerScale L K Ω y.1)⁻¹) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ν μ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ x ((s.1, ν), s.2)) (y, μ)‖ ≤
            Bx * (layerScale L K Ω y ^ 2)⁻¹) →
        (∀ u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω,
          √(∑ i, ‖(((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) *
            (Qb *ᵥ x) (u, i)‖ ^ 2) ≤ β) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ x ((s.1, ν), s.2)) z‖ ≤
            C₃ * (α + ‖A'‖ + Bx + β) * (layerScale L K Ω z ^ 3)⁻¹ := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨C₃, hC₃, ϱ₃, ε₃, ν₃, hε₃, H3⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨r₀, Cf, αs, ϱs, νs, hr₀, hCf, hαs, H8⟩ :=
    exists_norm_euclideanField_criticalSource_le_of_landau b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  refine ⟨C₃ * (Cf + 1), by positivity, r₀, min αs ε₃, max ϱs ϱ₃, max νs ν₃, hr₀,
    lt_min hαs hε₃,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' x f hLan hfx Bx β hBx hβ hx hDx hβB z ν
  have hf := H8 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' hA' hLan
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₃ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW p).trans
      (div_le_div_of_nonneg_right (hαα.trans (min_le_right _ _)) (sq_nonneg _))
  have hBf : 0 ≤ Cf * (α + ‖A'‖) := mul_nonneg hCf (add_nonneg hα (norm_nonneg _))
  have h := H3 N K ((le_max_right _ _).trans hN) K Ω le_rfl hΩ.isMultiscaleGeometry ϱ
    ((le_max_right _ _).trans hϱ) hΩ.separated_of_one_le W hWp Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
    f x hfx (Cf * (α + ‖A'‖)) Bx β hBf hBx hβ hf hx hDx hβB z ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) z
  exact h.trans (mul_add_add_le_mul_add_add_of_nonneg hC₃ hCf (add_nonneg hα (norm_nonneg _))
    hBx hβ (inv_nonneg.2 (pow_nonneg hℓ.le 3)))

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_fderiv_weightedWilsonActionC_zero_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_fderiv_weightedWilsonActionC_zero_single_le

/-- info:
'LatticeGauge.Multiscale.norm_sum_apply_single_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_sum_apply_single_mul_le

/-- info:
'LatticeGauge.Multiscale.add_add_add_le_mul_add_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_add_add_le_mul_add_of_le

/-- info:
'LatticeGauge.Multiscale.norm_dotProduct_mulVec_repr_single_le_of_isSymm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_dotProduct_mulVec_repr_single_le_of_isSymm

/-- info:
'LatticeGauge.Multiscale.exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_fderiv_comp_sub_sub_hessian_le_of_landau

/-- info:
'LatticeGauge.Multiscale.ofSelfAdjoint_repr_single_coe_eq_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.ofSelfAdjoint_repr_single_coe_eq_single

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_criticalSource_le_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_euclideanField_criticalSource_le_of_landau

/-- info:
'LatticeGauge.Multiscale.mul_add_add_le_mul_add_add_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_add_le_mul_add_add_of_nonneg

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_landau
