/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOperatorSubspace

/-!
# The operator of the critical equation on a colour subspace, for any lift

T. Bałaban, CMP 102 (1985), 277, (99)–(111), (117), pp. 293–295, at a real subspace `𝔤` of the
self-adjoint elements which is invariant under the conjugations, for every `L ≥ 2`. The form of
`Δ₁` reads the current through a lift. The operator which inverts it on the constrained fields
exists for any real lift with a decaying kernel, in particular for the completed lift.

* `exists_criticalOperator_norm_le_of_lift_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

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
/-- **The operator `𝔊` of the critical equation for any lift, on a colour subspace, every `L ≥ 2`**
(T. Bałaban, CMP 102 (1985), 277, (99)–(111), (117), pp. 293–295): `𝔤` is a real subspace of the
self-adjoint elements invariant under the conjugations and `δ₀ > 0`, `B ≥ 0`. There are `C ≥ 0`,
`α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain sequence, the background
and the lift, such that at every background of the class of (14), p. 280, `α ≤ α_*`, and for every
operator `H` from the data on the retained rows to the fields which commutes with the star and has
the kernel bound `B e^{-δ₀ D} m_p⁻¹`: with `β(δ, x) = c(δ) ⬝ Δ_π c(x) - ½ J (H (Φ″(0)(x, δ) +
Φ″(0)(δ, x)))` there is an operator `𝔊` with constrained values, `β(δ, 𝔊 w) = ∑_l τ(δ(l) w(l))` for
the constrained `δ`, and `‖𝔊‖ ≤ C`; and there is an operator `N` with constrained values and
`‖N‖ ≤ 1` which corrects the part of the current: `β(δ, x + N x) = c(δ) ⬝ Δ_π c(x)` for the
constrained `δ`. At the lift of the constrained minimiser this is
`exists_criticalOperator_norm_le_subrepresentation`. -/
theorem exists_criticalOperator_norm_le_of_lift_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {δ₀ B : ℝ} (hδ₀ : 0 < δ₀) (hB : 0 ≤ B) :
    ∃ C αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < αs ∧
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
    ∀ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X, ScaledSup.toFun (Hl (star X)) = star (ScaledSup.toFun (Hl X))) →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (Hl fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B * Real.exp (-(δ₀ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
    let Φ := fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let J := fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
    let β := fun δ x : ScaledSup S ↦ c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      (1 / 2 : ℂ) * J (ScaledSup.toFun (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x)))
    Δπ.IsSymm ∧ ∃ 𝔊 : ScaledSup Y →L[ℂ] ScaledSup S, (∀ w, con (𝔊 w)) ∧
      (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ‖𝔊‖ ≤ C ∧
      ∃ N₁ : ScaledSup S →L[ℂ] ScaledSup S, ‖N₁‖ ≤ 1 ∧ (∀ x, con (N₁ x)) ∧
        ∀ δ, con δ → ∀ x, β δ (x + N₁ x) =
          c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) := by
  obtain ⟨η, _, _, B₀, hB₀⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hτ0
  obtain ⟨C₀, α₀, ϱ₀, ν₀, hC₀, hα₀, -, H0⟩ :=
    exists_constrainedGreen_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨K₀, α₂, ϱ₂, ν₂, hK₀, hα₂, H2⟩ :=
    exists_currentSecondJet_trace_and_norm_le_of_kernel (ι := ι) B₀ τ htr hB₀ hL hδ₀ hB
  obtain ⟨ε₀, ϱ₁, ν₁, hε₀, HP⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  have hCK : 0 < 2 * (C₀ * K₀) + 1 := by positivity
  refine ⟨2 * C₀, min (min α₀ ε₀) (min α₂ (1 / (2 * (C₀ * K₀) + 1))), max ϱ₀ (max ϱ₁ ϱ₂),
    max ν₀ (max ν₁ ν₂), by positivity,
    lt_min (lt_min hα₀ hε₀) (lt_min hα₂ (one_div_pos.2 hCK)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  have hsymm := (HP N K Ω hΩ.isMultiscaleGeometry hN.2.1 ϱ hϱ.2.1 hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hαs.1.2 (sq_nonneg _))) Q hQ).2.1
  obtain ⟨𝔊₀, hcon, hinv, -, hn₀⟩ := H0 N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hαs.1.1 hW Q hQ
  intro Q' H D R Sπ Δπ S Y c con Hl hHs hker Φ J β
  refine ⟨hsymm, ?_⟩
  obtain ⟨Ξ, hΞ, hΞn⟩ := H2 N K Mc hN.2.2 ϱ Ω hΩ hϱ.2.2 W α hα hαs.2.1 hW S
    (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l) Hl hHs hker
  -- the part of the current is a contraction
  have hCe : C₀ * (α * K₀) ≤ 1 / 2 := by
    have h1 : α * (2 * (C₀ * K₀) + 1) ≤ 1 := (le_div_iff₀ hCK).1 hαs.2.2
    linarith [h1, hα]
  have hcomp : ∀ x, ‖𝔊₀ (Ξ x)‖ ≤ 1 / 2 * ‖x‖ := fun x ↦ by
    refine (hn₀ _).trans ((mul_le_mul_of_nonneg_left (hΞn x) hC₀).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCe (norm_nonneg x)
  obtain ⟨𝔊, h𝔊⟩ := exists_apply_eq_apply_add_apply_of_norm_le 𝔊₀
    (LinearMap.toContinuousLinearMap Ξ) (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hcomp)
  have h𝔊' : ∀ w, 𝔊 w = 𝔊₀ (w + Ξ (𝔊 w)) := h𝔊
  have hβ : ∀ δ x, β δ x = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun (Ξ x) l) := fun δ x ↦
    congrArg (_ - ·) (hΞ δ x).symm
  have hcon' : ∀ w, con (𝔊 w) := fun w ↦ by rw [h𝔊']; exact hcon _
  have hinv' : ∀ δ, con δ → ∀ w,
      β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l) := fun δ hδ w ↦ by
    have h1 := hinv δ hδ (w + Ξ (𝔊 w))
    rw [← h𝔊'] at h1
    rw [hβ, h1, ScaledSup.toFun_add]
    simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib, add_sub_cancel_right]
  refine ⟨𝔊, hcon', hinv', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_,
    𝔊.comp (LinearMap.toContinuousLinearMap Ξ),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun x ↦ hcon' _,
    fun δ hδ x ↦ ?_⟩
  · have h1 : ‖𝔊 w‖ ≤ C₀ * ‖w‖ + 1 / 2 * ‖𝔊 w‖ := by
      conv_lhs => rw [h𝔊', map_add]
      exact (norm_add_le _ _).trans (add_le_add (hn₀ w) (hcomp _))
    linarith
  · change ‖𝔊 (Ξ x)‖ ≤ 1 * ‖x‖
    have h1 : ‖𝔊 (Ξ x)‖ ≤ 1 / 2 * ‖x‖ + 1 / 2 * ‖𝔊 (Ξ x)‖ := by
      conv_lhs => rw [h𝔊', map_add]
      exact (norm_add_le _ _).trans (add_le_add (hcomp x) (hcomp _))
    linarith
  · have h1 : β δ (x + 𝔊 (Ξ x)) = β δ x + β δ (𝔊 (Ξ x)) := by
      have h2 : c (ScaledSup.toFun (x + 𝔊 (Ξ x))) =
          c (ScaledSup.toFun x) + c (ScaledSup.toFun (𝔊 (Ξ x))) := funext fun p ↦ by
        change τ ((b p.2 : A) * (ScaledSup.toFun x _ + ScaledSup.toFun (𝔊 (Ξ x)) _)) = _
        rw [mul_add, map_add]
        rfl
      rw [hβ, hβ, hβ, h2, mulVec_add, dotProduct_add, map_add, ScaledSup.toFun_add]
      simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
      ring
    change β δ (x + 𝔊 (Ξ x)) = _
    rw [h1, hinv' δ hδ, hβ, sub_add_cancel]

end LatticeGauge.Multiscale
