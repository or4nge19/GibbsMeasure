/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CompletedLiftSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.RealForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TrueHessian
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# The second variation and the averages of the real fields of a colour subspace

T. Bałaban, CMP 102 (1985), 277, (41), p. 284: in the Landau gauge the second variation of the
action is the form of `Δ_π`. Here on the fields with values in a real subspace `𝔤` of the
self-adjoint elements invariant under the conjugations; and the averages of such a field vanish
exactly when the rows of the matrix of the averages do.

* `Submodule.mem_of_mem_span_complex_of_star_eq`: the real points of the complex span of `𝔤`;
* `fderiv_fderiv_wilsonActionC_zero_apply_self_eq_of_landau_subrepresentation`;
* `exists_mulVec_eq_zero_iff_fderiv_structureNewCoordC_eq_zero_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

/-- A self-adjoint element of the complex span of a real subspace of the self-adjoint elements with
a trace basis is in the subspace. -/
theorem Submodule.mem_of_mem_span_complex_of_star_eq {A κ : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Finite κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0) {x : A}
    (hx : x ∈ Submodule.span ℂ (𝔤 : Set A)) (hs : star x = x) : x ∈ 𝔤 := by
  let := Fintype.ofFinite κ
  have hr (i : κ) : τ ((b i : A) * x) = (((τ ((b i : A) * x)).re : ℝ) : ℂ) := by
    have h1 := map_star_of_forall_mul_star_nonneg τ
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) ((b i : A) * x)
    rw [star_mul, hs, show star (b i : A) = b i from h𝔤 (b i).2, htr] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
    (fun i j ↦ htr (b i) (b j)) hb hx]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [hr i, Complex.coe_smul]
  exact 𝔤.smul_mem _ (b i).2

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

/-- **`𝒜″(0) = Δ_π` in the Landau gauge, on the fields with values in `𝔤`** (T. Bałaban, CMP 102
(1985), 277, (41), p. 284): if the trace coordinates `c(Z)` of a `𝔤`-valued field `Z` satisfy
`R Dᴴ c(Z) = 0`, then `𝒜″(0)(Z, Z) = c(Z) ⬝ Δ_π c(Z)`, `Δ_π` the pulled Hessian on `𝔤`-valued
fields. Every torus, every `Q'`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_self_eq_of_landau_subrepresentation {n : ℕ}
    [NeZero n] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (Z : LatticeLink (ι → ZMod n) ι → A) (hZ : ∀ l, Z l ∈ 𝔤) :
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _)
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let c := fun p : ((ι → ZMod n) × ι) × κ ↦ τ ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)
    (R * Dᴴ) *ᵥ c = 0 →
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 Z Z =
        c ⬝ᵥ ((Sπᴴ * H * Sπ) *ᵥ c) := by
  intro H D R Sπ c hc
  have hτs : ∀ z, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star z) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) z) :=
    map_star_of_forall_mul_star_nonneg _ fun z ↦ map_nonneg τ (mul_star_self_nonneg z)
  -- the coordinates are real
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod n) × ι) × κ → ℝ,
      v = fun p ↦ τᵣ ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩) := ⟨_, rfl⟩
  have hcv : c = fun p ↦ (v p : ℂ) := funext fun p ↦ by
    have h1 := hτs ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)
    rw [star_mul, show star (b p.2 : A) = b p.2 from h𝔤 (b p.2).2,
      show star (Z ⟨p.1.1, p.1.2⟩) = Z ⟨p.1.1, p.1.2⟩ from h𝔤 (hZ _)] at h1
    rw [hv]
    exact (Complex.conj_eq_iff_re.1 (h1.symm.trans (htr _ _))).symm
  have hcs : star c = c := by
    rw [hcv]
    exact funext fun p ↦ Complex.conj_ofReal _
  -- the field from its coordinates
  let Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A := fun l ↦ ⟨Z l, h𝔤 (hZ l)⟩
  have hY : (fun l ↦ ∑ i, v ((l.site, l.dir), i) • Submodule.inclusion h𝔤 (b i)) = Y :=
    funext fun l ↦ by
      have h1 : ∑ i, v ((l.site, l.dir), i) • b i = ⟨Z l, hZ l⟩ := by
        conv_rhs => rw [← b.sum_repr ⟨Z l, hZ l⟩]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.repr_eq_trace_mul hb, hv]
      have h2 := congrArg (Submodule.inclusion h𝔤) h1
      rw [map_sum] at h2
      simp only [map_smul] at h2
      exact h2
  have hS : Sπ *ᵥ c = c := one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau
    (fun l ↦ ρ𝔤 (W l)) Q' a (by rw [mulVec_mulVec]; exact hc)
  have h1 : star c ⬝ᵥ ((Sπᴴ * H * Sπ) *ᵥ c) = star c ⬝ᵥ (H *ᵥ c) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hS, dotProduct_mulVec, ← star_mulVec, hS]
  have h2 := star_dotProduct_torusHessianMatrixOfFamily_mulVec
    (fun i ↦ (Submodule.inclusion h𝔤 (b i) : selfAdjoint A)) τᵣ univ W v
  have h3 := fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    hτs W Y
  have h4 : c ⬝ᵥ ((Sπᴴ * H * Sπ) *ᵥ c) = star c ⬝ᵥ (H *ᵥ c) :=
    (congrArg (· ⬝ᵥ ((Sπᴴ * H * Sπ) *ᵥ c)) hcs).symm.trans h1
  rw [h4, hcv]
  refine h3.trans (Eq.trans ?_ h2.symm)
  rw [← hY]
  rfl

include htr hb in
/-- **The averages of a `𝔤`-valued field vanish exactly when its rows do**, at a background with the
layer bound, on a domain sequence whose first domain is the torus: for `Y` with values in the
complex span of `𝔤`, `Q c(Y) = 0` if and only if `Φ′(0) Y = 0`. -/
theorem exists_mulVec_eq_zero_iff_fderiv_structureNewCoordC_eq_zero_subrepresentation
    [Nontrivial A] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ → ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
        (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ Y : ScaledSup S, (∀ l, ScaledSup.toFun Y l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        ((levelBondAverageMatrix b τᵣ h𝔤 W K Ω *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            τ ((b r.2 : A) * ScaledSup.toFun Y ⟨r.1.1, r.1.2⟩)) = 0 ↔
          fderiv ℂ (fun Z : ScaledSup S ↦
            structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 Y =
              0) := by
  obtain ⟨α₀, hα₀, ν₁, ϱ₀, H⟩ :=
    exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL
  refine ⟨α₀, hα₀, ν₁, ϱ₀, fun N K Mc _ hN ϱ Ω hΩ hΩ0 hϱ W α hα hαα hW P _ S hS Y hY ↦ ?_⟩
  have h := H N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW _ rfl S hS Y hY
  have hon : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0 :=
    PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb
  have hco (u : κ → ℂ) (i : κ) : τ ((b i : A) * ∑ j, u j • (b j : A)) = u i := by
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hon, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  constructor
  · intro h0
    refine funext fun j ↦ funext fun c ↦ (h 0 (fun p i ↦ ?_) j c).trans ?_
    · rw [h0]
      simp
    · simp
  · intro h0
    obtain ⟨V, hV⟩ : ∃ V, V = levelBondAverageMatrix b τᵣ h𝔤 W K Ω *ᵥ
      fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        τ ((b r.2 : A) * ScaledSup.toFun Y ⟨r.1.1, r.1.2⟩) := ⟨_, rfl⟩
    rw [← hV] at h ⊢
    have hL0 (m : ℕ) : (L : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    have h1 := h (fun j c ↦ ∑ i, (((L : ℂ) ^ (Fintype.card ι * (K - (j : ℕ))))⁻¹ *
      V (retainedLevelBond hΩ j c, i)) • (b i : A)) fun p i ↦ by
        rw [hco, mul_inv_cancel_left₀ (hL0 _)]
    funext ⟨q, i⟩
    obtain ⟨⟨j, c⟩, rfl⟩ := retainedLevelBond_surjective hΩ hΩ0 q
    have h2 := h1 j c
    rw [h0] at h2
    simp only [hco] at h2
    have h3 := congrArg (fun z : A ↦ τ ((b i : A) * z)) h2
    simp only [hco, Pi.zero_apply, mul_zero, map_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (inv_ne_zero (hL0 _))

end LatticeGauge.Multiscale
