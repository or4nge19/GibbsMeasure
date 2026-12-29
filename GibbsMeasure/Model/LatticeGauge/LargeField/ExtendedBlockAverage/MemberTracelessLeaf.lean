/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessPremises
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTowerRebase

/-!
# The premises of the closed form of `G` at the leaf's own objects

The premises of the closed form of `G` for the straightened average
(`eventuallyChosenAt_premises_tracelessHessian_meanContourFrame`) with their constants discharged
by the letters of the order of choice, and on the leaf's torus `(ℤ/2L^p)⁴` with the rows and the
mean-contour frame of the leaf's own tower over `2`:

* `EventuallyChosen.m₁'_le_r₁'`, `EventuallyChosenAt.of_le_pow_m₁'`: constants chosen from `L`
  alone are met by `L^{m'₁}`, `R₁ = L^{r'₁}` and the class constant `εᵥ`;
* `eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le`: on every torus
  `(ℤ/L^K N)⁴` with `L^{m'₁} ≤ N`, `ϱ ≥ L^{m'₁}`, `L² α ≤ εᵥ`;
* `eventuallyChosenAt_premises_tracelessHessian_of_volumeFloor`: at the levels read
  by the representation (`volumeFloor L y + k ≤ p`), `ϱ ≥ R₁`, `L² α ≤ εᵥ`, with the leaf's rows and
  frame at the levels `p - j`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge

open LargeField Multiscale

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **`R₁ ≥ M₁`** ([CA] Stage 5: the exponent `r'₁` of the separation `R₁` is chosen upward after
the exponent `m'₁` of the large cubes `M₁`): far enough along the order, `m'₁ ≤ r'₁`. -/
theorem EventuallyChosen.m₁'_le_r₁' : EventuallyChosen fun _ 𝔭 _ ↦ 𝔭.m₁' ≤ 𝔭.r₁' := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ _ ↦ ?_
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun m₁ ↦ ?_
  filter_upwards [eventually_ge_atTop m₁] with r₁ hr₁
  iterate 10 refine Eventually.of_forall fun _ ↦ ?_
  exact hr₁

/-- **Constants of `L` alone, at the letters chosen after them**: if a property `B L` holds far
enough along the order with the class constant, and from `B L` one gets a bound `D` and a smallness
`e > 0` such that `R` holds at every parameter tuple with `D ≤ L^{m'₁}`, `m'₁ ≤ m'` and class
constant `εᵥ ≤ e`, then `R` holds far enough along the order with the class constant. -/
theorem EventuallyChosenAt.of_le_pow_m₁' {B : ℕ → Prop}
    {R : ℕ → BalabanParameters → ℝ → ℝ → Prop} (hB : EventuallyChosenAt fun L _ _ _ ↦ B L)
    (hR : ∀ L, B L → ∃ D e : ℝ, 0 < e ∧ ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ),
      D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ e → R L 𝔭 εᵥ γ) :
    EventuallyChosenAt R :=
  EventuallyChosenAt.of_eventually_le_pow_m₁' (P := fun L _ _ ↦ B L)
    (eventuallyChosenAt_rBary_εBary_iff.1 hB) fun L _ _ hp ↦ by
      obtain ⟨D, e, he, H⟩ := hR L hp
      exact ⟨D, e, he, fun 𝔭 εᵥ γ _ _ ↦ H 𝔭 εᵥ γ⟩

open scoped _root_.Matrix in
/-- **The premises of the closed form of `G` for the straightened average, at the letters of the
order** (`eventuallyChosenAt_premises_tracelessHessian_meanContourFrame` with its constants, chosen
from `L` alone, discharged by the letters chosen after them): far enough along the order with the
class constant, the conclusion of that theorem holds on every torus `(ℤ/L^K N)⁴` with
`L^{m'₁} ≤ N`, for every separation `ϱ ≥ L^{m'₁}` and every `α` with `L² α ≤ εᵥ`. -/
theorem eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le (n : ℕ)
    [NeZero n]
    {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) (τ : Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ)
    (b : Module.Basis (κ ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)))
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ))
        ((b c : Matrix (Fin n) (Fin n) ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix (Fin n) (Fin n) ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix (Fin n) (Fin n) ℂ) = c₁ • 1) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], L ^ 𝔭.m₁' ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.m₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          (layer k Ω c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          (layer k Ω c) x)) a) ∧
      (∀ v : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            (layer k Ω c) x)) *ᵥ v = 0 →
        Q *ᵥ ((torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix id
          (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ,
        T = (torusHessianMatrix b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ)))
              (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l))).submatrix
              (fun p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ ↦ (p.1, Sum.inl p.2))
              (fun p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ ↦ (p.1, Sum.inl p.2)) +
          (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix id
              (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
                (layer k Ω c) x)) a *
            ((torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix id Subtype.val)ᴴ +
          Qᴴ * Matrix.diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card (Fin 4)) L r.1.1.1.1 a : ℝ) : ℂ)) * Q →
        T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det := by
  refine EventuallyChosenAt.of_le_pow_m₁'
    (eventuallyChosenAt_premises_tracelessHessian_meanContourFrame n β hβ hcβ τ b htr hb hbβ hbc ha)
    fun L hB ↦ ?_
  by_cases hL : 2 ≤ L
  · obtain ⟨ϱ₀, ε₀, ν₀, hε₀, H⟩ := @hB ⟨by omega⟩ hL
    refine ⟨max ϱ₀ ν₀, ε₀, hε₀, fun 𝔭 εᵥ γ hD _ he _ _ N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U
      α hα hαε hU Q hQ ↦ ?_⟩
    have hLm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) = (L : ℝ) ^ 𝔭.m₁' := Nat.cast_pow L 𝔭.m₁'
    have hν : ν₀ ≤ N :=
      (Nat.cast_le.1 ((le_max_right ϱ₀ (ν₀ : ℝ)).trans hD)).trans hN
    have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left ϱ₀ (ν₀ : ℝ)).trans (hD.trans (hLm.trans_le hϱ))
    exact H N K hν k Ω hgeom hkK ϱ hϱ₀ hsep o ho ho' U α hα (hαε.trans he) hU Q hQ
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩

open scoped _root_.Matrix in
/-- **The premises of the closed form of `G` on the leaf's torus, at the leaf's own objects and
the letters of the order** (the leaf-torus theorem
`eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus` with its guards
discharged): far enough along the order with the class constant, for `L ≥ 2`, a
level `k` read by the representation (`volumeFloor L y + k ≤ p`), a multiscale geometry `Ω` of
depth `k` of the leaf's torus `(ℤ/2L^p)⁴` separated by `ϱ L^j`, `ϱ ≥ R₁ = L^{r'₁}`, an axial order
and a special unitary field `U` of the leaf's torus whose plaquettes are within `α ℓ(p)⁻²` of `1`,
`L² α ≤ εᵥ`: with the rows `Q` and the mean-contour frame of the leaf's own tower over `2` (at the
levels `p - j`), the conclusion of `eventuallyChosenAt_premises_tracelessHessian_meanContourFrame`
holds at the cast domains `Ω'` and the cast field `U'` of the tower of depth `k` over
`N' = 2 L^{p-k}`, and the leaf's extended background is the leaf's complex tower on the blocks of
every bond. -/
theorem eventuallyChosenAt_premises_tracelessHessian_of_volumeFloor (n : ℕ)
    [NeZero n] {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) (τ : Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ)
    (b : Module.Basis (κ ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)))
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ))
        ((b c : Matrix (Fin n) (Fin n) ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix (Fin n) (Fin n) ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix (Fin n) (Fin n) ℂ) = c₁ • 1) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L 2 p) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let U' : LevelField (Fin 4) (Fin n) L N' k :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) L k Ω' × κ)
          (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) L k Ω' × κ)
          (s : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L 2 (p - (r.1.1.1.1 : ℕ)) (p - (p - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L 2 (Nat.sub_le p (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a (castLink (towerSize L N' (k - (r.1.1.1.1 : ℕ)))
                    (towerSize L 2 (p - (r.1.1.1.1 : ℕ)))
                    ⟨towerIndex L N' k (k - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩)) 0
              (Pi.single (castLink (towerSize L N' k)
                (towerSize L 2 (p - (r.1.1.1.1 : ℕ) + (p - (p - (r.1.1.1.1 : ℕ)))))
                  ⟨s.1.1, s.1.2⟩) (tracelessComplexBasis β s.2))) r.2) →
      (IsUnit (multiscaleOperatorOn univ L k Ω' (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U' l)))
        (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L 2 β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          (layer k Ω' c) (castSite (Fin 4) (towerSize L N' k) (towerSize L 2 p) x))) a) ∧
      IsUnit (cornerGreenSq univ L k Ω' (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U' l)))
        (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L 2 β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          (layer k Ω' c) (castSite (Fin 4) (towerSize L N' k) (towerSize L 2 p) x))) a) ∧
      (∀ v : {x : (Fin 4 → ZMod (towerSize L N' k)) × κ //
          x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N' k)))} → ℂ,
        averageOn univ L k Ω' (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L 2 β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            (layer k Ω' c) (castSite (Fin 4) (towerSize L N' k) (towerSize L 2 p) x))) *ᵥ v = 0 →
        Q *ᵥ ((torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U' l)))).submatrix id
          (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N' k)) × κ //
            x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N' k)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ,
        T = (torusHessianMatrix b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ)))
              (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U' l))).submatrix
              (fun s : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ (s.1, Sum.inl s.2))
              (fun s : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ (s.1, Sum.inl s.2)) +
          (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U' l)))).submatrix id
              (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N' k)) × κ //
                x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N' k)))} → _) *
            multiscaleLandauProjection univ L k Ω' (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
                (Matrix.specialUnitaryGroup.toUnitary (U' l)))
              (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L 2 β hβ hcβ
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
                (layer k Ω' c) (castSite (Fin 4) (towerSize L N' k) (towerSize L 2 p) x))) a *
            ((torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U' l)))).submatrix id Subtype.val)ᴴ +
          Qᴴ * Matrix.diagonal (fun r : LevelBond univ L k Ω' × κ ↦
            ((levelBondWeight (Fintype.card (Fin 4)) L r.1.1.1.1 a : ℝ) : ℂ)) * Q →
        T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det) ∧
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) L k Ω',
      ∀ t, k - (c.1.1.1 : ℕ) ≤ t → t ≤ k →
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' t)) (Fin 4),
        (towerIndex L N' t (k - (c.1.1.1 : ℕ)) l.site =
            towerIndex L N' k (k - (c.1.1.1 : ℕ)) c.1.1.2 ∨
          towerIndex L N' t (k - (c.1.1.1 : ℕ)) l.site =
            towerIndex L N' k (k - (c.1.1.1 : ℕ)) c.1.1.2 +
              (Pi.single c.1.2 1 : Fin 4 → ZMod (towerSize L N' (k - (c.1.1.1 : ℕ))))) →
        (towerIndex L N' t (k - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
            towerIndex L N' k (k - (c.1.1.1 : ℕ)) c.1.1.2 ∨
          towerIndex L N' t (k - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
            towerIndex L N' k (k - (c.1.1.1 : ℕ)) c.1.1.2 +
              (Pi.single c.1.2 1 : Fin 4 → ZMod (towerSize L N' (k - (c.1.1.1 : ℕ))))) →
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
            (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
              (n := Fin n) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L)
              2 p U (p - k + t) (castLink (towerSize L N' t) (towerSize L 2 (p - k + t)) l))) =
          finestComplexAverage L 2 p (p - k + t)
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            (castLink (towerSize L N' t) (towerSize L 2 (p - k + t)) l) := by
  have Hm := EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.m₁'_le_r₁'
  have Hm' := EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.m₁'_add_three_le_m'
  have H10 : EventuallyChosenAt fun L 𝔭 _ _ ↦
      (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) :=
    EventuallyChosenAt.of_le_pow_m₁' (B := fun _ ↦ True) (Hm.mono fun _ _ _ _ _ ↦ trivial)
      fun L _ ↦ ⟨2 * (Fintype.card (Fin 4) + 1) * L, 1, one_pos, fun _ _ _ hD _ _ ↦ hD⟩
  refine ((eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le n β hβ hcβ τ
    b htr hb hbβ hbc ha).and ((eventuallyChosenAt_extended_eq_finestComplexAverage_of_leafTorus
      n).and (Hm.and (Hm'.and H10)))).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL p k N' _ y hN' hfl Ω hgeom ϱ hϱ hsep o ho ho' U α hα hαε hU
  subst hN'
  intro Ω' U' Q hQ
  have hr : 𝔭.m₁' ≤ 𝔭.r₁' := h.2.2.1
  have h3 : 𝔭.m₁' + 3 ≤ 𝔭.m' := h.2.2.2.1
  have h10 : (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) := h.2.2.2.2
  have hp := 𝔭.add_le_of_volumeFloor_add_le hfl
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hN : L ^ 𝔭.m₁' ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have hLr : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁' := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hr
  have hϱm : (L : ℝ) ^ 𝔭.m₁' ≤ ϱ := (Nat.cast_pow L 𝔭.m₁').symm.trans_le (hLr.trans hϱ)
  have hgeom' : IsMultiscaleGeometry L k Ω' := hgeom.image_castSite hT
  have hsep' := lt_dist_image_castSite_of_lt_dist (L := L) (k := k) hT hsep
  have hU' : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U' q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω' q.site ^ 2 := fun q ↦ by
    have e := norm_plaquetteHolonomy_castLink_sub_one_le
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hT L k Ω U (ε := α)
      (fun q ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hU q) q
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hQ' := hQ.trans (congrArg Matrix.of (funext fun r ↦ funext fun s ↦
    congrArg (fun F ↦ (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) * ((tracelessComplexBasis β).repr F) r.2)
      (fderiv_straightenedIterate_towerSize_castLink 2 (p - k) k p (by omega)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (Fin.is_le r.1.1.1.1)
        ⟨towerIndex L (towerSize L 2 (p - k)) k (k - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩
        ⟨s.1.1, s.1.2⟩ (tracelessComplexBasis β s.2)).symm))
  have hΦ : (fun c x ↦ meanContourFrame L (towerSize L 2 (p - k)) β hβ hcβ
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
        (layer k Ω' c) x) =
      fun c x ↦ meanContourFrame L 2 β hβ hcβ
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (layer k Ω' c)
        (castSite (Fin 4) (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) x) :=
    funext fun c ↦ funext fun x ↦ meanContourFrame_towerSize_castSite β hβ hcβ 2 (p - k) k p
      (by omega) (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (layer_le k Ω' c) x
  have hK := congrArg (cellKernelMatrix L k Ω') hΦ
  have H1 := @h.1 hinst hL (towerSize L 2 (p - k)) k _ hN k Ω' hgeom' le_rfl ϱ hϱm hsep' o ho ho'
    U' α hα hαε hU' Q hQ'
  rw [hK] at H1
  refine ⟨H1, fun c t ht1 ht2 l hl1 hl2 ↦ ?_⟩
  exact @h.2.1 hinst hL p k _ _ rfl hkp Ω hgeom ϱ (h10.trans (hLr.trans hϱ)) hsep U α hα hαε hU c t
    ht1 ht2 l hl1 hl2

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.EventuallyChosen.m₁'_le_r₁'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosen.m₁'_le_r₁'

/-- info:
'LatticeGauge.EventuallyChosenAt.of_le_pow_m₁'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.of_le_pow_m₁'

/-- info:
'LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le

/-- info:
'LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_of_volumeFloor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_of_volumeFloor
