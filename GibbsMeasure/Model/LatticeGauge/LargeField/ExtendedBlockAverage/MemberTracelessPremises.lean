/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MeanContourAveraging
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerLayer
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRebase
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerRebase
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementTraceless

/-!
# The premises of the closed form of `G` for the straightened average

The mean-contour frame is uniformly averaging (`MeanContourAveraging.lean`) and the rows
`Q = L^{4j} D` of the straightened average are in `IsLevelBondRows` (`MemberLevelBondRows.lean`), so
the premises of the closed form of `G` at the traceless colour
(`IsUniformAveragingFrame.exists_premises_of_rows_tracelessHessian`) hold for them together.

* `Multiscale.IsMultiscaleGeometry.image_castSite`, `lt_dist_image_castSite_of_lt_dist`: a
  multiscale geometry and its separation read through the cast along `a = b`;
* `eventuallyChosenAt_premises_tracelessHessian_meanContourFrame`: on every torus `(ℤ/L^K N)⁴`,
  `N ≥ ν₀`;
* `eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus`: on the leaf's torus
  `(ℤ/2L^p)⁴` read as the tower of depth `k` over `2 L^{p-k}`, together with the background of the
  leaf's own extended tower on the blocks of every bond;
* `eventuallyChosenAt_extended_eq_finestComplexAverage_of_leafTorus`: that background is the leaf's
  own complex tower at the same level.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge

open LargeField Multiscale

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **A multiscale geometry read on an equal torus**: along `a = b`, the cast of the domains of a
multiscale geometry of depth `k` is a multiscale geometry of depth `k`. -/
theorem Multiscale.IsMultiscaleGeometry.image_castSite {ι : Type*} [Fintype ι] {L k a b : ℕ}
    [NeZero a] [NeZero b] {Ω : ℕ → Finset (ι → ZMod a)}
    (hΩ : IsMultiscaleGeometry L k Ω) (h : a = b) :
    IsMultiscaleGeometry L k (fun j ↦ (Ω j).image (castSite ι a b)) := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simpa only [he, Finset.image_id] using hΩ

/-- **The separation of the domains reads through the cast** along `a = b`: if the sites off
`Ω j` are farther than `ϱ L^j` from `Ω (j + 1)`, the same holds for the cast domains. -/
theorem lt_dist_image_castSite_of_lt_dist {ι : Type*} [Fintype ι] [DecidableEq ι] {L k a b : ℕ}
    (h : a = b) {Ω : ℕ → Finset (ι → ZMod a)} {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod a))).dist x y :
        ℝ)) :
    ∀ j, 1 ≤ j → j < k → ∀ x ∉ (Ω j).image (castSite ι a b),
      ∀ y ∈ (Ω (j + 1)).image (castSite ι a b), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod b))).dist x y :
          ℝ) := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simpa only [he, Finset.image_id] using hsep

open scoped _root_.Matrix in
/-- **The premises of the closed form of `G` for the straightened average** (T. Bałaban, CMP 99
(1985), 389, (3.111), (3.115), (3.122), pp. 417–420, at `SU(n)`, the compression of (3.10), p. 392,
with the averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12); here all links of the
torus): for a basis `β` of the traceless self-adjoint matrices with `tr (β a β a') = c_β δ`, a trace
`τ`, a `Re τ`-orthonormal basis `b` adapted to `β` and the centre, and `a > 0`, far enough along the
order of choice, for `L ≥ 2` there are `ϱ₀`, `ε₀ > 0` and `ν₀` such that on every torus
`(ℤ/L^K N)⁴`, `N ≥ ν₀`, for a multiscale geometry separated by `ϱ L^j`, `ϱ ≥ ϱ₀`, an axial order and
a special unitary field whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ ε₀`, with the
mean-contour frame and the rows `Q = L^{4j} D`: `Δ'_a` and `Q' G'² Q'*` are invertible,
`Q (D v) = 0` whenever `Q' v = 0`, and `T = H₀ + D R Dᴴ + Qᴴ W Q` is positive definite with
`Q T⁻¹ Qᴴ` invertible, `H₀` the compression of the torus Hessian at the field to the coordinates
of `β`. -/
theorem eventuallyChosenAt_premises_tracelessHessian_meanContourFrame (n : ℕ) [NeZero n]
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
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ϱ₀ ε₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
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
  refine ((eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame n β hβ hcβ ha).and
    (eventuallyChosenAt_isLevelBondRows_of_layer n)).mono fun L _ _ _ h ↦ ?_
  intro hinst hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h.1 hinst hL
  obtain ⟨ε₁r, -, Hr⟩ := @h.2 hinst hL
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    hΦ.exists_premises_of_rows_tracelessHessian τ b β hβ hcβ htr hb hbβ hbc hL ha hγ hε₁ hC₀
      (Fintype.card (Fin 4) + 1)
  obtain ⟨KQ, -, HK⟩ := Hr β hβ hcβ
  obtain ⟨ε₀r, hε₀r, -, HQ⟩ := HK q₀ hq₀
  refine ⟨max ϱ₀ (2 * (Fintype.card (Fin 4) + 1) * L), min ε₀ ε₀r, max ν₀ 2, lt_min hε₀ hε₀r,
    fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU Q hQ ↦ ?_⟩
  have hrows := HQ N K ((le_max_right _ _).trans hN) k Ω hgeom hkK ϱ ((le_max_right _ _).trans hϱ)
    hsep o ho ho' U α hα (hαε.trans (min_le_right _ _)) hU Q hQ a
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hα₀ : α ≤ ε₀ :=
    (le_mul_of_one_le_left hα hL1).trans (hαε.trans (min_le_left _ _))
  have hW : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
        unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        ε₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (hU p).trans (div_le_div_of_nonneg_right hα₀ (sq_nonneg _))
  exact H N K ((le_max_left _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep o ho
    ho' contourFamily isContourChoice_contourFamily U hW q₀ KQ (abs_of_pos hq₀).le Q hrows

open scoped _root_.Matrix in
/-- **The premises of the closed form of `G` on the leaf's torus, with the leaf's background**
(`eventuallyChosenAt_premises_tracelessHessian_meanContourFrame` on the torus `(ℤ/2L^p)⁴` read as
the tower of depth `k` over `N' = 2 L^{p-k}`, `TowerRebase.lean`): for the colour data of that
theorem, far enough along the order of choice, for `L ≥ 2` there are `ϱ₀`, `0 < ε₀ ≤ εᵥ` and `ν₀`
such that for `k ≤ p` with `ν₀ L^k ≤ 2 L^p`, a multiscale geometry `Ω` of depth `k` of the leaf's
torus separated by `ϱ L^j`, `ϱ ≥ ϱ₀`, an axial order and a special unitary field `U` of the leaf's
torus whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ ε₀`: at the cast domains `Ω'` and the
cast field `U'` the conclusion of that theorem holds, and on the two blocks of every bond of the
levels the background of the leaf's own extended tower at the level `p - k + t` is the complex
average of the tower over `N'` (`eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond`
read through `finestAverageTower_towerSize_castLink`). -/
theorem eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus (n : ℕ)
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
      ∃ ϱ₀ ε₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ ε₀ ≤ εᵥ ∧ ∀ (p k N' : ℕ) [NeZero N'],
      towerSize L 2 (p - k) = N' → k ≤ p → ν₀ * L ^ k ≤ towerSize L 2 p →
      ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L 2 p) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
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
              straightenedIterate L N' (k - (r.1.1.1.1 : ℕ)) (k - (k - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N' (Nat.sub_le k (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U'))
                  a ⟨towerIndex L N' k (k - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N' k)
                (towerSize L N' (k - (r.1.1.1.1 : ℕ) + (k - (k - (r.1.1.1.1 : ℕ)))))
                  ⟨s.1.1, s.1.2⟩) (tracelessComplexBasis β s.2))) r.2) →
      (IsUnit (multiscaleOperatorOn univ L k Ω' (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U' l)))
        (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L N' β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
          (layer k Ω' c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω' (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U' l)))
        (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L N' β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
          (layer k Ω' c) x)) a) ∧
      (∀ v : {x : (Fin 4 → ZMod (towerSize L N' k)) × κ //
          x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N' k)))} → ℂ,
        averageOn univ L k Ω' (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L N' β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
            (layer k Ω' c) x)) *ᵥ v = 0 →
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
              (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L N' β hβ hcβ
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
                (layer k Ω' c) x)) a *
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
          finestComplexAverage L N' k t
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U') l := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((eventuallyChosenAt_premises_tracelessHessian_meanContourFrame n β hβ hcβ τ b htr hb
    hbβ hbc ha).and ((eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond n).and
      Hpos)).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  have hεᵥ : 0 < εᵥ := h.2.2
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, H⟩ := @h.1 hinst hL
  refine ⟨max ϱ₀ (2 * (Fintype.card (Fin 4) + 1) * L), min ε₀ εᵥ, ν₀, lt_min hε₀ hεᵥ,
    min_le_right _ _, fun p k N' _ hN' hkp hν Ω hgeom ϱ hϱ hsep o ho ho' U α hα hαε hU ↦ ?_⟩
  subst hN'
  intro Ω' U' Q hQ
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hN : ν₀ ≤ towerSize L 2 (p - k) :=
    Nat.le_of_mul_le_mul_right (hν.trans_eq (hT.trans ((towerSize_eq k).trans (mul_comm _ _))))
      (pow_pos (NeZero.pos L) k)
  have hN2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (NeZero.pos L) _)
  have hgeom' : IsMultiscaleGeometry L k Ω' := hgeom.image_castSite hT
  have hsep' := lt_dist_image_castSite_of_lt_dist (L := L) (k := k) hT hsep
  have hU' : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U' q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω' q.site ^ 2 := fun q ↦ by
    have e := norm_plaquetteHolonomy_castLink_sub_one_le
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hT L k Ω U (ε := α)
      (fun q ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hU q) q
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at e
  refine ⟨H (towerSize L 2 (p - k)) k hN k Ω' hgeom' le_rfl ϱ ((le_max_left _ _).trans hϱ) hsep' o
    ho ho' U' α hα (hαε.trans (min_le_left _ _)) hU' Q hQ, fun c t ht1 ht2 l hl1 hl2 ↦ ?_⟩
  have e6 := @h.2.1 hinst hL (towerSize L 2 (p - k)) k _ hN2 k Ω' hgeom' le_rfl ϱ
    ((le_max_right _ _).trans hϱ) hsep' U' α hα (hαε.trans (min_le_right _ _)) hU' c t ht1 ht2 l
    hl1 hl2
  refine Eq.trans ?_ e6
  exact congrArg (fun V ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary V))
    (finestAverageTower_towerSize_castLink (torusSpecialUnitaryExtendedBlockAverageMap
      (ι := Fin 4) (n := Fin n) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L)
      2 (p - k) k p (by omega) U t l).symm

/-- **The background of the leaf's extended tower is the leaf's complex tower on the blocks of
every bond** (row 6 on the leaf's torus `(ℤ/2L^p)⁴` read as the tower of depth `k` over
`N' = 2 L^{p-k}`): far enough along the order of choice, for `L ≥ 2`, `k ≤ p`, a multiscale
geometry `Ω` of depth `k` of the leaf's torus separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, and a
special unitary field `U` of the leaf's torus whose plaquettes are within `α ℓ(p)⁻²` of `1`,
`L² α ≤ εᵥ`: for a bond `c` of the levels of the cast geometry and a link `l` of a level
`t ≥ k - j(c)` over `N'` with both end points in the blocks of `c`, the leaf's extended background
and the leaf's complex average agree at the level `p - k + t`, at the cast link. -/
theorem eventuallyChosenAt_extended_eq_finestComplexAverage_of_leafTorus (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L → ∀ (p k N' : ℕ) [NeZero N'],
      towerSize L 2 (p - k) = N' → k ≤ p →
      ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L 2 p) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω q.site ^ 2) →
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) L k
        (fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))),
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
  refine (eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL p k N' _ hN' hkp Ω hgeom ϱ hϱ hsep U α hα hαε hU c t ht1 ht2 l hl1 hl2
  subst hN'
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hN2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (NeZero.pos L) _)
  have hU' : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) q :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        α / layerScale L k (fun j ↦ (Ω j).image
          (castSite (Fin 4) (towerSize L 2 p) (towerSize L (towerSize L 2 (p - k)) k)))
          q.site ^ 2 := fun q ↦ by
    have e := norm_plaquetteHolonomy_castLink_sub_one_le
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hT L k Ω U (ε := α)
      (fun q ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hU q) q
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have e6 := @h hinst hL (towerSize L 2 (p - k)) k _ hN2 k _ (hgeom.image_castSite hT) le_rfl ϱ hϱ
    (lt_dist_image_castSite_of_lt_dist (L := L) (k := k) hT hsep)
    (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) α hα hαε
    hU' c t ht1 ht2 l hl1 hl2
  refine Eq.trans ?_ (e6.trans ?_)
  · exact congrArg (fun V ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary V))
      (finestAverageTower_towerSize_castLink (torusSpecialUnitaryExtendedBlockAverageMap
        (ι := Fin 4) (n := Fin n) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary)
        L) 2 (p - k) k p (by omega) U t l).symm
  · exact finestComplexAverage_towerSize_castLink 2 (p - k) k p (by omega)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) t l

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.IsMultiscaleGeometry.image_castSite' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsMultiscaleGeometry.image_castSite

/-- info:
'LatticeGauge.lt_dist_image_castSite_of_lt_dist' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.lt_dist_image_castSite_of_lt_dist

/-- info:
'LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_meanContourFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_meanContourFrame

/-- info:
'LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus

/-- info:
'LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_leafTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_leafTorus
