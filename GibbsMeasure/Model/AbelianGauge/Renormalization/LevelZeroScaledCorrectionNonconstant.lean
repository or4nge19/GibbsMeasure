/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivitySlope
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityScalar
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ScaledCorrectionNonconstant
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceUnit

/-!
# The level-zero connected logarithm is not constant in the mass

QED3.tex 31a47c5, prop:rgnl-cluster-logarithm (eq:rgnl-log-identity) at `k = 0`, on the level-zero
ball `{(m', 0)}` (l.8688–8690). The scalar part of the logarithm identity is a polynomial in the
mass `m'` of degree the number of modes, with top coefficient
`48^T det(48⁻¹ Γ_0(1, B)) = det Γ_0(1, B) ≠ 0` (route of record NV0 step 6, review RV84 F1 (c),
RV87 F3). Hence `ε ∑_X E_0^#(X)` is not constant in the mass on any infinite set of masses.

* `levelZeroFiniteActivity_eq_add_smul_sub`, `algebraMapInv_sum_levelZeroFiniteActivity`,
  `map_fst_sum_coe_levelZeroFiniteActivity_one_sub_zero`, `det_inv_fortyEight_smul_ne_zero`,
  `val_liftContinuous_levelZeroFiniteActivity_of_continuous`: the premises of the generic theorem
  at the level-zero local terms (affinity in the mass, no scalar part, the slope over the index
  type of the local terms, `det G ≠ 0`, the values of the continuous lifts), in the generic
  level-zero variables.
* `exists_algebraMapInv_val_sum_fluctuationLogarithm_levelZero_ne`: the level-zero instance of
  `exists_algebraMapInv_val_sum_fluctuationLogarithm_ne` in the generic level-zero variables, a
  REDUCTION to the local bound `hFb`, the box locality `hdep` and `IsUnit Γ_0(1, B)`.
* `levelZeroFluctuationLogarithm_eq_zero_of_not_connected`,
  `sum_levelZeroFluctuationLogarithm_eq_sum_powerset`: `E_0^#(X) = 0` off connected `X`, so the
  sum over the connected polymers is the sum over the subsets of `⋃Λ`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm
  SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology
  ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open Extraction Polymer

/-- **`det (48⁻¹ A) ≠ 0` for a unit `A`** (the premise `det G ≠ 0` at `G = 48⁻¹ Γ_0(1, B)`), with
the unit taken in the matrix ring of one decidable equality `d₁` of the index type and the
determinant computed with any other `d₂` (they agree: `DecidableEq` is a subsingleton), so that a
unit of the structural matrix ring gives the determinant of a linear order's matrix ring. -/
theorem det_inv_fortyEight_smul_ne_zero {ι : Type*} [Fintype ι] {d₁ : DecidableEq ι}
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {d₂ : DecidableEq ι} :
    @Matrix.det ι d₂ _ ℂ _ ((48⁻¹ : ℂ) • A) ≠ 0 := by
  obtain rfl : d₂ = d₁ := Subsingleton.elim _ _
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((Matrix.isUnit_iff_isUnit_det _).1 hA).ne_zero

section LevelZeroPremises

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The level-zero `F` is affine in the mass** (the last sentence of prop:rgnl-finite-bounds,
QED3.tex 31a47c5 l.11826–11827, at `k = 0`): `F(c) = F(0) + c (F(1) - F(0))`
(`levelZeroFiniteActivity_lineMap` at the masses `0`, `1`). -/
theorem levelZeroFiniteActivity_eq_add_smul_sub [LinearOrder (ActivityLeg N sc s)] (c : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c Zf 𝒳 ζ Y =
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 Zf 𝒳 ζ Y +
        c • (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 1 Zf 𝒳 ζ Y -
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 Zf 𝒳 ζ Y) := by
  have h := levelZeroFiniteActivity_lineMap (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 1 Zf 𝒳 ζ Y c
  have hc : AffineMap.lineMap (0 : ℂ) 1 c = c := by
    simp [AffineMap.lineMap_apply_module]
  rw [hc, AffineMap.lineMap_apply_module] at h
  rw [h]
  module

/-- **No scalar part in a sum of level-zero local terms** (`algebraMapInv_levelZeroFiniteActivity`
summed over any finite index type). -/
theorem algebraMapInv_sum_levelZeroFiniteActivity [LinearOrder (ActivityLeg N sc s)] {T : Type*}
    [Fintype T] (Y : T → Finset (Fin 3 → ZMod K)) (c : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)) :
    algebraMapInv (∑ t, levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c Zf 𝒳 ζ
      (Y t)) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun t _ ↦ algebraMapInv_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L c
    Zf 𝒳 ζ (Y t)

/-- **The mass slope summed over the index type of the local terms** (the form of
`map_fst_sum_levelZeroFiniteActivity_one_sub_zero` in which the generic logarithm identity reads
it): for a second family `𝒴` of all wall-connected polymers, indexed by its elements,
`fst_* ∑_{t ∈ 𝒴} (F(t; 1) - F(t; 0)) = gaussianForm (48⁻¹ Γ_0(1, 𝒜 + 𝒞))`. -/
theorem map_fst_sum_coe_levelZeroFiniteActivity_one_sub_zero [LinearOrder (ActivityLeg N sc s)]
    [LinearOrder (ChamberSite N × s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (h2ℓ : 2 * ℓ ≤ sc)
    (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y, Y ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)) :
    ExteriorAlgebra.map (LinearMap.fst ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
      (∑ t : 𝒴, (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 1 Zf 𝒳 ζ t.1 -
        levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 Zf 𝒳 ζ t.1)) =
      gaussianForm ((48⁻¹ : ℂ) • levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (cubeNeighbours (ι := Fin 3) (N := K)) 1) := by
  have h𝒴𝒳 : 𝒴 = 𝒳 := Finset.ext fun Y ↦ (h𝒴 Y).trans (h𝒳 Y).symm
  subst h𝒴𝒳
  rw [← map_fst_sum_levelZeroFiniteActivity_one_sub_zero γ w ρ p β ℓ m Γ bL τ q α L hp hNK h2ℓ hL
    hβ Zf h𝒳 ζ]
  congr 1
  exact Finset.sum_coe_sort 𝒴 fun Y ↦
    levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 1 Zf 𝒴 ζ Y -
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 Zf 𝒴 ζ Y

/-- **The continuous even lift of the level-zero `F` has the values of `F`** (generic form of
`val_liftContinuous_levelZeroFiniteActivity`): for a photon field `Zf(z)` whose values are
continuous in a parameter `z` of a topological space, the lift of `z ↦ F(Zf(z), Y)` into the
weighted even algebra (weights `w_W = √48` and `wl`) has value `F(Zf(z), Y)` at every `z`
(`continuous_repr_levelZeroFiniteActivity`, `levelZeroFiniteActivity_mem_even`). -/
theorem val_liftContinuous_levelZeroFiniteActivity_of_continuous
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (ChamberSite N × s)]
    (wl : ActivityLeg N sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite N × s) ×ₗ Fin 2) ⊕ _))] {D : Type*} [TopologicalSpace D]
    {Zf : D → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hZf : ∀ σ' l, Continuous fun z ↦ Zf z σ' l)
    (c : ℂ) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) (z : D) :
    val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
      (liftContinuous _ _ (fun z ↦
        levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y) z) =
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y :=
  val_liftContinuous (fun S ↦ continuous_repr_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L
      _ c hZf 𝒳 ζ Y S)
    (fun z ↦ levelZeroFiniteActivity_mem_even γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y) z

/-- **The level-zero connected logarithm is not constant in the mass** (route of record NV0
step 6, the level-zero instance of `exists_algebraMapInv_val_sum_fluctuationLogarithm_ne`;
[NL1, prop:rgnl-cluster-logarithm] at `k = 0`, QED3.tex 31a47c5; a REDUCTION to the local bound
`hFb` (eq:rgnl-F-bound at the masses of `S`), the box locality `hdep` and `IsUnit Γ_0(1, 𝒜 + 𝒞)`,
all discharged by theorems in `exists_chargeCeiling_levelZeroScaledCorrection_ne`): in the generic
level-zero variables (`s_c K = N`, aligned blocks of side `ℓ ≤ s_c/2`), for a photon field `Zf(z)`
continuous in the box coordinates `z ∈ ∏ [-p₀, p₀]`, the source's polymer families (all
wall-connected polymers), local terms `V_c(Y) = lift (z ↦ F(Zf(z), Y; c))` bounded by
`36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` at every mass `c` of an infinite set `S ∋ c₀`,
`κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1`, and `Γ_0(1, 𝒜 + 𝒞)` a unit: some `c ∈ S` has
`ε ∑_{X ⊆ ⋃Λ} E^#(X; V_c) ≠ ε ∑_{X ⊆ ⋃Λ} E^#(X; V_{c₀})`. The premises of the generic theorem:
`levelZeroFiniteActivity_mem_localSubalgebra` (locality of the modes),
`val_liftContinuous_levelZeroFiniteActivity_of_continuous` (values of the lifts),
`levelZeroFiniteActivity_eq_add_smul_sub` (affine in the mass),
`algebraMapInv_sum_levelZeroFiniteActivity` (no scalar part),
`map_fst_sum_coe_levelZeroFiniteActivity_one_sub_zero` (slope `-ψ̄ G ψ`, `G = 48⁻¹ Γ_0(1, B)`),
`det_inv_fortyEight_smul_ne_zero` (`det G ≠ 0`). -/
theorem exists_algebraMapInv_val_sum_fluctuationLogarithm_levelZero_ne
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (ChamberSite N × s)]
    [hQ : Nonempty (ChamberSite N × s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (hsc : 0 < sc)
    (h2ℓ : 2 * ℓ ≤ sc) (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β)
    (wl : ActivityLeg N sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite N × s) ×ₗ Fin 2) ⊕ _))]
    {Lb : Type*} [Fintype Lb] (p₀ : ℝ) [Fact (0 < p₀)]
    (Zf : (Lb → Set.Icc (-p₀) p₀) → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (hZf : ∀ σ' l, Continuous fun z ↦ Zf z σ' l) (lblk : Lb → Fin 3 → ZMod K)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y, Y ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    {S : Set ℂ} (hS : S.Infinite) {c₀ : ℂ} (hc₀ : c₀ ∈ S)
    (hdep : ∀ c ∈ S, ∀ Y ∈ 𝒴, DependsOn
      (fun z ↦ levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y)
      (lblk ⁻¹' (Y : Set (Fin 3 → ZMod K))))
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ c ∈ S, ∀ Y ∈ 𝒴, ∀ z,
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hΓ : IsUnit (levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (cubeNeighbours (ι := Fin 3) (N := K)) 1)) :
    ∃ c ∈ S, algebraMapInv (val (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) wl
        (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) wl (Real.sqrt 48)
            (Ω := fun _ : Lb ↦ Set.Icc (-p₀) p₀)
            (fun _ : ChamberSite N × s ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
            (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
            (fun t ↦ liftContinuous _ _ fun z ↦
              levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ t.1)
            Λ X)) ≠
      algebraMapInv (val (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) wl
        (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) wl (Real.sqrt 48)
            (Ω := fun _ : Lb ↦ Set.Icc (-p₀) p₀)
            (fun _ : ChamberSite N × s ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
            (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
            (fun t ↦ liftContinuous _ _ fun z ↦
              levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c₀ (Zf z) 𝒳 ζ t.1)
            Λ X)) := by
  have hν : ∀ t : ChamberSite N × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero : ChamberSite N × s → ℂˣ) t)⁻¹ :
        ℂˣ) : ℂ)‖ ≤ Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun Y ↦ by
    have := Real.rpow_nonneg he (1 / 4 - 5 * ε)
    positivity
  have hval : ∀ (c : ℂ) (Y : Finset (Fin 3 → ZMod K)) (z : Lb → Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y) z) =
        levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y :=
    fun c Y z ↦ val_liftContinuous_levelZeroFiniteActivity_of_continuous γ w ρ p β ℓ m Γ bL τ q α L
      wl hZf c 𝒳 ζ Y z
  have haff : ∀ (c : ℂ) (t : 𝒴) (z : Lb → Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ t.1) z) =
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 (Zf z) 𝒳 ζ t.1) z) +
      c • (val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 1 (Zf z) 𝒳 ζ t.1) z) -
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 (Zf z) 𝒳 ζ t.1) z)) :=
    fun c t z ↦ by
      rw [hval c t.1 z, hval 0 t.1 z, hval 1 t.1 z]
      exact levelZeroFiniteActivity_eq_add_smul_sub γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ t.1
  have hq : ∀ z : Lb → Set.Icc (-p₀) p₀, algebraMapInv (∑ t : 𝒴,
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 (Zf z) 𝒳 ζ t.1) z)) =
        0 := fun z ↦ by
    simp only [hval]
    exact algebraMapInv_sum_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L
      (fun t : 𝒴 ↦ t.1) 0 (Zf z) 𝒳 ζ
  have hD : ∀ z : Lb → Set.Icc (-p₀) p₀,
      ExteriorAlgebra.map (LinearMap.fst ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) (∑ t : 𝒴,
      (val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 1 (Zf z) 𝒳 ζ t.1) z) -
      val (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z ↦
          levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L 0 (Zf z) 𝒳 ζ t.1) z))) =
      gaussianForm ((48⁻¹ : ℂ) • levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
        (cubeNeighbours (ι := Fin 3) (N := K)) 1) := fun z ↦ by
    simp only [hval]
    exact map_fst_sum_coe_levelZeroFiniteActivity_one_sub_zero γ w ρ p β ℓ m Γ bL τ q α L hp hNK
      h2ℓ hL hβ (Zf z) h𝒳 h𝒴 ζ
  obtain ⟨c, hc, hne⟩ := exists_algebraMapInv_val_sum_fluctuationLogarithm_ne
    (Q := ChamberSite N × s) (Lb := Lb) (T := 𝒴) (n := K) (Ω := fun _ : Lb ↦ Set.Icc (-p₀) p₀)
    (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Real.sqrt_nonneg _) hν
    (fun v : ChamberSite N × s ↦ cubeIndex sc K v.1.1) lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))) (fun t ↦ (h𝒴 t.1).1 t.2)
    Subtype.val_injective
    (V := fun c t ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ t.1)
    (S := S) hS (c₀ := c₀) hc₀
    (fun c hc t ↦ liftContinuous_mem_fieldLocal _ wl (Real.sqrt 48) _ lblk t.1
      (fun z ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hNK hsc c
        (Zf z) 𝒳 ζ t.1) (hdep c hc t.1 t.2))
    hκ he hcS (fun c hc t ↦ norm_liftContinuous_le (hH t.1) (hFb c hc t.1 t.2)) hΛ _
    (det_inv_fortyEight_smul_ne_zero hΓ) haff hq hD
  exact ⟨c, hc, hne⟩

end LevelZeroPremises

section LevelZeroNonconstant

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **`E_0^#` vanishes off connected polymers** (the connected logarithm of a gas of connected
polymers, `localClusterSum_overlapGraph_eq_zero`): if every polymer of `Λ` is wall-connected and
`X` is not, `E_0^#(X; ζ) = 0`. -/
theorem levelZeroFluctuationLogarithm_eq_zero_of_not_connected {sc K : ℕ} [NeZero K] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 : Finset (Finset (Fin 3 → ZMod K))) {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y ∈ Λ, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) {X : Finset (Fin 3 → ZMod K)}
    (hX : ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ = 0 := by
  unfold levelZeroFluctuationLogarithm fluctuationActivity fluctuationLogarithm
  rw [localClusterSum_overlapGraph_eq_zero hΛ hX, map_zero]

/-- **The sum of `E_0^#` over the connected polymers is the sum over the subsets of `⋃Λ`** (for
the gas `Λ` and the family `𝒳'` of all wall-connected polymers): every connected polymer lies in
`⋃Λ` (its cubes are singletons of `Λ`), and `E_0^#` vanishes off connected polymers. -/
theorem sum_levelZeroFluctuationLogarithm_eq_sum_powerset {sc K : ℕ} [NeZero K] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 : Finset (Finset (Fin 3 → ZMod K))) {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) {𝒳' : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳' : ∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    ∑ X ∈ 𝒳', levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ =
      ∑ X ∈ (Λ.biUnion id).powerset,
        levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ :=
  Finset.sum_subset (fun X _ ↦ mem_powerset.2 fun x _ ↦ mem_biUnion.2 ⟨{x}, (hΛ _).2 (by
      rw [coe_singleton, SimpleGraph.induce_singleton_eq_top]; exact connected_top),
        mem_singleton_self x⟩)
    (fun X _ hX ↦ levelZeroFluctuationLogarithm_eq_zero_of_not_connected γ w ρ p β ℓ m Γ bL τ q α
      m' 𝒳 b p₀ wl 𝒴 (fun Y hY ↦ (hΛ Y).1 hY) (fun h ↦ hX ((h𝒳' X).2 h)) ζ)

end LevelZeroNonconstant

end AbelianGauge
