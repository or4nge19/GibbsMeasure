/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalColour
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLayeredBallRange
public import GibbsMeasure.Model.LatticeGauge.LargeField.InvariantColourBridge
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHSource

/-!
# The rows of the critical equation at the trivial background

The equation (157)–(158) of T. Bałaban, CMP 102 (1985), 277, p. 302, is tested with scalar rows. The
lemmas read the matrix-valued objects of a small field on these rows.

* `flatLandauCodiff_congr`: the flat Landau rows depend on the layers only;
* `norm_ofFun_layerCurlScaling_le_covariantGradScaling`: the norm (43) bounds the norm of values
  and curls;
* `flatLandauCodiff_mulVec_eq_zero_of_backgroundDivergence`: the Landau gauge in the colours of `𝔤`
  is the Landau gauge on every scalar row;
* `sum_star_smul_curlAdjointCurl_towerFlatVariationalH_eq_zero`: `D⋆ D H w` vanishes on `ker Q`;
* `towerBlockSumAverage_star_smul_eq_zero`: a scalar field of `ker Q` times a constant has zero
  averages;
* `flatLandauCodiff_mulVec_add_towerFlatVariationalH`,
  `sum_star_smul_curlAdjointCurl_add_towerFlatVariationalH`: the gauge and the equation are the same
  for `y` and `y + H w`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
  {A : Type*} [CStarAlgebra A]

local notation "T" => towerSize L N K
local notation "X" => ι → ZMod T
local notation "E" => LatticeLink (X) ι
local notation "e" => (fun μ ↦ (Pi.single μ 1 : X))
local notation "I₁" => (1 : E → unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
local notation "R" => BondOn (univ : Finset (X)) Unit
local notation "Q(" o ", " Ω ")" =>
  Matrix.submatrix (levelLineSumMatrix univ o L K Ω I₁) id (Subtype.val : R → _)

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

omit [NeZero L] [NeZero N] in
/-- **The flat Landau rows read the domains through the layers only.** -/
theorem flatLandauCodiff_congr {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} [NeZero m]
    (o : List ι) {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod m)} (h : layer k Ω = layer k Ω') :
    flatLandauCodiff κ o L k Ω = flatLandauCodiff κ o L k Ω' := by
  have hc : layerCorner L k Ω = layerCorner L k Ω' := by
    funext x
    rw [layerCorner, layerCorner, h]
  have hw (a : ℝ) : cellWeight L k Ω a = cellWeight L k Ω' a := by
    funext x
    rw [cellWeight, cellWeight, layerScale, layerScale, h]
  unfold flatLandauCodiff multiscaleLandauProjection cornerGreenSq averageOn multiscaleOperatorOn
    multiscaleOperator layerCellSumMatrix layerTransport CornerIndex
  rw [hw, hc]

/-- **The norm (43) at the trivial background bounds the layered norm of values and curls**, with
the constant `2`. -/
theorem norm_ofFun_layerCurlScaling_le_covariantGradScaling (Ω : ℕ → Finset (X)) (Y : E → A) :
    ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Y‖ ≤
      2 * ‖ScaledSup.ofFun (covariantGradScaling e (1 : E → unitary A)
        (fun l ↦ (L : ℝ) ^ linkLayer e K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer e K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)) Y‖ := by
  have hw : ∀ l : E, 0 < (L : ℝ) ^ linkLayer e K Ω l :=
    fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hw' : ∀ d : E × ι, 0 ≤ ((L : ℝ) ^ linkLayer e K Ω d.1) ^ 2 := fun _ ↦ sq_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖ScaledSup.ofFun (covariantGradScaling e (1 : E → unitary A)
    _ hw _ hw') Y‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hℓ (x : X) : 0 < layerScale L K Ω x := layerScale_pos (NeZero.pos L) x
  have hle (l : E) : layerScale L K Ω l.site ≤ (L : ℝ) ^ linkLayer e K Ω l :=
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hd (x : X) (μ ν : ι) : ‖Y ⟨x + Pi.single ν 1, μ⟩ - Y ⟨x, μ⟩‖ ≤
      r * (layerScale L K Ω x)⁻¹ ^ 2 := by
    have h := derWeight_mul_norm_le_covariantGradScaling e (1 : E → unitary A)
      hw hw' Y ⟨x, μ⟩ ν
    rw [← hr, Pi.one_apply, unitaryConj_apply, OneMemClass.coe_one, one_mul, star_one,
      mul_one] at h
    have h2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hℓ x).le (hle ⟨x, μ⟩) 2)
      (norm_nonneg _)).trans h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀' (pow_pos (hℓ x) 2)]
    exact h2
  rw [← hr]
  refine norm_ofFun_layerCurlScaling_le_two_mul Y hr0 (fun l ↦ ?_) fun x μ ν ↦ hd x ν μ
  have h := weight_mul_norm_le_covariantGradScaling e (1 : E → unitary A) hw hw' Y l
  rw [← hr] at h
  rw [← div_eq_mul_inv, le_div_iff₀' (hℓ _)]
  exact (mul_le_mul_of_nonneg_right (hle l) (norm_nonneg _)).trans h

/-- **The Landau gauge at the trivial background, on every scalar row.** Let `y` be a field with
values in an invariant subspace `𝔤`, with the basis `b` orthonormal for the trace. If the Landau
projection of the averages along the contours kills the coordinates of the divergence of `y`, then
`R D⋆ φ(y) = 0` for every linear functional `φ`, `R` the projection of the axial cell sums along any
order `o`: at the trivial background all contours carry the same transport `1`, and the operator is
the same in every colour. -/
theorem flatLandauCodiff_mulVec_eq_zero_of_backgroundDivergence {κ : Type*} [Fintype κ]
    [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] {𝔤 : Submodule ℝ A}
    [𝔤.IsUnitaryConjInvariant] (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
        if i = j then 1 else 0)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (o : List ι) (Ω : ℕ → Finset (X))
    (y : FineField ι A L N K) (hy : ∀ l, (y l : A) ∈ 𝔤)
    (h : let σ := Submodule.invariantColour b (fun x y ↦ congrArg Complex.re (htr x y)) hb
      multiscaleLandauProjection univ L K Ω (fun l ↦ σ ((1 : E → unitary A) l))
        (cellKernelMatrix L K Ω fun c z ↦
          gaugeAverageKernel L N K contourFamily K Ω (1 : E → unitary A) c z σ) 1 *ᵥ
        (fun q ↦ τ ((b q.1.2 : A) * backgroundDivergence e (1 : E → unitary A) y q.1.1)) = 0)
    (φ : A →ₗ[ℂ] ℂ) :
    flatLandauCodiff Unit o L K Ω *ᵥ (fun r : R ↦ φ (y ⟨r.1.1.1, r.1.1.2⟩ : A)) = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
    σ = Submodule.invariantColour b (fun x y ↦ congrArg Complex.re (htr x y)) hb := ⟨_, rfl⟩
  have hσ1 : (fun l ↦ σ ((1 : E → unitary A) l)) = 1 := funext fun _ ↦ map_one σ
  have hQ : cellKernelMatrix L K Ω (fun c z ↦
      gaugeAverageKernel L N K contourFamily K Ω (1 : E → unitary A) c z σ) =
      layerCellSumMatrix o L K Ω 1 := by
    rw [← cellKernelMatrix_gaugeAverageKernel_one isContourChoice_contourFamily o K Ω]
    refine congrArg (cellKernelMatrix L K Ω) (funext fun c ↦ funext fun z ↦ ?_)
    rw [gaugeAverageKernel, gaugeAverageKernel, contourFrame_one isContourChoice_contourFamily,
      contourFrame_one_of_map_one isContourChoice_contourFamily σ (map_one σ)]
  -- the Landau gauge in the colours of the basis
  have hκ : flatLandauCodiff κ o L K Ω *ᵥ (fun r : BondOn (univ : Finset (X)) κ ↦
      τ ((b r.1.2 : A) * (y ⟨r.1.1.1, r.1.1.2⟩ : A))) = 0 := by
    dsimp only at h
    rw [mulVec_trace_mul_backgroundDivergence_eq b τ htr hb h𝔤, ← hσ, hσ1, hQ,
      ← mulVec_mulVec] at h
    rw [flatLandauCodiff, ← mulVec_mulVec, ← h]
    refine congrArg _ ?_
    exact submatrix_id_bondOn_univ_mulVec
      ((torusDiffMatrix (1 : E → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        id (Subtype.val : {x : (X) × κ // x.1 ∈ (univ : Finset (X))} → _))ᴴ _
  -- one colour at a time
  have hi (i : κ) : flatLandauCodiff Unit o L K Ω *ᵥ (fun r : R ↦
      τ ((b i : A) * (y ⟨r.1.1.1, r.1.1.2⟩ : A))) = 0 := by
    funext x
    have h1 := mulVec_apply_eq_mulVec_apply_of_kronecker_one
      (exists_flatLandauCodiff_kronecker (κ := κ) (κ' := Unit) o L K Ω)
      (fun r : BondOn (univ : Finset (X)) κ ↦ τ ((b r.1.2 : A) * (y ⟨r.1.1.1, r.1.1.2⟩ : A)))
      (fun r : R ↦ τ ((b i : A) * (y ⟨r.1.1.1, r.1.1.2⟩ : A))) i () (fun _ ↦ rfl)
      ⟨x.1.1, x.2⟩
    rw [hκ] at h1
    exact h1.symm
  have hφ : (fun r : R ↦ φ (y ⟨r.1.1.1, r.1.1.2⟩ : A)) =
      ∑ i, φ (b i) • fun r : R ↦ τ ((b i : A) * (y ⟨r.1.1.1, r.1.1.2⟩ : A)) := by
    funext r
    conv_lhs => rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb (Submodule.subset_span (hy ⟨r.1.1.1, r.1.1.2⟩))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_comm]
  rw [hφ, mulVec_sum]
  exact sum_eq_zero fun i _ ↦ by rw [mulVec_smul, hi, smul_zero]

/-- **The curl form of the flat lift vanishes on `ker Q`** (T. Bałaban, CMP 102 (1985), 277, (87),
p. 291, at the trivial background): `D⋆ D H w = Q⋆ (…)`, tested with scalar fields `δ`. -/
theorem sum_star_smul_curlAdjointCurl_towerFlatVariationalH_eq_zero [Nonempty ι]
    [FiniteDimensional ℂ A] {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    (hT : (multiscaleOneFormOperator univ L K Ω I₁ (layerCellSumMatrix o L K Ω 1)
      (levelLineSumMatrix univ o L K Ω 1) 1).PosDef)
    (hH : ∀ w, fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily (1 : E → unitary A) (retainedBonds L N K Ω)
        (ScaledSup.toFun Z)) 0 (towerFlatVariationalH A L K N Ω o w) = w)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (δ : R → ℂ) (hδ : Q(o, Ω) *ᵥ δ = 0) :
    ∑ r : R, star (δ r) • curlAdjointCurl e (1 : E → unitary A) 1
      (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨r.1.1.1, r.1.1.2⟩ = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_
  obtain ⟨v, hv⟩ : ∃ v : R → ℂ, v = fun r ↦
    φ (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨r.1.1.1, r.1.1.2⟩) := ⟨_, rfl⟩
  have hvB : v = flatVariationalH Unit o L K Ω *ᵥ (Q(o, Ω) *ᵥ v) := by
    funext r
    rw [hv]
    exact map_towerFlatVariationalH_eq_mulVec_of_retainedLevelBond hΩ h0 o w (fun _ : Unit ↦ φ) _
      (fun j c _ ↦ (levelLineSumMatrix_mulVec_eq_map_fderiv_structureNewCoordC hΩ o
        (towerFlatVariationalH A L K N Ω o w) φ j c).trans (by rw [hH]))
      ⟨r.1.1.1, r.1.1.2⟩ ()
  have h87 := curlForm_mul_flatVariationalH hΩ.isMultiscaleGeometry ho ho' hT
  have hsum : φ (∑ r : R, star (δ r) • curlAdjointCurl e (1 : E → unitary A) 1
      (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨r.1.1.1, r.1.1.2⟩) =
      star δ ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e I₁)ᴴ *
        covariantCurlMatrix e 1)).submatrix (Subtype.val : R → _) Subtype.val *ᵥ v) := by
    rw [map_sum, dotProduct]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_curlAdjointCurl_one_eq_mulVec, hv]
    rfl
  rw [hsum, hvB, mulVec_mulVec, h87, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hδ,
    star_zero, zero_dotProduct]

/-- **A scalar field of `ker Q` times a constant has zero linear averages.** -/
theorem towerBlockSumAverage_star_smul_eq_zero [FiniteDimensional ℂ A] {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω) (o : List ι) (δ : R → ℂ)
    (hδ : Q(o, Ω) *ᵥ δ = 0) (x : A) (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) :
    let d := fun l : E ↦ star (δ ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩) • x
    (towerBlockSumAverage contourFamily (1 : E → unitary A) j (fun l ↦ realPart (d l)) c.1 : A) +
      Complex.I • (towerBlockSumAverage contourFamily (1 : E → unitary A) j
        (fun l ↦ imaginaryPart (d l)) c.1 : A) = 0 := by
  intro d
  have hF := congrFun (congrFun (fderiv_structureNewCoordC_one_layer A contourFamily N K Ω
    (retainedBonds L N K Ω) (ScaledSup.ofFun _ d)) j) c
  simp only [ScaledSup.toFun_ofFun] at hF
  rw [← hF]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_
  have h := levelLineSumMatrix_mulVec_eq_map_fderiv_structureNewCoordC hΩ o
    (ScaledSup.ofFun (layerCurlScaling A L K N Ω) d) φ j c
  have hstar : Q(o, Ω) *ᵥ star δ = 0 := by
    have h1 : Q(o, Ω)ᴴᵀ = Q(o, Ω) := by
      ext r s
      exact congrFun (congrFun (map_starRingEnd_levelLineSumMatrix_one (κ := Unit)
        (univ : Finset (X)) o (L := L) (k := K) (Ω := Ω)) r) s.1
    have h2 := congrArg star hδ
    rwa [star_mulVec, star_zero, ← mulVec_transpose, h1] at h2
  have hd : (fun r : R ↦ φ (ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N Ω) d)
      ⟨r.1.1.1, r.1.1.2⟩)) = φ x • star δ := by
    funext r
    rw [ScaledSup.toFun_ofFun, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [hd, mulVec_smul, hstar, smul_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))))

/-- **The flat lift does not change the Landau rows** (T. Bałaban, CMP 102 (1985), 277, (45),
p. 285: `R D⋆ H = 0`), on every scalar row. -/
theorem flatLandauCodiff_mulVec_add_towerFlatVariationalH [FiniteDimensional ℂ A]
    {Ω : ℕ → Finset (X)} {o : List ι} (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (hw : towerFlatLandau A L K N Ω o (towerFlatVariationalH A L K N Ω o w) = 0) (Y : E → A)
    (φ : A →ₗ[ℂ] ℂ) (hY : flatLandauCodiff Unit o L K Ω *ᵥ
      (fun r : R ↦ φ (Y ⟨r.1.1.1, r.1.1.2⟩)) = 0) :
    flatLandauCodiff Unit o L K Ω *ᵥ (fun r : R ↦
      φ ((Y + ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨r.1.1.1, r.1.1.2⟩)) = 0 := by
  have h2 : flatLandauCodiff Unit o L K Ω *ᵥ (fun r : R ↦
      φ (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨r.1.1.1, r.1.1.2⟩)) = 0 := by
    funext x
    have h3 := congrArg φ (congrFun hw x)
    rw [Pi.zero_apply, map_zero] at h3
    refine Eq.trans ?_ h3
    change _ = φ (∑ r, flatLandauCodiff Unit o L K Ω x r •
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨r.1.1.1, r.1.1.2⟩)
    rw [map_sum]
    exact sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
  have h4 : (fun r : R ↦
      φ ((Y + ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨r.1.1.1, r.1.1.2⟩)) =
      (fun r : R ↦ φ (Y ⟨r.1.1.1, r.1.1.2⟩)) + fun r : R ↦
        φ (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨r.1.1.1, r.1.1.2⟩) := by
    funext r
    rw [Pi.add_apply, map_add]
    rfl
  rw [h4, mulVec_add, hY, h2, add_zero]

/-- **The equation of a critical field on scalar rows, and the flat lift** (T. Bałaban, CMP 102
(1985), 277, (157)–(158), p. 302). If `D⋆ D Y + F`, with values in the span of `𝔤`, is orthogonal
for the trace to the fields of zero linear averages with values in the span of `𝔤`, then
`D⋆ D (Y + H w) + F` is orthogonal to the scalar fields `δ` with `Q δ = 0`. -/
theorem sum_star_smul_curlAdjointCurl_add_towerFlatVariationalH [Nonempty ι]
    [FiniteDimensional ℂ A] {κ : Type*} [DecidableEq κ] [PartialOrder A] [StarOrderedRing A]
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
        if i = j then 1 else 0)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    (hT : (multiscaleOneFormOperator univ L K Ω I₁ (layerCellSumMatrix o L K Ω 1)
      (levelLineSumMatrix univ o L K Ω 1) 1).PosDef)
    (hH : ∀ w, fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily (1 : E → unitary A) (retainedBonds L N K Ω)
        (ScaledSup.toFun Z)) 0 (towerFlatVariationalH A L K N Ω o w) = w)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (Y F : E → A)
    (hG : ∀ l, curlAdjointCurl e (1 : E → unitary A) 1 Y l + F l ∈ Submodule.span ℂ (𝔤 : Set A))
    (hY : ∀ d : E → A, (∀ l, d l ∈ Submodule.span ℂ (𝔤 : Set A)) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily (1 : E → unitary A) j (fun l ↦ realPart (d l)) c.1 :
          A) + Complex.I • (towerBlockSumAverage contourFamily (1 : E → unitary A) j
            (fun l ↦ imaginaryPart (d l)) c.1 : A) = 0) →
      ∑ l, τ (d l * (curlAdjointCurl e (1 : E → unitary A) 1 Y l + F l)) = 0)
    (δ : R → ℂ) (hδ : Q(o, Ω) *ᵥ δ = 0) :
    ∑ r : R, star (δ r) • (curlAdjointCurl e (1 : E → unitary A) 1
      (Y + ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨r.1.1.1, r.1.1.2⟩ +
        F ⟨r.1.1.1, r.1.1.2⟩) = 0 := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
  have : Fintype κ := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  obtain ⟨G, hGe⟩ : ∃ G : E → A, G = fun l ↦
    curlAdjointCurl e (1 : E → unitary A) 1 Y l + F l := ⟨_, rfl⟩
  have h2 : ∑ r : R, star (δ r) • G ⟨r.1.1.1, r.1.1.2⟩ = 0 := by
    rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb (Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (hGe ▸ hG _))]
    refine sum_eq_zero fun i _ ↦ ?_
    have h3 := hY (fun l ↦ star (δ ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩) • (b i : A))
      (fun l ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2))
      fun j c ↦ towerBlockSumAverage_star_smul_eq_zero hΩ o δ hδ (b i : A) j c
    rw [mul_sum, map_sum]
    refine smul_eq_zero_of_left (Eq.trans ?_ h3) _
    let eqv : R ≃ E :=
      { toFun := fun r ↦ ⟨r.1.1.1, r.1.1.2⟩
        invFun := fun l ↦ ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.sum_equiv eqv _ _ fun r ↦ ?_
    rw [hGe, mul_smul_comm, smul_mul_assoc]
    rfl
  have h1 := sum_star_smul_curlAdjointCurl_towerFlatVariationalH_eq_zero hΩ h0 ho ho' hT hH w δ hδ
  rw [← h1, ← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun r _ ↦ ?_) h2
  rw [hGe, curlAdjointCurl_add, ← smul_sub]
  exact congrArg _ (by abel)

end LatticeGauge
