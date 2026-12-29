/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverageTraceless
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsChartRegime
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthBondCoordinates
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# Curved Wilson equation and source estimates in the Hermitian chart

The constrained minimiser supplies the lift. Reality of the Picard map and
the volume conversion on each retained row give physical variations. The
resulting equation tests the full kernel, including directions off the
Landau slice. Its source controls the covariant Laplacian with the actual
retained logarithms as data.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex ScaledSup Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [LinearOrder n] [Nonempty n] {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The variational change of variables preserves projected divergence exactly.
Its local inverse on real data is unique even among complex preimages in
the closed ball. The radii and quadratic constant precede the geometry. -/
theorem exists_analyticOnNhd_sub_retainedLift_and_inverse
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    let b := Matrix.hermitianBasis (n := n)
    let τ := tracePositiveLinearMap n ℂ ℂ
    let ht := fun x y : A ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)
    let hb := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n
    let σ := ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
      Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self ht hb u)
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ r > 0, ∃ C ≥ 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
    let X := ι → ZMod (towerSize L N K)
    let I := (X × ι) × (n × n)
    let J := LevelBond (univ : Finset X) L K Ω × (n × n)
    let B := {x : X × (n × n) // x.1 ∈ (univ : Finset X)}
    ∀ (W : LatticeLink X ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let P : Matrix J I ℂ := Matrix.of fun r c ↦
      let i := K - r.1.1.1.1
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily W i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨c.1.1, c.1.2⟩, c.2) : ℝ)
    let U := diagonal fun r : J ↦ (levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℂ)
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let D₀ := torusDiffMatrix (fun l ↦ σ (W l))
    let D := D₀.submatrix id (Subtype.val : B → X × (n × n))
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q' a
    let G := gaugeComplementHessian L K Ω b τ tracePositiveLinearMap_mul_comm hb W Q' a
    let Hπ := Matrix.constrainedMinimizer (G + D * R * Dᴴ + Pᴴ * U * P)⁻¹ P
    ∀ H₀ : Matrix (levelCoordIndex ι (n × n) L N K)
        ((Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n)) ℂ,
    H₀ = Hπ.submatrix (fun c : levelCoordIndex ι (n × n) L N K ↦
        ((c.1.site, c.1.dir), c.2))
      (fun q : (Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n) ↦
        (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q ↦ (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
    let w := fun l : LatticeLink X ι ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    ∀ S : ScaledSupData ℂ (LatticeLink X ι) (LatticeLink X ι × ι) A,
    S = covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _) →
    let Φ := fun z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
    let H := retainedLift S b (retainedBonds L N K Ω) H₀
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
    let χ := fun z ↦ z - H (Dl z)
    let coords := fun (z : ScaledSup S) (c : I) ↦ b.ofSelfAdjoint.repr (toFun z ⟨c.1.1, c.1.2⟩) c.2
    (∀ x : ScaledSup S, R *ᵥ (Dᴴ *ᵥ coords (χ x)) = R *ᵥ (Dᴴ *ᵥ coords x)) ∧
    (∀ s : ℝ, 0 < s → 4 * s ≤ r → ∀ u : ScaledSup S, ‖u‖ < s →
      (∀ l, IsSelfAdjoint (toFun u l)) →
      ∃ x : ScaledSup S, ‖x‖ < 2 * s ∧ (∀ l, IsSelfAdjoint (toFun x l)) ∧ χ x = u ∧
        ∀ z : ScaledSup S, ‖z‖ ≤ 2 * s → χ z = u → z = x) ∧
    AnalyticOnNhd ℂ χ (ball 0 r) ∧
    ∀ x : ScaledSup S, ‖x‖ < r →
      Φ (χ x) = fderiv ℂ Φ 0 x ∧ ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 ∧
      ((∀ l, IsSelfAdjoint (toFun x l)) → ∀ l, IsSelfAdjoint (toFun (χ x) l)) := by
  intro b τ ht hb σ
  have htr : ∀ x y, τ (x * y) = τ (y * x) := tracePositiveLinearMap_mul_comm
  let proj := ContinuousLinearMap.id ℂ A
  have hproj : ∀ x y z : A, (τ (⁅x, y⁆ * proj z)).re = (τ (⁅x, y⁆ * z)).re := fun _ _ _ ↦ rfl
  obtain ⟨r₂, ε₂, ϱ₂, ν₂, hr₂, hε₂, H₂⟩ :=
    exists_linearizingMap_retainedLift_star_covariantGrad (ι := ι) b τ htr hb hL ha proj hproj
  obtain ⟨_, _, _, η₀, η₁, C₂, _, r₃, ε₃, εJ, ϱ₃, ν₃, -, -, -, hη₀, hη₁, hC₂, -, hr₃,
    hε₃, hεJ, H₃⟩ :=
    exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette (ι := ι)
      b τ htr hb hL ha proj hproj
  let k := (‖proj‖ + 1) * (1 + Fintype.card ι)
  have hk : 0 < k := by unfold k; positivity
  let C := (η₀ + η₁ * εJ) * (4 * C₂)
  have hC : 0 ≤ C := by unfold C; positivity
  let r := min r₂ r₃
  refine ⟨max ν₂ ν₃, max ϱ₂ ϱ₃, min (min ε₂ ε₃) (min 1 (εJ / k)),
    by positivity, r, by unfold r; positivity, C, hC, ?_⟩
  intro N K Mc _ ϱ Ω hN hϱ hΩ X I J B W α hα hε hW P U Q' D₀ D R G Hπ H₀ hH₀
    w S hS Φ H Dl χ coords
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε
  obtain ⟨hpl, hJ⟩ := norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet
    hα hε.2.1 proj hW
  have hJ' : k * α ≤ εJ := by rw [mul_comm]; exact (le_div_iff₀ hk).mp hε.2.2
  -- The current uses the same regularity threshold after conversion by k.
  have spec := H₃ N K Mc hN.2 ϱ Ω hΩ hϱ.2 W α hα hε.1.2 hpl
    εJ hεJ.le le_rfl (fun l ↦ (hJ l).trans (div_le_div_of_nonneg_right hJ'
      (pow_nonneg (layerScale_pos (NeZero.pos L) _).le _)))
    P rfl U rfl Q' rfl D rfl R rfl H₀ hH₀ S hS
  have hH : ‖H‖ ≤ η₀ + η₁ * εJ := spec.2.2.1
  have hdl : AnalyticOnNhd ℂ Dl (ball 0 r₃) := spec.2.2.2.2.1
  have hs (u : ScaledSup S) (hu : ‖u‖ < r₃) :
      Φ (χ u) = fderiv ℂ Φ 0 u ∧ ‖Dl u‖ ≤ 4 * C₂ * ‖u‖ ^ 2 := by
    obtain ⟨he, hn, -⟩ := spec.2.2.2.2.2.1 u (mem_ball_zero_iff.mpr hu)
    exact ⟨he, hn⟩
  have hR (x : ScaledSup S) : R *ᵥ (Dᴴ *ᵥ coords (χ x)) = R *ᵥ (Dᴴ *ᵥ coords x) := by
    have hv : coords (χ x) = coords x - coords (H (Dl x)) := by
      funext c
      simp only [coords, χ, toFun_sub, Pi.sub_apply, map_sub, Finsupp.sub_apply]
    have hzero : (R * Dᴴ) *ᵥ coords (H (Dl x)) = 0 := by
      unfold H
      rw [hH₀]
      exact mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero S b
        (retainedBonds L N K Ω) (R * Dᴴ) Hπ (fun q ↦ (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q ↦ (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) spec.2.1 (Dl x)
    rw [← mulVec_mulVec] at hzero
    rw [hv, mulVec_sub, mulVec_sub, hzero, sub_zero]
  obtain ⟨hiso, hHstar, hDstar⟩ := H₂ N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hε.1.1 hW
    P rfl U rfl Q' rfl D rfl R rfl H₀ hH₀ S hS
  have hstar (u : ScaledSup S) (hu : ‖u‖ < r₂) :
      toFun (χ (ofFun S (star (toFun u)))) = star (toFun (χ u)) := by
    have hd : Dl (ofFun S (star (toFun u))) = star (Dl u) := hDstar u hu
    have hh : toFun (H (star (Dl u))) = star (toFun (H (Dl u))) := hHstar _
    unfold χ
    rw [toFun_sub, toFun_ofFun, hd, hh, toFun_sub, star_sub]
  refine ⟨hR, ?_, ?_, ?_⟩
  · intro s hs' hsr u hu hm
    have hr : r ≤ min r₂ r₃ := le_rfl
    obtain ⟨x, hx, hxu, -, uniq⟩ := spec.2.2.2.2.2.2.1 s hs'
      (hsr.trans (hr.trans (min_le_right _ _))) u (mem_ball_zero_iff.mpr hu)
    change χ x = u at hxu
    let x' := ofFun S (star (toFun x))
    have hx' : ‖x'‖ = ‖x‖ := hiso x
    have hx₂ : ‖x‖ < r₂ := by
      linarith only [hx, hs', hsr, show r ≤ r₂ from hr.trans (min_le_left _ _)]
    have he : χ x' = u := by
      apply (ScaledSup.equiv S).injective
      exact (hstar x hx₂).trans ((congrArg (fun z ↦ star (toFun z)) hxu).trans
        (funext fun l ↦ hm l))
    refine ⟨x, hx, fun l ↦ ?_, hxu, uniq⟩
    exact congrFun (congrArg toFun (uniq x' (hx'.trans_le hx.le) he)) l
  · intro x hx
    have hx₃ := ball_subset_ball (min_le_right r₂ r₃) hx
    exact analyticAt_id.sub ((H.analyticAt _).comp (hdl x hx₃))
  intro x hx
  obtain ⟨hx₂, hx₃⟩ := lt_min_iff.mp hx
  refine ⟨(hs x hx₃).1, ?_, ?_⟩
  · rw [show χ x - x = -(H (Dl x)) by unfold χ; abel, norm_neg]
    unfold C
    rw [mul_assoc]
    exact (H.le_opNorm _).trans (mul_le_mul hH (hs x hx₃).2 (norm_nonneg _) (by positivity))
  · intro hm
    have hu : star (toFun x) = toFun x := funext fun l ↦ hm l
    have hh := hstar x hx₂
    rw [hu, ofFun_toFun] at hh
    exact fun l ↦ congrFun hh.symm l

/-- On a uniform chart ball, the real Wilson criticality test implies the
penalised equation and the weight-three estimate. The datum bound is
in mean units on physical bonds. The test here is on all Hermitian fields. -/
theorem exists_norm_criticalSource_and_covariantLaplacian_le (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    let b := Matrix.hermitianBasis (n := n)
    let τ := tracePositiveLinearMap n ℂ ℂ
    let τc := (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    let t := reCLM ∘L τc.restrictScalars ℝ
    let ht := fun x y : A ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)
    let hb := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n
    let σ := ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
      Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self ht hb u)
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ r > 0, ∃ C ≥ 0, ∃ Cf ≥ 0, ∃ C₃ ≥ 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
    let X := ι → ZMod (towerSize L N K)
    let I := (X × ι) × (n × n)
    let J := LevelBond (univ : Finset X) L K Ω × (n × n)
    let B := {x : X × (n × n) // x.1 ∈ (univ : Finset X)}
    ∀ (W : LatticeLink X ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let P : Matrix J I ℂ := Matrix.of fun r c ↦
      let i := K - r.1.1.1.1
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily W i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨c.1.1, c.1.2⟩, c.2) : ℝ)
    let U := diagonal fun r : J ↦ (levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℂ)
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let D₀ := torusDiffMatrix (fun l ↦ σ (W l))
    let D := D₀.submatrix id (Subtype.val : B → X × (n × n))
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q' a
    let M := torusHessianMatrix b t W
    let G := gaugeComplementHessian L K Ω b τ tracePositiveLinearMap_mul_comm hb W Q' a
    let Hπ := Matrix.constrainedMinimizer (G + D * R * Dᴴ + Pᴴ * U * P)⁻¹ P
    ∀ H₀ : Matrix (levelCoordIndex ι (n × n) L N K)
        ((Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n)) ℂ,
    H₀ = Hπ.submatrix (fun c : levelCoordIndex ι (n × n) L N K ↦
        ((c.1.site, c.1.dir), c.2))
      (fun q : (Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n) ↦
        (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q ↦ (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
    let w := fun l : LatticeLink X ι ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let S := covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)
    let Φ := fun z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
    let H := retainedLift S b (retainedBonds L N K Ω) H₀
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
    let χ := fun z ↦ z - H (Dl z)
    let coords := fun (z : ScaledSup S) (c : I) ↦ b.ofSelfAdjoint.repr (toFun z ⟨c.1.1, c.1.2⟩) c.2
    let Y := FineField ι A L N K
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    let F := fun z ↦ weightedWilsonActionC (Pi.single · 1) τc (fun _ ↦ 1) W (toFun (χ z))
    (∀ x : ScaledSup S, R *ᵥ (Dᴴ *ᵥ coords (χ x)) = R *ᵥ (Dᴴ *ᵥ coords x)) ∧
    (∀ s : ℝ, 0 < s → 4 * s ≤ r → ∀ u : ScaledSup S, ‖u‖ < s →
      (∀ l, IsSelfAdjoint (toFun u l)) →
      ∃ x : ScaledSup S, ‖x‖ < 2 * s ∧ (∀ l, IsSelfAdjoint (toFun x l)) ∧ χ x = u ∧
        ∀ z : ScaledSup S, ‖z‖ ≤ 2 * s → χ z = u → z = x) ∧
    ∀ x : ScaledSup S, ‖x‖ < r → (∀ l, IsSelfAdjoint (toFun x l)) →
    let z := coords x
    let f := fun c : I ↦ fderiv ℂ F x
      (ofFun S (Pi.single ⟨c.1.1, c.1.2⟩ (b c.2 : A))) - (M *ᵥ z) c
    ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 ∧
    ∃ y : Y, toFun (χ x) = (fun l ↦ (y l : A)) ∧
    (∀ i l, (data y i l : A) = fderiv ℂ Φ 0 x i l) ∧
    (R *ᵥ (Dᴴ *ᵥ z) = 0 →
      (∀ u : X × ι, ‖euclideanField f u‖ ≤ Cf * (α + ‖x‖) * (layerScale L K Ω u.1 ^ 3)⁻¹) ∧
      (IsCriticalConfiguration id (fun v ↦ plaquetteAction (Pi.single · 1) t univ
        (twistField W v)) data Set.univ (data y) y →
        (∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0) ∧
        (Ω 0 = univ → ∀ β : ℝ, 0 ≤ β →
          (∀ i l j, ‖b.repr (data y i l) j‖ ≤ β) →
          ∀ (u : X) (μ : ι),
          ‖euclideanField ((D₀ᴴ * D₀) *ᵥ fun s ↦ z ((s.1, μ), s.2)) u‖ ≤
            C₃ * (α + ‖x‖ + β) * (layerScale L K Ω u ^ 3)⁻¹))) := by
  intro b τ τc t ht hb σ
  have htr : ∀ x y, τ (x * y) = τ (y * x) := tracePositiveLinearMap_mul_comm
  let proj := ContinuousLinearMap.id ℂ A
  have hproj : ∀ x y z : A, t (⁅x, y⁆ * proj z) = t (⁅x, y⁆ * z) := fun _ _ _ ↦ rfl
  have hL₂ : 2 ≤ L := Nat.le_trans (by decide : 2 ≤ 3) hL
  refine (exists_star_dotProduct_wilsonActionC_eq_zero_of_colour (ι := ι)
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl hL₂).elim fun ν₁ h ↦
    h.elim fun ϱ₁ h ↦ h.elim fun ε₁ h ↦ h.2.elim fun a₁ h' ↦ ?_
  have hε₁ := h.1
  have ha₁ := h'.1
  have H₁ := @And.right _ _ h'
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, r₂, hr₂, C, hC, H₂⟩ :=
    exists_analyticOnNhd_sub_retainedLift_and_inverse (ι := ι) (n := n) hL ha
  refine (exists_norm_euclideanField_criticalSource_le_of_landau (ι := ι)
    b τ htr hb hL ha proj hproj).elim fun r₄ h ↦ h.elim fun Cf h ↦
    h.elim fun ε₄ h ↦ h.elim fun ϱ₄ h ↦ h.elim fun ν₄ h ↦ ?_
  have hr₄ := h.1
  have hCf := h.2.1
  have hε₄ := h.2.2.1
  have H₄ := h.2.2.2
  refine (exists_norm_covariantLaplacian_le_of_critical_of_datum (ι := ι)
    b τ htr hb hL ha proj hproj).elim fun C₃ h ↦ h.2.elim fun r₅ h' ↦
    h'.elim fun ε₅ h' ↦ h'.elim fun ϱ₅ h' ↦ h'.elim fun ν₅ h' ↦ ?_
  have hC₃ := h.1
  have hr₅ := h'.1
  have hε₅ := h'.2.1
  have H₅ := h'.2.2
  refine (exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer (ι := ι) b hL₂).elim
    fun ε₆ h ↦ h.2.elim fun ν₆ h' ↦ h'.elim fun ϱ₆ H₆ ↦ ?_
  have hε₆ := h.1
  let r := min (min r₂ (min r₄ r₅)) (min 1 (a₁ / (1 + C)))
  refine ⟨max (max ν₁ ν₂) (max (max ν₄ ν₅) ν₆), max (max ϱ₁ ϱ₂) (max (max ϱ₄ ϱ₅) ϱ₆),
    min (min ε₁ ε₂) (min (min ε₄ ε₅) (min ε₆ 1)),
    by positivity, r, by unfold r; positivity, C, hC, Cf, hCf, C₃, hC₃, ?_⟩
  intro N K Mc _ ϱ Ω hN hϱ hΩ X I J B W α hα hε hW P U Q' D₀ D R M G Hπ H₀ hH₀
    w S Φ H Dl χ coords Y data F
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε
  obtain ⟨hpl, -⟩ := norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet
    hα hε.2.2.2 proj hW
  have hr : r ≤ r₂ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hchart :
    (∀ x : ScaledSup S, R *ᵥ (Dᴴ *ᵥ coords (χ x)) = R *ᵥ (Dᴴ *ᵥ coords x)) ∧
    (∀ s : ℝ, 0 < s → 4 * s ≤ r₂ → ∀ u : ScaledSup S, ‖u‖ < s →
      (∀ l, IsSelfAdjoint (toFun u l)) →
      ∃ x : ScaledSup S, ‖x‖ < 2 * s ∧ (∀ l, IsSelfAdjoint (toFun x l)) ∧ χ x = u ∧
        ∀ z : ScaledSup S, ‖z‖ ≤ 2 * s → χ z = u → z = x) ∧
    AnalyticOnNhd ℂ χ (ball 0 r₂) ∧
    ∀ x : ScaledSup S, ‖x‖ < r₂ →
      Φ (χ x) = fderiv ℂ Φ 0 x ∧ ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 ∧
      ((∀ l, IsSelfAdjoint (toFun x l)) → ∀ l, IsSelfAdjoint (toFun (χ x) l)) :=
    H₂ hN.1.2 hϱ.1.2 hΩ W α hα hε.1.2 hW H₀ hH₀ S rfl
  obtain ⟨hR, hinv, hχa, hs⟩ := hchart
  refine ⟨hR, fun s hs hsr ↦ hinv s hs (hsr.trans hr), ?_⟩
  intro x hx hxm z f
  obtain ⟨⟨hx₂, hx₄, hx₅⟩, hx₁, hxa⟩ : (‖x‖ < r₂ ∧ ‖x‖ < r₄ ∧ ‖x‖ < r₅) ∧
      ‖x‖ < 1 ∧ ‖x‖ < a₁ / (1 + C) := by simpa only [r, lt_min_iff] using hx
  obtain ⟨-, hdiff, hreal⟩ := hs x hx₂
  change ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 at hdiff
  have hsmall : ‖χ x‖ < a₁ := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1 + C)).mp hxa
    have hv := mul_le_mul_of_nonneg_left (show ‖x‖ ^ 2 ≤ ‖x‖ by
      rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hx₁.le) hC
    linarith only [hh, hv, hdiff, norm_le_norm_sub_add (χ x) x]
  let y : Y := fun l ↦ ⟨toFun (χ x) l, hreal hxm l⟩
  have hy (l) : layerScale L K Ω l.site * ‖(y l : A)‖ < a₁ :=
    ((mul_le_mul_of_nonneg_right (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
      (norm_nonneg _)).trans (weight_mul_norm_le (χ x) l)).trans_lt hsmall
  have hχ : DifferentiableAt ℂ χ x := (hχa x (mem_ball_zero_iff.mpr hx₂)).differentiableAt
  have hlocal : ∀ᶠ u in 𝓝 x, (∀ l, IsSelfAdjoint (toFun u l)) →
      (∀ l, IsSelfAdjoint (toFun (χ u) l)) ∧ Φ (χ u) = fderiv ℂ Φ 0 u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx₂)] with u hu hm
    have hh := hs u (mem_ball_zero_iff.mp hu)
    exact ⟨hh.2.2 hm, hh.1⟩
  obtain ⟨hdata, eqn⟩ := H₁ hN.1.1 hϱ.1.1 hΩ W
    (fun p ↦ (hpl p).trans (div_le_div_of_nonneg_right hε.1.1 (sq_nonneg _)))
    (fun i _ l ↦ towerBlockSumAverage_mem_selfAdjoint contourFamily W i _ l)
    S χ x hχ hxm hlocal y rfl hy
  refine ⟨hdiff, y, rfl, hdata, ?_⟩
  intro hlan
  refine ⟨H₄ N K Mc hN.2.1.1 ϱ Ω hΩ hϱ.2.1.1 W α hα hε.2.1.1 hW
    P rfl U rfl Q' rfl D rfl R rfl H₀ hH₀ S rfl x hx₄ hlan, ?_⟩
  intro hc
  have hτ : ∀ u, τc (star u) = star (τc u) :=
    map_star_of_forall_mul_star_nonneg τc fun u ↦ map_nonneg τ (mul_star_self_nonneg u)
  have hc' : IsCriticalConfiguration id (fun v ↦ plaquetteAction (Pi.single · 1) t univ
      (twistField W v)) data {v : Y | ∀ l, (v l : A) ∈ selfAdjoint.submodule ℝ A}
      (data y) y := by
    rwa [show {v : Y | ∀ l, (v l : A) ∈ selfAdjoint.submodule ℝ A} = Set.univ from
      Set.eq_univ_of_forall (fun v l ↦ (v l).2)]
  have heq : ∀ d, P *ᵥ d = 0 →
      star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
    have ha := eqn τc hτ hc' M D R U z hlan
    simp only [P, LinearMap.toMatrix_apply, levelBasis_apply, levelBasis_repr_apply]
    exact ha
  refine ⟨heq, ?_⟩
  intro hroot β hβ hβ'
  refine H₅ N K Mc hN.2.1.2 ϱ Ω hΩ hϱ.2.1.2 W α hα hε.2.1.2 hW
    P rfl U rfl Q' rfl D rfl R rfl H₀ hH₀ S rfl x hx₅ hlan heq β hβ ?_
  rintro ⟨p, j⟩
  obtain ⟨⟨i, l⟩, rfl⟩ := retainedLevelBond_surjective hΩ hroot p
  have hrow := H₆ N K Mc hN.2.2 ϱ Ω hΩ hϱ.2.2 W α hα hε.2.2.1 hpl P rfl S x (⟨i, l⟩, j)
  change (L : ℂ) ^ (Fintype.card ι * (K - (i : ℕ))) *
    b.ofSelfAdjoint.repr (fderiv ℂ Φ 0 x i l) j = (P *ᵥ z) (retainedLevelBond hΩ i l, j) at hrow
  rw [← hrow, ← hdata, Module.Basis.ofSelfAdjoint_repr_coe, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_real, Nat.mul_comm, pow_mul]
  change (((L : ℝ) ^ (K - (i : ℕ))) ^ Fintype.card ι)⁻¹ * _ ≤ β
  rw [inv_mul_cancel_left₀ (by positivity)]
  exact hβ' i l j

/-- Starting with the physical critical point, invert the chart and estimate
its unique small preimage. Only the projected divergence of the physical
field must vanish. The kernel test is over all complex variations. -/
theorem exists_critical_preimage_of_landau (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    let b := Matrix.hermitianBasis (n := n)
    let τ := tracePositiveLinearMap n ℂ ℂ
    let τc := (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    let t := reCLM ∘L τc.restrictScalars ℝ
    let ht := fun x y : A ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)
    let hb := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul n
    let σ := ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
      Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self ht hb u)
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ r > 0, ∃ C ≥ 0, ∃ Cf ≥ 0, ∃ C₃ ≥ 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
    let X := ι → ZMod (towerSize L N K)
    let I := (X × ι) × (n × n)
    let J := LevelBond (univ : Finset X) L K Ω × (n × n)
    let B := {x : X × (n × n) // x.1 ∈ (univ : Finset X)}
    ∀ (W : LatticeLink X ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let P : Matrix J I ℂ := Matrix.of fun r c ↦
      let i := K - r.1.1.1.1
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily W i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨c.1.1, c.1.2⟩, c.2) : ℝ)
    let U := diagonal fun r : J ↦ (levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℂ)
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let D₀ := torusDiffMatrix (fun l ↦ σ (W l))
    let D := D₀.submatrix id (Subtype.val : B → X × (n × n))
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q' a
    let M := torusHessianMatrix b t W
    let G := gaugeComplementHessian L K Ω b τ tracePositiveLinearMap_mul_comm hb W Q' a
    let Hπ := Matrix.constrainedMinimizer (G + D * R * Dᴴ + Pᴴ * U * P)⁻¹ P
    ∀ H₀ : Matrix (levelCoordIndex ι (n × n) L N K)
        ((Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n)) ℂ,
    H₀ = Hπ.submatrix (fun c : levelCoordIndex ι (n × n) L N K ↦
        ((c.1.site, c.1.dir), c.2))
      (fun q : (Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (n × n) ↦
        (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q ↦ (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
    let w := fun l : LatticeLink X ι ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let S := covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)
    let Φ := fun z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
    let H := retainedLift S b (retainedBonds L N K Ω) H₀
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
    let χ₀ := fun z ↦ z - H (Dl z)
    ∀ χ : ScaledSup S → ScaledSup S, χ = χ₀ →
    let coords := fun (z : ScaledSup S) (c : I) ↦ b.ofSelfAdjoint.repr (toFun z ⟨c.1.1, c.1.2⟩) c.2
    let Y := FineField ι A L N K
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    let F := fun z ↦ weightedWilsonActionC (Pi.single · 1) τc (fun _ ↦ 1) W (toFun (χ z))
    let act := fun v ↦ plaquetteAction (Pi.single · 1) t univ (twistField W v)
    ∀ s : ℝ, 0 < s → 4 * s ≤ r → ∀ y : Y,
    let u := ofFun S (fun l ↦ (y l : A))
    ‖u‖ < s → R *ᵥ (Dᴴ *ᵥ coords u) = 0 →
    IsCriticalConfiguration id act data Set.univ (data y) y →
    ∃ x : ScaledSup S,
    let z := coords x
    let f := fun c : I ↦ fderiv ℂ F x
      (ofFun S (Pi.single ⟨c.1.1, c.1.2⟩ (b c.2 : A))) - (M *ᵥ z) c
    (y ≠ 0 → x ≠ 0) ∧ ‖x‖ < 2 * s ∧ (∀ l, IsSelfAdjoint (toFun x l)) ∧
    R *ᵥ (Dᴴ *ᵥ z) = 0 ∧ χ x = u ∧ (∀ i l, (data y i l : A) = fderiv ℂ Φ 0 x i l) ∧
    (∀ v : ScaledSup S, ‖v‖ ≤ 2 * s → χ v = u → v = x) ∧
    ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 ∧
    (∀ u : X × ι, ‖euclideanField f u‖ ≤ Cf * (α + ‖x‖) * (layerScale L K Ω u.1 ^ 3)⁻¹) ∧
    (∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0) ∧
    (Ω 0 = univ → ∀ β : ℝ, 0 ≤ β →
      (∀ i l j, ‖b.repr (data y i l) j‖ ≤ β) → ∀ (u : X) (μ : ι),
      ‖euclideanField ((D₀ᴴ * D₀) *ᵥ fun q ↦ z ((q.1, μ), q.2)) u‖ ≤
        C₃ * (α + ‖x‖ + β) * (layerScale L K Ω u ^ 3)⁻¹) := by
  intro b τ τc t ht hb σ
  refine (exists_norm_criticalSource_and_covariantLaplacian_le (ι := ι) (n := n)
    hL ha).elim fun ν h ↦ h.elim fun ϱ h ↦ h.elim fun ε he ↦ he.2.elim fun r hr ↦
    hr.2.elim fun C hC ↦ hC.2.elim fun Cf hf ↦ hf.2.elim fun C₃ h₃ ↦ ?_
  refine ⟨ν, ϱ, ε, he.1, r, hr.1, C, hC.1, Cf, hf.1, C₃, h₃.1, ?_⟩
  intro N K Mc _ ϱ' Ω hN hϱ hΩ X I J B W α hα hε hW P U Q' D₀ D R M G Hπ H₀ hH₀
    w S Φ H Dl χ φ hφ
  rw [hφ]
  intro coords Y data F act s hs hsr y u hu hdiv hc
  have Hx := h₃.2 hN hϱ hΩ W α hα hε hW H₀ hH₀
  refine (Hx.2.1 s hs hsr u hu (fun l ↦ (y l).2)).elim fun x hx ↦ ?_
  have hxu : χ x = u := hx.2.2.1
  have hlan : R *ᵥ (Dᴴ *ᵥ coords x) = 0 := by
    have hh : R *ᵥ (Dᴴ *ᵥ coords (χ x)) = R *ᵥ (Dᴴ *ᵥ coords x) := Hx.1 x
    rw [← hh, hxu, hdiv]
  have hs₂ : 2 * s ≤ 4 * s := mul_le_mul_of_nonneg_right (by norm_num) hs.le
  have hout := Hx.2.2 x (hx.1.trans_le (hs₂.trans hsr)) hx.2.1
  have hdiff : ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 := hout.1
  have hxne : y ≠ 0 → x ≠ 0 := by
    intro hy he
    rw [hxu, he, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdiff
    have hu := norm_le_zero_iff.mp hdiff
    exact hy (funext fun l ↦ Subtype.ext (congrFun (congrArg toFun hu) l))
  refine hout.2.elim fun y' hy' ↦ ?_
  have hyx : toFun (χ x) = fun l ↦ (y l : A) := congrArg toFun hxu
  have hyχ : toFun (χ x) = fun l ↦ (y' l : A) := hy'.1
  have he' : y' = y := funext fun l ↦ Subtype.ext (congrFun (hyχ.symm.trans hyx) l)
  have hc' : IsCriticalConfiguration id act data Set.univ (data y') y' := he'.symm ▸ hc
  have hk := hy'.2.2 hlan
  refine ⟨x, hxne, hx.1, hx.2.1, hlan, hxu, ?_, hx.2.2.2, hdiff, hk.1, (hk.2 hc').1, ?_⟩
  · rw [← he']
    exact hy'.2.1
  · rw [← he']
    exact (hk.2 hc').2

end LatticeGauge.LargeField
