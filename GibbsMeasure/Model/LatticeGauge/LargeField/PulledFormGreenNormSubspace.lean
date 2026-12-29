/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledFormGreenGradientSubspace

/-!
# The norm of the constrained Green operator of the pulled form on a colour subspace

T. Bałaban, CMP 99 (1985), 389, Theorem 3.13, p. 426. Let `𝔤` be a real subspace of the self-adjoint
elements which is invariant under the conjugations and
`𝔊₀ = (1 - H_π Q) T_π⁻¹ - P Pᴴ` the constrained Green operator of the pulled form on `𝔤`-valued
fields. The bounds on the `1`-forms of one cell are summed over the cells
(`norm_euclideanField_mulVec_le_of_forall_cell_bond`).

* `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le_subrepresentation`: a `1`-form of
  size `ℓ^{-(n+2)}` is sent to size `ℓ^{-n}` with covariant gradient of size `ℓ^{-(n+1)}`, for every
  natural `n`;
* `exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`: the lift of `𝔊₀` to
  `A`-valued fields, through the trace coordinates of `𝔤`, from the norm of the sources to the norm
  of the values and covariant gradients which the critical equation reads.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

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
/-- **The constrained Green operator of the pulled form in the scale-weighted norms on a colour
subspace, every `L ≥ 2` and every weight**: under the hypotheses of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation` on the background, with
constants bound before the volume, the depth, the geometry and the background, a `1`-form with
`‖f‖ ≤ F ℓ^{-(n+2)}` satisfies `‖𝔊₀ f‖ ≤ (C₀ + C₁ ε_J) F ℓ^{-n}`, and the covariant gradient of
`𝔊₀ f` is at most `(C₀ + C₁ ε_J) F ℓ^{-(n+1)}`, `𝔊₀ = (1 - H_π Q) T_π⁻¹ - P Pᴴ`. The critical
equation reads `n = 1`. -/
theorem exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R
    let S := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S + D * R * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ (n + 2))⁻¹) →
    ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
        (C₀ + C₁ * εJ) * F * (layerScale L k Ω x ^ n)⁻¹ ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ fun z ↦
        (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f) ((z.1, ν), z.2)) (x, μ')‖ ≤
        (C₀ + C₁ * εJ) * F * (layerScale L k Ω x ^ (n + 1))⁻¹ := by
  obtain ⟨lam₁, C₁, C₁', ε₁, εJ₁, ϱ₁, ν₁, hlam₁, hC₁, hC₁', hε₁, hεJ₁, H₁⟩ :=
    exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation (ι := ι)
      b τ htr hb h𝔤 hτ0 proj hproj hL ha
  obtain ⟨δ, C₂, C₂', ε₂, εJ₂, ϱ₂, ν₂, hδ₂, hC₂, hC₂', hε₂, hεJ₂, H₂⟩ :=
    exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation
      (ι := ι) b τ htr hb h𝔤 hτ0 proj hproj hL ha
  -- a common rate
  obtain ⟨lam, hδ, hμμ₁, hμδ⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ lam₁ ∧ lam ≤ δ :=
    ⟨min lam₁ δ, lt_min hlam₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
  have hS := layerSumConst_nonneg (Fintype.card ι) L (lam / 2)
  -- the constant of the summation over the cells
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ, Wc = Real.exp (lam * Fintype.card ι) *
      (Real.exp (lam * Fintype.card ι) * (L : ℝ) ^ (n + 2) *
        (Real.exp (lam / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (lam / 2)) * Fintype.card ι) := ⟨_, rfl⟩
  have hWc0 : 0 ≤ Wc := by rw [hWc]; positivity
  obtain ⟨ϱ₃, hϱ₃⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop (1 : ℝ)).and
    ((eventually_le_mul_sub_one (((n + 2 : ℕ) : ℝ) * Real.log L) (half_pos hδ)).and
      (eventually_le_mul_sub_one (2 * Fintype.card ι * Real.log L) (half_pos (half_pos hδ)))))
  refine ⟨(C₁ + C₂) * Wc, (C₁' + C₂') * Wc, min ε₁ ε₂, min εJ₁ εJ₂, max (max ϱ₁ ϱ₂) ϱ₃, max ν₁ ν₂,
    by positivity, by positivity, lt_min hε₁ hε₂, lt_min hεJ₁ hεJ₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε hεJs
  obtain ⟨h1ϱ, hq, hsum⟩ := hϱ₃ ϱ hϱ.2
  have hv := H₁ N K k Ω hgeom hkK hN.1 ϱ hϱ.1.1 hsep W ε hε0 hε.1 hW εJ hεJ hεJs.1 hJ Q hQ
  have hg := H₂ N K k Ω hgeom hkK hN.2 ϱ hϱ.1.2 hsep W ε hε0 hε.2 hW εJ hεJ hεJs.2 hJ Q hQ
  intro Q' H D R P S Tπ f F hf x ν
  have hx := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hF : 0 ≤ F := by
    have h0 := (norm_nonneg _).trans (hf x ν)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (inv_pos.2 (pow_pos hx (n + 2)))
  have hB₁ : 0 ≤ C₁ + C₁' * εJ := by positivity
  have hB₂ : 0 ≤ C₂ + C₂' * εJ := by positivity
  have key : ∀ (X Z t : ℝ), 0 ≤ X → 0 ≤ Z →
      X ≤ C₁ + C₂ + (C₁' + C₂') * εJ → t ≤ X * Wc * F * Z →
        t ≤ ((C₁ + C₂) * Wc + (C₁' + C₂') * Wc * εJ) * F * Z := by
    intro X Z t _ hZ hX ht
    refine ht.trans ?_
    calc X * Wc * F * Z ≤ (C₁ + C₂ + (C₁' + C₂') * εJ) * Wc * F * Z := by gcongr
      _ = _ := by ring
  refine ⟨key (C₁ + C₁' * εJ) _ _ hB₁ (by positivity) ?_ ?_, fun μ' ↦
    key (C₂ + C₂' * εJ) _ _ hB₂ (by positivity) ?_ ?_⟩
  · nlinarith [mul_nonneg hC₂' hεJ]
  · refine (norm_euclideanField_mulVec_le_of_forall_cell_bond (p := 2) hgeom hsep h1ϱ _ hB₁ hδ
      (fun c hc g M hM hgc hgM x' ν' ↦ (hv c hc g M hM hgc hgM x' ν').trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hμμ₁
          (layerDist_nonneg (Nat.cast_nonneg L) x' c)))) (mul_nonneg (mul_nonneg hB₁ hM)
            (sq_nonneg _)))) n hq hsum f hF hf x ν).trans_eq ?_
    rw [hWc]
    ring
  · nlinarith [mul_nonneg hC₁' hεJ]
  · have h := norm_euclideanField_mulVec_le_of_forall_cell_bond (p := 1) hgeom hsep h1ϱ
      (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *
        ((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ).submatrix
          (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν), s.2)) id) hB₂ hδ
      (fun c hc g M hM hgc hgM x' ν' ↦ by
        rw [← mulVec_mulVec, pow_one]
        refine (hg c hc g M hM hgc hgM x' ν ν').trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hμδ
            (layerDist_nonneg (Nat.cast_nonneg L) x' c)))) (mul_nonneg (mul_nonneg hB₂ hM)
              (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x').le)))
      (n + 1) hq hsum f hF hf x μ'
    rw [← mulVec_mulVec] at h
    refine h.trans_eq ?_
    rw [hWc]
    ring

open scoped Matrix.Norms.L2Operator in
/-- **The operator norm of the constrained Green operator of the pulled form on a colour subspace,
every `L ≥ 2`**: under the hypotheses of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation` on the background, let `w`
be an `A`-valued field, `c(w)(l, i) = τ(b_i w(l))` its trace coordinates on `𝔤` and
`Y(l) = ∑_i (𝔊₀ c(w))(l, i) b_i`. Then `‖Y‖ ≤ (C₀ + C₁ ε_J) ‖w‖`, where `‖w‖` is the supremum of
`ℓ³ ‖w‖` and `‖Y‖` that of `L^{j(l)} ‖Y(l)‖` and `L^{2 j(l)} ‖(∇ Y)(l)‖`, `j(l)` the layer of the
link and `∇` the covariant differences at the background. The field `w` need not be `𝔤`-valued.

AGAINST THE PRINT (T. Bałaban, CMP 99 (1985), 389, Theorem 3.13, p. 426): `𝔊₀` is the propagator
`𝔊` of (3.153) at `Δ_π^(2) = 0`. Of (3.42), p. 397, the value and the gradient are bounded, not the
entry with the derivative on the source; the Hölder and `L²` bounds are not here. The torus stands
for the domain `Ω₀` with Dirichlet conditions, p. 417, the bounds of the plaquettes and of the
current `current … proj` for (3.35), (3.36), p. 396, and the averages of `contourFamily` for those
with one contour for each site (CMP 98 (1985), 17, (42), p. 23). That `𝔤` is invariant under all
unitaries is more than its invariance under a gauge group with Lie algebra `𝔤`. The rows of `Q` are
the averages times `L^{d j}`. -/
theorem exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R
    let S := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S + D * R * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    ∀ w : ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A),
      ‖ScaledSup.ofFun (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _))
        (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          ∑ i, (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ
            fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              τ ((b q.2 : A) * ScaledSup.toFun w ⟨q.1.1, q.1.2⟩)) ((l.site, l.dir), i) •
                (b i : A))‖ ≤ (C₀ + C₁ * εJ) * ‖w‖ := by
  obtain ⟨C₀, C₁, εs, εJs, ϱs, νs, hC₀, hC₁, hεs, hεJs, H₁⟩ :=
    exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le_subrepresentation
      (ι := ι) b τ htr hb h𝔤 hτ0 proj hproj hL ha 1
  obtain ⟨t, ht⟩ : ∃ t : A →L[ℂ] ℂ, ∀ z, t z = τ z :=
    ⟨PositiveContinuousLinearMap.ofClass τ, fun _ ↦ rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ i, ‖t‖ * ‖(b i : A)‖ := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have hc : ∀ z : A, ‖(WithLp.toLp 2 (fun i ↦ τ ((b i : A) * z)) : EuclideanSpace ℂ κ)‖ ≤
      Cb * ‖z‖ := fun z ↦ by
    refine (norm_euclideanField_le_sum (fun r : Unit × κ ↦ τ ((b r.2 : A) * z)) ()).trans ?_
    rw [hCb, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← ht, mul_assoc]
    exact (t.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg t))
  obtain ⟨Sb, hSb⟩ : ∃ Sb : ℝ, Sb = (∑ i, ‖(b i : A)‖) * Cb * (L + (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hSb0 : 0 ≤ Sb := by rw [hSb]; positivity
  refine ⟨Sb * C₀, Sb * C₁, εs, εJs, max ϱs 1, νs, by positivity, by positivity, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  have h := H₁ N K k Ω hgeom hkK hN ϱ hϱ.1 hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ
  intro Q' H D R P S Tπ w
  have hB : 0 ≤ C₀ + C₁ * εJ := by positivity
  refine (norm_ofFun_covariantGradScaling_mulVec_le_of_conjRep b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb hgeom hsep hϱ.2 W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))
    ((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) hB hB
    (fun f F hf x ν ↦ ((h f F hf x ν).1).trans_eq (by rw [pow_one]))
    (fun f F hf x ν μ' ↦ (h f F hf x ν).2 μ') (fun z i ↦ τ ((b i : A) * z)) hCb0 hc w).trans_eq ?_
  rw [hSb]
  ring

end LatticeGauge.Multiscale
