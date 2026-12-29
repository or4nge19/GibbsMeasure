/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacian

/-!
# The Laplacian of the Green function of the `1`-forms of a domain at the print's objects

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 4 (p. 397), `|(Δ_U G λ)(x)| ≤ B₀ e^{-δ₀ d(y, y')} |λ|`
with no scale factor, for `G = (Δ_a↾Ω₀)⁻¹` (Theorem 3.3, p. 399) under (3.35) on the plaquettes of
`Ω₀` only (p. 396), for the Laplacian `Δ₁(U)` of the `1`-forms and for the covariant Laplacian of
each component: the bounds of `MultiscaleDomainGreenLaplacian` at the print's operator, its value
bound from `exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le`, (a') from
`exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem`.

* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit`: the bounds for an
  invertible operator;
* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le`: the fourth inequality of (3.42);
* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_hyperplane`: its joint witness.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**Reduction of the fourth inequality of (3.42) for the Green function of the `1`-forms of `Ω₀` to
the invertibility of the print's operator** (the premise named is `IsUnit T`, discharged by
`exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem`): the bounds of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le` for an invertible `T`. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      IsUnit T →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)) ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₁, μ₁, hC₁, hμ₁, ϱ₁, ε₁', ν₁, hε₁', H1⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨v, μ₃, ϱ₃, ε₃, ν₃, hv, hμ₃, hε₃, H3⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₁' (min ε₃ ε₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₁' (lt_min hε₃ hε₆)
  have hε₁1 : ε₁ ≤ ε₁' := by rw [hε₁def]; exact min_le_left _ _
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (μ₁ / 4) (μ₃ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min (by positivity) (by positivity)
  have hr1 : r ≤ μ₁ / 4 := by rw [hrdef]; exact min_le_left _ _
  have hr3 : r ≤ μ₃ / 2 := by rw [hrdef]; exact min_le_right _ _
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith only [hε₁])
  obtain ⟨eE, heEdef⟩ : ∃ eE : ℝ, eE = (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * ε₁ + 16 * Fintype.card ι) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have heE : 0 ≤ eE := by
    rw [heEdef]
    exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁.le) (by positivity))
      (by positivity)
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = √(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L (r / 2) + a +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
        Real.exp (r * (2 * L + 2 * Fintype.card ι)) +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
        (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
          (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
        Real.exp (r * (2 * L + 2 * Fintype.card ι)) := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by
    rw [hK₁def]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ha.le) ?_) (by positivity)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hv) (Real.sqrt_nonneg _))
        (layerSumConst_nonneg _ _ _)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) heE))
        (Real.exp_pos _).le
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 1 + (K₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
      Real.exp (r * (2 * Fintype.card ι + 2))) * C₁ := ⟨_, rfl⟩
  have hC : 0 ≤ C := by
    rw [hCdef]
    exact add_nonneg zero_le_one (mul_nonneg (add_nonneg hK₁ (mul_nonneg (mul_nonneg
      (by positivity) hκ₀) (Real.exp_pos _).le)) hC₁)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨C, r / 2, hC, half_pos hr,
    max (max ϱ₁ (max ϱ₃ ϱ₆)) (max (max (4 * L) (rP * L + 4))
      (max (1 + (Fintype.card ι + 2) * Real.log L / μ₃) (1 + 8 * Fintype.card ι * Real.log L / r))),
    ε₁, max ν₁ ν₃, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ T hT hT4 c
      hc J hJ M₀ hM x ν ↦ ?_⟩
  have hϱA : max ϱ₁ (max ϱ₃ ϱ₆) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱB : max (max (4 * (L : ℝ)) (rP * L + 4))
      (max (1 + (Fintype.card ι + 2) * Real.log L / μ₃)
        (1 + 8 * Fintype.card ι * Real.log L / r)) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1' : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱA
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱA
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱA
  have hϱL : 4 * (L : ℝ) ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱB
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱB
  have hϱθ : 1 + (Fintype.card ι + 2) * Real.log L / μ₃ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱB
  have hϱc : 1 + 8 * Fintype.card ι * Real.log L / r ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱB
  have hNν1 : ν₁ ≤ N := (le_max_left _ _).trans hNν
  have hNν3 : ν₃ ≤ N := (le_max_right _ _).trans hNν
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱL, hL3]
  have hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) + r ≤ μ₃ := by
    have h1 : (Fintype.card ι + 2) * Real.log L ≤ (ϱ - 1) * μ₃ :=
      (div_le_iff₀ hμ₃).1 (by linarith only [hϱθ])
    have h2 : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ₃ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ1])]
      linarith only [h1]
    linarith only [h2, hr3]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 / 2 * (ϱ - 1) := by
    have h1 : 8 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * r :=
      (div_le_iff₀ hr).1 (by linarith only [hϱc])
    linarith only [h1]
  have hsep6 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₆ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ6 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have hV := H3 N K hN hN2 hNν3 k Ω o hkK hgeom ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT hQT
  have h1 := fun z μ' ↦ (H1 N K hN hN2 hNν1 k Ω o hkK hgeom h4L ho ho' ϱ hϱ1' hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁1 (sq_nonneg _))) Q hQ c hc
    J hJ M₀ hM z μ').1
  rw [← hT] at h1
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (x, ν))
  have hu : ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι), ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (T⁻¹ *ᵥ J) 0)
        (z, μ')‖ ≤ C₁ * M₀ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c)) := fun z μ' ↦
    (h1 z μ').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hr1 (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
      (mul_nonneg (mul_nonneg hC₁ hM0) (sq_nonneg _)))
  have hS2 : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱL, hL3, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  have e0 := torusHessianMatrixOn_sub_add_eq_submatrix_univ b τ htr hb hgeom F U ha.le hγ hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q hQ QT hQT 0
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)))
  have hTJ : T *ᵥ (T⁻¹ *ᵥ J) = J := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT4),
      one_mulVec]
  simp only [sub_zero] at e0
  rw [e0, ← hId, Matrix.submatrix_submatrix] at hT
  subst hT
  have hMk : ∀ c' x' : ι → ZMod (towerSize L N K), ‖gaugeAverageKernel L N K F k Ω U c' x'
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)‖ ≤ 1 :=
    fun c' x' ↦ norm_gaugeAverageKernel_le_one F k Ω U c' x' _
  have hE := fun (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x' : (ι → ZMod (towerSize L N K)) × ι) ↦
    norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup b τ htr hb U L k Ω hS2
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
      (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hgeom.one_le
      hgeom.nested hsep hϱL (le_refl (2 : ℝ)) hU w x'
  rw [← heEdef] at hE
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have key := norm_euclideanField_oneFormLaplacian_extend_le_of_rowCell hgeom hϱL hsep (𝒰 U) hS2
    hMk ha.le hv hV heE hE hr hθ hcond hK₁def.ge hJ hM hTJ (mul_nonneg hC₁ hM0) hu x ν
  have key2 := norm_euclideanField_laplacian_le_of_oneFormLaplacian_le hgeom hadj hκ₀ hUall hr.le
    (mul_nonneg hC₁ hM0) hu x ν key
  rw [hCdef]
  exact ⟨key2.1.trans_eq (by ring), key2.2.trans_eq (by ring)⟩

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396), with the readings of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`.

**The fourth inequality of (3.42) for the Green function of the `1`-forms of `Ω₀`** (p. 397,
`|(Δ_U G λ)(x)| ≤ B₀ e^{-δ₀ d(y, y')} |λ|` with no scale factor, Theorem 3.3, p. 399, for
`G = T⁻¹`, `T = (H_P + D R Dᴴ + Qᴴ W Q)↾S` the operator of (3.27) at the Hessian of the action of
the plaquettes of `S`, named by an equation): there are `C ≥ 0`, `μ > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`,
bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such that for `J` on the bonds of
`S` based in the cell of a corner `c`, with colour vectors of norm at most `M₀`, the extension `û`
of `G J` by `0` has `‖(Δ₁(U) û)(x, ν)‖ ≤ C M₀ e^{-μ D(r(x), c)}` (`Δ₁ = ½ Cᴴ C + D Dᴴ` on the
`1`-forms) and `‖(Δ_U û_ν)(x)‖ ≤ C M₀ e^{-μ D(r(x), c)}` (`Δ_U = Dᴴ D` on each component). -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)) ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)) := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨B₄, t₄, -, -, ϱ₄, ε₄, ν₄, hε₄, H4⟩ :=
    exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨C, μ, hC, hμ, max ϱ₀ ϱ₄, min ε₁ ε₄, max ν₀ ν₄, lt_min hε₁ hε₄,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ T hT ↦ ?_⟩
  have hT4 := (H4 N K hN hN2 ((le_max_right _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_right _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Q hQ
    T hT).1
  exact H N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_left _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Q hQ
    T hT hT4

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which the fourth inequality of
(3.42) holds**: with the constants `C`, `μ` of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le`,
for every half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`, `N ≥ n_v`, at the geometry of
depth `1` of the block of the origin, the box `S` of half-width `r` and the background `W = -1` on
the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `S ≠ univ`, a plaquette has holonomy `-1`,
the plaquettes of `S` have holonomy `1`, and the two Laplacian bounds hold.
Exercises: (i) the hypotheses of the theorem jointly, at the print's averages; (iii) the holonomy
`-1` outside `S`, stated here. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N →
      2 * r + 3 * L ≤ L * N →
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      let S : Finset (ι → ZMod (towerSize L N 1)) :=
        univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L
      let x₀ : ι → ZMod (towerSize L N 1) :=
        Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1))
      let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A := fun l ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
      let P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :=
        univ.filter fun p ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      S ≠ univ ∧ (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧
      (∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1) ∧
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (𝒰 W)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (𝒰 W)
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) →
      ∀ c : ι → ZMod (towerSize L N 1), layerCorner L 1 Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W)) +
          torusDiffMatrix (𝒰 W) * (torusDiffMatrix (𝒰 W))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
          (layerCorner L 1 Ω x) c)) ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 W))ᴴ * torusDiffMatrix (𝒰 W)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤
        C * M₀ * Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
          (layerCorner L 1 Ω x) c)) := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, nv, hε₁, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨C, μ, hC, hμ, ⌈ϱ₀⌉₊ + 1, nv, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    isMultiscaleGeometry_blockOfOrigin (by omega) (by change L ∣ L * N; exact dvd_mul_right L N)
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀ : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    change (Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) :
      ι → ZMod (towerSize L N 1)) μ₀ + 1 = _
    rw [Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr0 : ϱ₀ < r := lt_of_le_of_lt (Nat.le_ceil ϱ₀)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) := fun x hx y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
    rw [torusDist_eq_dist] at h
    exact hr0.trans h
  have hP1 : ∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1 := fun p hp ↦
    plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hp).2 l hl)
  have hplaq : ∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _)
    (by simp)
  exact ⟨hSne, hplaq, hP1, H N 1 hN hN2 hNν 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
    contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q hQ⟩

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_hyperplane
