/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacianGlobal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenBoundClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenEndpointClass

/-!
# The Laplacian of the Green function of the `1`-forms of a domain, for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 4 (p. 397), and (3.47), entry 4 in its `Δ_U` form
(p. 398), for `G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only (p. 396), for every
matrix of averages of the `1`-forms in `IsLevelBondRowsOn S` in place of the print's averages.

* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit_of_isLevelBondRowsOn`:
  the bounds for an invertible operator;
* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`: (3.42),
  fourth inequality;
* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn`:
  (3.47), fourth inequality, for `|γ| ≤ γ₁`.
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

**`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit` for rows in the
class**: its conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀` (the premise `IsUnit T`
named, discharged by `exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`). -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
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
  obtain ⟨C₁, μ₁, hC₁, hμ₁, ϱ₁, ε₁', q₀, ν₁, hε₁', hq₀, H1⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr
      hb (ι := ι) (κ := κ) hL ha R hKQ
  obtain ⟨v, μ₃, ϱ₃, ε₃, ν₃, hv, hμ₃, hε₃, H3⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha (max R (Fintype.card ι + 1)) q₀
      (le_max_of_le_left hKQ : (0 : ℝ) ≤ max KQ 1)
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
    ε₁, q₀, max ν₁ ν₃, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q hqQ
      hQc T hT hT4 c hc J hJ M₀ hM x ν ↦ ?_⟩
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
      QT = Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p := ⟨_, rfl⟩
  have h₀ := hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)
  have hV := H3 N K hNν3 k Ω o hkK hgeom ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT
    (block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read)
    (exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1)) h₀.near)
    (norm_block_le_of_eq_dite o _ Q QT hQT h₀.entry)
  have h1 := fun z μ' ↦ (H1 N K hN hN2 hNν1 k Ω o hkK hgeom h4L ho ho' ϱ hϱ1' hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁1 (sq_nonneg _))) Q q hqQ
    hQc c hc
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
  have e0 := torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le hγ
    hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q o QT hQT 0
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
(1985), 389, p. 396).

**The fourth inequality of (3.42) for the Green function of the `1`-forms of `Ω₀`, for rows in the
class**: the conclusion of `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le` for every
`Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge functions, the radius `R`, the
block constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen after `R` and `K_Q`. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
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
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit_of_isLevelBondRowsOn b τ
      htr hb (ι := ι) (κ := κ) hL ha R hKQ
  obtain ⟨B₄, t₄, -, -, ϱ₄, ε₄, q₄, ν₄, hε₄, hq₄, H4⟩ :=
    exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  refine ⟨C, μ, hC, hμ, max ϱ₀ ϱ₄, min ε₁ ε₄, min q₀ q₄, max ν₀ ν₄, lt_min hε₁ hε₄,
    lt_min hq₀ hq₄, fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU
      Q q hqQ hQc T hT ↦ ?_⟩
  have hT4 := (H4 N K hN hN2 ((le_max_right _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_right _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Q q
    KQ (hqQ.trans (min_le_right _ _)) hQc T hT).1
  exact H N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_left _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Q q
    (hqQ.trans (min_le_left _ _)) hQc T hT hT4

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The fourth inequality of (3.47) for the Green function of the `1`-forms of `Ω₀`, for rows in the
class and `γ` in a compact set**: the conclusion of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow` for every `Q` in
`IsLevelBondRowsOn S` at the print's averages of the gauge functions, the radius `R`, the block
constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen after `R`, `K_Q` and `γ₁`. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) (γ₁ : ℝ) :
    ∃ B₀ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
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
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L k Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤ B₀ * F₀ * layerScale L k Ω x ^ γ ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤ B₀ * F₀ * layerScale L k Ω x ^ γ := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr hb
      (ι := ι) (κ := κ) hL ha R hKQ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 2 / 2)
  have hc₀ : (0 : ℝ) < 1 + |γ₁| := by positivity
  refine ⟨C * (Real.exp (μ * Fintype.card ι) * Real.exp (μ * Fintype.card ι) *
      (L : ℝ) ^ (0 + 0) * (Real.exp (μ / 2 / 2 * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (μ / 2 / 2)) * Fintype.card ι) *
      Real.exp (2 * ((1 + |γ₁|) * Real.log L)),
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / μ), ε₁, q₀, ν₀,
    by positivity, hε₁, hq₀, fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS
      hsepS hU Q q hqQ hQc T hT γ hγ J F₀ hF₀ hJ x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / μ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱm : 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hϱμ0 : 0 ≤ (ϱ - 1) * μ := mul_nonneg (by linarith only [hϱ2]) hμ.le
  have hγl : 0 ≤ |γ₁| * Real.log L := mul_nonneg (abs_nonneg _) hlog
  have hθ : (1 + |γ₁|) * (Real.log L / (ϱ - 1)) + 0 ≤ μ / 2 := by
    rw [add_zero, ← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ2])]
    linarith only [hϱm, hdlog, hlog, hγl, hϱμ0]
  have hq : ((0 + 0 : ℕ) : ℝ) * Real.log L ≤ μ / 2 / 2 * (ϱ - 1) := by
    rw [show ((0 + 0 : ℕ) : ℝ) = 0 by norm_num, zero_mul]
    linarith only [hϱμ0]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ μ / 2 / 2 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog, hγl]
  have hγ₀ : |((0 : ℕ) : ℝ) + γ| ≤ 1 + |γ₁| := by
    rw [Nat.cast_zero, zero_add]
    exact (hγ.trans (le_abs_self γ₁)).trans (by linarith only [abs_nonneg γ₁])
  obtain ⟨V, hV⟩ : ∃ V : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      V = Function.ExtendByZero.linearMap ℂ ℂ
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) ∘ₗ
        T⁻¹.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    ⟨_, rfl⟩
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      T₄ = euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ).mulVecLin ∘ₗ V := ⟨_, rfl⟩
  obtain ⟨T₅, hT₅⟩ : ∃ T₅ : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      T₅ = LinearMap.pi fun z : (ι → ZMod (towerSize L N K)) × ι ↦
        LinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod (towerSize L N K) ↦
          EuclideanSpace ℂ κ) z.1 ∘ₗ
        euclideanFieldLinearMap (ι → ZMod (towerSize L N K)) κ ∘ₗ
        ((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, z.2), s.2)) ∘ₗ
        V := ⟨_, rfl⟩
  have hVapp : ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      V f = Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (T⁻¹ *ᵥ fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) 0 := fun f ↦ by
    rw [hV]
    rfl
  have hT₄app : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), T₄ f z =
        euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ V f) z := fun f z ↦ by
    rw [hT₄]
    rfl
  have hT₅app : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), T₅ f z =
        euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ
          fun s ↦ V f ((s.1, z.2), s.2)) z.1 := fun f z ↦ by
    rw [hT₅]
    rfl
  have hpt : ∀ (f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) b,
      ‖Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) 0 b‖ ≤
          ‖f' ⟨b, Or.inl (mem_univ _)⟩‖ := by
    intro f' b
    by_cases hb : ∃ i : BondOn S κ, i.1 = b
    · obtain ⟨i, rfl⟩ := hb
      exact le_of_eq (congrArg norm (Subtype.val_injective.extend_apply _ _ i))
    · rw [Function.extend_apply' _ _ _ hb, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hcell : ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f' i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f' ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) →
      ∀ z, ‖T₄ f' z‖ ≤ C * layerScale L k Ω z.1 ^ 0 *
        Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M ∧
        ‖T₅ f' z‖ ≤ C * layerScale L k Ω z.1 ^ 0 *
        Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M := by
    intro c hc f' hf' M hM z
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS hU Q q hqQ
      hQc T hT c hc (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) (fun i hi ↦ hf' _ hi) M
      (fun q ↦ (norm_euclideanField_le_of_forall_norm_le (hpt f') q).trans (hM q)) z.1 z.2
    rw [hT₄app, hT₅app, hVapp, pow_zero]
    exact ⟨h.1.trans_eq (by ring), h.2.trans_eq (by ring)⟩
  obtain ⟨f, hfdef⟩ : ∃ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      f = fun i ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0 i.1 := ⟨_, rfl⟩
  have hfJ : (fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) = J :=
    funext fun i ↦ by
      rw [hfdef]
      exact Subtype.val_injective.extend_apply J 0 i
  have hf0 : ∀ (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        F₀ * layerScale L k Ω x' ^ γ * Real.exp (-(0 * (fun _ ↦ (0 : ℝ)) x')) :=
    fun x' ν' ↦ by
      rw [hfdef]
      exact (hJ x' ν').trans_eq (by simp)
  have hw0 : ∀ y y' : ι → ZMod (towerSize L N K), (fun _ ↦ (0 : ℝ)) y ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y y' + (fun _ ↦ (0 : ℝ)) y' :=
    fun y y' ↦ by
      simp only [add_zero]
      exact layerDist_nonneg (Nat.cast_nonneg L) y y'
  have h1 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T₄
    Prod.fst (p := 0) hC hμ (fun c hc f' hf' M hM z ↦ (hcell c hc f' hf' M hM z).1) hc₀ hγ₀
    le_rfl (fun _ ↦ 0) hw0 hθ hq hsum f hF₀ hf0 (x, ν)
  have h2 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T₅
    Prod.fst (p := 0) hC hμ (fun c hc f' hf' M hM z ↦ (hcell c hc f' hf' M hM z).2) hc₀ hγ₀
    le_rfl (fun _ ↦ 0) hw0 hθ hq hsum f hF₀ hf0 (x, ν)
  rw [hT₄app, hVapp, hfJ] at h1
  rw [hT₅app, hVapp, hfJ] at h2
  exact ⟨h1.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Nat.cast_zero,
      zero_add]), h2.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one,
      Nat.cast_zero, zero_add])⟩

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isUnit_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn

end LatticeGauge.Multiscale
