/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianDecayClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenSecondDifference

/-!
# The endpoint and second-difference bounds of the Green function of a domain for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.46), entries 2 to 6 (p. 398), for `G = (Δ_a↾Ω₀)⁻¹` under (3.35)
on the plaquettes of `Ω₀` only (p. 396), for every matrix of averages of the `1`-forms in
`IsLevelBondRowsOn S` in place of the print's averages.

* `exists_endpoints_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`: entries 2, 3 and 5;
* `exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`: entries 4 and 6.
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

**For rows in the class**:
`exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem`, its
conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, every `K_Q` and `|q| ≤ q₀`, the constants chosen after `R`. -/
theorem exists_endpoints_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ q KQ : ℝ, |q| ≤ q₀ →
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
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
        ‖star J ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ r, J r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) *
            (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (J₁ J₂ : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ), (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.1.1) →
        ‖star J₁ ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix (𝒰 U) r.2 (b.1.1, b.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J₂)))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, q₀, ν₃, hC₃, hε₃, hq₀, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows b τ htr hb (ι := ι)
      (κ := κ) hL ha (max R (Fintype.card ι + 1))
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      (max R (Fintype.card ι + 1)) q₀
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ (min ε₄ ε₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ (lt_min hε₄ hε₆)
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨t, ht0, ht1, htν, hbud⟩ :=
    exists_pos_combesThomas_rate_le (Fintype.card ι) L hC₃ hκ₀ hν hm₀
  obtain ⟨bt, hbt⟩ : ∃ bt : ℝ, bt = √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) +
      √(Fintype.card ι) * Real.exp 1 * t / √(C₃⁻¹) := ⟨_, rfl⟩
  have hbt0 : 0 ≤ bt := by
    rw [hbt]
    exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (Real.exp_pos _).le) ht0.le) (Real.sqrt_nonneg _))
  have hc₂ : 0 ≤ 2 * bt / √(C₃⁻¹) :=
    div_nonneg (mul_nonneg zero_le_two hbt0) (Real.sqrt_nonneg _)
  have hc₅ : 0 ≤ 2 * bt ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨2 * bt / √(C₃⁻¹) + 2 * bt ^ 2, t, add_nonneg hc₂ hc₅, ht0,
    max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)), ε₁, q₀, max ν₃ ν₄, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q KQ hqQ hQc
        T hT ↦ ?_⟩
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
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
  have hnearT := exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1))
    h₀.near
  have hreadT := block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read
  have h3 :=
    H3 N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS
        hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT q₀ (le_of_eq
        (abs_of_pos hq₀)) hnearT
  have hM :=
    H4 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hreadT hnearT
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
  have key := isUnit_det_and_endpoints_inv_submatrix_le_of_le h3 hC₃ hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hκ₀ hUall hν hM ht0.le ht1 htν hbud
    (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb U _) ha.le S
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  have e0 :=
    torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le hγ hK6.1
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
  simp only [sub_zero] at e0
  rw [e0, ← hId, Matrix.submatrix_submatrix] at hT
  subst hT
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 key.1, fun Z hZ D₀ f J hf hJ ↦ ?_,
    fun Z hZ D₀ g J hJ hg ↦ ?_, fun Z hZ D₀ J₁ J₂ hJ₂ hJ₁ ↦ ?_⟩
  · refine (key.2.1 Z hZ D₀ f J hf hJ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_right hc₅
  · refine (key.2.2.1 Z hZ D₀ g J hJ hg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_right hc₅
  · refine (key.2.2.2 Z hZ D₀ J₁ J₂ hJ₂ hJ₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity))
    rw [← hbt]
    exact le_add_of_nonneg_left hc₂

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**For rows in the class**:
`exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem`, its
conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, every `K_Q` and `|q| ≤ q₀`, the constants chosen after `R`. -/
theorem exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ q KQ : ℝ, |q| ≤ q₀ →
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
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.2.1) →
        ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
              (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ), (∀ i, g i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
              (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, q₀, ν₃, hC₃, hε₃, hq₀, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows b τ htr hb (ι := ι)
      (κ := κ) hL ha (max R (Fintype.card ι + 1))
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      (max R (Fintype.card ι + 1)) q₀
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ (min ε₄ ε₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ (lt_min hε₄ hε₆)
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨m₁, hm₁def⟩ : ∃ m₁ : ℝ, m₁ = 2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
      Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν :=
    ⟨_, rfl⟩
  have hm₁ : 0 ≤ m₁ := by
    rw [hm₁def]
    exact add_nonneg (mul_nonneg zero_le_two hm₀)
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _))
  have hcν : 0 ≤ (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν.le))
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨sB, hsBdef⟩ : ∃ sB : ℝ, sB = min (min (1 / 2) (ν / 2)) (C₃⁻¹ /
      (4 * (2 * Fintype.card ι * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * (κ₀ * 1) +
        (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
          (m₁ + C₃⁻¹)))) := ⟨_, rfl⟩
  have hsB : 0 < sB := by
    rw [hsBdef]
    exact conjugationBudget_rate_pos hd (sq_nonneg _) hκ₀ zero_le_one hcν hm₁ hC₃ hν
  have hX : 0 ≤ m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ :=
    add_nonneg hm₁ (mul_nonneg (by positivity) hκ₀)
  have hnn : 0 ≤ (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹))) :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg hX (inv_pos.2 hC₃).le))
      (mul_nonneg (mul_nonneg zero_le_two (by positivity))
        (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (inv_pos.2 hC₃).le)))
  obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : ℝ, A₂ = √((1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹)))) := ⟨_, rfl⟩
  have hA₂sq : A₂ ^ 2 = (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹))) := by rw [hA₂def, Real.sq_sqrt hnn]
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨√(2 * (1 + 4 * (sB / 2) / 2 * Fintype.card ι) * (3 * (1 +
        ((1 + 1 / 2 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₁ *
          (4 / 3 * L / C₃⁻¹)) ^ 2 +
        (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * (sB / 2)) ^ 2 * (L : ℝ) ^ 4) *
          (4 / 3 * L / C₃⁻¹) ^ 2)) +
      2 * (4 * (sB / 2) / 2 + (4 * (sB / 2) * L) ^ 2 * Fintype.card ι +
          (4 * (sB / 2) * κ₀ + κ₀ + κ₀ * Real.exp (2 * (sB / 2)) ^ 2) * (L : ℝ) ^ 2 *
            Fintype.card ι / 2) * A₂ ^ 2 +
      2 * ((κ₀ ^ 2 + 4 * (sB / 2) * κ₀ / 2) * Real.exp (2 * (sB / 2)) ^ 2 * (L : ℝ) ^ 8 *
        Fintype.card ι ^ 2) * (4 / 3 * L / C₃⁻¹) ^ 2), sB / 2, Real.sqrt_nonneg _, half_pos hsB,
    max (max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)))
      (max (4 * L) (max (1 + 4 * Fintype.card ι * Real.log L / ν) (1 + 2 * Real.log L / sB))),
    ε₁, q₀, max ν₃ ν₄, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q KQ hqQ hQc
        T hT ↦ ?_⟩
  have hϱA : max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱB : max (4 * (L : ℝ)) (max (1 + 4 * Fintype.card ι * Real.log L / ν)
      (1 + 2 * Real.log L / sB)) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱA
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱA
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱA
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱA
  have hϱL : 4 * (L : ℝ) ≤ ϱ := (le_max_left _ _).trans hϱB
  have hϱc : 1 + 4 * Fintype.card ι * Real.log L / ν ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱB
  have hϱs : 1 + 2 * Real.log L / sB ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱB
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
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
  have hnearT := exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1))
    h₀.near
  have hreadT := block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read
  have h3 :=
    H3 N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS
        hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT q₀ (le_of_eq
        (abs_of_pos hq₀)) hnearT
  have hM :=
    H4 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hreadT hnearT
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
  have e0 :=
    torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le hγ hK6.1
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
  simp only [sub_zero] at e0
  rw [e0, ← hId, Matrix.submatrix_submatrix] at hT
  subst hT
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hS2 : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱL, hL3, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hlog : 0 < Real.log L := Real.log_pos (by linarith only [hL3])
  have hcond := two_mul_mul_le_div_two_mul_sub_one_of_le hν hϱc
  obtain ⟨ht1, htν, hbud0⟩ := conjugationBudget_le_of_one_add_le (d := Fintype.card ι)
    (L₂ := (L : ℝ) ^ 2) (Cρ := κ₀) (εK := 1) (K₃ := C₃)
    (c := (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)))
    (m₁ := m₁) (ν := ν) (ε := 1) (e₀ := 0) (t₀ := sB / 2) (x := Real.log L) (ϱ := ϱ) hd
    (sq_nonneg _) hκ₀ hcν hm₁ hC₃ hν hlog
    zero_le_one le_rfl (inv_nonneg.2 hC₃.le) (half_pos hsB).le (hsBdef ▸ le_rfl) (hsBdef ▸ hϱs)
  have hbud : 2 * Fintype.card ι * Real.exp 1 * (sB / 2 + Real.log L / (ϱ - 1)) ^ 2 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (sB / 2 + Real.log L / (ϱ - 1)) +
      (sB / 2 + Real.log L / (ϱ - 1)) *
        (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₁ ≤
        C₃⁻¹ / 4 := by
    simpa only [mul_one, add_zero] using hbud0
  have hs0 : 0 ≤ sB / 2 + Real.log L / (ϱ - 1) :=
    add_nonneg (half_pos hsB).le (div_nonneg hlog.le (by linarith only [hϱ1]))
  have hC := targetSplit_constants_le_of_le (d := (Fintype.card ι : ℝ)) (L := (L : ℝ))
    (c := (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)))
    hX (inv_pos.2 hC₃) hcν hm₁ hs0 ht1
  have hA₂ := hC.1.trans hA₂sq.ge
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  exact isUnit_and_secondDiff_inv_submatrix_le_of_le h3 hC₃ hgeom hadj hκ₀ hUall hν hM hϱ1 hsep
    hS2 hϱL hcond hm₁def.ge (half_pos hsB).le ht1 htν hbud le_rfl hA₂ hC.2
    (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb U _) ha.le

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_endpoints_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

end LatticeGauge.Multiscale
