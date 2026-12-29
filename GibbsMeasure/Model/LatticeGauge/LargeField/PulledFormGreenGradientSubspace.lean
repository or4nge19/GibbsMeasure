/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledFormGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPropagatorColour
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreenGradientColour

/-!
# The covariant gradient of the constrained Green operator of the pulled form on a colour subspace

In the situation of `PulledFormGreenSubspace`, the covariant gradient of
`((1 - H_π Q) T_π⁻¹ - P Pᴴ) f` for a `1`-form `f` on the bonds of one cell, at a real subspace `𝔤`
of the self-adjoint elements which is invariant under the conjugations, for every `L ≥ 2`.

* `exists_norm_grad_wardSource_le_subrepresentation`: the source of the Ward equation of
  `MultiscalePulledGreenGradientColour`, with its covariant gradient;
* `exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation`: the covariant
  gradient of the constrained Green operator.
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
/-- **The source of the Ward equation for the gradient, for a `1`-form on one cell, on a colour
subspace, every `L ≥ 2`**: in the situation of `exists_norm_wardSource_le_subrepresentation` let
`G̃` be the constrained Green operator of the background Hessian on `𝔤`-valued fields, `P = D G' R`,
`𝒲 = H P` and `s = Pᴴ f`. Let `f` be a `1`-form with `‖f‖ ≤ m` which vanishes off the bonds based in
the cell of the corner `c₀`, and `E = e^{-δ D(·, c₀)}`. The covariant gradient of `G̃ f` is at
most `C m ℓ E`, those of `P s` and `G̃ 𝒲 s` are together at most `(C + C₁ ε_J) m ℓ E`, and the field
`𝒲ᴴ (P s - G̃ 𝒲 s - G̃ f)` is at most `C₂ ε_J m ℓ E`, its covariant gradient at most `C₂ ε_J m E`.
-/
theorem exists_norm_grad_wardSource_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ C C₁ C₂ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < εs ∧ 0 < εJs ∧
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
    let D := torusDiffMatrix (fun l ↦ ρ𝔤 (W l))
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    let Gt := (1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹
    let r := fun (v : (ι → ZMod (towerSize L N K)) × κ → ℂ)
      (w : (ι → ZMod (towerSize L N K)) × κ) ↦ (R *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩
    let G := fun (g : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (l : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ g j.1)
          ⟨l, Or.inl (mem_univ _)⟩
    ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m : ℝ), 0 ≤ m →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ m) →
    let s := r (G' *ᵥ (Dᴴ *ᵥ f))
    ∀ x : ι → ZMod (towerSize L N K),
      (∀ ν μ' : ι,
        ‖euclideanField (D *ᵥ fun z ↦ G f ((z.1, ν), z.2)) (x, μ')‖ ≤
          C * m * layerScale L k Ω x *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
        ‖euclideanField (D *ᵥ fun z ↦ (D *ᵥ (G' *ᵥ r s)) ((z.1, ν), z.2)) (x, μ')‖ +
          ‖euclideanField (D *ᵥ fun z ↦ G ((H * D) *ᵥ (G' *ᵥ r s)) ((z.1, ν), z.2)) (x, μ')‖ ≤
            (C + C₁ * εJ) * m * layerScale L k Ω x *
              Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ‖euclideanField (r (G' *ᵥ ((H * D)ᴴ *ᵥ
          (D *ᵥ (G' *ᵥ r s) - G ((H * D) *ᵥ (G' *ᵥ r s)) - G f)))) x‖ ≤
        C₂ * εJ * m * layerScale L k Ω x ^ (1 : ℤ) *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ' : ι, ‖euclideanField (D *ᵥ r (G' *ᵥ ((H * D)ᴴ *ᵥ
          (D *ᵥ (G' *ᵥ r s) - G ((H * D) *ᵥ (G' *ᵥ r s)) - G f)))) (x, μ')‖ ≤
        C₂ * εJ * m * layerScale L k Ω x ^ ((1 : ℤ) - 1) *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 0, 1, 1, 0, 0, one_pos, le_rfl, le_rfl, le_rfl, one_pos, one_pos,
      fun N K _ k Ω _ _ _ ϱ _ _ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D G' R T Q₁ Gt r G c₀ _ f m _ _ _ s x
    exact ⟨fun ν μ' ↦ ⟨(norm_of_subsingleton _).trans_le (by simp),
      (congrArg₂ (· + ·) (norm_of_subsingleton _) (norm_of_subsingleton _)).trans_le (by simp)⟩,
      (norm_of_subsingleton _).trans_le (by simp),
      fun μ' ↦ (norm_of_subsingleton _).trans_le (by simp)⟩
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hτs (x : A) : τᵣ (star x) = τᵣ x :=
    (congrArg Complex.re (map_star_of_forall_mul_star_nonneg τ
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x)).trans (Complex.conj_re _)
  have hCρ : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := fun u : unitary A ↦
    Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)
  obtain ⟨μ₂, hμ₂, HG⟩ := exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation
    (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨CH, lamH, εH, ϱH, νH, hCH, hlamH, hεH, HH⟩ :=
    exists_norm_conjTranspose_inv_landau_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 proj
      hproj hL ha 2
  obtain ⟨CP, lamP, ϱL, εL, νL, hCP, hlamP, hεL, HL⟩ :=
    exists_norm_landauPropagator_zpow_le_contourFrame (ι := ι) ρ𝔤 hCρ hρ hL ha 0
  obtain ⟨CJ, hCJ, HJ⟩ :=
    exists_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le_subrepresentation (ι := ι) b hτ hb
      h𝔤 hτ0 hτs proj hproj
  obtain ⟨CD, hCD, HD⟩ := exists_norm_plaquetteDivergence_le_of_current_subrepresentation (ι := ι)
    b hτ hb h𝔤 hτ0 proj hproj
  have hKd : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εa, εJa, hεa, hεJa, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCD hKd hεL
  obtain ⟨μ, hμ, hμμ₂, hμH, hμP⟩ :
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ₂ ∧ μ ≤ 256 * lamH ∧ μ ≤ 256 * lamP :=
    ⟨min μ₂ (min (256 * lamH) (256 * lamP)), lt_min hμ₂ (lt_min (by positivity) (by positivity)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨CG, ε₂, ϱ₂, ν₂, hCG, hε₂, HG⟩ := HG μ hμ hμμ₂
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = μ / 8 / 32 := ⟨_, rfl⟩
  have hlam1 : 0 < lam := by rw [hlam]; positivity
  have hlam0 : 0 ≤ lam := hlam1.le
  have hlH : lam ≤ lamH := by rw [hlam]; linarith
  have hlP : lam ≤ lamP := by rw [hlam]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (lam * Fintype.card ι) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  -- the constants of `K` and of `𝒲`
  obtain ⟨cK, hcK⟩ : ∃ cK : ℝ, cK = CG * E * E := ⟨_, rfl⟩
  have hcK0 : 0 ≤ cK := by rw [hcK]; positivity
  obtain ⟨cW, hcW⟩ : ∃ cW : ℝ, cW = 2 * (Fintype.card κ : ℝ) ^ 2 * (CJ * (L : ℝ) ^ 2) * L *
      Real.exp (Real.log L + lam) := ⟨_, rfl⟩
  have hcW0 : 0 ≤ cW := by rw [hcW]; positivity
  obtain ⟨cS, hcS⟩ : ∃ cS : ℝ, cS = CP + cK * (cW * CP) + cK := ⟨_, rfl⟩
  have hcS0 : 0 ≤ cS := by rw [hcS]; positivity
  refine ⟨lam, E * (cK + CP), E * (cK * (cW * CP)), E * (CH * cS), min ε₂ (min εH εa), min εJa 1,
    max ϱ₂ (max ϱH (max ϱL (4 * L))), max ν₂ (max νH νL), hlam1, by positivity, by positivity,
    by positivity, lt_min hε₂ (lt_min hεH hεa), lt_min hεJa one_pos,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε hεJs
  obtain ⟨hϱ₂, hϱH, hϱL, hϱ4⟩ := hϱ
  have hL0 : 0 < L := by omega
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ (z) := layerScale_pos (k := k) (Ω := Ω) hL0 z
  have hG := (HG N K k Ω hgeom hkK hN.1 ϱ hϱ₂ hsep W ε hε0 hε.1 hW Q hQ).2.2 0 (by decide)
  have hX : 0 ≤ CD * (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) := by
    positivity
  have hdiv := HD hgeom.one_le hgeom.nested hsep (by linarith) W hε0 hW hJ
  intro Q' H D G' R T Q₁ Gt r G c₀ hc₀ f m hm hfc hfm s
  rw [← hlam] at hG
  -- `K = G̃` on `1`-forms of weight zero, read at the sites
  have hKb : ∀ (g : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField g l‖ ≤
        B * layerScale L k Ω l.1 ^ (0 : ℤ) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (G g) (x, ν)‖ ≤ cK * B * layerScale L k Ω x ^ ((0 : ℤ) + 2) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
        ∀ μ' : ι, ‖euclideanField (D *ᵥ fun z ↦ G g ((z.1, ν), z.2)) (x, μ')‖ ≤
            cK * B * layerScale L k Ω x ^ ((0 : ℤ) + 1) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro g B hB hg x ν
    have h := hG c₀ (fun j ↦ g j.1) (B * E) lam le_rfl (fun z ν₂ ↦ (hg (z, ν₂)).trans (by
      calc _ ≤ B * layerScale L k Ω z ^ (0 : ℤ) *
            (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c₀))) := by
            rw [hE]
            exact mul_le_mul_of_nonneg_left
              (exp_neg_mul_layerDist_le_mul_layerCorner hgeom hlam0 z c₀)
              (mul_nonneg hB (zpow_nonneg (hℓ z).le _))
        _ = _ := by ring)) x ν _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hdown : ∀ p : ℤ, CG * (L : ℝ) ^ (0 : ℤ).natAbs * (B * E) * layerScale L k Ω x ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c₀)) ≤
          cK * B * layerScale L k Ω x ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun p ↦ by
      calc _ ≤ CG * (L : ℝ) ^ (0 : ℤ).natAbs * (B * E) * layerScale L k Ω x ^ p *
            (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
            rw [hE]
            exact mul_le_mul_of_nonneg_left
              (exp_neg_mul_layerDist_layerCorner_le hgeom hlam0 le_rfl x c₀)
              (mul_nonneg (by positivity) (zpow_nonneg (hℓ x).le _))
        _ = _ := by rw [hcK, Int.natAbs_zero, pow_zero]; ring
    exact And.intro (h.1.trans (hdown _)) fun μ' ↦ (h.2 μ').trans (hdown _)
  -- the source
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = m * E := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hMd]; positivity
  have hf : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField f l‖ ≤
      M * layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := fun l ↦ by
    refine (norm_euclideanField_le_zpow_zero_of_cell (lam := lam) hL0 c₀ f hm hfc hfm l.1 l.2).trans
      ((mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hlam0 le_rfl l.1 c₀)
        (mul_nonneg hm (zpow_nonneg (hℓ l.1).le _))).trans_eq ?_)
    rw [hMd, hE]
    ring
  have hP := HL N K k Ω hgeom hkK hN.2.2 (fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱL (by positivity)).trans_lt (hsep j hj hjk x hx y hy)) W _
    (add_nonneg hε0 hX) (HS ε εJ hε0 hε.2.2 hεJ hεJs.1)
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hX) (sq_nonneg _)))
    (fun l ↦ (hdiv l).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hε0)
      (pow_nonneg (hℓ _).le 3))) lam hlam0 hlP c₀ f M hM hf
  -- `𝒲` on the source
  have hWs : ∀ v : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      (∀ y, ‖euclideanField v y‖ ≤ CP * M * layerScale L k Ω y ^ ((0 : ℤ) + 3) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField ((H * D) *ᵥ v) l‖ ≤
          cW * εJ * (CP * M) * layerScale L k Ω l.1 ^ (0 : ℤ) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := by
    intro v hv l
    have h := norm_euclideanField_mulVec_le_of_entry_adjacent hgeom (by linarith : 1 < ϱ) hsep
      (H * D) (by positivity : 0 ≤ CJ * (L : ℝ) ^ 2 * εJ)
      (HJ hgeom (by linarith) hsep hεJ W hJ) (0 + 3) hlam0 c₀ v (by positivity) hv l.1 l.2
    have h2 : Real.exp (((0 : ℤ) + 3 - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) ≤
        Real.exp (Real.log L + lam) := by
      have h3 : Real.log L / (ϱ - 1) ≤ Real.log L :=
        div_le_self hlog (by linarith)
      rw [show ((0 : ℤ) + 3 - 2).natAbs = 1 from rfl, Nat.cast_one, one_mul]
      gcongr
    refine h.trans ?_
    rw [show (0 : ℤ) + 3 - 3 = 0 from rfl]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (zpow_nonneg (hℓ l.1).le _)) (Real.exp_pos _).le
    calc _ ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * (CJ * (L : ℝ) ^ 2 * εJ) *
          (L : ℝ) ^ ((0 : ℤ) + 3 - 2).natAbs * Real.exp (Real.log L + lam) * (CP * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
            (by positivity)
      _ = _ := by rw [hcW, show ((0 : ℤ) + 3 - 2).natAbs = 1 from rfl, pow_one]; ring
  have hKs := hKb _ (cW * εJ * (CP * M)) (by positivity) (hWs _ fun y ↦ (hP y).2.1)
  have hKf := hKb f M hM hf
  -- the source of the equation of `u - Pᴴ f` has a bounded gradient
  have hsrc := HH N K k Ω hgeom hkK hN.2.1 ϱ hϱH hsep W ε hε0 hε.2.1 hW εJ hεJ hJ lam hlam0
    hlH c₀ (D *ᵥ (G' *ᵥ r s) - G ((H * D) *ᵥ (G' *ᵥ r s)) - G f) (cS * M) (by positivity)
    fun l ↦ by
      have h1 := ((hP l.1).2.2 l.2).1
      have h2 := (hKs l.1 l.2).1
      have h3 := (hKf l.1 l.2).1
      rw [euclideanField_sub, euclideanField_sub]
      refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
        h3)).trans ?_
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (zpow_nonneg (hℓ l.1).le _)) (Real.exp_pos _).le
      have h4 : cK * (cW * εJ * (CP * M)) ≤ cK * (cW * 1 * (CP * M)) := by
        gcongr
        exact hεJs.2
      rw [hcS]
      linarith
  have hx := hℓ
  refine fun x ↦ ⟨fun ν μ' ↦ ⟨((hKf x ν).2 μ').trans ?_,
    (add_le_add (((hP x).2.2 ν).2 μ') ((hKs x ν).2 μ')).trans ?_⟩, (hsrc x).1.trans_eq ?_,
    fun μ' ↦ ((hsrc x).2 μ').trans_eq ?_⟩
  · rw [zero_add, zpow_one]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hx x).le) (Real.exp_pos _).le
    rw [hMd]
    linarith [mul_nonneg hCP (mul_nonneg hm hE0)]
  · rw [zero_add, zpow_one, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hx x).le) (Real.exp_pos _).le
    rw [hMd]
    linarith [mul_nonneg hcK0 (mul_nonneg hm hE0)]
  · rw [show (2 : ℤ) - 1 = 1 from rfl, hMd]
    ring
  · rw [show (2 : ℤ) - 2 = 1 - 1 from rfl, hMd]
    ring

open scoped Matrix.Norms.L2Operator in
/-- **The covariant gradient of the constrained Green operator of the pulled form on a colour
subspace, every `L ≥ 2`**: under the hypotheses of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation` on the background, with a
rate `δ` and constants bound before the volume, the depth, the geometry and the background, a
`1`-form `f` with `‖f‖ ≤ m` which vanishes off the bonds based in the cell of the corner `c₀`
satisfies
`‖D_{μ'} ((((1 - H_π Q) T_π⁻¹ - P Pᴴ) f)(·, ν))(x)‖ ≤ (C₀ + C₁ ε_J) m ℓ(x) e^{-δ D(x, c₀)}`,
`D` the covariant differences at the colour of `𝔤`. No difference of `f` is read: this is the
gradient entry of (3.42) for the operator of `PulledFormGreenNormSubspace`. -/
theorem exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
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
    ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m : ℝ), 0 ≤ m →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ m) →
    ∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ fun z ↦
        (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f) ((z.1, ν), z.2)) (x, μ')‖ ≤
        (C₀ + C₁ * εJ) * m * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 1, 1, 0, 0, one_pos, le_rfl, le_rfl, one_pos, one_pos,
      fun N K _ k Ω _ _ _ ϱ _ _ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D R P S Tπ c₀ _ f m _ _ _ x ν μ'
    exact (norm_of_subsingleton _).trans_le (by simp)
  obtain ⟨εP, ϱP, νP, hεP, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨δ, C, C₁, C₂, ε₁, εJ₁, ϱ₁, ν₁, hδ, hC, hC₁, hC₂, hε₁, hεJ₁, HS⟩ :=
    exists_norm_grad_wardSource_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 proj hproj hL ha
  obtain ⟨μ₂, hμ₂, HW⟩ := exists_norm_wardCorrection_zpow_le_subrepresentation (ι := ι) b τ htr hb
    h𝔤 hτ0 proj hproj hL ha (p := 1) (by decide)
  -- a common rate
  obtain ⟨μ, hμ, hμμ₂, hμδ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ₂ ∧ μ / 8 / 32 ≤ δ :=
    ⟨min μ₂ (256 * δ), lt_min hμ₂ (by positivity), min_le_left _ _, by
      linarith [min_le_right μ₂ (256 * δ)]⟩
  obtain ⟨Cw, εw, εJw, ϱw, νw, hCw, hεw, hεJw, HW⟩ := HW μ hμ hμμ₂
  refine ⟨μ / 8 / 32, 2 * C, C₁ + Cw * C₂, min εP (min ε₁ εw), min εJ₁ εJw, max ϱP (max ϱ₁ ϱw),
    max νP (max ν₁ νw), by positivity, by positivity, by positivity, lt_min hεP (lt_min hε₁ hεw),
    lt_min hεJ₁ hεJw, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε hεJs
  obtain ⟨hB, hK, hQD, hpos⟩ := HP N K k Ω hgeom hkK hN.1 ϱ hϱ.1 hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε.1 (sq_nonneg _))) Q hQ
  obtain ⟨hT, hS⟩ := hpos _ rfl
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  intro Q' H D R P S Tπ c₀ hc₀ f m hm hfc hfm x ν μ'
  have hsrc := HS N K k Ω hgeom hkK hN.2.1 ϱ hϱ.2.1 hsep W ε hε0 hε.2.1 hW εJ hεJ hεJs.1 hJ Q hQ c₀
    hc₀ f m hm hfc hfm
  have hℓ := fun y ↦ (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y).le
  have hw : ∀ (B r : ℝ) (y : ι → ZMod (towerSize L N K)), 0 ≤ B →
      r ≤ B * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c₀)) →
        r ≤ B * Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun B r y hB h ↦
    h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hμδ (layerDist_nonneg (Nat.cast_nonneg L) y c₀)))) hB)
  have hward := HW N K k Ω hgeom hkK hN.2.2 ϱ hϱ.2.2 hsep W ε hε0 hε.2.2 hW εJ hεJ hεJs.2 hJ Q hQ c₀
    _ (C₂ * εJ * m) (by positivity) fun y ↦
      hw _ _ y (mul_nonneg (by positivity) (zpow_nonneg (hℓ y) _)) (hsrc y).2.1
  refine (norm_grad_pullbackGauge_constrainedGreen_mulVec_le hgeom hsupp hB hK hQD hT hS
    (isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W) f
    (B₀ := fun x ↦ C * m * layerScale L k Ω x *
      Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    (B₁ := fun x ↦ (C + C₁ * εJ) * m * layerScale L k Ω x *
      Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    (fun x ν μ' ↦ hw _ _ x (mul_nonneg (by positivity) (hℓ x)) ((hsrc x).1 ν μ').1)
    (fun x ν μ' ↦ hw _ _ x (mul_nonneg (by positivity) (hℓ x)) ((hsrc x).1 ν μ').2)
    (fun w hw' ↦ (hward w hw').2 fun y ξ ↦
      hw _ _ y (mul_nonneg (by positivity) (zpow_nonneg (hℓ y) _)) ((hsrc y).2.2 ξ))
    x ν μ').trans_eq ?_
  simp only [zpow_one]
  ring

end LatticeGauge.Multiscale
