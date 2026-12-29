/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.WardCorrectionSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedMinimizerColour
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColour

/-!
# The constrained minimiser of the pulled form on a colour subspace

For a real subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, let
`H` be the Hessian of the plaquette action on `𝔤`-valued fields, `D`, `R`, `G'` the covariant
differences, the Landau projection and the scalar Green operator at the colour of `𝔤`, and `Q` the
averages of `𝔤`-valued fields. The pulled form is `T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q`,
`S = 1 - D G' R Dᴴ`. Every operator is compressed to `𝔤` before it is inverted.

* `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation`: at small
  plaquettes and a small current, the constrained minimiser of `T_π` and its covariant gradient
  decay exponentially from the coarse bond of the datum, for every `L ≥ 2`.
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
/-- **The constrained minimiser of the pulled form on a colour subspace, value and covariant
gradient, every `L ≥ 2`** (the operator `H` of T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420,
there with Dirichlet conditions, here on the torus). `𝔤` is a real subspace of the self-adjoint
elements invariant under the conjugations, `b` a basis of `𝔤` orthonormal for `re τ (x y)`, a form
which is definite on the self-adjoint elements, and `ρ` the colour of `𝔤`. There are a rate
`λ > 0`, `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth,
the geometry and the background, with the following property at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and current `Im D⋆ ∂W` composed with `proj` at most `ε_J ℓ⁻³`,
`ε_J ≤ ε_J*`. The map `proj` is any map with `re τ ([x, y] proj z) = re τ ([x, y] z)`, for instance
the identity.

Let `Q` be the matrix of the trace coordinates of the block-sum averages of `𝔤`-valued fields and
`T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q`, `S = 1 - D G' R Dᴴ`, with `H` the Hessian of the plaquette action
on `𝔤`-valued fields and `D`, `R`, `G'` at `ρ(W)`. Then `T_π` is positive definite, `Q T_π⁻¹ Qᴴ` is
invertible, and for a datum `g` living on one coarse bond `u` of scale `m = L^{j(u)}` and anchor
`a_u`, the field `v = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹ (m g)` satisfies
`‖v(x)‖ ≤ (C₀ + C₁ ε_J) m^{-d} e^{-λ D(x, a_u)} ‖g‖`, and its covariant gradient is at most
the same with the factor `ℓ(x)⁻¹`.

AGAINST THE PRINT (Theorem 3.12, p. 423, and (3.133), p. 422, there): of (3.133) the value and the
gradient are bounded, not the Hölder norm. The torus stands for the domain `Ω₀` with Dirichlet
conditions, the bounds of the plaquettes and of the current `current … proj` for (3.35), (3.36),
and the averages of `contourFamily` for those with one contour for each site. That `𝔤` is invariant
under all unitaries is more than its invariance under a gauge group with Lie algebra `𝔤`. The rows
of `Q` are the averages times `L^{d j}` (`levelBondAverageMatrix`); with this factor the datum `m g`
gives the factor `m^{-d}` of (3.133). -/
theorem exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ,
      0 < lam ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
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
    let S := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S +
      D * multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    Tπ.PosDef ∧ IsUnit (Q * Tπ⁻¹ * Qᴴ).det ∧
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
    let v := (constrainedMinimizer Tπ⁻¹ Q *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g
    ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField v (x, ν)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) * √(∑ r, ‖g r‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ
          fun s ↦ v ((s.1, ν), s.2)) (x, μ')‖ ≤
        (C₀ + C₁ * εJ) *
          ((layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) * √(∑ r, ‖g r‖ ^ 2) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 1, 1, 0, 0, one_pos, le_rfl, le_rfl, one_pos, one_pos,
      fun N K _ k Ω _ _ _ ϱ _ _ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D S Tπ
    exact ⟨⟨Subsingleton.elim _ _, fun x hx ↦ (hx (Subsingleton.elim _ _)).elim⟩,
      by rw [det_isEmpty]; exact isUnit_one,
      fun u g _ x ν ↦ ⟨(norm_of_subsingleton _).trans_le (by simp),
        fun μ' ↦ (norm_of_subsingleton _).trans_le (by simp)⟩⟩
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCρ : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := fun u : unitary A ↦
    Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
        4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH0 : 0 ≤ cH := by rw [hcH]; positivity
  have hR : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 * (Fintype.card ι + 1) * L by nlinarith)
  -- the density kernel, the invertible operators, the rows, the source and the Ward correction
  obtain ⟨q, μ₁, hq, hμ₁, HC⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows_contourFrame (ι := ι) ρ𝔤 hCρ hρ hL ha
      hcH0
  obtain ⟨εP, ϱP, νP, hεP, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨KQ, _, hKQ, -, HR⟩ :=
    exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b hτ hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q hq
  obtain ⟨C₂, lam₀, εs, ϱs, νs, hC₂, hlam₀, hεs, HS⟩ :=
    exists_norm_conjTranspose_inv_landau_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 proj
      hproj hL ha 0
  obtain ⟨μ₂, hμ₂, HW⟩ := exists_norm_wardCorrection_zpow_le_subrepresentation (ι := ι) b τ htr hb
    h𝔤 hτ0 proj hproj hL ha (p := -1) (by decide)
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = min (min μ₁ μ₂) (256 * lam₀) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμd]; exact lt_min (lt_min hμ₁ hμ₂) (by positivity)
  have hμμ₀ := hμd.le
  simp only [le_min_iff] at hμμ₀
  obtain ⟨⟨hμμ₁, hμμ₂⟩, hμl⟩ := hμμ₀
  obtain ⟨CM, ε₁, ϱ₁, νM, hCM, hε₁, HC⟩ := HC μ hμ hμμ₁ KQ hKQ
  obtain ⟨Cw, εw, εJw, ϱw, νw, hCw, hεw, hεJw, HW⟩ := HW μ hμ hμμ₂
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = μ / 8 / 32 := ⟨_, rfl⟩
  have hlamp : 0 < lam := by rw [hlam]; positivity
  have hlam0 := hlamp.le
  have hlamle : lam ≤ lam₀ := by rw [hlam]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (lam * Fintype.card ι) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨lam, CM * E, Cw * C₂ * (CM * E), min (min ε₁ εP) (min α₁ (min εs εw)), εJw,
    max (max ϱ₁ ϱP) (max (max ϱ₂ (4 * L)) (max ϱs ϱw)), max (max νM νP) (max ν₁ (max νs νw)),
    hlamp, by positivity, by positivity, lt_min (lt_min hε₁ hεP) (lt_min hα₁ (lt_min hεs hεw)),
    hεJw,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε
  obtain ⟨⟨hN₁, hNP⟩, hN₂, hNs, hNw⟩ := hN
  obtain ⟨⟨hϱ₁, hϱP⟩, ⟨hϱ₂, hϱ4⟩, hϱs, hϱw⟩ := hϱ
  obtain ⟨⟨hεε₁, hεεP⟩, hεα, hεεs, hεεw⟩ := hε
  have hL0 : 0 < L := by omega
  have hW' {α : ℝ} (hα : ε ≤ α) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  obtain ⟨hB, hK, hQD, hpos⟩ := HP N K k Ω hgeom hkK hNP ϱ hϱP hsep W (hW' hεεP) Q hQ
  obtain ⟨hT, hS⟩ := hpos _ rfl
  obtain ⟨h1, h2, h3, -⟩ := HR N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W (hW' hεα) Q hQ
  have hH := isHermitian_torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
  have hmin := HC N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hεε₁ hW Q h1
    (fun c ↦ (h2 c).imp' ρ𝔤 fun _ h ↦ h) h3
    (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l))))
    (hH.sub ((isHermitian_conjTranspose_mul_self _).smul
      (show IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) by
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]))) fun v x ↦
    (norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup L k Ω b h𝔤 τ
      htr hb W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hε0 hgeom.one_le
      hgeom.nested hsep hϱ4 hR hW v x).trans (le_of_eq (by rw [hcH]; ring))
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  intro Q' H D S Tπ
  have hπ := posDef_and_isUnit_pullbackGauge_add hgeom hsupp hB hK hQD hT hS
  refine ⟨hπ.1, hπ.2, ?_⟩
  intro u g hg v x ν
  replace hmin := hmin u g hg
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ι → ZMod (towerSize L N K), c₀ =
      if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2 else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
        (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(∑ r, ‖g r‖ ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [← hc₀, ← hM, ← hs]
  simp only [← hc₀, ← hM, ← hs] at hmin
  have hdown (z : ι → ZMod (towerSize L N K)) :
      Real.exp (-(μ / 8 / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c₀)) ≤
        E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
    rw [hE]
    exact exp_neg_mul_layerDist_layerCorner_le hgeom hlam0 (by rw [hlam]; linarith) z c₀
  -- the minimiser of `T`, value and gradient, with the decay read at the site
  have h₀ (x : ι → ZMod (towerSize L N K)) (ν : ι) := And.intro
    ((hmin x ν).1.trans (show _ ≤ CM * E * M * s *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) by
      calc _ ≤ CM * M * (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) * s := by
            gcongr
            exact hdown x
        _ = _ := by ring))
    fun μ' ↦ ((hmin x ν).2 μ').trans (show _ ≤ CM * E * M * s * (layerScale L k Ω x)⁻¹ *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x
      calc _ ≤ CM * ((layerScale L k Ω x)⁻¹ * M) *
            (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) * s := by
            gcongr
            exact hdown x
        _ = _ := by ring)
  have hsrc := HS N K k Ω hgeom hkK hNs ϱ hϱs hsep W ε hε0 hεεs hW εJ hεJ hJ lam hlam0 hlamle c₀ _
    (CM * E * M * s) (by positivity) fun l ↦ by
      rw [zpow_zero, mul_one]
      exact (h₀ l.1 l.2).1
  have hward := HW N K k Ω hgeom hkK hNw ϱ hϱw hsep W ε hε0 hεεw hW εJ hεJ hεJs hJ Q hQ c₀ _
    (C₂ * εJ * (CM * E * M * s)) (by positivity) (by rw [← hlam]; exact fun y ↦ (hsrc y).1)
  rw [← hlam] at hward
  have key := norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le hgeom hsupp hB hK hQD hT hS hH
    (fun r ↦ (L : ℝ) ^ (r.1.1.1.1 : ℕ)) g h₀
    (fun u hu x ν ↦ ⟨(hward u hu).1 x ν, (hward u hu).2 (fun y ↦ (hsrc y).2) x ν⟩) x ν
  refine ⟨key.1.trans (le_of_eq ?_), fun μ' ↦ (key.2 μ').trans (le_of_eq ?_)⟩
  · rw [show (-1 : ℤ) + 1 = 0 from rfl, zpow_zero]
    ring
  · rw [_root_.zpow_neg_one]
    ring

end LatticeGauge.Multiscale
