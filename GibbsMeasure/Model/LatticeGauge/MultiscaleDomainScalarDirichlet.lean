/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletCollar
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquetteNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoerciveLocal

/-!
# The scalar Dirichlet operator of a collar of `Ω₁` at the print's averages

T. Bałaban, CMP 99 (1985), 389, (3.42) and Corollaries 3.5–3.6 for the scalar operator
`Dᴴ D + Q'ᴴ W_a Q'` with Dirichlet conditions outside the sites within graph distance `R` of
`Ω₁`, at the average of the gauge functions over the contours (`gaugeAverageKernel`) and the colour
field `Ad U`, under (3.35) on the plaquettes of `Ω₀` only (p. 396): its invertibility and the bounds
(27.1) of the extension by zero of its inverse in the corner form. These are the premises `hGs`,
`hG` of the Dirichlet bootstrap of `MultiscaleDomainGreenPointwise`.

* `norm_plaquetteHolonomy_map_sub_one_le_of_le`: the plaquette bound under a representation;
* `mem_filter_pathLinks_of_mem_one`: the plaquettes near `Ω₁` are plaquettes of `S`;
* `exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem`: the scalar Dirichlet
  operator of the collar and its bounds (27.1).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Generic

variable {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] [NeZero n] in
/-- **The plaquette bound under a representation**: if `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖` for every unitary
`u`, a plaquette of `U` within `ε / s` of `1` is a plaquette of `ρ ∘ U` within `C_ρ ε / s` of
`1`. -/
theorem norm_plaquetteHolonomy_map_sub_one_le_of_le {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (ρ : unitary A →* unitary B) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : B) - 1‖ ≤ Cρ * ‖(u : A) - 1‖)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {p : LatticePlaquette (ι → ZMod n) ι} {ε s : ℝ}
    (hp : ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / s) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (U l)) p : unitary B) : B) - 1‖ ≤
      Cρ * ε / s := by
  have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (U l)) p =
      ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy _ ρ _ _).symm
  rw [he, mul_div_assoc]
  exact (hρ _).trans (mul_le_mul_of_nonneg_left hp hCρ)

/-- **The plaquettes near `Ω₁` are plaquettes of `S`**: if `Sᶜ` is farther than `ϱ` from `Ω₁` and
`rP L + 4 ≤ ϱ`, every plaquette within `rP ℓ(y)` of a site `y` of `Ω₁` has its links based in
`S`. -/
theorem mem_filter_pathLinks_of_mem_one {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {rP : ℝ} (hrP : 0 ≤ rP) (hϱ : rP * L + 4 ≤ ϱ) {y : ι → ZMod n} (hy : y ∈ Ω 1)
    {p : LatticePlaquette (ι → ZMod n) ι} (hp : torusDist p.site y ≤ rP * layerScale L k Ω y) :
    p ∈ univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S := by
  refine mem_filter.2 ⟨mem_univ _, fun l hl ↦ Or.inl ?_⟩
  rcases Nat.eq_zero_or_pos (layer k Ω y) with h0 | h0
  · by_contra hlS
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
    have hl4 : torusDist p.site l.site ≤ 4 :=
      (torusDist_le_of_mem_pathLinks hl).trans (by simp [squareWord])
    have hℓ : layerScale L k Ω y = 1 := by rw [layerScale, h0, pow_zero]
    rw [hℓ, mul_one] at hp
    have h1 := hsepS l.site hlS y hy
    have h2 := dist_le_torusDist l.site y
    have h3 := torusDist_triangle l.site p.site y
    have h4 := torusDist_comm l.site p.site
    have h5 : rP ≤ rP * L := le_mul_of_one_le_right hrP hL1
    linarith only [h1, h2, h3, h4, hl4, hp, h5, hϱ]
  · exact mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱ ⟨y, h0, hp⟩ hl

end Generic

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

/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396), with the readings of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`.

**The scalar Dirichlet operator of a collar of `Ω₁`** ((3.42) and Corollaries 3.5–3.6 for `G'`
with Dirichlet conditions outside the sites `S'` within graph distance `R` of `Ω₁`): there are
`c_p ≥ 0`, `δ > 0`, `R ≥ 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`,
`F`, `U`, `S`, such that the Dirichlet operator of `S'` at `Ad U` and the averages of the gauge
functions over the contours is invertible and the extension by zero `G_s` of its inverse has
`‖(G_s g)(x)‖ ≤ c_p ℓ(x)² e^{-δ D(r(x), c)} M` and
`‖(D G_s g)(x, μ)‖ ≤ c_p ℓ(x) e^{-δ D(r(x), c)} M`
for `g` on the cell of a corner `c` with colour vectors of norm at most `M`. -/
theorem exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c_p δ R ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ R ∧ 0 < ε₁ ∧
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
      IsUnit (multiscaleOperatorOn (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R) L k Ω (𝒰 U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) ∧
      ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField ((Matrix.of fun i j ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)} →
          (ι → ZMod (towerSize L N K)) × κ)
        (fun q ↦ Function.extend
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)} →
            (ι → ZMod (towerSize L N K)) × κ)
          ((multiscaleOperatorOn
            (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)
            L k Ω (𝒰 U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
            a)⁻¹ q) 0 j) 0 i) *ᵥ g) x‖ ≤
        c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ ((Matrix.of fun i j ↦ Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)} →
          (ι → ZMod (towerSize L N K)) × κ)
        (fun q ↦ Function.extend
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)} →
            (ι → ZMod (towerSize L N K)) × κ)
          ((multiscaleOperatorOn
            (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ R)
            L k Ω (𝒰 U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
            a)⁻¹ q) 0 j) 0 i) *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * M := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨Cad, hCaddef⟩ : ∃ Cad : ℝ, Cad = 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ :=
    ⟨_, rfl⟩
  have hCad : 0 ≤ Cad := by rw [hCaddef]; positivity
  have hρ : ∀ u : unitary A, ‖(selfAdjoint.adjointColour b τᵣ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cad * ‖(u : A) - 1‖ := fun u ↦ by
    rw [hCaddef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ) hτ hb u
  have hgA : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  obtain ⟨γ, ε₇, ϱ₇, hγ, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨B, δ', ϱ₉, α₀, hB, hδ', hα₀, H9⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ (by omega : 2 ≤ L) ha hγ
  obtain ⟨ε₂, hε₂, C₂, hC₂, ϱ₂, ν₂, H2⟩ :=
    exists_local_gauge_of_norm_plaquette_le_of_near ι
      (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (by omega : 1 ≤ L)
      (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  obtain ⟨rQ, hrQdef⟩ : ∃ rQ : ℝ, rQ = (Fintype.card ι : ℝ) *
      (3 * (⌈3 * comparisonRadius (Fintype.card ι) L⌉₊ : ℝ) + 8) := ⟨_, rfl⟩
  have hrQ : 0 ≤ rQ := by rw [hrQdef]; positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ,
      X = C₂ * Cad + Cad * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    rw [hXdef]
    exact add_nonneg (mul_nonneg hC₂ hCad) (mul_nonneg (mul_nonneg hCad hgA) (by positivity))
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₇ (min (ε₂ / (Cad + 1)) (α₀ / (X + 1))) :=
    ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min hε₇ (lt_min (div_pos hε₂ (by linarith)) (div_pos hα₀ (by linarith)))
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁2 : Cad * ε₁ ≤ ε₂ := by
    have h1 : ε₁ * (Cad + 1) ≤ ε₂ := (le_div_iff₀ (by linarith)).1 (by
      rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _))
    nlinarith only [h1, hε₁]
  have hε₁α : C₂ * (Cad * ε₁) + Cad * gaugeAverageConst (Fintype.card ι) *
      ((L : ℝ) ^ 2 * ε₁) ≤ α₀ := by
    have h1 : ε₁ * (X + 1) ≤ α₀ := (le_div_iff₀ (by linarith)).1 (by
      rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _))
    have e : C₂ * (Cad * ε₁) + Cad * gaugeAverageConst (Fintype.card ι) *
        ((L : ℝ) ^ 2 * ε₁) = X * ε₁ := by rw [hXdef]; ring
    rw [e]
    nlinarith only [h1, hε₁]
  refine ⟨B * Real.exp (2 * Fintype.card ι * δ'), δ', max ϱ₉ 0,
    max (max ϱ₇ ϱ₉) (max ϱ₂ (max (rP * L + 4) (rQ * L + 4))), ε₁, ν₂,
    mul_nonneg hB (Real.exp_pos _).le, hδ',
    le_max_right _ _, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU ↦ ?_⟩
  have hϱ7 : ϱ₇ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ9 : ϱ₉ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱQ : rQ * L + 4 ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hvol : ν₂ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hNν (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK7 := H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP hrPdef.ge
    hnear
  have hS'sep : ∀ x ∉ (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ ∃ y ∈ Ω 1,
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) ≤ max ϱ₉ 0),
      ∀ y ∈ Ω 1, ϱ₉ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun x hx y hy ↦
    lt_of_le_of_lt (le_max_left _ _) (lt_dist_of_not_mem_filter_exists_dist_le hx y hy)
  refine ⟨isUnit_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hK7.2 _,
    fun c' hc' g M hg hgM x ↦ ?_⟩
  refine norm_euclideanField_of_extend_inv_multiscaleOperatorOn_mulVec_le hgeom hB hδ'.le
    (fun c hc f m₀ hfc hfS hm z ↦ H9 (towerSize L N K) k Ω hgeom (hsepr hϱ9) _ hS'sep o ho ho'
      (𝒰 U)
      (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
        (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))
      _ hK7.1 (mul_nonneg (mul_nonneg hCad hgA) (mul_nonneg (by positivity) hε₁.le)) hK7.2
      (C₂ * (Cad * ε₁)) (mul_nonneg hC₂ (mul_nonneg hCad hε₁.le)) hε₁α
      (fun y hy ↦ H2 (towerSize L N K) k Ω hgeom.nested (hsepr hϱ2) hvol (𝒰 U) (Cad * ε₁)
        (mul_nonneg hCad hε₁.le) hε₁2 y (fun p hp ↦ norm_plaquetteHolonomy_map_sub_one_le_of_le
          (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (hU p
            (mem_filter_pathLinks_of_mem_one hgeom hsep hS hsepS hrQ hϱQ hy
              (by rw [torusDist_comm, hrQdef]; exact hp)))))
      c hc f m₀ hfc hfS hm z) c' hc' g M hg hgM x

end Domain

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_map_sub_one_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_map_sub_one_le_of_le

/-- info:
'LatticeGauge.Multiscale.mem_filter_pathLinks_of_mem_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mem_filter_pathLinks_of_mem_one

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem

end LatticeGauge.Multiscale
