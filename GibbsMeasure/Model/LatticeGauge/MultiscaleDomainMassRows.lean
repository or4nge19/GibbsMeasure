/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineMassRowsNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainScalarDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingKernelLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFramePointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeLandau

/-!
# The row-to-cell bound of the mass part at the print's averages, from the plaquettes of a domain

T. Bałaban, CMP 99 (1985), 389, (3.42) (p. 397) and its proof for `G = (Δ_a↾Ω₀)⁻¹` under (3.35) on
the plaquettes of `Ω₀` only (p. 396): the row-to-cell bound (a') of `S (M - M_s ⊗ 1) S`, `M` the
mass part of the operator of record on the torus at the print's averages `Q_j(U)` (3.15) and
`Q'_j(U)` (3.18)–(3.19) and `M_s` the cell mass of the scalar operator, read from the plaquettes
near `Ω₁` only (`norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le` at `E = 0`).

* `exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem`: the bounds (27.1) of the
  scalar Green operator of the torus at the average of the gauge functions over the contours;
* `exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near`: the blocks of `J` and `B` of the
  Landau projection;
* `exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem`: (a').
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The scalar Green operator of the torus at the print's average from the plaquettes of a
domain** (the bounds (27.1), T. Bałaban, CMP 99 (1985), 389, (3.42) and Corollaries 3.5–3.6 for
`G'` on the torus, under (3.35) on the plaquettes of `S ⊇ Ω₁` only): there are `c_p ≥ 0`, `δ > 0`,
`ϱ₀`, `ε₁ > 0` and `ν₀`, bound before the volume, the geometry and the field, such that the inverse
of the scalar operator at `ρ ∘ U` and the average of the gauge functions over the contours has
`‖(G' g)(x)‖ ≤ c_p ℓ(x)² e^{-δ D(r(x), c)} M` and `‖(D G' g)(x, μ)‖ ≤ c_p ℓ(x) e^{-δ D(r(x), c)} M`
for `g` on the cell of a corner `c` with colour vectors of norm at most `M`. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem {B : Type*}
    [CStarAlgebra B] (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c_p δ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
            g) x‖ ≤
        c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (U l)) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
              g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
  have hgA : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  obtain ⟨γ, ε₇, ϱ₇, hγ, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ ρ hCρ hρ hL ha
  obtain ⟨Bc, δ', ϱ₉, α₀, hBc, hδ', hα₀, H9⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL ha hγ
  obtain ⟨ε₂, hε₂, C₂, hC₂, ϱ₂, ν₂, H2⟩ :=
    exists_local_gauge_of_norm_plaquette_le_of_near ι
      (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (by omega : 1 ≤ L)
      (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  obtain ⟨rQ, hrQdef⟩ : ∃ rQ : ℝ, rQ = (Fintype.card ι : ℝ) *
      (3 * (⌈3 * comparisonRadius (Fintype.card ι) L⌉₊ : ℝ) + 8) := ⟨_, rfl⟩
  have hrQ : 0 ≤ rQ := by rw [hrQdef]; positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ,
      X = C₂ * Cρ + Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    rw [hXdef]
    exact add_nonneg (mul_nonneg hC₂ hCρ) (mul_nonneg (mul_nonneg hCρ hgA) (by positivity))
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₇ (min (ε₂ / (Cρ + 1)) (α₀ / (X + 1))) :=
    ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min hε₇ (lt_min (div_pos hε₂ (by linarith)) (div_pos hα₀ (by linarith)))
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁2 : Cρ * ε₁ ≤ ε₂ := by
    have h1 : ε₁ * (Cρ + 1) ≤ ε₂ := (le_div_iff₀ (by linarith)).1 (by
      rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _))
    nlinarith only [h1, hε₁]
  have hε₁α : C₂ * (Cρ * ε₁) + Cρ * gaugeAverageConst (Fintype.card ι) *
      ((L : ℝ) ^ 2 * ε₁) ≤ α₀ := by
    have h1 : ε₁ * (X + 1) ≤ α₀ := (le_div_iff₀ (by linarith)).1 (by
      rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _))
    have e : C₂ * (Cρ * ε₁) + Cρ * gaugeAverageConst (Fintype.card ι) *
        ((L : ℝ) ^ 2 * ε₁) = X * ε₁ := by rw [hXdef]; ring
    rw [e]
    nlinarith only [h1, hε₁]
  refine ⟨Bc * Real.exp (2 * Fintype.card ι * δ'), δ',
    max (max ϱ₇ ϱ₉) (max ϱ₂ (max (rP * L + 4) (rQ * L + 4))), ε₁, ν₂,
    mul_nonneg hBc (Real.exp_pos _).le, hδ', hε₁,
    fun N K _ hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU c' hc' g m hg hgm x ↦ ?_⟩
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
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK7 := H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP hrPdef.ge
    hnear
  have hdir : ∀ g' : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      dirichletSolution univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a g' =
      (multiscaleOperator L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
          g' :=
    fun g' ↦ funext fun q ↦ by
      unfold dirichletSolution
      exact (Subtype.val_injective.extend_apply _ (0 : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (⟨q, mem_univ _⟩ : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ univ})).trans
          (congrFun (inv_multiscaleOperatorOn_univ_mulVec _ _ a g') ⟨q, mem_univ _⟩)
  have hS9 := H9 (towerSize L N K) k Ω hgeom (hsepr hϱ9) univ
    (fun x hx ↦ absurd (mem_univ x) hx) o ho ho' (fun l ↦ ρ (U l))
    (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) _ hK7.1
    (mul_nonneg (mul_nonneg hCρ hgA) (mul_nonneg (by positivity) hε₁.le)) hK7.2
    (C₂ * (Cρ * ε₁)) (mul_nonneg hC₂ (mul_nonneg hCρ hε₁.le)) hε₁α
    (fun y hy ↦ H2 (towerSize L N K) k Ω hgeom.nested (hsepr hϱ2) hvol (fun l ↦ ρ (U l))
      (Cρ * ε₁) (mul_nonneg hCρ hε₁.le) hε₁2 y (fun p hp ↦
        norm_plaquetteHolonomy_map_sub_one_le_of_le ρ hCρ hρ (hU p
          (mem_filter_pathLinks_of_mem_one hgeom hsep hS hsepS hrQ hϱQ hy
            (by rw [torusDist_comm, hrQdef]; exact hp)))))
    c' hc' g m hg (fun y _ ↦ mem_univ _) hgm x
  rw [hdir] at hS9
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hgm x)
  have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
  have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
  refine ⟨hS9.1.trans ?_, fun μ ↦ (hS9.2 μ).trans ?_⟩
  · calc _ ≤ Bc * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c'))) * m := by gcongr
      _ = _ := by ring
  · calc _ ≤ Bc * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c'))) * m := by gcongr
      _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The blocks of the Landau projection at the print's average from the plaquettes near the
positive layers** (the blocks of `J = ℓ^{(d+4)/2} (Q' G'² Q'*)⁻¹ ℓ^{(d+4)/2}` and of
`B = S D G' Q'* ℓ^{-(d+4)/2}` on the torus): there are `c_K, b_g ≥ 0`, `β, ν > 0`,
`ϱ₀` and `ε₀ > 0`, bound before the volume, the geometry and the field, such that
`|J|(c, c') ≤ c_K e^{-β D(c, c')}` and `|B|(y, c) ≤ b_g e^{-ν D(y, c)}` at every field whose
plaquettes within `rP ℓ(y)` of the sites `y` of positive layer are within `ε₀ ℓ(p)⁻²` of `1`,
`rP ≥ 4 (d + 1) L`. -/
theorem exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near {B : Type*}
    [CStarAlgebra B] (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c_K β b_g ν ϱ₀ ε₀ : ℝ, 0 ≤ c_K ∧ 0 < β ∧ 0 ≤ b_g ∧ 0 < ν ∧ 0 < ε₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B,
      ∀ rP : ℝ, 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      (∀ c c' : ι → ZMod (towerSize L N K),
        blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
          (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
          (diagonal (fun i : CornerIndex L k Ω univ κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq univ L k Ω (fun l ↦ ρ (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω univ κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
          c_K * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω c c'))) ∧
      ∀ y c : ι → ZMod (towerSize L N K),
        blockNorm (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix (fun l ↦ ρ (U l))).submatrix id Subtype.val *
            (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *
            (averageOn univ L k Ω
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)))ᴴ *
            diagonal fun i : CornerIndex L k Ω univ κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
          b_g * Real.exp (-(ν * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := by
  have hgA : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg hCρ hgA) (by positivity)
  obtain ⟨γ, ε₇, ϱ₇, hγ, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ ρ hCρ hρ hL ha
  obtain ⟨B₀, β, ϱJ, εJ, hB₀, hβ, hεJ, HJ⟩ :=
    LatticeGauge.exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near (ι := ι) (κ := κ)
      (MonoidHom.id (unitary B)) (fun N K F U j x ↦ contourFrame _ L N K F U j x ρ) hC hCρ hρ hL
      ha hγ
  obtain ⟨εm, hεm, hεm1, hs⟩ :=
    exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ εm := by linarith
  have hν : 0 < εm / 4 := by positivity
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcg : 0 ≤ Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * εm ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ εm)⁻¹ *
      Real.exp (4 * Fintype.card ι * εm) / Real.sqrt γ := by positivity
  refine ⟨(Fintype.card κ : ℝ) ^ 2 * B₀, β,
    Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * εm ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ εm)⁻¹ *
      Real.exp (4 * Fintype.card ι * εm) / Real.sqrt γ * L *
        layerSumConst (Fintype.card ι) L (εm / 4), εm / 4,
    max (max ϱ₇ ϱJ) (1 + 4 * Fintype.card ι * Real.log L / (εm / 4)), min ε₇ εJ,
    mul_nonneg (sq_nonneg _) hB₀, hβ,
    mul_nonneg (mul_nonneg hcg (Nat.cast_nonneg L)) (layerSumConst_nonneg _ _ _), hν,
    lt_min hε₇ hεJ, fun N K _ k Ω hgeom hkK ϱ hϱ hsep o ho ho' F hF U rP hrP hU ↦ ?_⟩
  have hϱ7 : ϱ₇ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱJ : ϱJ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱq : 1 + 4 * Fintype.card ι * Real.log L / (εm / 4) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱm : 4 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * (εm / 4) :=
    (div_le_iff₀ hν).1 (by linarith only [hϱq])
  have hq : 0 < 4 * Fintype.card ι * Real.log L / (εm / 4) :=
    div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hd1])) hlog) hν
  have hϱ1 : 1 < ϱ := by linarith only [hϱq, hq]
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog.le hd1
  have hθ : Real.log L / (ϱ - 1) ≤ εm / 4 := by
    rw [div_le_iff₀ (by linarith only [hϱ1])]
    linarith only [hϱm, hdlog, hlog]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ εm / 4 / 2 * (ϱ - 1) := by
    linarith only [hϱm]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hK7 := H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U (min ε₇ εJ)
    (lt_min hε₇ hεJ).le (min_le_left _ _) rP hrP hU
  have hM' : IsAveragingKernel o L k Ω (fun l ↦ ρ (MonoidHom.id (unitary B) (U l)))
      (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x ρ)
      (Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 * min ε₇ εJ) := by
    rw [mul_assoc _ ((L : ℝ) ^ 2) (min ε₇ εJ)]
    exact hK7.1
  have hd : (Fintype.card ι : ℝ) ≤ 4 * ((Fintype.card ι : ℝ) + 1) * L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (one_le_two.trans hL)
    nlinarith only [this, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hJe := (HJ N K k Ω hgeom (hsepr hϱJ) o ho ho' F U (min ε₇ εJ) (lt_min hε₇ hεJ).le
    (min_le_right _ _) rP (hd.trans hrP) hU hM' hK7.2 univ (fun _ _ ↦ mem_univ _)).2
  have hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
      (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ layerCorner L k Ω x.1.1)
      (averageOn univ L k Ω
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))) c c ≤
        Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) :=
    fun c ↦ blockNorm_averageOn_cellKernelMatrix_le hgeom hK7.1.norm_le univ c c
  have hLs := blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le' hgeom ha.le
    (U := fun l ↦ ρ (U l)) hγ hK7.2 univ hP hεm.le hεm1 hs hϱ1 hsep hν (by linarith only) hθ hcond
  exact ⟨fun c c' ↦ blockNorm_scaled_le_of_norm_apply_mul_le _ _ hB₀ hJe c c',
    fun y c ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ hLs y c⟩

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
attribute [local instance] instDecidableEqLevelBondRows in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The row-to-cell bound (a') of the mass part at the print's averages** (the premise of the
Dirichlet bootstrap for (3.42), p. 397): there are `v ≥ 0`, `μ > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`,
bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such that the row at `(x, ν)` of
`ℓ (M - M_s ⊗ 1) ℓ`, `M = Qᴴ W Q - X (1 - R) Xᴴ` the mass part on the torus at the print's averages
of the `1`-forms and of the gauge functions and `M_s` the cell mass of the scalar operator, maps a
`1`-form `w` to a colour vector of norm at most `v ℓ(x)^{-d/2} ∑_z e^{-μ D(r(x), z)} ‖w_z‖`. -/
theorem exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ v μ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ v ∧ 0 < μ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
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
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
        (ν : ι),
      ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ)) *
          ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
              (torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                ((torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
            of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
              (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                  ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) z)) *
            √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨Cad, hCaddef⟩ : ∃ Cad : ℝ, Cad = 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ :=
    ⟨_, rfl⟩
  have hCad : 0 ≤ Cad := by rw [hCaddef]; positivity
  have hρ : ∀ u : unitary A, ‖(selfAdjoint.adjointColour b τᵣ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cad * ‖(u : A) - 1‖ := fun u ↦ by
    rw [hCaddef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ) hτ hb u
  obtain ⟨χ, hχ, hbχ⟩ := exists_norm_sq_le_sum_repr_sq b
  obtain ⟨c_p, δ, ϱD, εD, νD, hcp, hδ, hεD, HD⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem (ι := ι) (κ := κ)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨c_K, β, b_g, νL, ϱJ, εJ, hcK, hβ, hbg, hνL, hεJ, HJ⟩ :=
    exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near (ι := ι) (κ := κ)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨_, ε₇, ϱ₇, -, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨rq, hrq, HQ⟩ := exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_of_near
    (ι := ι) (A := A) (κ := κ) hL b hχ.le (fun z ↦ (hbχ z).2)
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, -⟩ := exists_pos_rowCompare_smallness (ι := ι) A L hrq
    (f := fun ε ↦ ε) continuous_id rfl one_pos
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min (δ / 8) (min (β / 2) (νL / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμdef]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hμ1 : μ ≤ δ / 8 := by rw [hμdef]; exact min_le_left _ _
  have hμ2 : μ ≤ β / 2 := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ νL / 2 := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min εD εJ) (min ε₇ (ε₀ / (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min (lt_min hεD hεJ) (lt_min hε₇ (by positivity))
  have hε₁D : ε₁ ≤ εD := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁J : ε₁ ≤ εJ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁0 : (L : ℝ) ^ 2 * ε₁ ≤ ε₀ := by
    have h : ε₁ ≤ ε₀ / (L : ℝ) ^ 2 := by
      rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  have hX0 : 0 ≤ stepBlockSumConst ι A L * (2 + (2 * Fintype.card ι *
      (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) :=
    mul_nonneg (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)
  have hY0 : 0 ≤ (L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹ := by positivity
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = stepBlockSumConst ι A L * (2 + (2 * Fintype.card ι *
      (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ 2 * ε₁) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg hX0 (by positivity)) hY0
  have hdE : (Fintype.card ι : ℝ) * E ≤ 1 := by
    rw [hEdef]
    refine le_trans ?_ h4.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hε₁0 hX0) hY0) (Nat.cast_nonneg _)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = ((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1 := ⟨_, rfl⟩
  have h4rP : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP := by
    have e : rP - 4 * ((Fintype.card ι : ℝ) + 1) * L = ((Fintype.card ι : ℝ) + 1) *
        (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + L + 2) + 1 := by rw [hrPdef]; ring
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) *
        (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + L + 2) := by positivity
    linarith only [e, h0]
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : 0 < 32 * Fintype.card ι * Real.log L / μ :=
    div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hd1])) hlog) hμ
  refine ⟨((4 * Fintype.card ι : ℕ) : ℝ) *
      (√a * χ * (1 + 3 * E) * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2)) *
      (χ * (1 + 3 * E) * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2)) *
      Real.exp (μ * (4 * Fintype.card ι * L + 2 * Fintype.card ι)) +
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 + a, μ,
    max (max (max ϱD ϱJ) (max ϱ₇ ((((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1) * L)))
      (max (rP * L + 4) (1 + 32 * Fintype.card ι * Real.log L / μ)), ε₁, νD, ?_, hμ, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT hQT w x ν ↦ ?_⟩
  · positivity
  have hϱD : ϱD ≤ ϱ := (((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans hϱ
  have hϱJ : ϱJ ≤ ϱ := (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans hϱ
  have hϱ7 : ϱ₇ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hϱ
  have hϱR : (((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) +
      1) * L ≤ ϱ := (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱμ : 1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hϱm : 32 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱμ, hq]
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog.le hd1
  have hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hϱ1])]
    have h8 : 8 * μ * (ϱ - 1) ≤ δ * (ϱ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ1]) (by linarith only [hϱ1])
    linarith only [hϱm, h8, hdlog, hlog]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK7 := H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP h4rP hnear
  have hJB := HJ N K k Ω hgeom hkK ϱ hϱJ hsep o ho ho' F hF U rP h4rP
    (fun p hp ↦ (hnear p hp).trans (div_le_div_of_nonneg_right hε₁J (sq_nonneg _)))
  have hQ := HQ N K hN hkK Ω hgeom hsep (s := 8 * Fintype.card ι + 6) (by omega) hN2 hϱR U
    hε₁.le hrPdef.ge hnear ((mul_le_mul_of_nonneg_left hε₁0 (by positivity)).trans h1.le)
    (by linarith only [h2, hε₁0])
    ((mul_le_mul_of_nonneg_left hε₁0 (by positivity)).trans_lt h3) hEdef.ge hdE QT hQT ha.le
    hμ.le
  have h := norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le hgeom hϱ1 hsep (𝒰 U)
    hK7.1.norm_le ha.le (E := 0) (vE := 0) hQ
    (fun w' x' ν' ↦ by
      simp only [Matrix.mul_zero, Matrix.zero_mulVec, zero_mul]
      simp [euclideanField, ← Pi.zero_def, WithLp.toLp_zero])
    hcp hcK hbg hμ (by linarith only [hμ1]) hθ (by linarith only [hμ2]) (by linarith only [hμ3])
    hcond
    (fun c' hc' g m hg hgm x' μ' ↦ ((HD N K hNν k Ω o hkK hgeom ho ho' ϱ hϱD hsep F hF U S hS
      hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁D (sq_nonneg _))) c' hc'
        g m hg hgm x').2 μ'))
    hJB.1 (fun y c _ _ ↦ hJB.2 y c) w x ν
  simp only [add_zero] at h
  exact h

end Domain

/-- info:
'LatticeGauge.Multiscale.exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_mem

end LatticeGauge.Multiscale
