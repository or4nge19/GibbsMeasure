/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenDivergenceClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacianClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRowsNear

/-!
# Joint witnesses of the Green bounds of a domain for the print's line sums in the class

T. Bałaban, CMP 99 (1985), 389, (3.42) and (3.47) (pp. 397–398) under (3.35) on the plaquettes of
`Ω₀ = S` only (p. 396): at a box `S` with a plaquette of holonomy `-1` outside it (the background
`-1` on the links transverse to one direction across one hyperplane), the rows of the print's
averages on `S` are in `IsLevelBondRowsOn S`, and the class finals hold for them.

* `hyperplane_geometry_facts`: the geometry;
* `exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`: the rows in the class there;
* the joint witnesses of the class finals of (3.42) entries 1–4 and (3.47) entries 3–4.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The hyperplane geometry**: on the torus of side `L N ≥ 2 r + 3 L`, `N ≥ 2`, at the geometry
of depth `1` of the block of the origin `Ω`, the box `S` of half-width `r > ϱ` and the background
`W = -1` on the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `Ω` is a multiscale geometry,
`Ω₁ ⊆ S`, `Sᶜ` is farther than `ϱ` from `Ω₁`, the plaquettes `P` of `S` have holonomy `1`, a
plaquette has holonomy `-1`, `S ≠ univ`, and `S` contains exactly the sites whose corners it
contains. -/
theorem hyperplane_geometry_facts [Nonempty ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 3 ≤ L) (hN : 2 ≤ N) {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) (r : ℕ)
    (hNr : 2 * r + 3 * L ≤ L * N) {ϱ : ℝ} (hr : ϱ < r)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
    (hΩ : Ω = fun j ↦ if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ)
    (S : Finset (ι → ZMod (towerSize L N 1)))
    (hS : S = univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L)
    (x₀ : ι → ZMod (towerSize L N 1))
    (hx₀ : x₀ = Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)))
    (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
    (hW : W = fun l ↦ if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) :
    IsMultiscaleGeometry L 1 Ω ∧ Ω 1 ⊆ S ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ)) ∧
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        plaquetteHolonomy (Pi.single · 1) W p = 1) ∧
      (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧ S ≠ univ ∧
      (∀ z, layerCorner L 1 Ω z ∈ S → z ∈ S) ∧ ∀ z ∈ S, layerCorner L 1 Ω z ∈ S := by
  subst hΩ hS hW
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hgeom : IsMultiscaleGeometry L 1 (fun j ↦ if j = 1 then
      univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) :=
    isMultiscaleGeometry_blockOfOrigin (by omega) (by change L ∣ L * N; exact dvd_mul_right L N)
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀' : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    rw [hx₀, Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hSμ : ∀ z ∈ (univ.filter fun x : ι → ZMod (towerSize L N 1) ↦
      ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L),
      z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀', ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) 1 ⊆
      (univ.filter fun x : ι → ZMod (towerSize L N 1) ↦
        ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L) := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hLn : L < towerSize L N 1 := by
    change L < L * N
    exact lt_mul_of_one_lt_right hL0 (lt_of_lt_of_le one_lt_two hN)
  have hbc0 : ∀ z : ι → ZMod (towerSize L N 1), blockCorner L 0 z = z := fun z ↦
    funext fun ν ↦ by simp [blockCorner]
  have h00 : blockCorner L 1 (0 : ι → ZMod (towerSize L N 1)) = 0 := by
    have h := (layer_blockOfOrigin (ι := ι) (n := towerSize L N 1) (L := L) (by omega) hLn).2.1
    have h1 := (layer_blockOfOrigin (ι := ι) (n := towerSize L N 1) (L := L) (by omega) hLn).1
    unfold layerCorner at h
    rwa [h1] at h
  have hlay : ∀ z, layer 1 (fun j ↦ if j = 1 then
      univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) z = 0 ∨
      layer 1 (fun j ↦ if j = 1 then
      univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) z = 1 :=
    fun z ↦ by
      have := layer_le 1 (fun j ↦ if j = 1 then
        univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) z
      omega
  refine ⟨hgeom, hΩS, fun x hx y hy ↦ ?_, fun p hp ↦ ?_, ?_, fun h ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hy0 : blockCorner L 1 y = 0 := by simpa using hy
    have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
    rw [torusDist_eq_dist] at h
    exact hr.trans h
  · exact plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hSμ l ((mem_filter.1 hp).2 l hl)
  · rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  · exact hSμ (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _) (by simp)
  · rcases hlay z with h | h
    · unfold layerCorner at hz
      rwa [h, hbc0] at hz
    · exact hΩS (by simpa using blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one h)
  · rcases hlay z with h | h
    · unfold layerCorner
      rwa [h, hbc0]
    · unfold layerCorner
      rw [h, blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one h]
      exact hΩS (by simpa using h00)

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
/-- **The print's line sums are in the class at the hyperplane geometry**: there is `K_Q ≥ 0` and
for every `q > 0` there are `ϱ₁` and `ν₁` such that at the data of `hyperplane_geometry_facts`
with half-width `r > ϱ₁` and `N ≥ ν₁`, the rows of the print's averages on the box `S` are in
`IsLevelBondRowsOn S` at `R = 2 (d + 1) L` (`exists_isLevelBondRowsOn_towerLevelLineSum_of_near`;
the plaquettes near `Ω₁` are plaquettes of `S`, of holonomy `1`). -/
theorem exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q → ∃ ϱ₁ : ℝ, ∃ ν₁ : ℕ, ∀ {μ₀ ν₀ : ι}, ν₀ ≠ μ₀ →
    ∀ (r N : ℕ) [NeZero N], ν₁ ≤ N → 2 ≤ N → 2 * r + 3 * L ≤ L * N → ϱ₁ < r →
    ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))),
      Ω = (fun j ↦ if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ) →
    ∀ (S : Finset (ι → ZMod (towerSize L N 1))),
      S = (univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L) →
    ∀ (x₀ : ι → ZMod (towerSize L N 1)),
      x₀ = Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A),
      W = (fun l ↦ if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) →
    ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      IsLevelBondRowsOn S L 1 Ω (univ : Finset ι).toList (𝒰 W)
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q := by
  obtain ⟨KQ, hKQ, HM⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_of_near b τ htr hb (ι := ι)
    (κ := κ) hL ha
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨α₁, ϱ₂, rQ, ν₁, hα₁, HM'⟩ := HM q hq
  refine ⟨max ϱ₂ (rQ * L + 4), ν₁, fun {μ₀ ν₀} hν₀ r N _ hNν hN2 hNr hr Ω hΩ S hS x₀ hx₀ W hW Q hQ ↦
    ?_⟩
  obtain ⟨hgeom, hΩS, hsepS, hP1, -, -, hS', hSc⟩ :=
    hyperplane_geometry_facts hL hN2 hν₀ r hNr hr Ω hΩ S hS x₀ hx₀ W hW
  have hsep0 : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      max ϱ₂ (rQ * L + 4) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) :=
    fun j hj hj1 ↦ absurd hj1 (by omega)
  have hWn : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      (∃ y, 0 < layer 1 Ω y ∧ torusDist p.site y ≤ rQ * layerScale L 1 Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L 1 Ω p.site ^ 2 := fun p hp ↦ by
    rw [hP1 p (mem_filter.2 ⟨mem_univ _, fun l hl ↦ Or.inl (mem_of_mem_pathLinks_of_near hgeom
      hsep0 hΩS hsepS (le_max_right _ _) hp hl)⟩), OneMemClass.coe_one, sub_self, norm_zero]
    exact div_nonneg hα₁.le (sq_nonneg _)
  exact HM' N 1 1 Ω hgeom le_rfl hNν (max ϱ₂ (rQ * L + 4)) (le_max_left _ _) hsep0
    (univ : Finset ι).toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W rQ le_rfl hWn
    S hS' hSc Q hQ

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which
the third inequality of (3.47) for `|γ| ≤ γ₁` holds for the print's line sums in the class**: with
the constants of
`exists_norm_extend_inv_conjTranspose_le_rpow_of_isLevelBondRowsOn`
at `R = 2 (d + 1) L` and the `K_Q` of `exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`, at
the data of `hyperplane_geometry_facts`
for every half-width `r ≥ r₀` and `N ≥ n_v`: `S ≠ univ`, a plaquette has holonomy `-1`, the
plaquettes of `S` have holonomy `1`, the rows of the print's averages on `S` are in the class at
`q`, and the conclusion of that theorem holds.
Exercises: (i) the hypotheses jointly, at the print's averages; (iii) the holonomy `-1` outside
`S`, stated here. -/
theorem exists_norm_extend_inv_conjTranspose_le_rpow_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι}
    (hν₀ : ν₀ ≠ μ₀) (γ₁ : ℝ) :
    ∃ B₀ q KQ : ℝ, 0 ≤ B₀ ∧ 0 < q ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N → 2 * r + 3 * L ≤ L * N →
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
      IsLevelBondRowsOn S L 1 Ω (univ : Finset ι).toList (𝒰 W)
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q ∧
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
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ) → ℂ) (F₀ : ℝ),
      0 ≤ F₀ →
      (∀ (η : ι) (x : ι → ZMod (towerSize L N 1)) (μ : ι),
        ‖euclideanField (fun s ↦ J (η, s)) (x, μ)‖ ≤ F₀ * layerScale L 1 Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 W) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))ᴴ *ᵥ J)) 0)
          (x, ν)‖ ≤ B₀ * F₀ * layerScale L 1 Ω x ^ (1 + γ) := by
  obtain ⟨KQ, hKQ, HG⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨B₀, ϱ₀, ε₁, q₀, νP, hB₀, hε₁, hq₀, H⟩ :=
    exists_norm_extend_inv_conjTranspose_le_rpow_of_isLevelBondRowsOn
      b τ htr hb (ι := ι) (κ := κ) hL ha (2 * (Fintype.card ι + 1) * L) hKQ γ₁
  obtain ⟨ϱ₁, ν₁, HG'⟩ := HG (q₀ / 2) (half_pos hq₀)
  refine ⟨B₀, q₀ / 2, KQ, hB₀, half_pos hq₀, ⌈max ϱ₀ ϱ₁⌉₊ + 1,
    max νP ν₁, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hr' : max ϱ₀ ϱ₁ < r := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  obtain ⟨hgeom, hΩS, hsepS, hP1, hplaq, hSne, -, -⟩ :=
    hyperplane_geometry_facts hL (by omega) hν₀ r hNr hr' Ω rfl S rfl x₀ rfl W rfl
  have hmem := HG' hν₀ r N ((le_max_right _ _).trans hNν) (by omega) hNr
    ((le_max_right _ _).trans_lt hr') Ω rfl S rfl x₀ rfl W rfl Q hQ
  have hsep0 : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), max ϱ₀ ϱ₁ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) :=
    fun j hj hj1 ↦ absurd hj1 (by omega)
  refine ⟨hSne, hplaq, hP1, hmem, ?_⟩
  exact H N 1 hN hN2 ((le_max_left _ _).trans hNν) 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    (max ϱ₀ ϱ₁) (le_max_left _ _) hsep0 contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q (q₀ / 2)
    (by rw [abs_of_pos (half_pos hq₀)]; linarith) hmem

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which
the fourth inequality of (3.42) holds for the print's line sums in the class**: with
the constants of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`
at `R = 2 (d + 1) L` and the `K_Q` of `exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`, at
the data of `hyperplane_geometry_facts`
for every half-width `r ≥ r₀` and `N ≥ n_v`: `S ≠ univ`, a plaquette has holonomy `-1`, the
plaquettes of `S` have holonomy `1`, the rows of the print's averages on `S` are in the class at
`q`, and the conclusion of that theorem holds.
Exercises: (i) the hypotheses jointly, at the print's averages; (iii) the holonomy `-1` outside
`S`, stated here. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_class_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι}
    (hν₀ : ν₀ ≠ μ₀) :
    ∃ C μ q KQ : ℝ, 0 ≤ C ∧ 0 < μ ∧ 0 < q ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N → 2 * r + 3 * L ≤ L * N →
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
      IsLevelBondRowsOn S L 1 Ω (univ : Finset ι).toList (𝒰 W)
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q ∧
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
  obtain ⟨KQ, hKQ, HG⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, νP, hε₁, hq₀, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
      b τ htr hb (ι := ι) (κ := κ) hL ha (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨ϱ₁, ν₁, HG'⟩ := HG (q₀ / 2) (half_pos hq₀)
  refine ⟨C, μ, q₀ / 2, KQ, hC, hμ, half_pos hq₀, ⌈max ϱ₀ ϱ₁⌉₊ + 1,
    max νP ν₁, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hr' : max ϱ₀ ϱ₁ < r := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  obtain ⟨hgeom, hΩS, hsepS, hP1, hplaq, hSne, -, -⟩ :=
    hyperplane_geometry_facts hL (by omega) hν₀ r hNr hr' Ω rfl S rfl x₀ rfl W rfl
  have hmem := HG' hν₀ r N ((le_max_right _ _).trans hNν) (by omega) hNr
    ((le_max_right _ _).trans_lt hr') Ω rfl S rfl x₀ rfl W rfl Q hQ
  have hsep0 : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), max ϱ₀ ϱ₁ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) :=
    fun j hj hj1 ↦ absurd hj1 (by omega)
  refine ⟨hSne, hplaq, hP1, hmem, ?_⟩
  exact H N 1 hN hN2 ((le_max_left _ _).trans hNν) 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    (max ϱ₀ ϱ₁) (le_max_left _ _) hsep0 contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q (q₀ / 2)
    (by rw [abs_of_pos (half_pos hq₀)]; linarith) hmem

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which
the fourth inequality of (3.47) for `|γ| ≤ γ₁` holds for the print's line sums in the class**: with
the constants of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn`
at `R = 2 (d + 1) L` and the `K_Q` of `exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`, at
the data of `hyperplane_geometry_facts`
for every half-width `r ≥ r₀` and `N ≥ n_v`: `S ≠ univ`, a plaquette has holonomy `-1`, the
plaquettes of `S` have holonomy `1`, the rows of the print's averages on `S` are in the class at
`q`, and the conclusion of that theorem holds.
Exercises: (i) the hypotheses jointly, at the print's averages; (iii) the holonomy `-1` outside
`S`, stated here. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_class_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι}
    (hν₀ : ν₀ ≠ μ₀) (γ₁ : ℝ) :
    ∃ B₀ q KQ : ℝ, 0 ≤ B₀ ∧ 0 < q ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N → 2 * r + 3 * L ≤ L * N →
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
      IsLevelBondRowsOn S L 1 Ω (univ : Finset ι).toList (𝒰 W)
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q ∧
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
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L 1 Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W)) +
          torusDiffMatrix (𝒰 W) * (torusDiffMatrix (𝒰 W))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤ B₀ * F₀ * layerScale L 1 Ω x ^ γ ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 W))ᴴ * torusDiffMatrix (𝒰 W)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤ B₀ * F₀ * layerScale L 1 Ω x ^ γ := by
  obtain ⟨KQ, hKQ, HG⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨B₀, ϱ₀, ε₁, q₀, νP, hB₀, hε₁, hq₀, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn
      b τ htr hb (ι := ι) (κ := κ) hL ha (2 * (Fintype.card ι + 1) * L) hKQ γ₁
  obtain ⟨ϱ₁, ν₁, HG'⟩ := HG (q₀ / 2) (half_pos hq₀)
  refine ⟨B₀, q₀ / 2, KQ, hB₀, half_pos hq₀, ⌈max ϱ₀ ϱ₁⌉₊ + 1,
    max νP ν₁, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hr' : max ϱ₀ ϱ₁ < r := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  obtain ⟨hgeom, hΩS, hsepS, hP1, hplaq, hSne, -, -⟩ :=
    hyperplane_geometry_facts hL (by omega) hν₀ r hNr hr' Ω rfl S rfl x₀ rfl W rfl
  have hmem := HG' hν₀ r N ((le_max_right _ _).trans hNν) (by omega) hNr
    ((le_max_right _ _).trans_lt hr') Ω rfl S rfl x₀ rfl W rfl Q hQ
  have hsep0 : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), max ϱ₀ ϱ₁ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) :=
    fun j hj hj1 ↦ absurd hj1 (by omega)
  refine ⟨hSne, hplaq, hP1, hmem, ?_⟩
  exact H N 1 hN hN2 ((le_max_left _ _).trans hNν) 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    (max ϱ₀ ϱ₁) (le_max_left _ _) hsep0 contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q (q₀ / 2)
    (by rw [abs_of_pos (half_pos hq₀)]; linarith) hmem

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which
the first two inequalities of (3.42) holds for the print's line sums in the class**: with
the constants of
`exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`
at `R = 2 (d + 1) L` and the `K_Q` of `exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`, at
the data of `hyperplane_geometry_facts`
for every half-width `r ≥ r₀` and `N ≥ n_v`: `S ≠ univ`, a plaquette has holonomy `-1`, the
plaquettes of `S` have holonomy `1`, the rows of the print's averages on `S` are in the class at
`q`, and the conclusion of that theorem holds.
Exercises: (i) the hypotheses jointly, at the print's averages; (iii) the holonomy `-1` outside
`S`, stated here. -/
theorem exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_class_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι}
    (hν₀ : ν₀ ≠ μ₀) :
    ∃ C μ q KQ : ℝ, 0 ≤ C ∧ 0 < μ ∧ 0 < q ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N → 2 * r + 3 * L ≤ L * N →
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
      IsLevelBondRowsOn S L 1 Ω (univ : Finset ι).toList (𝒰 W)
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q ∧
      ∀ c : ι → ZMod (towerSize L N 1), layerCorner L 1 Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        C * M₀ * layerScale L 1 Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 W) *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * M₀ * layerScale L 1 Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c)) := by
  obtain ⟨KQ, hKQ, HG⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, νP, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
      b τ htr hb (ι := ι) (κ := κ) hL ha (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨ϱ₁, ν₁, HG'⟩ := HG (q₀ / 2) (half_pos hq₀)
  refine ⟨C, μ, q₀ / 2, KQ, hC, hμ, half_pos hq₀, ⌈max ϱ₀ ϱ₁⌉₊ + 1,
    max νP ν₁, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hr' : max ϱ₀ ϱ₁ < r := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  obtain ⟨hgeom, hΩS, hsepS, hP1, hplaq, hSne, -, -⟩ :=
    hyperplane_geometry_facts hL (by omega) hν₀ r hNr hr' Ω rfl S rfl x₀ rfl W rfl
  have hmem := HG' hν₀ r N ((le_max_right _ _).trans hNν) (by omega) hNr
    ((le_max_right _ _).trans_lt hr') Ω rfl S rfl x₀ rfl W rfl Q hQ
  have hsep0 : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), max ϱ₀ ϱ₁ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) :=
    fun j hj hj1 ↦ absurd hj1 (by omega)
  refine ⟨hSne, hplaq, hP1, hmem, ?_⟩
  exact H N 1 hN hN2 ((le_max_left _ _).trans hNν) 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    (max ϱ₀ ϱ₁) (le_max_left _ _) hsep0 contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q (q₀ / 2)
    (by rw [abs_of_pos (half_pos hq₀)]; linarith) hmem

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms hyperplane_geometry_facts

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_extend_inv_conjTranspose_le_rpow_hyperplane

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_class_hyperplane

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_class_hyperplane

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_class_hyperplane

end LatticeGauge.Multiscale
