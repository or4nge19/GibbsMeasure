/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenClassWitness

/-!
# A joint witness for the third inequality of (3.42) on a domain, for the print's line sums

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 3 (p. 397), under (3.35) on the plaquettes of
`Ω₀ = S` only (p. 396), at the box of `hyperplane_geometry_facts`.

* `exists_norm_euclideanField_extend_inv_conjTranspose_le_hyperplane`.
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
/-- **A domain with a plaquette of holonomy `-1` outside it, at which the third inequality of (3.42)
holds for the print's line sums in the class**: with the constants of
`exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn` and the `K_Q` of
`exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane`, at the data of
`hyperplane_geometry_facts`: `S ≠ univ`, a plaquette has holonomy `-1`, the plaquettes of `S` have
holonomy `1`, the rows of the print's averages on `S` are in the class, and the inequality holds.
Exercises: (i) the hypotheses jointly, at the print's averages; (iii) the holonomy `-1` outside
`S`, stated here. -/
theorem exists_norm_euclideanField_extend_inv_conjTranspose_le_hyperplane [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι}
    (hν₀ : ν₀ ≠ μ₀) :
    ∃ C δ₀ q KQ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ 0 < q ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r →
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
      ∀ J : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ) → ℂ,
      (∀ r, J r ≠ 0 → layerCorner L 1 Ω r.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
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
            (((of fun (r : ι × (((ι → ZMod (towerSize L N 1)) × ι) × κ))
                (b' : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
              if r.1 = b'.1.2 then torusDiffMatrix (𝒰 W) r.2 (b'.1.1, b'.2) else 0 :
                Matrix _ _ ℂ).submatrix
              id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))ᴴ *ᵥ J)) 0)
          (x, ν)‖ ≤
        C * H * layerScale L 1 Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c)) := by
  obtain ⟨KQ, hKQ, HG⟩ := exists_isLevelBondRowsOn_towerLevelLineSum_hyperplane b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, δ₀, hC, hδ₀, ϱ₀, ε₁, q₀, νP, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_conjTranspose_le_of_isLevelBondRowsOn
      b τ htr hb (ι := ι) (κ := κ) hL ha (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨ϱ₁, ν₁, HG'⟩ := HG (q₀ / 2) (half_pos hq₀)
  refine ⟨C, δ₀, q₀ / 2, KQ, hC, hδ₀, half_pos hq₀, ⌈max ϱ₀ ϱ₁⌉₊ + 1,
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
#print axioms exists_norm_euclideanField_extend_inv_conjTranspose_le_hyperplane

end LatticeGauge.Multiscale
