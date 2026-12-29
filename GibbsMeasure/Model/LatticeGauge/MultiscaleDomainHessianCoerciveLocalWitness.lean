/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoerciveLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoerciveWitness

/-!
# A domain with a plaquette of holonomy `-1` outside it, for the regularity on the domain only

The hypotheses of
`exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem` hold jointly
at a background with a plaquette of holonomy `-1` outside the domain, with the print's averages at
that background: the box `S` of half-width `r` around the block of the origin,
`r` beyond the theorem's separation, and the background `-1` on the links transverse to `μ₀` on a
hyperplane outside `S`.

* `lt_torusDist_of_not_forall_val_add_lt`: the box is farther than `r` from the block;
* `exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane_of_mem`: the witness.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CStarAlgebra A] {n : ℕ}

omit [LinearOrder ι] in
/-- **The box of half-width `r` around the block of the origin is farther than `r` from it**: on
a torus of side at least `2 r + 3 L`, a site with `(x μ + r) mod n ≥ 2 r + 2 L` at some `μ` is at
`ℓ¹` distance more than `r` from the block of side `L` of the origin. -/
theorem lt_torusDist_of_not_forall_val_add_lt [Fintype ι] [NeZero n] {L r : ℕ} (hL : 0 < L)
    (hn : 2 * r + 3 * L ≤ n) {x y : ι → ZMod n}
    (hx : ¬ ∀ μ, (x μ + (r : ZMod n)).val < 2 * r + 2 * L) (hy : blockCorner L 1 y = 0) :
    (r : ℝ) < torusDist x y := by
  obtain ⟨μ, hμ⟩ := not_forall.1 hx
  have hyv := val_lt_of_blockCorner_one_eq_zero hL hy μ
  have hvr : ((r : ℕ) : ZMod n).val = r := ZMod.val_natCast_of_lt (by omega)
  have hlt := ZMod.val_lt (x μ)
  rw [ZMod.val_add, hvr] at hμ
  have hxv' : (x μ).val + r < n := by
    by_contra h
    have h' : ((x μ).val + r) % n = (x μ).val + r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h'] at hμ
    omega
  rw [Nat.mod_eq_of_lt hxv'] at hμ
  have hsub : (x μ - y μ).val = (x μ).val - (y μ).val := ZMod.val_sub (by omega)
  have hmin : r + 1 ≤ (x μ - y μ).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, hsub]
    omega
  have h1 : (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist x y := by
    unfold torusDist
    exact single_le_sum (f := fun ν ↦ (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ))
      (fun ν _ ↦ by positivity) (mem_univ μ)
  calc (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
    _ ≤ _ := by exact_mod_cast hmin
    _ ≤ torusDist x y := h1

section Witness

open scoped ComplexOrder

variable [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

attribute [local instance] instDecidableEqLevelBondRows in
/-- **A domain with a plaquette of holonomy `-1` outside it, the print's averages at that
background, and the operator of the action of the domain coercive**: with the constant `C` of
`exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem`, for every
half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`: the geometry of depth `1` of the block of
the origin, the box `S` of half-width `r` around it, the background `W = -1` on the links
transverse to `μ₀` based on `x μ₀ = r + 2 L` and `1` elsewhere: `S ≠ univ`, a plaquette has
holonomy `-1`, every plaquette of `S` has holonomy `1`, and
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (H_P + D R Dᴴ + Qᴴ W Q)↾S v⟩` with `Q'` and `Q` the print's at `W`.
Exercises: (i) the hypotheses of the theorem jointly, outside the global plaquette hypothesis of
the torus theorems; (iii) the holonomy `-1` outside `S`, stated here. -/
theorem exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane_of_mem
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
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
      ∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
            multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω
                W c z 𝒜)) a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
          Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨C, ϱ₀, ε₁, hC, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨C, hC, ⌈ϱ₀⌉₊ + 1, fun r hr N _ hN hN2 hNr ↦ ?_⟩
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
  refine ⟨hSne, hplaq, hP1, fun v ↦ ?_⟩
  exact H N 1 hN hN2 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
    contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q hQ v

end Witness

end LatticeGauge.Multiscale
