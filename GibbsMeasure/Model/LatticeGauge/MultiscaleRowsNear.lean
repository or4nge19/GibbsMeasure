/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourInstance

/-!
# The rows of the print's averages from the plaquettes near the positive layers

The range and the comparison with the covariant line sums of the rows of the print's averages
(conclusions (1)-(2) of `exists_towerLevelLineSum_rows_of_plaquette`) at a field whose plaquettes
are small within `rP ℓ(y)` of the sites `y` of positive layer only: a row of level `0` is the
coordinate of its bond, for both line sums.

* `levelLineSumMatrix_mulVec_apply_of_level_zero`;
* `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near`;
* `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_near`;
* `exists_towerLevelLineSum_rows_of_near`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

/-- **A row of level `0` of the covariant line sums is the coordinate of its bond.** -/
theorem levelLineSumMatrix_mulVec_apply_of_level_zero {n : ℕ} [NeZero n]
    {S : Finset (ι → ZMod n)} (o : List ι) {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (r : LevelBond S L k Ω × κ) (hr : (r.1.1.1.1 : ℕ) = 0) :
    (levelLineSumMatrix S o L k Ω V *ᵥ v) r = v ((r.1.1.1.2, r.1.1.2), r.2) := by
  rw [levelLineSumMatrix_mulVec, hr]
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦
    funext fun ν ↦ by simp [blockCorner]
  have hbt : ∀ z : ι → ZMod n, blockTransport o L 0 V z = 1 := fun z ↦ by
    have h0 : axialWord o (fun μ ↦ (((z μ - blockCorner L 0 z μ).val : ℕ) : ℤ)) = [] :=
      List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
    rw [blockTransport, h0, pathHolonomy_nil]
  simp [levelLineSum, hbc, hbt, lineTransport_zero, sum_filter, euclideanField]

omit [Fintype κ] [DecidableEq κ] in
/-- `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ` at a positive level, from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ R + 1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near {A : Type*}
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {S : Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) (hϱ : (R + 1) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ ε₀ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : (L : ℝ) ^ 2 * ε₁ ≤ ε₀) {rP : ℝ} (hrP : R + 1 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {j : ℕ} (hj1 : 1 ≤ j) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : torusDist p.site y ≤ R * layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod n))) y) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ε₀ / layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ 2 := by
  rw [layerScale, layer_const_univ] at hp ⊢
  exact (norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near hΩ hsep hL hR hϱ hε₁ hrP hU
    hj1 hb p hp).trans (div_le_div_of_nonneg_right hε (by positivity))

/-- `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond` at a bond of a positive
level, from the plaquettes within `rP ℓ(y)` of a site `y` of positive layer,
`rP ≥ (d + 1) (3 s + 5 L + 2) + 1`. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_near
    {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {j : ℕ}, 1 ≤ j → j ≤ K →
    ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) a :
              ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L j
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)‖ ^ 2 ≤
          (2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖)) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2) * (L : ℝ) ^ ((Fintype.card ι + 2) * j) *
            blockPairSum (towerIndex L N K (K - j))
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff (ι := ι)
      (A := A) (κ := κ) (by omega : 2 ≤ L) b hτ hb
  refine ⟨χ, hχ, r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ ε₀ hε hC hρ hεr s hs hsN hϱ rP hrP
    hU E hE hdE j hj1 hjK S y μ hb o ho ho' ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hcd : c.dir = μ := rfl
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs, hcd]
    exact hb
  obtain ⟨W, hW⟩ := H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀
    hC hρ hεr hs hsN hE (by norm_num : (0 : ℝ) ≤ 3)
    (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE)
    (Nat.sub_le K j) c (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near hΩ hsep
      (by omega) hR hϱ hε₁ hε hrP hU hj1 hc p hp) ho ho'
  refine ⟨W, fun Y ↦ ?_⟩
  have h := hW Y
  rw [Nat.sub_sub_self hjK, hcs, hcd] at h
  refine h.trans (le_of_eq ?_)
  rw [show (L : ℝ) ^ ((Fintype.card ι + 2) * j) = ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) by
    rw [← pow_mul, Nat.mul_comm]]
  ring

/-- **At a row of level `0` the print's average and the covariant line sum agree**: both are the
coordinate of the bond. -/
theorem norm_sq_toLp_mulVec_sub_one_levelLineSumMatrix_of_level_zero {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι)
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) (hc : (c.1.1.1 : ℕ) = 0)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) - ((1 : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
      (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ v) (c, i)))‖ ^ 2 = 0 := by
  have e : (fun i ↦ (Q *ᵥ v) (c, i)) = fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ v) (c, i) :=
    funext fun i ↦ by
      rw [towerLevelLineSum_mulVec_apply_of_level_zero b univ U hQ v (c, i) hc,
        levelLineSumMatrix_mulVec_apply_of_level_zero o V v (c, i) hc]
  rw [e]
  simp

section Instance

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

open scoped Matrix.Norms.L2Operator in
/-- **The rows of the print's averages from the plaquettes near the positive layers**: for
`L ≥ 3` and every `q > 0` there are `α₁ > 0`, `ϱ₂`, `r_Q` and `ν₁`, bound before the volume, the
depth, the geometry, the separation, the order of the directions and the background, such that at
every background `W` with `‖W(∂p) - 1‖ ≤ α₁ ℓ(p)⁻²` on the plaquettes within `rP ℓ(y)` of a site
`y` of positive layer, `rP ≥ r_Q`, conclusions (1) and (2) of
`exists_towerLevelLineSum_rows_of_plaquette` hold for the matrix `Q` of the print's averages: the
rows read the ball of radius `R L^{j(c)}`, `R = 2 (d + 1) L`, and each is within
`q (L^{j(c)})^{(d+2)/2}` of one unitary times the covariant row (at level `0` both are the
coordinate of the bond). -/
theorem exists_towerLevelLineSum_rows_of_near [Nonempty ι] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {q : ℝ} (hq : 0 < q) :
    ∃ α₁ ϱ₂ rQ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (rP : ℝ), rQ ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (𝔼 →L[ℂ] 𝔼), ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) - (Wc : 𝔼 →L[ℂ] 𝔼)
            (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦ 𝒜 (W l)) *ᵥ v)
              (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) := by
  obtain ⟨χ₁, hχ₁, r₁, hr₁, H1⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_near (ι := ι)
      (A := A) (κ := κ) hL b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hnb : 0 ≤ ∑ a, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, h5⟩ :=
    exists_pos_rowCompare_smallness (ι := ι) A L hr₁
      (f := (fun ε ↦ 2 * (2 * (Fintype.card κ *
        (χ₁ * (blockSumCompareConst ι A L ε
            ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε) *
          Real.exp (blockSumCompareConst ι A L ε
            ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε))) * ∑ a', ‖b a'‖) *
        (2 * χ₁ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2))) * ε * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) *
              ∑ a', ‖b a'‖)) +
      2 * ((4 * ∑ a, ∑ a', ‖τᵣ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
        ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
          2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε))) ^ 2)))
      (by unfold blockSumCompareConst; fun_prop) (by simp [blockSumCompareConst]) (c := q ^ 2)
      (by positivity)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = stepBlockSumConst ι A L *
      (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
        (Fintype.card ι + 1) ^ 2))) * ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity))
      hε₀.le) (by positivity)
  have hdE : (Fintype.card ι : ℝ) * E ≤ 1 := by
    rw [hEdef]
    exact h4.le
  have hLL : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
  have hB0 : 0 ≤ blockSumCompareConst ι A L ε₀
      ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
        (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    unfold blockSumCompareConst
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (add_nonneg (add_nonneg
      (by positivity) (by positivity)) (div_nonneg (by positivity) hLL))) hLL
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * (Fintype.card κ *
      (χ₁ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2)) * ε₀) *
        Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2)) * ε₀))) * ∑ a', ‖b a'‖) *
      (2 * χ₁ * (1 + 3 * E) * ∑ a', ‖b a'‖)) +
    2 * ((4 * ∑ a, ∑ a', ‖τᵣ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
      ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁def]
    refine add_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hχ₁.le (mul_nonneg hB0 (Real.exp_pos _).le)) hnb))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hχ₁.le) (by linarith)) hnb)))
      (mul_nonneg zero_le_two (sq_nonneg _))
  have hqC : 2 * C₁ ≤ q ^ 2 := by
    rw [hC₁def, hEdef]
    exact h5.le
  refine ⟨ε₀ / (L : ℝ) ^ 2, (((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1) * L,
    ((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1,
    2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1),
    div_pos hε₀ (by positivity), fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W rP hrP hW Q hQ ↦
      ?_⟩
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    (by omega : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ N).trans
      (Nat.le_mul_of_pos_left N (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have hα0 : (0 : ℝ) ≤ ε₀ / (L : ℝ) ^ 2 := (div_pos hε₀ (by positivity)).le
  have hε : (L : ℝ) ^ 2 * (ε₀ / (L : ℝ) ^ 2) ≤ ε₀ := le_of_eq (by field_simp)
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  have hR1 : (Fintype.card ι : ℝ) + 1 ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have hd : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by positivity
    rw [hRc]
    calc (Fintype.card ι : ℝ) + 1 = ((Fintype.card ι : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((Fintype.card ι : ℝ) + 1) * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL3]) hd
      _ = 2 * ((Fintype.card ι : ℝ) + 1) * L := by ring
  refine ⟨fun c x hx ↦ towerLevelLineSum_block_eq_zero_of_lt_dist b hkK W hQ hR1 c x hx,
    fun c ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (c.1.1.1 : ℕ) with hj0 | hj1
  · refine ⟨1, fun v ↦ ?_⟩
    rw [norm_sq_toLp_mulVec_sub_one_levelLineSumMatrix_of_level_zero b W _ o hQ c hj0 v]
    positivity
  · have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
    have hj1' : 1 ≤ (c.1.1.1 : ℕ) := hj1
    subst hC₁def
    refine (H1 N K hN1 hgeom.nested hsep W hα0 hε h1.le h2 h3
      (s := 8 * Fintype.card ι + 6) le_rfl hN2 hϱ hrP hW (E := E) hEdef.ge hdE
      (j := (c.1.1.1 : ℕ)) hj1' hj (S := univ) (y := c.1.1.2) (μ := c.1.2) c.2 ho ho').elim
      fun Wc hWc ↦ ⟨Wc, fun v ↦ ?_⟩
    exact (norm_sq_towerLevelLineSum_row_sub_le_of_real b hkK W (fun l ↦ 𝒜 (W l)) o hQ c hC₁ hR1
      Wc hWc v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqC
        (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end Instance

/-- info:
'LatticeGauge.Multiscale.levelLineSumMatrix_mulVec_apply_of_level_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.levelLineSumMatrix_mulVec_apply_of_level_zero

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_near

/-- info:
'LatticeGauge.Multiscale.exists_towerLevelLineSum_rows_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_towerLevelLineSum_rows_of_near

/-- info:
'LatticeGauge.Multiscale.norm_sq_toLp_mulVec_sub_one_levelLineSumMatrix_of_level_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_sq_toLp_mulVec_sub_one_levelLineSumMatrix_of_level_zero

end LatticeGauge.Multiscale
