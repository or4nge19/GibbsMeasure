/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineLowerBound

/-!
# The operator of the `1`-forms with the print's averages is bounded below

AGAINST THE PRINT'S SETTING, FIRST: the print's operator `Δ_a = Δ + D R D* + Q* a Q`
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is taken with Dirichlet conditions on
`Ω₀ᶜ`; here the first domain is the whole torus. The averaging of the gauge functions is the
print's `Q'_j(U)` of (3.18)–(3.19), p. 393 (the cell matrix of `gaugeAverageKernel`, every contour
family); the part `Δ' - Δ'_π` of the print's operator is absent (the curl part is `½ Cᴴ C`); the
hypothesis on the background is the plaquettes only, weaker than (3.35). NO PRINTED COUNTERPART:
the print's Theorem 3.11 (p. 416) states the positivity without a bound.

* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_plaquette_map`: in a
  representation `ρ` with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, with the covariant line sums of (3.16)
  (`levelLineSumMatrix`, ANOTHER OBJECT than the print's `Q_j(U)`):
  `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩`, constants before the volume, the depth, the domains, the contour
  family and the background;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`:
  in the adjoint representation, with the print's line sums (the carrier's block-sum averages
  `Q^B_{K-j}(U)` on the bonds of the levels, a READING of `Q_j(U)` of (3.15), as a matrix given by
  its entries): the same bound, `L ≥ 3`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter
open scoped Real Topology

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ`; here the first domain is the whole torus. The averaging of the gauge
functions is the print's `Q'_j(U)` of (3.18)–(3.19), p. 393, in a representation `ρ`; the line sums
are the covariant model of (3.16) (`levelLineSumMatrix`), ANOTHER OBJECT than the print's `Q_j(U)`;
the part `Δ' - Δ'_π` of the print's operator is absent; the plaquettes only, weaker than (3.35);
the volume hypothesis `4 L^k ≤ L^K N`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print
is qualitative.

**The operator of the `1`-forms with the print's average of gauge transformations at a background
with small plaquettes is bounded below in the scale norm, uniformly in the volume, the depth, the
domains, the contour family and the background**: for `L ≥ 2` and `a > 0` there are `K₃ > 0`,
`ϱ₀` and `ε₁ > 0`, bound after `ρ`, `C_ρ`, `L` and `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`,
`F`, `U` and `v`, such that on every multiscale geometry of depth `k ≤ K` on the tower torus with
`4 L^k ≤ L^K N`, separated by `ϱ ≥ ϱ₀`, for every contour family and every `U` with
`‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, for every `v` on the `1`-form coordinates of the torus,
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩`, `T = multiscaleOneFormOperator univ L k Ω (ρ ∘ U) Q' Q a` with `Q'`
the cell matrix of the print's kernel of `U` in `ρ` and `Q` the covariant line sums of `ρ ∘ U`.
The instance at the frame `contourFrame` of the tower (0.4), whose kernel is the print's average
(`exists_isUniformAveragingFrame_contourFrame`), of the frame-generic
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_plaquette_map
    {B : Type*} [CStarAlgebra B] (ρ : unitary B →* unitary (𝔼 →L[ℂ] 𝔼)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary B, ‖(ρ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cρ * ‖(u : B) - 1‖)
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → 4 * L ^ k ≤ towerSize L N K →
      o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (ρ ∘ U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
            (levelLineSumMatrix univ o L k Ω (ρ ∘ U)) a *ᵥ v)) := by
  obtain ⟨γ, ε₀, ϱ₁, -, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₀ hC hCρ hρ hL ha
  exact ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ k Ω o hgeom hkK h4L ho ho' ϱ hϱ hsep F hF U hU v ↦
    H N K k Ω o hgeom hkK (Nat.zero_le _) h4L ho ho' ϱ hϱ hsep F hF U ε₁ hε₁.le le_rfl hU v⟩

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ`; here the first domain is the whole torus. The averaging of the gauge
functions is the print's `Q'_j(U)` of (3.18)–(3.19), p. 393, in the adjoint representation `R` of a
trace-orthonormal basis of `selfAdjoint A`, for every contour family; the line sums are the
print's: the carrier's block-sum averages `Q^B_{K-j}(U)` (a READING of `Q_j(U)` of (3.15)), the
matrix `Q` given by its entries; the part `Δ' - Δ'_π` of the print's operator is absent; the
hypothesis on the background is the plaquettes only, `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, in the place of
CMP 99 (3.35); the volume hypotheses `4 L^k ≤ L^K N`, `2 ((2 d + 3) L + 1) ≤ L N`,
`2 (8 d + 7) ≤ N`; `L ≥ 3`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is
qualitative.

**The operator of the `1`-forms with the print's averages at a background with small plaquettes
is bounded below in the scale norm, uniformly in the volume, the depth, the domains, the contour
family and the background**: for `L ≥ 3` and `a > 0` there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound
after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `Q` and `v` (the
constants depend on `b` and the colour algebra), such that on every multiscale geometry of depth
`k ≤ K` on the tower torus separated by `ϱ ≥ ϱ₀`, for every contour family, at every `U` with
`‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, for the matrix `Q` of the print's line sums and every `v` on the
`1`-form coordinates of the torus, `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩`,
`T = multiscaleOneFormOperator univ L k Ω (R ∘ U) Q'(U) Q a`, `Q'(U)` the cell matrix of the
print's kernel of `U` in `R`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
          (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₁, ϱ₁, ε₃, hK₁, hε₃, H1⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨χ, -, r, hr, H2⟩ :=
    exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add (ι := ι) (A := A)
      (κ := κ) hL b hτ hb
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  -- the smallness of `ε₀` by continuity at `0`
  have hev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < c := fun f hf h0 c hc ↦
    (hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))
  have ev1 := hev (fun ε ↦ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε)
    (by fun_prop) (by simp) (1 / 3) (by norm_num)
  have ev2 := hev (fun ε ↦ 2 * ε) (by fun_prop) (by simp) (stepCompareRadius ι A L)
    (stepCompareRadius_pos L)
  have ev3 := hev (fun ε ↦ 8 * (Fintype.card ι + 1) ^ 2 * ε) (by fun_prop) (by simp) r hr
  have ev4 := hev (fun ε ↦ (Fintype.card ι : ℝ) * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) (by fun_prop) (by simp) 1
    one_pos
  have ev5 := hev (fun ε ↦ ε / (L : ℝ) ^ 2) (by fun_prop) (by simp) (min ε₃ εa)
    (lt_min hε₃ hεa)
  have ev6 := hev (fun ε ↦ K₁ * (16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε) *
            Real.exp (blockSumCompareConst ι A L ε
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
              2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε))) ^ 2)))
    (by unfold blockSumCompareConst; fun_prop) (by simp [blockSumCompareConst]) (1 / 2)
    (by norm_num)
  obtain ⟨ε₀, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hpos⟩ :=
    (((((((ev1.and ev2).and ev3).and ev4).and ev5).and ev6).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have hpos' : 0 < ε₀ := hpos
  have hε₁ : 0 < ε₀ / (L : ℝ) ^ 2 := div_pos hpos' (by positivity)
  have h5' : ε₀ / (L : ℝ) ^ 2 < min ε₃ εa := h5
  refine ⟨8 * K₁, max (max ϱ₁ (((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) :
      ℝ) + 5 * L + 2)) + 1) * L)) ϱa, ε₀ / (L : ℝ) ^ 2, by linarith, hε₁,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU Q hQ v ↦ ?_⟩
  obtain ⟨hϱ12, hϱa⟩ := max_le_iff.1 hϱ
  obtain ⟨hϱ1, hϱ2⟩ := max_le_iff.1 hϱ12
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₃ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₃ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (h5'.le.trans (min_le_left _ _)) (sq_nonneg _))
  -- the operator with the covariant line sums at the print's average
  have hS : ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₁ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (fun l ↦
          selfAdjoint.adjointColour b τ hτ hb (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb)))
        (levelLineSumMatrix univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) a *ᵥ
          v)) :=
    H1 N K k Ω o hgeom hkK h4L ho ho' ϱ hϱ1 hsep F hF U hU₃ v
  -- the Landau projection of the print's average at the coupling `a` is a star projection
  obtain ⟨-, -, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U (ε₀ / (L : ℝ) ^ 2) hε₁.le
    (h5'.le.trans (min_le_right _ _)) hU
  have hP : IsStarProjection (multiscaleLandauProjection univ L k Ω (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (U l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) a) :=
    isStarProjection_multiscaleLandauProjection univ (hKa univ (fun x _ ↦ mem_univ x)).1
  -- the forms of the two operators
  have hT : ∀ Q' : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q' a *ᵥ v)) =
        1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
              (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
                (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ
            (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
              κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q' *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) r‖ ^ 2 := fun Q' ↦ by
    rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective]
    exact re_star_dotProduct_half_gaugeFixed_mulVec ((torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id (Subtype.val :
          {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N
              K)))} → (ι → ZMod (towerSize L N K)) × κ)) (covariantCurlMatrix (Pi.single · 1)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) Q'
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq _
  have hTc := hT (levelLineSumMatrix univ o L k Ω (fun l ↦
    selfAdjoint.adjointColour b τ hτ hb (U l)))
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq] at hTc
  rw [hTc] at hS
  rw [hT Q]
  -- the covariant energy against the print's at the extension of `v`
  have hR0 : (0 : ℝ) ≤ (((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L
      + 2)) := by positivity
  have h3c := H2 N K hN hkK Ω U hpos'.le h1.le h2 h3 le_rfl hN2 le_rfl h4.le
    (fun j _ y μ hlb p hp ↦ by
      have h := norm_plaquetteHolonomy_sub_one_le_of_isLevelBond hgeom.nested hsep
        (by omega : 1 ≤ L) hR0 hϱ2 hε₁.le hU hlb p hp
      rwa [show (L : ℝ) ^ 2 * (ε₀ / (L : ℝ) ^ 2) = ε₀ by field_simp] at h)
    ho ho' ha.le Q hQ (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N
        K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)
  have hext := sum_mul_norm_sq_extend Subtype.val_injective
    (fun x : (((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ (layerScale L k Ω x.1.1 ^ 2)⁻¹) v
  rw [hext] at h3c
  -- the absorption
  have hF0 : 0 ≤ 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
      ∑ x, ‖(multiscaleLandauProjection univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
        (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ
          (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
            κ → (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW0 : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      0 ≤ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a := fun r ↦ by
    unfold levelBondWeight
    exact div_nonneg ha.le (by positivity)
  have hE0 : 0 ≤ ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ (Function.extend
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) r‖ ^ 2 :=
    sum_nonneg fun r _ ↦ mul_nonneg (hW0 r) (sq_nonneg _)
  have hS0 : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  generalize 16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
              2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2) = C' at h3c h6
  have := mul_le_mul_of_nonneg_left h3c hK₁.le
  have := mul_le_mul_of_nonneg_right h6.le hS0
  nlinarith [mul_nonneg hK₁.le hF0, mul_nonneg hK₁.le hE0]

end LatticeGauge.Multiscale
