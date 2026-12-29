/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageNear

/-!
# The `1`-form operator of a domain from the regularity on the domain only

T. Bałaban, CMP 99 (1985), 389, Theorem 3.11 asks (3.35) on `Ω₀` only (p. 396). With the operator
of the domain read as the Hessian of the action of its plaquettes (CMP 102 (1985), 277, (5)), the
lower bound reads only the plaquettes near the positive layers, and these lie in `Ω₀` once `Ω₀ᶜ`
is far from `Ω₁`.

* `mem_of_mem_pathLinks_of_near`: the plaquettes near the positive layers lie in `S`;
* `exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem`: the lower
  bound with (3.35) on the plaquettes of `S` only.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The plaquettes near the positive layers are plaquettes of `S`**: if `Sᶜ` is farther than `ϱ`
from `Ω 1` and `ϱ ≥ rP L + 4`, every link of a plaquette within `rP ℓ(y)` of a site `y` of positive
layer has its base site in `S`. -/
theorem mem_of_mem_pathLinks_of_near {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {rP : ℝ} (hϱ : rP * L + 4 ≤ ϱ) {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : ∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y)
    {l : LatticeLink (ι → ZMod n) ι} (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
    l.site ∈ S := by
  obtain ⟨y, hy0, hyd⟩ := hp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hl4 : torusDist p.site l.site ≤ 4 :=
    (torusDist_le_of_mem_pathLinks hl).trans (by simp [squareWord])
  have hly : torusDist y l.site ≤ 4 + rP * layerScale L k Ω y := by
    have t := torusDist_triangle y p.site l.site
    rw [torusDist_comm y p.site] at t
    linarith
  have hy1 : y ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl hy0
  by_contra hlS
  rcases Nat.lt_or_ge 1 (layer k Ω y) with h2 | h1
  · have hp1 : (1 : ℝ) ≤ (L : ℝ) ^ (layer k Ω y - 1) := one_le_pow₀ hL1
    have hpow : (L : ℝ) ^ layer k Ω y = L * (L : ℝ) ^ (layer k Ω y - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hm := mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (layer k Ω y - 1))
    rw [layerScale, hpow] at hly
    have hxw : torusDist y l.site ≤ ϱ * (L : ℝ) ^ (layer k Ω y - 1) := by nlinarith
    have hlay := sub_one_le_layer_of_torusDist_le hgeom.nested hsep hxw
    exact hlS (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
  · have hj : layer k Ω y = 1 := by omega
    have h := hsepS l.site hlS y hy1
    have hd := dist_le_torusDist l.site y
    rw [torusDist_comm] at hd
    rw [layerScale, hj, pow_one] at hly
    nlinarith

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

attribute [local instance] instDecidableEqLevelBondRows in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396: no constraint on `U` outside `Ω₀`); `Sᶜ` farther than `ϱ` from `Ω₁` (the print's `Ω₀`
is the union of the blocks within `RM` of `Ω₁`, p. 396). READINGS, as in
`exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on`: (3.35) in its
plaquette form; the line sums the carrier's block-sum averages, a reading of `Q_j(U)` of (3.15);
the volume hypotheses and `L ≥ 3`. NO PRINTED COUNTERPART for the constant: Theorem 3.11
(p. 416) is qualitative.

**The `1`-form operator of `Ω₀` at the Hessian of the action of its plaquettes is bounded below,
uniformly, from the regularity on `Ω₀` only** (Theorem 3.11 with (3.26)–(3.27)): there are `C > 0`,
`ϱ₀`, `ε₁ > 0`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, `v`, such that
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (H_P + D R Dᴴ + Qᴴ W Q)↾S v⟩` whenever `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on the
plaquettes `p` of `P`, those each link of which has an end in `S`. -/
theorem exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C ϱ₀ ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ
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
            Subtype.val Subtype.val *ᵥ v)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on_of_near
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K₃ * (1 + 8 * Fintype.card ι / a) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos hK₃ (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) ha.le))
  have hd : (0 : ℝ) ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by positivity
  have h1 : 0 < 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1 := by linarith
  have hε₂ : 0 < (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos two_pos hc0) h1)
  have hκ : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (2 * c)⁻¹ := by
    calc 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) *
          (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min hε₁.le hε₂.le) h1.le
      _ = (2 * c)⁻¹ := by
        rw [mul_inv (2 * c), mul_comm, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    positivity
  refine ⟨2 * c, max (max ϱ₀ (4 * (L : ℝ))) (R * L + 4),
    min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹,
    mul_pos two_pos hc0, lt_min hε₁ hε₂,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ v ↦ ?_⟩
  have hϱR := (le_max_right _ _).trans hϱ
  have hϱ0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ3 : (3 : ℝ) < ϱ := by
    linarith only [mul_nonneg hR0 (Nat.cast_nonneg L : (0 : ℝ) ≤ L), hϱR]
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ R * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱR hp hl)⟩)).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h3 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U R hR.ge hnear S hS
    (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := by linarith
      exact_mod_cast h1.trans (hsepS x hx y hy)) Q hQ
  have key := sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le b τ htr
    hb U Ω S (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q ha
    (fun w r hr ↦ towerLevelLineSum_mulVec_apply_of_level_zero b S U hQ w r hr)
    (fun r i h ↦ isLevelBond_zero_of_covariantCurlMatrixOn_ne hgeom.nested
      (fun x hx y hy ↦ lt_of_lt_of_le (hϱ3.trans (hsepS x hx y hy)) (dist_le_torusDist x y))
      _ r i h)
    (lt_min hε₁ hε₂).le (by omega) hgeom.nested hsep hϱ4 hU hK₃ (by rw [← hc]; exact hκ) h3 v
  rw [← hc] at key
  exact key

end Domain

end LatticeGauge.Multiscale
