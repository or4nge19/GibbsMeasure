/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormLowerBoundBackground

/-!
# The operator of the `1`-forms with the print's line sums at a background is bounded below

AGAINST THE PRINT'S SETTING, FIRST: the print's operator `Δ_a = Δ + D R D* + Q* a Q`
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is taken with Dirichlet conditions on
`Ω₀ᶜ`; here the first domain is the whole torus. The line sums are the print's: the carrier's
block-sum averages `Q^B_{K-j}(U)` (a READING of `Q_j(U)` of (3.15)) on the bonds of the levels,
as a matrix `Q` given by its entries (the pattern of `towerLineSum_mulVec`; an expression, no
definition). The averaging `Q'` of the gauge functions is still the covariant model (the axial
cell sums `layerCellSumMatrix`), ANOTHER OBJECT than the print's `Q'_j(U)` of (3.19); the part
`Δ' - Δ'_π` of the print's operator is absent. NO PRINTED COUNTERPART: the print's Theorem 3.11
(p. 416) is qualitative.

* `towerLevelLineSum_mulVec`: the rows of `Q` on the coordinates of a field;
* `sum_levelBondWeight_mul_norm_towerLevelLineSum_mulVec_sq`: the weighted energy of `Q` is the
  print's averaging energy (3.16) at a field;
* `exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add`: for every complex
  `1`-form `v`, `E_cov(v) ≤ 4 ∑_b W_b ‖(Q v)_b‖² + 16 d a B ∑ ℓ⁻² ‖v‖²` (real and imaginary parts);
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_towerLevelLineSum_of_plaquette`: for
  `L ≥ 3` and `a > 0` there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound before the volume, the depth,
  the domains and the background, with `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T(U) v⟩`,
  `T(U) = multiscaleOneFormOperator univ L k Ω (R ∘ U) Q'(R ∘ U) Q a`, at every background with
  `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`.
-/

@[expose] public section

open Finset Matrix Filter
open scoped Real Topology

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; here the bonds of the levels of the torus. The rows are the carrier's
block-sum averages (a READING of `Q_j(U)` of (3.15)).

**The print's line sums as a matrix on the bonds of the levels**: if `Q` has the entries
`L^{dj}` times the entries of `Q^B_{K-j}(U)` in the coordinates `levelBasis b` on the row of the
bond `(j, y, μ)`, then `Q` reads the coordinates of a field `Y` as `L^{dj} Q^B_{K-j}(U) Y` at the
coarse link of the corner `y`. -/
theorem towerLevelLineSum_mulVec {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Q : Matrix (LevelBond (univ :
        Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (r : LevelBond (univ : Finset
        (ι → ZMod (towerSize L N K))) L k Ω × κ) :
    (Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r =
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        b.repr (towerBlockSumAverage contourFamily U (K - r.1.1.1.1) Y
          ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ) := by
  subst hQ
  set M := LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
    (towerBlockSumAverage contourFamily U (K - r.1.1.1.1)) with hM
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K)
    (levelBasis b (K - r.1.1.1.1)) (towerBlockSumAverage contourFamily U (K - r.1.1.1.1)) Y)
    (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
  rw [← hM, levelBasis_repr_apply] at h
  rw [← h]
  simp only [mulVec, dotProduct, of_apply, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [mul_sum]
  refine Fintype.sum_equiv ((LatticeLink.equivProd.prodCongr (Equiv.refl κ)).symm) _ _
    fun p ↦ ?_
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    levelBasis_repr_apply]
  push_cast
  rw [mul_assoc]
  rfl

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; here the bonds of the levels of the torus.

**The weighted energy of the print's line sums is the averaging energy (3.16) of the print** at a
field `Y`: `∑_b W_b ‖(Q Y)_b‖² = ∑_{j ≤ k} ∑_{(y, μ) ∈ Λ_j} a (L^j)^{-d-4}
‖L^{dj} Q^B_{K-j}(U) Y (y, μ)‖²`. -/
theorem sum_levelBondWeight_mul_norm_towerLevelLineSum_mulVec_sq {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L
        N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Q : Matrix (LevelBond (univ :
        Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) (a : ℝ)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r‖ ^ 2 =
      ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω j y μ then
          levelBondWeight (Fintype.card ι) L j a *
          ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun α ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y
              ⟨towerIndex L N K (K - j) y, μ⟩) α : ℂ))‖ ^ 2 else 0) := by
  simp only [towerLevelLineSum_mulVec b U Q hQ Y]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω, ∑ α, levelBondWeight
      (Fintype.card ι) L r.1.1.1 a *
      ‖(((L : ℝ) ^ (Fintype.card ι * (r.1.1.1 : ℕ)) *
        b.repr (towerBlockSumAverage contourFamily U (K - r.1.1.1) Y
          ⟨towerIndex L N K (K - r.1.1.1) r.1.1.2, r.1.2⟩) α : ℝ) : ℂ)‖ ^ 2 =
      levelBondWeight (Fintype.card ι) L r.1.1.1 a *
        ‖((L : ℝ) ^ (Fintype.card ι * (r.1.1.1 : ℕ))) • WithLp.toLp 2 (fun α ↦ (b.repr
          (towerBlockSumAverage contourFamily U (K - r.1.1.1) Y
            ⟨towerIndex L N K (K - r.1.1.1) r.1.1.2, r.1.2⟩) α : ℂ))‖ ^ 2 := fun r ↦ by
    rw [← mul_sum]
    congr 1
    rw [norm_smul, mul_pow, norm_toLp_ofReal_sq, mul_sum]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [sum_congr rfl fun r _ ↦ h1 r]
  rw [← Finset.sum_subtype (univ.filter fun r : (Fin (k + 1) × (ι → ZMod (towerSize L N K))) × ι ↦
      IsLevelBond univ L k Ω r.1.1 r.1.2 r.2) (fun r ↦ by simp)
    (fun r ↦ levelBondWeight (Fintype.card ι) L r.1.1 a *
      ‖((L : ℝ) ^ (Fintype.card ι * (r.1.1 : ℕ))) • WithLp.toLp 2 (fun α ↦ (b.repr
          (towerBlockSumAverage contourFamily U (K - r.1.1) Y
            ⟨towerIndex L N K (K - r.1.1) r.1.2, r.2⟩) α : ℂ))‖ ^ 2), sum_filter]
  simp only [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]

/-- `exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add` from the plaquettes
near the bonds of the positive levels only. -/
theorem exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add_of_pos {L : ℕ}
    [NeZero L]
    (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    (∀ j ≤ k, 1 ≤ j → ∀ y μ, IsLevelBond univ L k Ω j y μ →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site y ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₀ / ((L : ℝ) ^ j) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) → ∀ {a : ℝ}, 0 ≤ a →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
        (towerSize L N K)) × ι) × κ) ℂ,
    (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ v : (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a v ≤
        4 * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ v) r‖ ^ 2 +
        16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
          ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_lineAverageEnergy_adjointColour_le_of_levelBond_of_pos (ι := ι) (A := A) (κ := κ) hL b hτ
      hb
  refine ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE hU o ho ho'
    a ha Q hQ v ↦ ?_⟩
  -- the real and the imaginary part of `v` as fields
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∀ l α, b.repr (Y₁ l) α = (v ((l.site, l.dir), α)).re :=
    ⟨fun l ↦ b.equivFun.symm (fun α ↦ (v ((l.site, l.dir), α)).re), fun l α ↦ by
      change b.repr (b.equivFun.symm _) α = _
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∀ l α, b.repr (Y₂ l) α = (v ((l.site, l.dir), α)).im :=
    ⟨fun l ↦ b.equivFun.symm (fun α ↦ (v ((l.site, l.dir), α)).im), fun l α ↦ by
      change b.repr (b.equivFun.symm _) α = _
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  have hc₁ : (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) = fun r ↦ ((v r).re : ℂ) := by
    funext r
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) (hY₁ _ _)
  have hc₂ : (fun r ↦ (b.repr (Y₂ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) = fun r ↦ ((v r).im : ℂ) := by
    funext r
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) (hY₂ _ _)
  have hv : v = (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) + Complex.I • (fun r ↦ (b.repr (Y₂
      ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) := by
    rw [hc₁, hc₂]
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (v r)).symm
  -- the covariant energy of `v` by those of its parts
  have key : ∀ x y : 𝔼, ‖x + Complex.I • y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
    have h := norm_add_le x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hcov : lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a v
      ≤
      2 * lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a (fun
          r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) +
        2 * lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a
            (fun r ↦ (b.repr (Y₂ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) := by
    rw [hv]
    unfold lineAverageEnergy
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ ?_
    split_ifs
    · rw [levelLineSum_add, levelLineSum_smul]
      have hw : 0 ≤ levelBondWeight (Fintype.card ι) L j a := by
        unfold levelBondWeight
        exact div_nonneg ha (by positivity)
      have := mul_le_mul_of_nonneg_left (key (levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour
          b τ hτ hb (U l)) (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)
        (levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) (fun r ↦ (b.repr (Y₂
            ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)) hw
      linarith
    · simp
  -- the print's energy of `v` is the sum of those of its parts
  have hQr : ∀ r p, Q r p = (((Q r p).re : ℝ) : ℂ) := fun r p ↦ by
    rw [hQ, of_apply, Complex.ofReal_re]
  have hEP : ∀ r, ‖(Q *ᵥ v) r‖ ^ 2 =
      ‖(Q *ᵥ (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) r‖ ^ 2 + ‖(Q *ᵥ (fun r ↦ (b.repr (Y₂
          ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) r‖ ^ 2 := fun r ↦ by
    have e1 : (Q *ᵥ (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) r = ((∑ p, (Q r p).re * (v p).re
        : ℝ) : ℂ) := by
      rw [hc₁]
      simp only [mulVec, dotProduct, Complex.ofReal_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Complex.ofReal_mul, ← hQr r p]
    have e2 : (Q *ᵥ (fun r ↦ (b.repr (Y₂ ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) r = ((∑ p, (Q r p).re * (v p).im
        : ℝ) : ℂ) := by
      rw [hc₂]
      simp only [mulVec, dotProduct, Complex.ofReal_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Complex.ofReal_mul, ← hQr r p]
    have ev : (Q *ᵥ v) r = ((∑ p, (Q r p).re * (v p).re : ℝ) : ℂ) +
        ((∑ p, (Q r p).re * (v p).im : ℝ) : ℂ) * Complex.I := by
      simp only [mulVec, dotProduct, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hQr r p]
      conv_lhs => rw [← Complex.re_add_im (v p)]
      ring
    rw [ev, e1, e2, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsplit : ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ v) r‖ ^ 2 = ∑ r,
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩)
      r.2 : ℂ))) r‖ ^ 2 + ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ (fun r ↦
      (b.repr (Y₂ ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) r‖ ^ 2 := by
    simp only [hEP, mul_add, sum_add_distrib]
  -- the weighted norms of the parts
  have hnorm : ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₁ l) α :
      ℂ)) : 𝔼)‖ ^ 2 +
      ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₂ l) α : ℂ)) : 𝔼)‖ ^
          2 =
      ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
    rw [← sum_add_distrib]
    have e : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₁ l) α : ℂ)) : 𝔼)‖ ^ 2
            +
          (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₂ l) α : ℂ)) : 𝔼)‖ ^
              2 =
        ∑ α, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖v ((l.site, l.dir), α)‖ ^ 2 := fun l ↦ by
      rw [norm_toLp_ofReal_sq, norm_toLp_ofReal_sq, ← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun α _ ↦ ?_
      rw [hY₁, hY₂, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [sum_congr rfl fun l _ ↦ e l, Fintype.sum_prod_type]
    exact Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ rfl
  have h1 := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE hU ho ho' ha Y₁
  have h2 := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE hU ho ho' ha Y₂
  have hP1 := sum_levelBondWeight_mul_norm_towerLevelLineSum_mulVec_sq b U Q hQ a Y₁
  have hP2 := sum_levelBondWeight_mul_norm_towerLevelLineSum_mulVec_sq b U Q hQ a Y₂
  have hnorm' : 16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
      (∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₁ l) α : ℂ)) : 𝔼)‖
          ^ 2 +
        ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y₂ l) α : ℂ)) : 𝔼)‖
            ^ 2) =
      16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
        ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by rw [hnorm]
  linarith [hcov, h1, h2, hP1, hP2, hsplit, hnorm']

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; here the first domain is the whole torus. NO PRINTED COUNTERPART: the
covariant line sums (ANOTHER OBJECT) against the print's (a READING of `Q_j(U)` of (3.15)); `L ≥ 3`;
the plaquette bound `ε₀ L^{-2j}` near every bond of the level `j`, in the place of CMP 99 (3.35).

**The covariant averaging energy of a complex `1`-form against the print's**: there are `χ > 0`
and `r > 0`, bound after `L`, `b`, `τ` and before `N`, `K`, the depth, the domains, the field, `a`
and `v`, such that for every complex `1`-form `v`,
`lineAverageEnergy (R ∘ U) a v ≤ 4 ∑_b W_b ‖(Q v)_b‖² + 16 d a B ∑_x ℓ(x)⁻² ‖v x‖²`, `B` as in
`exists_lineAverageEnergy_adjointColour_le_of_levelBond`, applied to the real and imaginary parts
of `v` (the matrix `Q` has real entries). -/
theorem exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add {L : ℕ} [NeZero L]
    (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    (∀ j ≤ k, ∀ y μ, IsLevelBond univ L k Ω j y μ →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site y ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₀ / ((L : ℝ) ^ j) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) → ∀ {a : ℝ}, 0 ≤ a →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
        (towerSize L N K)) × ι) × κ) ℂ,
    (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ v : (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a v ≤
        4 * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ v) r‖ ^ 2 +
        16 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
          ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add_of_pos (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE hU o ho ho' a ha
    Q hQ v ↦ H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE (fun j hj _ ↦ hU j hj) ho ho' ha Q hQ v⟩

variable (ι κ) in
/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; here the first domain is the whole torus. The line sums are the print's (a
READING of `Q_j(U)` of (3.15), the matrix `Q` given by its entries); the averaging of the gauge
functions is the covariant model (`layerCellSumMatrix`), ANOTHER OBJECT than the print's `Q'_j(U)`
of (3.19); the part `Δ' - Δ'_π` of the print's operator is absent; the hypothesis on the background
is the plaquettes only, `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, in the place of CMP 99 (3.35); the volume
hypotheses `4 L^k ≤ L^K N`, `2 ((2 d + 3) L + 1) ≤ L N`, `2 (8 d + 7) ≤ N`; `L ≥ 3`. NO PRINTED
COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The operator of the `1`-forms with the print's line sums at a background with small plaquettes
is bounded below in the scale norm, uniformly in the volume, the depth, the domains and the
background**: for `L ≥ 3` and `a > 0` there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound after `L`,
`b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `U`, `Q` and `v` (the constants depend on
`b` and the colour algebra), such that on every multiscale geometry of depth `k ≤ K` on the tower
torus separated by `ϱ ≥ ϱ₀`, at every `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, for the matrix `Q` of the
print's line sums and every `v` on the `1`-form coordinates of the torus,
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩`, `T = multiscaleOneFormOperator univ L k Ω (R ∘ U) Q'(R ∘ U) Q a`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_towerLevelLineSum_of_plaquette
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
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
            (layerCellSumMatrix o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) Q a *ᵥ
                v)) := by
  obtain ⟨K₁, ϱ₁, κ₀, hK₁, hκ₀, H1⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ (by omega : 2 ≤ L) ha
  obtain ⟨χ, -, r, hr, H2⟩ :=
    exists_lineAverageEnergy_adjointColour_le_four_mul_towerLevelLineSum_add (ι := ι) (A := A)
      (κ := κ) hL b hτ hb
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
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
  have ev5 := hev (fun ε ↦ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε / (L : ℝ) ^ 2))
    (by fun_prop) (by simp) κ₀ hκ₀
  have ev6 := hev (fun ε ↦ 2 * (Fintype.card ι : ℝ) ^ 3 *
      ((4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε / (L : ℝ) ^ 2)) ^ 2)
    (by fun_prop) (by simp) (min (2 / (Fintype.card ι : ℝ)) a)
    (lt_min (by positivity) ha)
  have ev7 := hev (fun ε ↦ K₁ * (16 * Fintype.card ι * a * (2 * (Fintype.card κ *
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
  obtain ⟨ε₀, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hpos⟩ :=
    ((((((((ev1.and ev2).and ev3).and ev4).and ev5).and ev6).and ev7).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have hpos' : 0 < ε₀ := hpos
  have hε₁ : 0 < ε₀ / (L : ℝ) ^ 2 := div_pos hpos' (by positivity)
  refine ⟨8 * K₁, max ϱ₁ (((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5
      * L + 2)) + 1) * L), ε₀ / (L : ℝ) ^ 2, by linarith, hε₁,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep U hU Q hQ v ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2)) +
      1) * L ≤ ϱ := (le_max_right _ _).trans hϱ
  -- the plaquettes of the colour field `R ∘ U`
  have hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) p :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₀ / (L : ℝ) ^ 2) /
          layerScale L k Ω p.site ^ 2 := fun p ↦ by
    have e : plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) p
        =
        selfAdjoint.adjointColour b τ hτ hb (plaquetteHolonomy (Pi.single · 1) U p) := by
      simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [e, mul_div_assoc]
    exact (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans
      (mul_le_mul_of_nonneg_left (hU p) hCad0)
  -- the gauge-fixed operator at the covariant model
  have hS := H1 (towerSize L N K) k Ω o hgeom h4L ho ho' ϱ hϱ1 hsep (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (U l))
    (fun p ↦ (hV p).trans (div_le_div_of_nonneg_right h5.le (sq_nonneg _))) v
  -- the Landau projection at the coupling `a` is a star projection
  have hcell : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) p :
          unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₀ / (L : ℝ) ^ 2) /
          layerScale L k Ω c ^ 2 := fun c hc p hp ↦
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hV hc hp
  have hQa := isCellAverage_layerCellSumMatrix hgeom ho ho' (mul_nonneg hCad0 hε₁.le) hcell
    (θ := 1 / 2) (a := a) (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_half_pos h6) hQa univ
  have hP := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa)
  -- the forms of the two operators
  have hT : ∀ Q' : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι →
      ZMod (towerSize L N K)) × ι) × κ) ℂ,
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω (fun l ↦ selfAdjoint.adjointColour
          b τ hτ hb (U l))
        (layerCellSumMatrix o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) Q' a *ᵥ v))
            =
        1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ
            hb (U l)) *ᵥ (Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize
            L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U
            l)) (layerCellSumMatrix o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) a
            *ᵥ (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
            (Subtype.val :
          {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N
              K)))} → (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ (Function.extend (Subtype.val : BondOn
              (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q' *ᵥ (Function.extend (Subtype.val
            : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) r‖ ^ 2 := fun Q' ↦ by
    rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective]
    exact re_star_dotProduct_half_gaugeFixed_mulVec ((torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id (Subtype.val :
          {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N
              K)))} → (ι → ZMod (towerSize L N K)) × κ)) (covariantCurlMatrix (Pi.single · 1) (fun l
              ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) Q'
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦ levelBondWeight
          (Fintype.card ι) L r.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq _
  have hTc := hT (levelLineSumMatrix univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U
      l)))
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
  have hF0 : 0 ≤ 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ (Function.extend (Subtype.val : BondOn (univ :
      Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0)) p‖ ^ 2 +
      ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U
          l)) (layerCellSumMatrix o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))) a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
          (Subtype.val :
          {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N
              K)))} → (ι → ZMod (towerSize L N K)) × κ))ᴴ *ᵥ (Function.extend (Subtype.val : BondOn
              (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          (((ι → ZMod (towerSize L N K)) × ι) × κ)) v 0))) x‖ ^ 2 :=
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
              2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2) = C' at h3c h7
  have := mul_le_mul_of_nonneg_left h3c hK₁.le
  have := mul_le_mul_of_nonneg_right h7.le hS0
  nlinarith [mul_nonneg hK₁.le hF0, mul_nonneg hK₁.le hE0]

end LatticeGauge.Multiscale
