/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectValueCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovariance
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedMinimizerPullback

/-!
# The constrained minimiser of the pulled form at a curved background

T. Bałaban, CMP 99 (1985), 389. The print's `H B = G Q* (Q G Q*)⁻¹ B` of (3.126), p. 420, is
written with the pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122)). Through the objects
of `G₀ = Δ_a⁻¹` (p. 421) it is the doubly constrained minimiser of `G₀`, corrected along the
gauge directions `P = D G' R` by the defect `Δ P` and the inverse `N` of `R - Θ` on the range of
the Landau projection `R`:

* `exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`: at every background with small
  plaquettes, every premise discharged, the constrained minimiser of `G⁻¹` is
  `H + (P - K (Δ P)) N (Δ P)ᴴ H`, `H` the constrained minimiser of `G₀⁻¹`, `K = (1 - H Qb) G₀`;
  `pullbackGauge_constrainedMinimizer_eq_curved_witness`: the same at a curved background.
* `norm_star_dotProduct_le_of_decay_of_current` (REDUCTION to the value bound of the field and the
  bound of the current): the pairing of a field decaying from a site `a` with a current bounded
  by `ε_J ℓ^r` is at most a constant times `ε_J ℓ(a)^{p + r + d}`, the summation that reads the
  bound (H*) of `H` off its value bound (the two-centre site sum at one centre);
  `norm_star_dotProduct_le_of_decay_of_current_witness`: its hypotheses hold jointly at a nonzero
  field.
* `exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`: the value bound of the
  density kernel `H m` of the constrained minimiser of `G₀⁻¹` at the print's averages and small
  plaquettes, `‖(H m g)(x)‖ ≤ C m_u^{-d} e^{-λ₁ D(r(x), a_u)} ‖g‖`, with the rate and the constant
  chosen before the plaquette constant (`decayBudget_le_of_le`: two sets of constants of the class
  share one decay rate); `norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness`:
  its hypotheses and its conclusion at a curved background.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.126), pp. 417–420.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Pairing

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **The pairing of a decaying field with a current, at one geometry** (the summation that reads
the bound (H*) of the print's `H` off its value bound, T. Bałaban, CMP 99 (1985), 389: a
REDUCTION of the pairing bound to the value bound of the field and the bound of the current): on
a multiscale geometry separated at `ϱ > 1`, for integers `p`, `r`, a rate `λ > 0` with
`|p + r + d| θ ≤ λ / 4`, `θ = log L / (ϱ - 1)`, and the counting condition at `λ / 4`, if
`‖v(x, ν)‖ ≤ B ℓ(x)^p e^{-λ D(x, a)}` and `‖J(x, ν)‖ ≤ ε_J ℓ(x)^r` at every site `x` and
direction `ν` (colour vectors), then
`|⟨v, J⟩| ≤ d B ε_J e^{d λ} L^{|p + r + d|} κ_{λ/4} ℓ(a)^{p + r + d}`, `d = |ι|`, uniformly in the
volume, the depth and the domains. Proof: the per-site Cauchy–Schwarz inequality
(`norm_star_dotProduct_le_sum_norm_euclideanField`) and the two-centre site sum at `a' = a` and the
rate `λ / 2` (`sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le`). -/
theorem norm_star_dotProduct_le_of_decay_of_current (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (p r : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hθ : ((p + r + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2 / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 / 2 * (ϱ - 1)) (a : ι → ZMod n)
    {B εJ : ℝ} (hB : 0 ≤ B) (hεJ : 0 ≤ εJ) (v J : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x ν, ‖euclideanField v (x, ν)‖ ≤ B * layerScale L k Ω x ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x a)))
    (hJ : ∀ x ν, ‖euclideanField J (x, ν)‖ ≤ εJ * layerScale L k Ω x ^ r) :
    ‖star v ⬝ᵥ J‖ ≤ Fintype.card ι * B * εJ *
      (Real.exp (2 * Fintype.card ι * (lam / 2)) * (L : ℝ) ^ (p + r + Fintype.card ι).natAbs *
        layerSumConst (Fintype.card ι) L (lam / 2 / 2)) *
      layerScale L k Ω a ^ (p + r + Fintype.card ι) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hz : ∀ z : ι → ZMod n, ∑ ν : ι, B * layerScale L k Ω z ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) * (εJ * layerScale L k Ω z ^ r) =
      Fintype.card ι * (B * εJ) * (layerScale L k Ω z ^ (p + r) *
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) *
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a))) := by
    intro z
    have he : Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) =
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) *
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [sum_const, card_univ, nsmul_eq_mul,
      zpow_add₀ (layerScale_pos (k := k) (Ω := Ω) hL1 z).ne', he]
    ring
  have hsum := sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le hgeom hϱ hsep (p + r)
    (half_pos hlam) hθ hcond a a
  rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, mul_one] at hsum
  calc ‖star v ⬝ᵥ J‖ ≤ ∑ x : (ι → ZMod n) × ι, ‖euclideanField v x‖ * ‖euclideanField J x‖ :=
        norm_star_dotProduct_le_sum_norm_euclideanField v J
    _ ≤ ∑ x : (ι → ZMod n) × ι, B * layerScale L k Ω x.1 ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 a)) *
          (εJ * layerScale L k Ω x.1 ^ r) :=
        sum_le_sum fun x _ ↦ mul_le_mul (hv x.1 x.2) (hJ x.1 x.2) (norm_nonneg _)
          (by have := layerScale_pos (k := k) (Ω := Ω) hL1 x.1; positivity)
    _ = Fintype.card ι * (B * εJ) * ∑ z : ι → ZMod n, layerScale L k Ω z ^ (p + r) *
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) *
        Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z a)) := by
        rw [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun z _ ↦ hz z
    _ ≤ Fintype.card ι * (B * εJ) *
        (Real.exp (2 * Fintype.card ι * (lam / 2)) * (L : ℝ) ^ (p + r + Fintype.card ι).natAbs *
          layerSumConst (Fintype.card ι) L (lam / 2 / 2) *
          layerScale L k Ω a ^ (p + r + Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Pairing

section PairingWitness

omit [DecidableEq κ] in
/-- **Witness of the hypotheses of `norm_star_dotProduct_le_of_decay_of_current`, jointly**: on
the tower torus of base `1` and depth `k` with every domain the whole torus, for `L ≥ 2` and every
rate `λ > 0`, at a separation `ϱ` chosen from `λ`, the exponents `p = r = 0`, `B = ε_J = 1` and
the field `v = J` with one nonzero coordinate (`1` at the site `0`), all the hypotheses hold
together, the conclusion is instantiated, and `⟨v, v⟩ = 1`.

Exercises: (i) premise satisfiability, jointly; (iii) non-degeneracy: the field is nonzero and
the pairing equals `1`, stated in the same example. Not (ii): at `p = r = 0` and a field on one
site the two-centre sum is not exercised beyond its single term. -/
theorem norm_star_dotProduct_le_of_decay_of_current_witness [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (ϱ : ℝ) (v : ((ι → ZMod (towerSize L 1 k)) × ι) × κ → ℂ),
      IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) ∧
      1 < ϱ ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) j,
        ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) (j + 1),
        ϱ * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L 1 k)))).dist x y) ∧
      ((((0 : ℤ) + 0 + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2 / 2) ∧
      2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 / 2 * (ϱ - 1) ∧
      (∀ x ν, ‖euclideanField v (x, ν)‖ ≤ 1 *
        layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) x ^ (0 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L 1 k)))) (L : ℝ) k
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) x 0))) ∧
      (∀ x ν, ‖euclideanField v (x, ν)‖ ≤ 1 *
        layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 k)))) x ^ (0 : ℤ)) ∧
      star v ⬝ᵥ v = 1 := by
  classical
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty κ)
  have hs0 : ∀ b : ((ι → ZMod (towerSize L 1 k)) × ι) × κ,
      ‖(Pi.single (((0 : ι → ZMod (towerSize L 1 k)), μ₀), i₀) (1 : ℂ) :
        ((ι → ZMod (towerSize L 1 k)) × ι) × κ → ℂ) b‖ ≤ 1 := fun b ↦ by
    by_cases hb : b = (((0 : ι → ZMod (towerSize L 1 k)), μ₀), i₀)
    · subst hb
      simp
    · rw [Pi.single_eq_of_ne hb, norm_zero]
      exact zero_le_one
  have hv1 : ∀ (x : ι → ZMod (towerSize L 1 k)) (ν : ι),
      ‖euclideanField (Pi.single (((0 : ι → ZMod (towerSize L 1 k)), μ₀), i₀) (1 : ℂ))
        (x, ν)‖ ≤ 1 := fun x ν ↦ by
    refine (norm_euclideanField_le_sum _ (x, ν)).trans ?_
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      rw [Pi.single_eq_of_ne (by simp [hi]), norm_zero]) (fun h ↦ absurd (mem_univ _) h)]
    exact hs0 _
  have hv0 : ∀ (x : ι → ZMod (towerSize L 1 k)) (ν : ι), x ≠ 0 →
      euclideanField (Pi.single (((0 : ι → ZMod (towerSize L 1 k)), μ₀), i₀) (1 : ℂ))
        (x, ν) = 0 := fun x ν hx ↦ by
    ext j
    simp [euclideanField, hx]
  refine ⟨max 2 (max (1 + 2 * (Fintype.card ι : ℝ) * Real.log L / (lam / 2))
      (1 + 4 * (Fintype.card ι : ℝ) * Real.log L / (lam / 2 / 2))),
    Pi.single (((0 : ι → ZMod (towerSize L 1 k)), μ₀), i₀) (1 : ℂ),
    isMultiscaleGeometry_const_univ (by omega) ⟨1, towerSize_eq k⟩,
    lt_of_lt_of_le one_lt_two (le_max_left _ _), fun _ _ _ x hx ↦ absurd (mem_univ x) hx,
    ?_, ?_, fun x ν ↦ ?_, fun x ν ↦ ?_, ?_⟩
  · have hnat : (((0 : ℤ) + 0 + Fintype.card ι).natAbs : ℝ) = Fintype.card ι := by
      simp
    rw [hnat]
    exact mul_log_div_sub_one_le_half_of_one_add_le (half_pos hlam)
      (lt_of_lt_of_le one_lt_two (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact counting_le_of_one_add_le (Fintype.card ι) (half_pos (half_pos hlam))
      ((le_max_right _ _).trans (le_max_right _ _))
  · by_cases hx : x = 0
    · subst hx
      refine (hv1 0 ν).trans_eq ?_
      rw [layerDist_self (Nat.cast_nonneg L), zpow_zero, mul_zero, neg_zero, Real.exp_zero,
        mul_one, mul_one]
    · rw [hv0 x ν hx, norm_zero, zpow_zero, mul_one]
      positivity
  · rw [zpow_zero, mul_one]
    exact hv1 x ν
  · simp [dotProduct_single]

end PairingWitness

/-- **The decay budget at two sets of constants**: the budget `x + y + t P (Y + Z) ≤ M` of the
class of rows is monotone in the part `Y` and in the bound `M`; a budget at `Y'` and `M` gives the
budget at every `Y ≤ Y'` and `M' ≥ M` (two sets of constants of the class theorems share one decay
rate `t`: `Y' = Y_A + (Y_B + Y_B')`, `M = min M₁ M₂`). -/
theorem decayBudget_le_of_le {x y t P Y Y' Z M M' : ℝ} (ht : 0 ≤ t) (hP : 0 ≤ P) (hY : Y ≤ Y')
    (hM : M ≤ M') (h : x + y + t * P * (Y' + Z) ≤ M) : x + y + t * P * (Y + Z) ≤ M' :=
  (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hY Z) (mul_nonneg ht hP))
    (x + y)).trans (h.trans hM)

/-- **The bound of the class at the rate `μ / 8` and the energy `c ≤ c_*`**: a bound
`n ≤ P (2 c L_p) L₂ (δ κ(r/2)) m e^{-(r/4) D} s` with `r = μ / 8` and `c ≤ c_*` gives the bound at
`c_*` and the rate `μ / 8` (the shape of the value bound of the density kernel of the constrained
minimiser in the class theorems, `r` the rate of the class, `c` its energy constant). -/
theorem le_of_le_of_rate_eq_of_le (κf : ℝ → ℝ) {n P c cs Lp L₂ dd r μ md D s : ℝ}
    (hr : r = μ / 8) (hc : c ≤ cs) (hP : 0 ≤ P) (hLp : 0 ≤ Lp) (hL₂ : 0 ≤ L₂)
    (hdd : 0 ≤ dd * κf (μ / 8 / 2)) (hmd : 0 ≤ md) (hs : 0 ≤ s)
    (h : n ≤ P * (2 * c * Lp) * L₂ * (dd * κf (r / 2)) * md * Real.exp (-(r / 4 * D)) * s) :
    n ≤ P * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * md * Real.exp (-(μ / 8 / 4 * D)) * s := by
  subst hr
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) hLp) hP) hL₂) hdd) hmd)
    (Real.exp_pos _).le) hs)

section Regime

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

include htr hb in
/-- Said first: as `exists_pullbackGauge_coarse_eq_of_plaquette` (the print's operators on a
domain `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417, here all links of
the torus; the print's averages read as the carrier's; the plaquettes only, in the place of
(3.35); `L ≥ 3`).

**The constrained minimiser of the pulled form through `G₀`, at every background with small
plaquettes, every premise discharged**: with the constants and the objects of
`exists_pullbackGauge_coarse_eq_of_plaquette` (`P = D G' R`, `Δ` the Hessian matrix,
`T = Δ + D R Dᴴ + Qbᴴ Wb Qb`, `H = constrainedMinimizer T⁻¹ Qb`, `K = (1 - H Qb) T⁻¹`,
`Θ = Pᴴ (Δ P) - (Δ P)ᴴ K (Δ P)`): some `N` has `(R - Θ) N = R` ((3) of that theorem, restated
here), and for every such `N` the constrained minimiser of the pulled form
`G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` (below (3.122), p. 420) is
`constrainedMinimizer G Qb = H + (P - K (Δ P)) N (Δ P)ᴴ H`: the form `G Qbᴴ (Qb G Qbᴴ)⁻¹` of the
print's `H` of (3.126), p. 420, at the carrier's averages, written through the objects of
`G₀ = T⁻¹`, the defect `Δ P` and `N`. Proof:
`Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau` at the Landau data of `Q'`
(`g = G'`) and `gaugeComplementHessian_eq_pullback`, with every premise from
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`. -/
theorem exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ) ∧
      ∀ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ →
        Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
          Matrix.constrainedMinimizer T⁻¹ Qb + (P - (1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) *
            T⁻¹ * (torusHessianMatrix b τᵣ W * P)) * N₁ * (torusHessianMatrix b τᵣ W * P)ᴴ *
              Matrix.constrainedMinimizer T⁻¹ Qb := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP T hT ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, hS⟩ := HT T hT
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hPr := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a hK
  refine ⟨(Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hT hTd hS).1, fun N₁ hN₁ ↦ ?_⟩
  rw [gaugeComplementHessian_eq_pullback]
  exact Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hT hTd hS hN₁

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the part `E` of the class is `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`),
so that the operator is `Δ_a` of (3.111), p. 417 (`multiscaleOneFormOperator_add_submatrix_eq`).
The print states (3.133), p. 422, for `H₀` in the norms of its Theorem; here the VALUE part only,
in the carrier's normalisation (the density weights `m = L^{j}`).

**The value bound of the density kernel of the constrained minimiser at the print's averages, the
Hessian and small plaquettes, with the rate and the constant chosen before the plaquette
constant**: for `L ≥ 3` and `a > 0` there are a rate `λ₁ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and
`ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume,
the depth, the geometry, the separation and the background, such that for every `g` living on one
coarse bond `u`: `‖(H m g)(x, ν)‖ ≤ C m_u^{-d} e^{-λ₁ D(r(x), a_u)} ‖g‖`,
`H = constrainedMinimizer T⁻¹ Qb`, `m_u = L^{j(u)}`, `a_u` the anchor of `u`. Proof: the class
theorem `IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows` at the
contour frame of the adjoint representation. Its two sets of constants share one decay rate `t`
(`decayBudget_le_of_le`); `μ ≤ 4 t_*`, `t_*` the rate of the coarse kernel at `c_* ≥ c(ε)`
(`exists_forall_rowsRightInverseEnergy_le`, `min_div_four_mul_mul_le_of_le`), so that the rate of
the class is `μ / 8` for every `ε ≤ ε_*`: `λ₁ = μ / 32`, and `C` is the constant of the class at
`c_*`. -/
theorem exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity)))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hPnn : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) := by
    positivity
  refine ⟨μ / 8 / 4, 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) *
      (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)),
    div_pos (div_pos hμ (by norm_num)) (by norm_num),
    mul_nonneg (mul_nonneg (mul_nonneg hPnn (mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16),
    min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (1 + 2 * 8 * Real.log L / (μ / 4))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb u g hg x ν₁ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW (fun _ _ ↦ 0) 0 le_rfl
    (fun c i ↦ by simp) (fun c i ↦ by simp) 0 (by ext p q; simp)
  rw [sub_zero] at He
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ le_rfl)
  have he1 : cH * ε + CΞ * 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
  exact le_of_le_of_rate_eq_of_le (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hPnn hLp
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16)
    (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) (Real.sqrt_nonneg _)
    (key.2 u g hg x ν₁).1

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_eq_curved_witness` (the `2 × 2`
matrices, depth `K = k` for every `k`, every domain the whole torus, `a = 1`, the print's averages
at the contour family read as the carrier's, T. Bałaban, CMP 99 (1985), 389, (3.15)).

**The constrained minimiser of the pulled form through `G₀`, at a curved background**: for
`L ≥ 3`, directions `μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a background `W` of
`2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that in the
same example some `N₁` has `(R - Θ) N₁ = R` and
`constrainedMinimizer G Qb = H + (P - K (Δ P)) N₁ (Δ P)ᴴ H`, `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb`
(`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette` at `N = ν₀` and the field of
`exists_const_plaquetteHolonomy_le_and_ne`).

Exercises: (i) the regime of `exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette` holds at
one curved background, and its conclusion is instantiated there; (iii) non-degeneracy: the
curvature is stated in the same example. Not (ii). NOT shown: `Δ P ≠ 0` (a nonzero correction of
the minimiser) at this background; the matrix layer's witness with a nonzero defect is
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`. -/
theorem pullbackGauge_constrainedMinimizer_eq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (k : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Q' := cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _)
      let Rℓ := multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1
      let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1)⁻¹ * Rℓ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb := diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb
      let Hm := Matrix.constrainedMinimizer T⁻¹ Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∃ N₁ : Matrix {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))}
          {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Hm * Qb) * T⁻¹) * (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ ∧
        Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
          Hm + (P - (1 - Hm * Qb) * T⁻¹ * (torusHessianMatrix b τᵣ W * P)) * N₁ *
            (torusHessianMatrix b τᵣ W * P)ᴴ * Hm := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL one_pos
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμν
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  have Hc := H (ν₀ + 1) k (Nat.le_succ ν₀) k (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) W (fun p ↦ by rw [hls]; exact h1 p) _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl
  refine ⟨ν₀, W, ?_⟩
  intro Ω Q' D Rℓ P Qb Wb T Hm
  obtain ⟨N₁, hN₁⟩ := Hc.1
  exact ⟨h3, N₁, hN₁, Hc.2 N₁ hN₁⟩

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as
in `pullbackGauge_constrainedMinimizer_eq_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*`.

**The hypotheses of `exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` hold
together at a curved background, and its conclusion holds there**: for `L ≥ 3`, directions
`μ₀ < ν₀` and `a > 0`, with the theorem's rate `λ₁ > 0` and `C`, there are a base `N + 1`, a
geometry `Ω` with a coarse bond, and a background `W` of `2 × 2` unitaries whose plaquette in the
plane `(μ₀, ν₀)` is not `1` at any site, such that the value bound of the density kernel of the
constrained minimiser holds for every `g` living on one coarse bond. The theorem is applied at
`N = ν_*`, `ϱ = ϱ_*` and `ε = ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions, the
smallness of the bootstrap) are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and a coarse bond are stated in the same example. Not (ii). NOT shown: `Δ' ≠ 0` at
this background, or a lower bound of `H m g`. -/
theorem norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField (fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖g r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lam₁, C, hlam₁, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨lam₁, C, hlam₁, hC, νs, Ω, W, hcurv, hne, ?_⟩
  intro Qb u g hg x ν₁
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl u g hg x ν₁

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_le_of_decay_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_le_of_decay_of_current

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_le_of_decay_of_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_le_of_decay_of_current_witness

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_eq_curved_witness

/-- info:
'LatticeGauge.Multiscale.decayBudget_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.decayBudget_le_of_le

/-- info:
'LatticeGauge.Multiscale.le_of_le_of_rate_eq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_of_le_of_rate_eq_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness
