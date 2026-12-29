/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianLandauCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverse
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepBackgroundLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLayerZero
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Model.LatticeGauge.NoncommutingBackgroundWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit

/-!
# The premises of the closed form of the print's `G`: from the plaquettes, and at a curved field

T. Bałaban, CMP 99 (1985), 389. The reductions `posDef_gaugeComplementHessian_add`,
`inv_gaugeComplementHessian_add_eq` and
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq`
(`G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122), p. 420, positive definite; `G` through
`G₀ = Δ_a⁻¹`, p. 421; the coarse form of (3.126), p. 420) have the premises: `T = Δ_a` positive
definite (`hT`), `Qb T⁻¹ Qbᴴ` invertible (`hS`), `G'` and `Q' G'² Q'*` invertible (`hB`, `hK`),
`Q'` reading each cell on its sites (`hsupp`) and the kernel form of (3.115), p. 418 (`hQD`).

* `exists_gaugeComplementHessian_premises_of_plaquette`: at the print's averages `hB`, `hK`, `hQD`
  and `hT` hold together at every background with small plaquettes, the constants first;
* `towerLevelLineSum_congr_background_of_depth_one`: at depth one the averages on the bonds of the
  levels read the background only on the two blocks of each row of level one;
* `towerIndex_eq_zero_or_of_isLevelBond_blockOfOrigin`, `single_add_single_notMem_pair`,
  `plaquetteHolonomy_ite_link_eq`, `reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul`: the
  rows of level one of the block of the origin, a coarse site off them, the plaquette of a field
  with one link different from `1`, a trace-orthonormal basis of the Hermitian `n × n` matrices;
* `gaugeComplementHessian_premises_witness`: THE JOINT WITNESS: at the `2 × 2` matrices, depth
  one, the block of the origin and a curved background equal to `1` except on one link far from
  the origin, all seven premises hold together.

`hS` is not derived in this file. At every background with small plaquettes, whose curvature the
averages read, it is `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` (in
`MultiscaleGaugeComplementCurved`), from the right inverse of the averages
`exists_towerLevelLineSum_mul_eq_one_of_plaquette`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.126), pp. 417–420.
* T. Bałaban, *Averaging operations for lattice gauge theories*, Comm. Math. Phys. 98 (1985),
  17–51, p. 34.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The rows of level one of the block of the origin**: on the tower torus of depth one, with the
geometry whose domain of level one is the block of side `L` of the origin
(`isMultiscaleGeometry_blockOfOrigin`), a bond `(y, μ)` of level one has the coarse site `0` or
`-e_μ`: one of its two blocks has layer `1`, so it is the block of the origin. -/
theorem towerIndex_eq_zero_or_of_isLevelBond_blockOfOrigin {L N : ℕ} [NeZero L] [NeZero N]
    {y : ι → ZMod (towerSize L N 1)} {μ : ι}
    (hb : IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1
      (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) 1 y μ) :
    towerIndex L N 1 0 y = 0 ∨ towerIndex L N 1 0 y + Pi.single μ 1 = 0 := by
  have hone : ∀ x : ι → ZMod (towerSize L N 1), layer 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ) x = 1 →
      towerIndex L N 1 0 x = 0 := by
    intro x hx
    have hmem := mem_of_le_layer (k := 1) (Ω := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ)
      (fun j h1 h2 ↦ absurd h2 (by omega)) (x := x) (j := 1) le_rfl hx.ge
    rw [ite_eq_left rfl, mem_filter] at hmem
    have e := blockCorner_eq_towerCorner_towerIndex (L := L) (N := N) (K := 1) (Nat.zero_le 1) x
    rw [← towerIndex_towerCorner (L := L) (N := N) (K := 1) (Nat.zero_le 1)
      (towerIndex L N 1 0 x), ← e]
    change towerIndex L N 1 0 (blockCorner L 1 x) = 0
    rw [hmem.2, towerIndex_zero]
  rcases hb.2.2.2.1 with h | h
  · exact Or.inl (hone y h)
  · right
    have e := towerIndex_add_single_pow (L := L) (N := N) (Nat.zero_le 1) y μ
    have hs : y + (L ^ 1) • (Pi.single μ 1 : ι → ZMod (towerSize L N 1)) =
        y + Pi.single μ ((L ^ (1 - 0) : ℕ) : ZMod (towerSize L N 1)) := by
      congr 1
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp
      · simp [Pi.single_eq_of_ne hν]
    rw [← e, ← hs]
    exact hone _ h

/-- **The site `e_{μ₀} + e_{ν₀}` is off the pair of a row through the origin**: in `(ℤ/m)^ι` with
`1 ≠ 0` and `μ₀ ≠ ν₀`, if `t = 0` or `t + e_μ = 0`, then `e_{μ₀} + e_{ν₀} ∉ {t, t + e_μ}`. -/
theorem single_add_single_notMem_pair {m : ℕ} (h1 : (1 : ZMod m) ≠ 0) {μ₀ ν₀ : ι}
    (hμν : μ₀ ≠ ν₀) {t : ι → ZMod m} {μ : ι} (ht : t = 0 ∨ t + Pi.single μ 1 = 0) :
    (Pi.single μ₀ 1 + Pi.single ν₀ 1 : ι → ZMod m) ∉
      ({t, t + Pi.single μ 1} : Finset (ι → ZMod m)) := by
  have hc0 : (Pi.single μ₀ 1 + Pi.single ν₀ 1 : ι → ZMod m) ≠ 0 := fun h ↦ by
    have e := congrFun h μ₀
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero] at e
    exact h1 e
  have hcμ : (Pi.single μ₀ 1 + Pi.single ν₀ 1 : ι → ZMod m) ≠ Pi.single μ 1 := fun h ↦ by
    by_cases hμ : μ = μ₀
    · subst hμ
      have e := congrFun h ν₀
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, zero_add] at e
      exact h1 e
    · have e := congrFun h μ₀
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero,
        Pi.single_eq_of_ne (Ne.symm hμ)] at e
      exact h1 e
  have hcμ' : (Pi.single μ₀ 1 + Pi.single ν₀ 1 : ι → ZMod m) + Pi.single μ 1 ≠ 0 := fun h ↦ by
    by_cases hμ : μ = μ₀
    · subst hμ
      have e := congrFun h ν₀
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, zero_add,
        add_zero] at e
      exact h1 e
    · have e := congrFun h μ₀
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero,
        Pi.single_eq_of_ne (Ne.symm hμ), add_zero] at e
      exact h1 e
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h) <;> rcases ht with rfl | ht
  · exact hc0 h
  · exact hcμ' (by rw [h, ht])
  · exact hcμ (by rw [h, zero_add])
  · exact hc0 (by rw [h, ht])

/-- **A field with one link different from `1` has that value as a plaquette**: on `(ℤ/n)^ι` with
`1 ≠ 0`, for `μ₀ < ν₀` the plaquette at `x₀` in the plane `(μ₀, ν₀)` of the field equal to `w` on
the link `(x₀, μ₀)` and to `1` on every other link is `w`: its other three links differ from
`(x₀, μ₀)` (the form of `plaquetteHolonomy_single_link_eq` at every site and every pair of
directions). -/
theorem plaquetteHolonomy_ite_link_eq {G : Type*} [Group G] {n : ℕ} (h1 : (1 : ZMod n) ≠ 0)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (x₀ : ι → ZMod n) (w : G) :
    plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (ι → ZMod n) ι ↦ if l = ⟨x₀, μ₀⟩ then w else 1)
      ⟨x₀, μ₀, ν₀, hμν⟩ = w := by
  have e1 : (⟨x₀ + Pi.single μ₀ 1, ν₀⟩ : LatticeLink (ι → ZMod n) ι) ≠ ⟨x₀, μ₀⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have e2 : (⟨x₀ + Pi.single ν₀ 1, μ₀⟩ : LatticeLink (ι → ZMod n) ι) ≠ ⟨x₀, μ₀⟩ := fun h ↦ by
    have hs : (x₀ + Pi.single ν₀ 1 : ι → ZMod n) ν₀ = x₀ ν₀ :=
      congrFun (congrArg LatticeLink.site h) ν₀
    rw [Pi.add_apply, Pi.single_eq_same, add_eq_left] at hs
    exact h1 hs
  have e3 : (⟨x₀, ν₀⟩ : LatticeLink (ι → ZMod n) ι) ≠ ⟨x₀, μ₀⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  simp only [plaquetteHolonomy, squareHolonomy, reduceIte, ite_eq_right e1, ite_eq_right e2,
    ite_eq_right e3, inv_one, mul_one]

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
/-- **The Hermitian matrix units are orthonormal for the real part of the positive trace**: the
basis `Matrix.hermitianBasis` of the Hermitian `n × n` matrices has `Re tr (b_p b_q) = δ_{pq}` for
`τ = Matrix.tracePositiveLinearMap` (`re_trace_hermitianBasis_mul`, through
`reCLM_comp_tracePositiveLinearMap_eq_reTrace`): the hypothesis `hb` of the statements at the real
part of a positive tracial functional, at the matrix trace. -/
theorem reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (n : Type*) [Fintype n]
    [LinearOrder n] (p q : n × n) :
    Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
        Matrix n n ℂ →L[ℂ] ℂ))
        ((Matrix.hermitianBasis p : Matrix n n ℂ) * Matrix.hermitianBasis q) =
      if p = q then 1 else 0 := by
  rw [reCLM_comp_tracePositiveLinearMap_eq_reTrace]
  exact reTrace_hermitianBasis_mul n p q

/-- **At depth one the averages on the bonds of the levels read the background only on the blocks
of their rows** (the print states this support for the average itself, T. Bałaban, CMP 98 (1985),
17, p. 34; here the linear map): on the tower of depth one, if two backgrounds agree on every link
whose two end points lie in the two blocks of a row of level one, the matrices of the averages
(`L^{dj}` times the entries of `Q^B_{1-j}` in the coordinates `levelBasis b`) are equal. The rows of
level one by `towerBlockSumAverage_apply_congr_background_of_succ`; the rows of level zero are the
identity at every background (`pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero`). -/
theorem towerLevelLineSum_congr_background_of_depth_one {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))}
    {U U' : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A}
    (h : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω, (r.1.1.1 : ℕ) = 1 →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        towerIndex L N 1 0 l.site ∈ ({towerIndex L N 1 0 r.1.1.2,
          towerIndex L N 1 0 r.1.1.2 + Pi.single r.1.2 1} : Finset _) →
        towerIndex L N 1 0 (l.site + Pi.single l.dir 1) ∈ ({towerIndex L N 1 0 r.1.1.2,
          towerIndex L N 1 0 r.1.1.2 + Pi.single r.1.2 1} : Finset _) → U l = U' l) :
    (Matrix.of fun (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω × κ)
        (p : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
      ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) =
      Matrix.of fun (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω × κ)
        (p : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
      ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := by
  ext r p
  simp only [Matrix.of_apply]
  obtain ⟨⟨⟨⟨⟨j, hj⟩, y⟩, μ⟩, hr⟩, a⟩ := r
  interval_cases j
  · exact congrArg (fun t : ℝ ↦ (t : ℂ))
      ((pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero b U rfl y μ a p).trans
        (pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero b U' rfl y μ a p).symm)
  · have hc := towerBlockSumAverage_apply_congr_background_of_succ (L := L) (N := N)
      isContourChoice_contourFamily (i := 0) (U := U) (U' := U')
      ⟨towerIndex L N 1 0 y, μ⟩ (fun l h1 h2 ↦ h ⟨⟨⟨⟨1, hj⟩, y⟩, μ⟩, hr⟩ rfl l h1 h2)
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply,
      levelBasis_repr_apply]
    exact congrArg (fun z : selfAdjoint A ↦
      ((((L : ℝ) ^ (Fintype.card ι * 1)) * b.repr z a : ℝ) : ℂ)) (hc _)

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

/-- Said first: the print's operators are on a domain `Ω₀` with Dirichlet conditions (T. Bałaban,
CMP 99 (1985), 389, p. 417), here all links of the torus; the print's averages are read as the
carrier's (`gaugeAverageKernel` of the contour family; the tower block-sum averages, a READING of
`Q_j(U)` of (3.15)); the plaquettes only, in the place of (3.35); `L ≥ 3` and the volume
hypotheses.

**Four premises of the closed form of the print's `G` hold together at small plaquettes**: for
`L ≥ 3` and `a > 0` there are `ϱ₀` and `ε₁ > 0`, bound after `b`, `τ`, `L`, `a` and before `N`,
`K`, `k`, `Ω`, `ϱ`, `W` and `Qb`, such that on every multiscale geometry of depth `k ≤ K` of the
tower torus separated by `ϱ ≥ ϱ₀`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with
`Q'` the cell matrix of the print's kernel of `W` and `Qb` the print's averages on the bonds of the
levels: `G'` and `Q' G'² Q'*` are invertible, `Qb (D v) = 0` whenever `Q' v = 0` (the kernel form
of (3.115), p. 418), and `Δ_a = H + D R Dᴴ + Qbᴴ Wb Qb` is positive definite ((3.111), p. 417),
`Wb` the diagonal of the weights `a (L^j)^{-(d+4)}`. These are the premises `hB`, `hK`, `hQD` and
`hT` of `posDef_gaugeComplementHessian_add`, `inv_gaugeComplementHessian_add_eq` and
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` at the print's averages (`hsupp`
is `cellKernelMatrix_apply_ne_zero`); `hS` is not among them. The proofs:
`exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map` with
`isUnit_multiscaleOperatorOn`;
`exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette`;
`exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum` with
`posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ`. -/
theorem exists_gaugeComplementHessian_premises_of_plaquette [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Qb = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) *ᵥ v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).PosDef := by
  obtain ⟨K₃, ϱT, εT, hK₃, hεT, HT⟩ :=
    exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum b τ htr hb (ι := ι)
      hL ha
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γa, CKa, ϱa, εa, hγa, -, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) 𝒜 hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  obtain ⟨r, hr, HQ⟩ :=
    exists_mulVec_torusDiffMatrix_univ_eq_zero_of_gaugeAverage_of_plaquette (ι := ι) (A := A)
      (κ := κ) (by omega : 2 ≤ L) b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
  have hc : (0 : ℝ) < π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by positivity
  set ε₀ : ℝ := min (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2)))
    (r / (16 * (Fintype.card ι + 1) ^ 2)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have h2 : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 :=
    calc 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤
        432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
          (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 / 3 := by field_simp
  have h3 : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r :=
    calc 8 * (Fintype.card ι + 1) ^ 2 * ε₀ ≤ 8 * (Fintype.card ι + 1) ^ 2 *
        (r / (16 * (Fintype.card ι + 1) ^ 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)
      _ = r / 2 := by field_simp; ring
      _ < r := by linarith
  refine ⟨max (max ϱT ϱa) ((((Fintype.card ι : ℝ) + 1) *
      (3 * ((Fintype.card ι + 1 : ℕ) : ℝ) + 5 * L + 2) + 1) * L),
    min (min εT εa) (ε₀ / (L : ℝ) ^ 2), lt_min (lt_min hεT hεa) (div_pos hε₀ hL0),
    fun N K _ hN hN2 k Ω hkK hgeom h4L ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  obtain ⟨hϱ', hϱQ⟩ := max_le_iff.1 hϱ
  obtain ⟨hϱT, hϱa⟩ := max_le_iff.1 hϱ'
  have hε : 0 ≤ min (min εT εa) (ε₀ / (L : ℝ) ^ 2) :=
    (lt_min (lt_min hεT hεa) (div_pos hε₀ hL0)).le
  have h1 : (L : ℝ) ^ 2 * min (min εT εa) (ε₀ / (L : ℝ) ^ 2) ≤ ε₀ :=
    (le_div_iff₀' hL0).1 (min_le_right _ _)
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W _ hε
    ((min_le_left _ _).trans (min_le_right _ _)) hW
  have hWT : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εT / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (sq_nonneg _))
  have hlow := HT N K hN hN2 k Ω univ.toList hkK hgeom h4L (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱT hsep contourFamily isContourChoice_contourFamily W
    hWT Qb hQb
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hWd : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.2 fun r ↦ Complex.zero_le_real.2
      (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
  have hHerm := ((isHermitian_torusHessianMatrix b τᵣ W).add
    (isHermitian_mul_mul_conjTranspose
      ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)) hP.isSelfAdjoint)).add
    (hWd.conjTranspose_mul_mul_same Qb).isHermitian
  exact ⟨isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ,
    (hKa univ fun x _ ↦ mem_univ x).1,
    fun v hv ↦ HQ N K hN hkK hgeom hsep W hε hW h1 h2 h3 (s := Fintype.card ι + 1) le_rfl hϱQ hQb
      v hv,
    posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ hHerm
      (fun x ↦ layerScale_pos (by omega) x) (mul_pos two_pos hK₃) hlow⟩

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

/-- Said first: a WITNESS. The colour algebra is that of the complex `2 × 2` matrices (the `L²`
operator norm, the matrix order), `b` orthonormal for the real part of a positive tracial `τ` (an
instance: `Matrix.hermitianBasis` and `Matrix.tracePositiveLinearMap`, by
`reCLM_comp_tracePositiveLinearMap_eq_reTrace` and `re_trace_hermitianBasis_mul`); the tower has
depth `K = k = 1`, the geometry is the block of side `L` of the origin, `a = 1`, the averages are
the print's at the contour family (T. Bałaban, CMP 99 (1985), 389, (3.15), (3.18)–(3.19), p. 393,
read as the carrier's); all links of the torus in the place of a domain with Dirichlet
conditions (p. 417).

**The premises of the closed form of the print's `G` hold together at a curved background**: for
`L ≥ 3`, directions `μ₀ < ν₀` and `N` with the volume hypotheses there is a background `W`, equal
to a unitary `g ≠ 1` near `1` on the link `(x₀, μ₀)`, `x₀` the corner of the coarse site
`e_{μ₀} + e_{ν₀}`, and to `1` elsewhere, such that in the same example: the plaquette of `W` at
`x₀` in the plane `(μ₀, ν₀)` is `g ≠ 1`; the geometry is a multiscale geometry; `Q'` reads each
cell on its sites (`hsupp`); `G'` and `Q' G'² Q'*` are invertible (`hB`, `hK`); `Qb (D v) = 0`
whenever `Q' v = 0` (`hQD`); `T = Δ_a` is positive definite (`hT`); `Qb T⁻¹ Qbᴴ` is invertible
(`hS`): the premises of `posDef_gaugeComplementHessian_add`, `inv_gaugeComplementHessian_add_eq`
and `inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` at `Wb` the diagonal of the
weights. `hB`, `hK`, `hQD`, `hT` from `exists_gaugeComplementHessian_premises_of_plaquette` at the
plaquette bound of `W`; `hS` because `Qb` at `W` is `Qb` at `1`
(`towerLevelLineSum_congr_background_of_depth_one`: the rows of level one read only links of the
cross of the origin, where `W = 1`), which is onto (`towerLevelLineSum_one_mulVec`,
`surjective_levelLineSumMatrix_one`), with `T` positive definite.

Exercises: (i) premise satisfiability of the three theorems, jointly, at one background, with the
regime-dependent premises `hB`, `hK`, `hQD`, `hT` compiled as implications of the plaquette bound
(`exists_gaugeComplementHessian_premises_of_plaquette`); (iii) non-degeneracy: the background is
curved, its plaquette at `x₀` is not `1`, stated in the same example. Not (ii). NOT shown here:
`hS` at a background whose curvature the averages read (that is
`gaugeComplementHessian_premises_curved_witness`, in `MultiscaleGaugeComplementCurved`);
`R ≠ 0` or `Θ₀ ≠ 0` at this background (the non-degenerate
matrix layer is
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`); depth above one. -/
theorem gaugeComplementHessian_premises_witness [Nonempty κ] {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ
    ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      let Q' := cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} → _)
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
                ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * multiscaleLandauProjection univ L 1 Ω
          (fun l ↦ 𝒜 (W l)) Q' 1 * Dᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ)) * Qb
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        plaquetteHolonomy (Pi.single · 1) W p ≠ 1) ∧
      IsMultiscaleGeometry L 1 Ω ∧ (∀ c y, Q' c y ≠ 0 → layerCorner L 1 Ω y.1 = c.1) ∧
      IsUnit (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' 1) ∧
      IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' 1) ∧
      (∀ v, averageOn univ L 1 Ω Q' *ᵥ v = 0 → Qb *ᵥ (D *ᵥ v) = 0) ∧
      T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  intro Ω
  have : Nonempty ι := ⟨μ₀⟩
  have hn : towerSize L N 1 = L * N := by rw [towerSize_eq, pow_one]
  have hN0 : towerSize L N 0 = N := by rw [towerSize_eq, pow_zero, one_mul]
  have hL1 : 1 ≤ L := by omega
  have hLN : 1 < L * N := lt_of_lt_of_le (by omega : 1 < L) (Nat.le_mul_of_pos_right L (by omega))
  have hLn : L ∣ towerSize L N 1 := by
    rw [hn]
    exact dvd_mul_right L N
  have hgeom : IsMultiscaleGeometry L 1 Ω := isMultiscaleGeometry_blockOfOrigin hL1 hLn
  have h1N : (1 : ZMod (towerSize L N 0)) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, hN0, Nat.mod_eq_of_lt (by omega)] at e
    exact one_ne_zero e
  have h1T : (1 : ZMod (towerSize L N 1)) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, hn, Nat.mod_eq_of_lt hLN] at e
    exact one_ne_zero e
  obtain ⟨ϱ₀, ε, hε, H⟩ := exists_gaugeComplementHessian_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨g, g', hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne (r := ε / (4 * (L : ℝ) ^ 2))
    (div_pos hε (by positivity))
  have hg1 : g ≠ 1 := fun h1 ↦ hgh (by rw [h1, one_mul, mul_one])
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
      unitary (Matrix (Fin 2) (Fin 2) ℂ), W = fun l ↦
        if l = (⟨towerCorner L N 1 0 (Pi.single μ₀ 1 + Pi.single ν₀ 1), μ₀⟩ :
          LatticeLink (ι → ZMod (towerSize L N 1)) ι) then g else 1 :=
    ⟨_, rfl⟩
  have hWl : ∀ l, ‖((W l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      ε / (4 * (L : ℝ) ^ 2) := fun l ↦ by
    by_cases hl : l = ⟨towerCorner L N 1 0 (Pi.single μ₀ 1 + Pi.single ν₀ 1), μ₀⟩
    · simp only [hW, ite_eq_left hl]
      exact hg
    · simp only [hW, ite_eq_right hl, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε.le (by positivity)
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2 := fun p ↦ by
    have hls0 : 0 < layerScale L 1 Ω p.site := layerScale_pos (by omega) _
    have hls : layerScale L 1 Ω p.site ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω p.site ≤ (L : ℝ) ^ 1 :=
            pow_le_pow_right₀ (by exact_mod_cast hL1) (layer_le _ _ _)
        _ = L := pow_one _
    refine (norm_plaquetteHolonomy_sub_one_le_four_mul _ W hWl p).trans ?_
    calc 4 * (ε / (4 * (L : ℝ) ^ 2)) = ε / (L : ℝ) ^ 2 := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)]
      _ ≤ ε / layerScale L 1 Ω p.site ^ 2 :=
        div_le_div_of_nonneg_left hε.le (pow_pos hls0 2) (pow_le_pow_left₀ hls0.le hls 2)
  have h4L : 4 * L ^ 1 ≤ towerSize L N 1 := by
    rw [hn, pow_one, mul_comm 4 L]
    exact Nat.mul_le_mul_left L (by omega)
  have Hc := H N 1 hN hN2 1 Ω le_rfl hgeom h4L ϱ₀ le_rfl (fun j h1 h2 ↦ absurd h2 (by omega)) W
    hpl _ rfl
  have hQ1 := towerLevelLineSum_congr_background_of_depth_one b (Ω := Ω) (U := W) (U' := 1)
    (fun r hr1 l h1 _ ↦ by
      rw [hW]
      change (if l = ⟨towerCorner L N 1 0 (Pi.single μ₀ 1 + Pi.single ν₀ 1), μ₀⟩ then g else 1) = 1
      rw [ite_eq_right]
      intro hl
      have hb1 :
          IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω 1 r.1.1.2 r.1.2 := by
        have h2 := r.2
        rw [hr1] at h2
        exact h2
      have hx : towerIndex L N 1 0 l.site = Pi.single μ₀ 1 + Pi.single ν₀ 1 := by
        rw [hl]
        exact towerIndex_towerCorner (Nat.zero_le 1) _
      rw [hx] at h1
      exact single_add_single_notMem_pair h1N hμν.ne
        (towerIndex_eq_zero_or_of_isLevelBond_blockOfOrigin hb1) h1)
  refine ⟨W, ?_⟩
  intro Q' D Qb T
  have hQ1' : Qb = _ := hQ1
  have hsurj : Function.Surjective Qb.mulVec := fun γ ↦ by
    obtain ⟨v, hv⟩ := surjective_levelLineSumMatrix_one (κ := κ) hgeom univ univ.toList γ
    exact ⟨v, (congrArg (· *ᵥ v) hQ1').trans
      ((towerLevelLineSum_one_mulVec b univ.toList le_rfl Ω rfl v).trans hv)⟩
  obtain ⟨B, hBr⟩ := mulVec_surjective_iff_exists_right_inverse.1 hsurj
  have hinj : Function.Injective Qb.vecMul := fun y y' hyy ↦ by
    have e := congrArg (fun z ↦ z ᵥ* B) hyy
    simpa only [vecMul_vecMul, hBr, vecMul_one] using e
  have hT : T.PosDef := Hc.2.2.2
  refine ⟨⟨⟨towerCorner L N 1 0 (Pi.single μ₀ 1 + Pi.single ν₀ 1), μ₀, ν₀, hμν⟩, ?_⟩,
    hgeom, fun c y h ↦ cellKernelMatrix_apply_ne_zero h, Hc.1, Hc.2.1, Hc.2.2.1, hT,
    (isUnit_iff_isUnit_det _).1 (hT.inv.mul_mul_conjTranspose_same hinj).isUnit⟩
  rw [hW]
  exact (plaquetteHolonomy_ite_link_eq h1T hμν _ g).trans_ne hg1

end Witness

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.towerIndex_eq_zero_or_of_isLevelBond_blockOfOrigin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerIndex_eq_zero_or_of_isLevelBond_blockOfOrigin

/-- info:
'LatticeGauge.Multiscale.single_add_single_notMem_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.single_add_single_notMem_pair

/-- info:
'LatticeGauge.Multiscale.plaquetteHolonomy_ite_link_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.plaquetteHolonomy_ite_link_eq

/-- info:
'LatticeGauge.Multiscale.reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul

/-- info:
'LatticeGauge.Multiscale.towerLevelLineSum_congr_background_of_depth_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerLevelLineSum_congr_background_of_depth_one

/-- info:
'LatticeGauge.Multiscale.exists_gaugeComplementHessian_premises_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_gaugeComplementHessian_premises_of_plaquette

/-- info:
'LatticeGauge.Multiscale.gaugeComplementHessian_premises_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeComplementHessian_premises_witness
