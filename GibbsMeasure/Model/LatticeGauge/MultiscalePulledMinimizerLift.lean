/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn
public import GibbsMeasure.Model.LatticeGauge.RetainedRowMatrixBackground
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftBlockSum

/-!
# The constrained minimiser of the pulled form as the lift of the retained rows

T. Bałaban, CMP 102 (1985), 277, (44)–(46), p. 285: the operator `H` of the chart is the
constrained minimiser `H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹` of the pulled form
`G⁻¹ = Δ_π + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985), 389, (3.122)–(3.126), p. 420, read on
the retained rows through the lift `retainedLift S b R H₀` (`Matrix.toLin` in the complex bases of
`Module.Basis.ofSelfAdjoint b`) of the matrix `H₀ = H_π` on the columns of the retained rows
(`retainedLevelBond`) times `diag(L^{d (K - j)})` (`retainedRowMatrix_mul_eq_one_of_mul_eq_one`).

* `exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette`: `Qb H_π = 1` at the print's
  objects at every background with small plaquettes, every premise discharged (the pulled form is
  positive definite and the rows of `Qb` are independent);
* `exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette`: the first clause of
  (45) in the block-sum form for the lift of `H_π` on a domain sequence at depth `K`.

AGAINST THE PRINT, FIRST: the print's averages (3.15) at the contour family are read as the
carrier's tower block-sum averages (a READING of `Q_j(U)`); all links of the torus stand in the
place of a domain with Dirichlet conditions (CMP 99, p. 417) and the plaquette bound in the place of
(3.35); `L ≥ 3`. The second clause `R D* H B = 0` of (45) is not proved here.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15), p. 393, (3.122)–(3.126), p. 420.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (44)–(46), p. 285.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Lift

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The lift of a datum on one row is bounded by the entries of its column**: for a real basis
`b` of `selfAdjoint A` there is `C ≥ 0`, depending on `b` and the norm of `A` only, such that for
every family `R` of rows, every scaling `S`, every matrix `H₀`, every row `p`, value `w` and fine
link `l`, if the entries `H₀((l, a), (p, c))` have norm at most `M`, then the lift of the datum `w`
at `p` has norm at most `C M ‖w‖` at `l`. Proof: `retainedLift_apply`; the coordinates of `w` in
`Module.Basis.ofSelfAdjoint b` are bounded by `‖w‖` (finite dimension). -/
theorem exists_norm_toFun_retainedLift_single_le [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N K : ℕ) [NeZero N]
      (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
        (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ)
      (p : Σ j : Fin (K + 1), R j) (w : A) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (M : ℝ), (∀ a c, ‖H₀ (l, a) (p, c)‖ ≤ M) →
      ‖ScaledSup.toFun (retainedLift S b R H₀ fun j b' ↦
          (Pi.single p w : (Σ j : Fin (K + 1), R j) → A) ⟨j, b'⟩) l‖ ≤ C * M * ‖w‖ := by
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (x : A) (c : κ),
      ‖b.ofSelfAdjoint.repr x c‖ ≤ Cb * ‖x‖ := by
    refine ⟨∑ c, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)‖,
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x c ↦ ?_⟩
    have h := (LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)).le_opNorm x
    have hs := Finset.single_le_sum
      (f := fun c ↦ ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ c)
    exact h.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg x))
  refine ⟨Fintype.card κ * Cb * ∑ a, ‖(b a : A)‖,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCb0) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    fun N K _ S R H₀ p w l M hM ↦ ?_⟩
  have hω : ∀ q : (Σ j : Fin (K + 1), R j) × κ,
      ‖b.ofSelfAdjoint.repr ((Pi.single p w : (Σ j : Fin (K + 1), R j) → A) ⟨q.1.1, q.1.2⟩) q.2‖ ≤
        if q.1 = p then Cb * ‖w‖ else 0 := by
    intro q
    split_ifs with hq
    · rw [show (⟨q.1.1, q.1.2⟩ : Σ j : Fin (K + 1), R j) = p from hq, Pi.single_eq_same]
      exact hCb w q.2
    · rw [show (⟨q.1.1, q.1.2⟩ : Σ j : Fin (K + 1), R j) = q.1 from rfl, Pi.single_eq_of_ne hq,
        map_zero, Finsupp.zero_apply, norm_zero]
  have hv : ∀ a, ‖(H₀ *ᵥ fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr
      ((Pi.single p w : (Σ j : Fin (K + 1), R j) → A) ⟨q.1.1, q.1.2⟩) q.2) (l, a)‖ ≤
      Fintype.card κ * (M * (Cb * ‖w‖)) := by
    intro a
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ q : (Σ j : Fin (K + 1), R j) × κ,
        ‖H₀ (l, a) q * b.ofSelfAdjoint.repr
          ((Pi.single p w : (Σ j : Fin (K + 1), R j) → A) ⟨q.1.1, q.1.2⟩) q.2‖ ≤
          if q.1 = p then M * (Cb * ‖w‖) else 0 := by
      intro q
      rw [norm_mul]
      split_ifs with hq
      · have hH : ‖H₀ (l, a) q‖ ≤ M := by
          rw [show q = (p, q.2) from Prod.ext hq rfl]
          exact hM a q.2
        have h1 := hω q
        rw [ite_eq_left hq] at h1
        exact mul_le_mul hH h1 (norm_nonneg _) ((norm_nonneg _).trans hH)
      · have h1 := hω q
        rw [ite_eq_right hq] at h1
        rw [norm_le_zero_iff.1 h1, norm_zero, mul_zero]
    refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p (fun s _ hs ↦ by simp [hs])
      (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp
  rw [retainedLift_apply, Module.Basis.equivFun_symm_apply]
  calc _ ≤ ∑ a, ‖(H₀ *ᵥ fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr
          ((Pi.single p w : (Σ j : Fin (K + 1), R j) → A) ⟨q.1.1, q.1.2⟩) q.2) (l, a)‖ *
          ‖b.ofSelfAdjoint a‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_smul _ _).le)
    _ ≤ ∑ a, Fintype.card κ * (M * (Cb * ‖w‖)) * ‖(b a : A)‖ :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [Module.Basis.ofSelfAdjoint_apply]
          exact mul_le_mul_of_nonneg_right (hv a) (norm_nonneg _)
    _ = Fintype.card κ * Cb * (∑ a, ‖(b a : A)‖) * M * ‖w‖ := by
        rw [← Finset.mul_sum]
        ring

/-- **The entries of the matrix of a lift on the column of a retained row, from the columns of a
matrix on the bonds of the levels**: on a domain sequence, for a matrix `H` from the bonds of the
levels (times a colour) to the `1`-forms of the torus whose columns `H diag(L^i) e_c` have colour
vectors of norm at most `B (L^{i(c)})^{-d} E(c, x)` at every bond `(x, ν)`, the matrix
`H₀ = H.submatrix (link, colour) (retainedLevelBond) · diag(L^{d (K - j)})` of the retained rows
has `‖H₀((l, a), (p, c))‖ ≤ B (L^{K - j(p)})⁻¹ E((retainedLevelBond p, c), l₋)`: the level of the
bond of the levels of a row of level `j` is `K - j`, and `m^d m^{-d} = 1` leaves one factor
`L^{-(K - j)}`. -/
theorem norm_submatrix_retainedLevelBond_mul_diagonal_le {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ) {B : ℝ}
    (E : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ →
      (ι → ZMod (towerSize L N K)) → ℝ)
    (hcol : ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod
          (towerSize L N K))) L K Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
            Pi.single c 1) (x, ν)‖ ≤
        B * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * E c x)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a : κ)
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (c : κ) :
    ‖(H.submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) (l, a) (p, c)‖ ≤
      B * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * E (retainedLevelBond hΩ p.1 p.2, c) l.site := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hℓ : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hD : (0 : ℝ) < ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := pow_pos hℓ _
  have h1 := (norm_le_norm_euclideanField _ (l.site, l.dir) a).trans
    (hcol (retainedLevelBond hΩ p.1 p.2, c) l.site l.dir)
  have heq : ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K
      Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
        Pi.single (retainedLevelBond hΩ p.1 p.2, c) 1) ((l.site, l.dir), a) =
      H ((l.site, l.dir), a) (retainedLevelBond hΩ p.1 p.2, c) *
        (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_diagonal]
    rfl
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le] at h1
  have h1' : ‖H ((l.site, l.dir), a) (retainedLevelBond hΩ p.1 p.2, c)‖ *
      (L : ℝ) ^ (K - (p.1 : ℕ)) ≤
      B * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
        E (retainedLevelBond hΩ p.1 p.2, c) l.site := h1
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, norm_mul, norm_pow, Complex.norm_natCast]
  rw [mul_comm (Fintype.card ι), pow_mul]
  calc ‖H ((l.site, l.dir), a) (retainedLevelBond hΩ p.1 p.2, c)‖ *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι =
        ‖H ((l.site, l.dir), a) (retainedLevelBond hΩ p.1 p.2, c)‖ *
          (L : ℝ) ^ (K - (p.1 : ℕ)) *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hℓ.ne', mul_one]
    _ ≤ B * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
          E (retainedLevelBond hΩ p.1 p.2, c) l.site *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) :=
        mul_le_mul_of_nonneg_right h1' (mul_nonneg hD.le (inv_nonneg.2 hℓ.le))
    _ = B * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * E (retainedLevelBond hΩ p.1 p.2, c) l.site *
        ((((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) := by ring
    _ = B * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * E (retainedLevelBond hΩ p.1 p.2, c) l.site := by
        rw [inv_mul_cancel₀ hD.ne', mul_one]

end Lift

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`.

**The constrained minimiser of the pulled form is a right inverse of the averages, every premise
discharged** (the first clause of T. Bałaban, CMP 102 (1985), 277, (45), p. 285, `Q H = 1`, for
`H = H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹`, `G⁻¹ = Δ_π + D R D* + Q* a Q` of CMP 99 (3.122)–(3.126), p. 420):
for `L ≥ 3` and `a > 0` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, bound after `b`, `τ`, `L`, `a` and
before `N`, `K`, `k`, `Ω`, `ϱ`, `W`, such that on every multiscale geometry of depth `k ≤ K` of the
tower torus with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Qb`, `Wb`, `Q'`, `D`, `R` the print's objects of
`exists_pullbackGauge_coarse_eq_of_plaquette`, `Qb H_π = 1`. Proof: `G⁻¹` is positive definite
((1) of `exists_pullbackGauge_coarse_eq_of_plaquette`); the rows of `Qb` are independent
(`Matrix.injective_vecMul_of_mul_eq_one` at `Qb H(T⁻¹) = 1`, `T = Δ + D R D* + Q* a Q`, from
`IsUnit (Qb T⁻¹ Qbᴴ).det` of `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`);
hence `Qb G Qbᴴ` is invertible (`Matrix.PosDef.isUnit_det_mul_inv_mul_conjTranspose`) and
`Matrix.mul_constrainedMinimizer`. -/
theorem exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
      Qb * Matrix.constrainedMinimizer
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
          1 := by
  obtain ⟨ϱ₁, ε₂, ν₁, hε₂, H1⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
      ha
  obtain ⟨ϱ₂, ε₃, ν₂, hε₃, H2⟩ := exists_pullbackGauge_coarse_eq_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha
  refine ⟨max ϱ₁ ϱ₂, min ε₂ ε₃, max ν₁ ν₂, lt_min hε₂ hε₃,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ ↦ ?_⟩
  have hP1 := (H1 N K ((le_max_left _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ)
    hsep W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Qb
    hQb).2.2.2 _ rfl
  have hinj := Matrix.injective_vecMul_of_mul_eq_one (Matrix.mul_constrainedMinimizer hP1.2)
  have hPD := (H2 N K ((le_max_right _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_right _ _).trans hϱ)
    hsep W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb
    hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ rfl).1
  exact Matrix.mul_constrainedMinimizer (hPD.isUnit_det_mul_inv_mul_conjTranspose hinj)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette` (the
averages a READING of `Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35);
`L ≥ 3`), at the depth `K` of a domain sequence; the scaled spaces are those whose derivative part
is indexed by the plaquettes (the domain of `retainedLift`). The second clause `R D* H B = 0` of
(45) is not proved here.

**The first clause of (45) for the lift of the constrained minimiser of the pulled form, in the
block-sum form, every premise discharged** (T. Bałaban, CMP 102 (1985), 277, (45), p. 285,
`L^{j'} η Q_{j'} H B = B` on the retained rows, with the print's `H` of (3.126), p. 420, of CMP 99
(1985), 389): for `L ≥ 3` and `a > 0` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before the volume,
the depth, the domains and the background, such that on every domain sequence `Ω` of depth `K` with
`N ≥ ν₀`, `ϱ ≥ ϱ₀`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Qb`, `Wb`,
`Q'`, `D`, `R` the print's objects at the depth `K` and `H₀` the matrix of `H_π` on the columns of
the retained rows (`retainedLevelBond`) times `diag(L^{d (K - j)})`, the lift
`H = retainedLift S b (retainedBonds L N K Ω) H₀` satisfies, on every scaled space `S`,
`Q^B_j(W)(ℜ (H w))(c) + i Q^B_j(W)(ℑ (H w))(c) = w(j, c)` for every datum `w` and retained row
`(j, c)`. Proof: `Qb H_π = 1`
(`exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette`) on the bonds of the torus
(`Matrix.submatrix_mul` along the bijection `Subtype.val`), the retained rows
(`retainedRowMatrix_mul_eq_one_of_mul_eq_one`) and
`towerBlockSumAverage_retainedLift_add_I_smul_eq`. -/
theorem exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K Mc : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L K Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette b
    τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K Mc _ hN ϱ Ω hΩ hϱ W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S
    w j c ↦ ?_⟩
  have h1 := H N K hN K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ hΩ.separated_of_one_le W hW Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ
  have hbij : Function.Bijective (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
      κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) :=
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have h2 : Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
      ((ι → ZMod (towerSize L N K)) × ι) × κ) * (Matrix.constrainedMinimizer
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
          Qb).submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
            ((ι → ZMod (towerSize L N K)) × ι) × κ) id = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ hbij, h1, Matrix.submatrix_id_id]
  have h3 := retainedRowMatrix_mul_eq_one_of_mul_eq_one hΩ b W Qb hQb _ h2
  subst hH₀
  exact towerBlockSumAverage_retainedLift_add_I_smul_eq b contourFamily W (retainedBonds L N K Ω)
    S _ h3 w j c

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` (the
averages a READING of `Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35),
with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only), at the depth `K` of a domain
sequence; the scaled spaces are those whose derivative part is indexed by the plaquettes (the
domain of `retainedLift`); an ENTRY form: the decay is read at the corner of the cell of the link
and from the anchor `p₋` of the row (the corner of its bond of the levels, moved by `L^{K-j} e_μ`
when that corner is not of the row's layer), and the factor is `(L^{K-j(p)})⁻¹` of the level of the
row, for the carrier's data (`m^d` times the print's, `m = L^{K-j}`) in the place of the print's
normalisation `|L^j η H(b, c′)| ≤ B₀ (L^{j′} η)^{-d} e^{-δ₀ d(c₋, c′₋)}`.

**The kernel of the lift of the constrained minimiser of the pulled form, in the entry form, with
the rate and the constants chosen before the plaquette constant and the constant of the current**
(the value bound of the kernel of the print's `H` used inside T. Bałaban, CMP 102 (1985), 277,
(69), p. 288, in the entry form above, for `H = H_π` of CMP 99 (1985), 389, (3.126), p. 420, on the
retained rows): for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such
that for every rate `0 < μ ≤ μ₀` there are `B₀, B₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`,
depending on `d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`, such that on every
domain sequence `Ω` of depth `K` with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the
print's objects at the depth `K` and `H₀` the matrix of `H_π` on the columns of the retained rows
times `diag(L^{d (K - j)})`, the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` has, on
every scaled space `S`, for every retained row `p`, value `w` and fine link `l`,
`‖(H (δ_p w))(l)‖ ≤ (B₀ + B₁ ε_J) e^{-(μ/256) D(r(l), p₋)} (L^{K-j(p)})⁻¹ ‖w‖`. Proof: the
entries of `H₀` on the column of `p` are `L^{d (K - j)}` times those of `H_π`, bounded by the
column theorem `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` at the bond
`retainedLevelBond p` (`m^d m^{-d} = 1`, one factor `L^{-(K-j)}` left); the lift on one row by
`exists_norm_toFun_retainedLift_single_le`; the decay read at the corner of the cell of `l` by
`exp_layerDist_layerCorner_le_mul` (the factor `e^{(μ/256) d}`). -/
theorem exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ B₀ B₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  obtain ⟨C, hC0, HC⟩ := exists_norm_toFun_retainedLift_single_le (ι := ι) (L := L) b
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hd := Real.exp_pos (μ / 8 / 32 * Fintype.card ι)
  refine ⟨C * C₀ * Real.exp (μ / 8 / 32 * Fintype.card ι),
    C * C₁ * Real.exp (μ / 8 / 32 * Fintype.card ι), εs, εJs, ϱs, νs,
    mul_nonneg (mul_nonneg hC0 H.1) hd.le, mul_nonneg (mul_nonneg hC0 H.2.1) hd.le, H.2.2.1,
    H.2.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ H₀ hH₀ S p w l ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hℓ : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos (Nat.cast_pos.2 hL0) _
  have hentry : ∀ a' c', ‖H₀ (l, a') (p, c')‖ ≤ (C₀ + C₁ * εJ) *
      ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          l.site (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := by
    intro a' c'
    rw [hH₀]
    exact norm_submatrix_retainedLevelBond_mul_diagonal_le hΩ _ (B := C₀ + C₁ * εJ)
      (fun c x ↦ Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω x
        (if layer K Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
            (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
      (H.2.2.2.2 N K K Ω hgeom le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0 hεs hW εJ hεJ
        hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ) l a' p c'
  have hcorner := (exp_layerDist_layerCorner_le_mul hgeom (-(μ / 8 / 32))
    (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
      towerCorner L N K p.1 p.2.1.site
    else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
      (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) l.site).2
  simp only [neg_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < μ / 8 / 32)] at hcorner
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω l.site
      (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
      (layerCorner L K Ω l.site) (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
  rw [← he₁] at hentry
  rw [← he₁, ← he₂] at hcorner
  rw [← he₂]
  have hB : 0 ≤ C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 (add_nonneg H.1 (mul_nonneg H.2.1 hεJ)))
      (inv_nonneg.2 hℓ.le)) (norm_nonneg w)
  refine (HC N K S (retainedBonds L N K Ω) H₀ p w l _ hentry).trans ?_
  calc C * ((C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * e₁) * ‖w‖ =
        C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ * e₁ := by ring
    _ ≤ C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ *
        (Real.exp (μ / 8 / 32 * Fintype.card ι) * e₂) := mul_le_mul_of_nonneg_left hcorner hB
    _ = (C * C₀ * Real.exp (μ / 8 / 32 * Fintype.card ι) +
          C * C₁ * Real.exp (μ / 8 / 32 * Fintype.card ι) * εJ) * e₂ *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, at the flat field `W = 1`, `ε = ε_J = 0`, on the maximal domain sequence
of the whole torus (`maximalDomains L N Mc ϱ univ`, a domain sequence by
`isDomainSequence_maximalDomains`), with the print's objects at the depth `K`.

**The hypotheses of `exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette` and
of `exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` hold together at the flat
field**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are
`B₀ ≥ 0`, `ϱ₀ ≥ 0` and `ν₀` such that on every tower torus with `N ≥ ν₀`, every depth `K` and every
`Mc`, the maximal domain sequence of the whole torus at `ϱ₀` is a domain sequence, and on it, at
the flat field, the lift `H` of the constrained minimiser of the pulled form satisfies the
block-sum form of the first clause of (45) and
`‖(H (δ_p w))(l)‖ ≤ B₀ e^{-(μ/256) D(r(l), p₋)} (L^{K-j(p)})⁻¹ ‖w‖`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of the two
theorems are on the objects only (the domain sequence, the volume, the plaquettes, the current):
their constants are existential and the numeric regime is compiled in their proofs. NOT (ii) and
NOT (iii): the field is flat. -/
theorem retainedLift_pullbackGauge_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ B₀ ϱ₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 ≤ ϱ₀ ∧ ∀ (N K Mc : ℕ) [NeZero N], ν₀ ≤ N →
      IsDomainSequence L N K Mc ϱ₀
        (maximalDomains L N Mc ϱ₀ (univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = maximalDomains L N Mc ϱ₀ univ →
      ∀ hΩ : IsDomainSequence L N K Mc ϱ₀ Ω,
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
              (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
            Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
              (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
                selfAdjoint A) : A) = w j c) ∧
        ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
              (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
            B₀ * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (layerCorner L K Ω l.site)
              (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  refine (exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H4 ↦ ?_
  obtain ⟨ϱc, ε₁, νc, hε₁, H2⟩ :=
    exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  refine ⟨B₀, max (max ϱs ϱc) 0, max νs νc, H4.1, le_max_right _ _, fun N K Mc _ hN ↦
    ⟨isDomainSequence_maximalDomains (le_max_right _ _) (fun _ y _ _ ↦ mem_univ y),
      fun Ω _ hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S ↦ ?_⟩⟩
  subst hW1
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ =
        0 :=
    fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ = 0 :=
    fun l ↦ by rw [current_one, norm_zero]
  refine ⟨fun w j c ↦ H2 N K Mc ((le_max_right _ _).trans hN) _ Ω hΩ
    ((le_max_right _ _).trans (le_max_left _ _)) 1
    (fun p ↦ (hW0 p).le.trans (div_nonneg hε₁.le (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
    H₀ hH₀ S w j c, fun p w l ↦ ?_⟩
  have key := H4.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) _ Ω hΩ
    ((le_max_left _ _).trans (le_max_left _ _)) 1 0 le_rfl H4.2.2.1.le
    (fun p ↦ (hW0 p).le.trans (le_of_eq (zero_div _).symm)) 0 le_rfl H4.2.2.2.1.le
    (fun l ↦ (hJ0 l).le.trans (le_of_eq (zero_div _).symm)) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀
    hH₀ S p w l
  exact key.trans_eq (by rw [mul_zero, add_zero])

end Regime

/-- info:
'LatticeGauge.Multiscale.exists_norm_toFun_retainedLift_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_toFun_retainedLift_single_le

/-- info:
'LatticeGauge.Multiscale.norm_submatrix_retainedLevelBond_mul_diagonal_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_submatrix_retainedLevelBond_mul_diagonal_le

/-- info:
'LatticeGauge.Multiscale.exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mul_pullbackGauge_constrainedMinimizer_eq_one_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.retainedLift_pullbackGauge_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedLift_pullbackGauge_flat_witness

end LatticeGauge.Multiscale
