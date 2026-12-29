/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.FunctionalGradient
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupGradient
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisProjection

/-!
# The gradient field of the functional (80) at the lift, in the norm `|·|_(-3)`

T. Bałaban, CMP 102 (1985), 277, (97)–(99), p. 293: the functional derivative `δV/δA′` is the
field `∇V(A′)` with `⟨δA′, ∇V(A′)⟩ = V′(A′) δA′` for the trace pairing; along the colour basis it
is the dual gradient `∑_c V′(A′)(δ_l b_c) b_c` (`ScaledSup.dualGradient`).

* `norm_dualGradient_fderiv_le`: the bound (98) of a functional gives `|∇V|_(-3) = O(‖A′‖²)`;
* `Multiscale.trace_mul_toFun_dualGradient`: the dual gradient is the gradient for the trace;
* `Multiscale.exists_norm_dualGradient_fderiv_remainderFunctional_le_sq`: (97)–(98) at the lift.
-/

@[expose] public section

open Finset Matrix Metric
open scoped ComplexOrder

namespace LatticeGauge

section Generic

variable {Λ κ' A η : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype κ'] [NormedAddCommGroup A]
  [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Fintype η]

/-- **The dual gradient of a functional with the bound (98)**: if
`‖V′(A′)(δ_l u)‖ ≤ C₄ ‖A′‖² s(l)⁻³ ‖u‖` for `‖A′‖ < a`, then
`|∇V(A′)|_(-3) ≤ C₄ ∑_k ‖e_k‖² ‖A′‖²` there. -/
theorem norm_dualGradient_fderiv_le (S : ScaledSupData ℂ Λ κ' A) {s : Λ → ℝ}
    (hs : ∀ l, 0 < s l) (e : η → A) {V : ScaledSup S → ℂ} {a C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hV : ∀ A' : ScaledSup S, ‖A'‖ < a → ∀ l u,
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤ C₄ * ‖A'‖ ^ 2 * (s l ^ 3)⁻¹ * ‖u‖) :
    ∀ A' ∈ ball (0 : ScaledSup S) a, ‖ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V A')‖ ≤
        C₄ * (∑ k, ‖e k‖ ^ 2) * ‖A'‖ ^ 2 := fun A' hA' ↦
  (ScaledSup.norm_dualGradient_ofScale_le (s := s) (hs := hs) (m := 3)
    (s' := fun _ : Empty ↦ (0 : ℝ)) (hs' := fun _ ↦ le_rfl) (m' := 0) (der := 0) S e _
    (mul_nonneg hC₄ (sq_nonneg _)) (hV A' (mem_ball_zero_iff.1 hA'))).trans_eq (by ring)

end Generic

/-- Dual gradient of the Wilson action after subtracting its constant and linear
first variations. The bound is uniform in the volume and depth for a fixed family of
directions. This is the action term in (98), before composing with the nonlinear chart. -/
theorem norm_dualGradient_fderiv_weightedWilsonActionC_sub_le_of_covariantGradScaling
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) (hτs : ∀ u, τ (star u) = star (τ u))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    {κ : Type*} [Fintype κ] [FiniteDimensional ℂ A] (b : κ → A) :
    let S := covariantGradScaling (Pi.single · 1) W w hw w' hw'
    let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ Multiscale.layerScale L K Ω l.site)
        (fun l ↦ Multiscale.layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let F := weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W
    ‖ScaledSup.dualGradient S Y₃ b
      ((fderiv ℂ F Z - fderiv ℂ F 0 - fderiv ℂ (fderiv ℂ F) 0 Z).comp
        (ScaledSup.equiv S).toContinuousLinearMap)‖ ≤
      ‖τ‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
        (8 * (22 + 32 * α) + 16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
        ∑ i, ‖b i‖ ^ 2 := by
  intro S Y₃ F
  have hr := (norm_nonneg _).trans hZ
  refine ScaledSup.norm_dualGradient_ofScale_le S b _ (by positivity) fun l z ↦ ?_
  exact norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling hΩ hϱ W hα hW
    τ hτ hτs hw hw' hwl hwl' Z hZ l z

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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

section Subspace

variable {𝔤 : Submodule ℝ A} (B : Module.Basis κ ℝ 𝔤)
  (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (t : A →ₚ[ℂ] ℂ)
  (ht : ∀ x y, t (x * y) = t (y * x))
  (hB : ∀ c c', (t ((B c : A) * B c')).re = if c = c' then 1 else 0)

include h𝔤 ht hB in
/-- The trace pairing with the dual gradient recovers the derivative in any direction
in the complex span of the colour subspace. -/
theorem trace_mul_toFun_dualGradient_of_mem_span [FiniteDimensional ℂ A]
    {Λ κ' κ'' : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype κ'] [Fintype κ'']
    (S : ScaledSupData ℂ Λ κ' A) (T : ScaledSupData ℂ Λ κ'' A)
    (f : ScaledSup S →L[ℂ] ℂ) (l : Λ) {u : A} (hu : u ∈ Submodule.span ℂ (𝔤 : Set A)) :
    t (u * ScaledSup.toFun (ScaledSup.dualGradient S T (fun c ↦ (B c : A)) f) l) =
      f (ScaledSup.ofFun S (Pi.single l u)) := by
  let g := f.toLinearMap ∘ₗ (ScaledSup.equiv S).symm.toLinearMap ∘ₗ
    LinearMap.single ℂ (fun _ : Λ ↦ A) l
  change _ = g u
  conv_rhs =>
    rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := B) h𝔤
      (fun i j ↦ ht (B i) (B j)) hB hu, map_sum]
  rw [ScaledSup.toFun_dualGradient, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_smul_comm, map_smul, ht, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

include h𝔤 ht hB in
/-- The sum against a field of admissible directions represents the functional. -/
theorem sum_trace_mul_toFun_dualGradient_of_mem_span [FiniteDimensional ℂ A]
    {Λ κ' κ'' : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype κ'] [Fintype κ'']
    (S : ScaledSupData ℂ Λ κ' A) (T : ScaledSupData ℂ Λ κ'' A)
    (f : ScaledSup S →L[ℂ] ℂ) (x : ScaledSup S)
    (hx : ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)) :
    ∑ l, t (ScaledSup.toFun x l *
      ScaledSup.toFun (ScaledSup.dualGradient S T (fun c ↦ (B c : A)) f) l) = f x := by
  have he : x = ∑ l, ScaledSup.ofFun S (Pi.single l (ScaledSup.toFun x l)) :=
    (congrArg (ScaledSup.equiv S).symm (Finset.univ_sum_single (ScaledSup.toFun x)).symm).trans
      (map_sum (ScaledSup.equiv S).symm _ _)
  conv_rhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦
    trace_mul_toFun_dualGradient_of_mem_span B h𝔤 t ht hB S T f l (hx l)

end Subspace

include htr hb in
/-- **The dual gradient along the colour basis is the gradient for the trace pairing**
(`δV/δA′` of (99), (101) for `⟨A, B⟩ = τ (A B)`): for a functional `f` on the scaled fields of
`S`, `τ (u ∇f(l)) = f(δ_l u)` for every link `l` and every `u`. -/
theorem trace_mul_toFun_dualGradient [FiniteDimensional ℂ A] {Λ κ' κ'' : Type*} [Fintype Λ]
    [DecidableEq Λ] [Fintype κ'] [Fintype κ''] (S : ScaledSupData ℂ Λ κ' A)
    (T : ScaledSupData ℂ Λ κ'' A)
    (f : ScaledSup S →L[ℂ] ℂ) (l : Λ) (u : A) :
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (u * ScaledSup.toFun (ScaledSup.dualGradient S T (fun c ↦ (b c : A)) f) l) =
      f (ScaledSup.ofFun S (Pi.single l u)) :=
  trace_mul_toFun_dualGradient_of_mem_span (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb
    S T f l (Submodule.eq_top_iff'.mp span_selfAdjoint u)

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 4 of CMP 102 at the lift of `H_π`, in the field form of (97)–(98)** (T. Bałaban,
CMP 102 (1985), 277, (97)–(98), p. 293): with the constants and thresholds of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad`, the gradient `δV/δA′ = ∇V(A′)` of
the functional `V` of (80) for the trace pairing (`τ (u ∇V(A′)(l)) = V′(A′)(δ_l u)`) has
`|∇V(A′)|_(-3) ≤ C₄ ‖A′‖²` for `‖A′‖ < a₃`. Readings: those of that theorem. -/
theorem exists_norm_dualGradient_fderiv_remainderFunctional_le_sq
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r a₃ αs C₄ ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < a₃ ∧ 0 < αs ∧ 0 ≤ C₄ ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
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
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          AnalyticOnNhd ℂ V (Metric.ball 0 r) ∧ AnalyticOnNhd ℂ (fderiv ℂ V) (Metric.ball 0 r) ∧
          (∀ (A' : ScaledSup S) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (u * ScaledSup.toFun
              (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V A')) l) =
              fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))) ∧
          ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
            ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V A')‖ ≤ C₄ * ‖A'‖ ^ 2 := by
  obtain ⟨r, a₃, αs, C₄, ϱs, νs, hr, ha₃, hαs, hC₄, H26⟩ :=
    exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  refine ⟨r, a₃, αs, C₄ * ∑ c, ‖(b c : A)‖ ^ 2, ϱs, νs, hr, ha₃, hαs,
    mul_nonneg hC₄ (sum_nonneg fun c _ ↦ sq_nonneg _),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃
  have h26 := H26 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP
  exact ⟨h26.1, h26.2.1, fun A' l u ↦ trace_mul_toFun_dualGradient b τ htr hb S Y₃ _ l u,
    fun A' hA' ↦ norm_dualGradient_fderiv_le S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site)
      (fun c ↦ (b c : A)) hC₄ h26.2.2 A' (mem_ball_zero_iff.2 hA')⟩

end Regime

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.norm_dualGradient_fderiv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_dualGradient_fderiv_le

/-- info:
'LatticeGauge.Multiscale.trace_mul_toFun_dualGradient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.trace_mul_toFun_dualGradient

/-- info:
'LatticeGauge.Multiscale.exists_norm_dualGradient_fderiv_remainderFunctional_le_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_dualGradient_fderiv_remainderFunctional_le_sq
