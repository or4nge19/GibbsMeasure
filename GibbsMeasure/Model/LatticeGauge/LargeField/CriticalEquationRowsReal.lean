/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsChartBounds
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationReal
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.ConjugationUnique
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupGradientStar

/-!
# The critical configuration of Proposition 6 is real for real data

T. Bałaban, CMP 102 (1985), 277, (99)–(103), (111), Proposition 6, on configurations with values
in `𝔤^c`: the averaging, the action and the operators of (111) are real, so the solution of
(111) at a real offset and the configuration `H₁ B` of a real datum take values in `𝔤`.

## Main results

* `LatticeGauge.apply_semiconj_of_chart`, `LatticeGauge.fderiv_semiconj_apply_semiconj_of_chart`:
  the functional `V` of (99) and its derivative are real on a set where the chart is real;
* `LatticeGauge.fderiv_zero_apply_star_eq_conj`: the derivative at `0` of a real function is real;
* `exists_star_objects_of_rows`: the operators, the form `β` and the functional `V` of (111) are
  real at the rows;
* `exists_star_solution_and_isSelfAdjoint_of_rows`: `H₁ B` of a real datum is Hermitian, the adjoint
  maps solutions of (111) at a Hermitian offset to solutions, and (47) preserves Hermitian fields;
* `exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows`: for a real datum, `A₁′` and
  `A₁′ - H D(A₁′)` are Hermitian, with (19)–(21) as a reduction to (128).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

section Functional

/-- **The functional `V` of CMP 102 (99) is real where the chart is**: for `T` with
`T ∘ σ = ⋆ ∘ T`, `H (w⋆) = σ (H w)`, an action with `𝒜(Z⋆) = conj 𝒜(Z)`, a form with
`P(Z⋆, Z′⋆) = conj P(Z, Z′)` and `K ∘ σ = σ ∘ K`, the functional `V` of (80) at
`χ(B) = B - H D(B)`, less the quadratic part `𝒜′(0) T B + ½ (P(TB, TB) - 𝒜′(0) T K B)`, has
`V(σ y) = conj V(y)` at every `y` with `D(σ y) = D(y)⋆`. -/
theorem apply_semiconj_of_chart {E Fd Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] [StarAddMonoid Fd] [StarModule ℂ Fd]
    [ContinuousStar Fd] [Star Y] {σ : E →L[ℝ] E} {T : E →L[ℂ] Fd}
    (hT : ∀ x, T (σ x) = star (T x)) {H : Y → E} (hH : ∀ w, H (star w) = σ (H w))
    {D : E → Y} {Act : Fd → ℂ} (hAct : ∀ Z, Act (star Z) = starRingEnd ℂ (Act Z))
    {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} (hP : ∀ Z Z', P (star Z) (star Z') = starRingEnd ℂ (P Z Z'))
    {K : E → E} (hK : ∀ B, K (σ B) = σ (K B)) {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - H (D B))) +
      (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
      (Act (T (B - H (D B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (D B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (D B))) (T (B - H (D B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))
    {y : E} (hy : D (σ y) = star (D y)) : V (σ y) = starRingEnd ℂ (V y) := by
  -- the conjugations of `ℂ` and of `Fd` as real continuous linear maps
  let τc : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hτc : ∀ w, τc w = starRingEnd ℂ w := fun w ↦ Complex.conjCLE_apply w
  have hτ : ∀ (c w : ℂ), τc (c • w) = starRingEnd ℂ c • τc w := fun c w ↦ by
    rw [hτc, hτc, smul_eq_mul, smul_eq_mul, map_mul]
  have hτi : Function.Involutive τc := fun w ↦ by rw [hτc, hτc, Complex.conj_conj]
  let σF : Fd →L[ℝ] Fd :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c Z ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, star_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  have hσF : ∀ (c : ℂ) Z, σF (c • Z) = starRingEnd ℂ c • σF Z := fun c Z ↦ star_smul c Z
  have hσFi : Function.Involutive σF := fun Z ↦ star_star Z
  have hev : ∀ᶠ Z in 𝓝 (0 : Fd), Act (σF Z) = τc (Act Z) :=
    Eventually.of_forall fun Z ↦ (hAct Z).trans (hτc _).symm
  have h0 : σF 0 = 0 := star_zero _
  -- the first and second derivatives of the action at `0` are real
  have hA1 : ∀ Z, fderiv ℂ Act 0 (star Z) = starRingEnd ℂ (fderiv ℂ Act 0 Z) := fun Z ↦ by
    have h := fderiv_apply_semiconj (𝕜 := ℂ) hσF hτ hσFi hτi hev Z
    rw [h0, hτc] at h
    exact h
  have hA2 : ∀ Z Z', fderiv ℂ (fderiv ℂ Act) 0 (star Z) (star Z') =
      starRingEnd ℂ (fderiv ℂ (fderiv ℂ Act) 0 Z Z') := fun Z Z' ↦ by
    have h := fderiv_fderiv_apply_semiconj (𝕜 := ℂ) hσF hτ hσFi hτi hev Z' Z
    rw [h0, hτc] at h
    exact h
  have hA0 : starRingEnd ℂ (Act 0) = Act 0 := by rw [← hAct, star_zero]
  have hZ : T (σ y - H (D (σ y))) = star (T (y - H (D y))) := by
    rw [hy, hH, ← map_sub, hT]
  rw [hV, hV, hZ, hT, hK, hT]
  simp only [hAct, hA1, hA2, hP, hA0, map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat]

/-- **The derivative at `0` of a conjugation-real function is real**: if `f (Z⋆) = conj (f Z)`
for every `Z`, then `f′(0) (Z⋆) = conj (f′(0) Z)`. -/
theorem fderiv_zero_apply_star_eq_conj {Fd : Type*} [NormedAddCommGroup Fd] [NormedSpace ℂ Fd]
    [StarAddMonoid Fd] [StarModule ℂ Fd] [ContinuousStar Fd] {f : Fd → ℂ}
    (hf : ∀ Z, f (star Z) = starRingEnd ℂ (f Z)) (Z : Fd) :
    fderiv ℂ f 0 (star Z) = starRingEnd ℂ (fderiv ℂ f 0 Z) := by
  let τc : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hτc : ∀ w, τc w = starRingEnd ℂ w := fun w ↦ Complex.conjCLE_apply w
  have hτ : ∀ (c w : ℂ), τc (c • w) = starRingEnd ℂ c • τc w := fun c w ↦ by
    rw [hτc, hτc, smul_eq_mul, smul_eq_mul, map_mul]
  have hτi : Function.Involutive τc := fun w ↦ by rw [hτc, hτc, Complex.conj_conj]
  let σF : Fd →L[ℝ] Fd :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c Z ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, star_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  have hσF : ∀ (c : ℂ) Z, σF (c • Z) = starRingEnd ℂ c • σF Z := fun c Z ↦ star_smul c Z
  have hσFi : Function.Involutive σF := fun Z ↦ star_star Z
  have hev : ∀ᶠ Z in 𝓝 (0 : Fd), f (σF Z) = τc (f Z) :=
    Eventually.of_forall fun Z ↦ (hf Z).trans (hτc _).symm
  have h := fderiv_apply_semiconj (𝕜 := ℂ) hσF hτ hσFi hτi hev Z
  rw [show σF 0 = 0 from star_zero _, hτc] at h
  exact h

/-- **The derivative of the functional `V` of CMP 102 (99) is real where the chart is**: in the
setting of `apply_semiconj_of_chart`, for an antilinear involution `σ` and `D(σ y) = D(y)⋆` on an
open set `U`, `V′(σ x) (σ v) = conj (V′(x) v)` at every `x ∈ U` (not only at the real points). -/
theorem fderiv_semiconj_apply_semiconj_of_chart {E Fd Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] [StarAddMonoid Fd]
    [StarModule ℂ Fd] [ContinuousStar Fd] [Star Y] {σ : E →L[ℝ] E}
    (hσ : ∀ (c : ℂ) v, σ (c • v) = starRingEnd ℂ c • σ v) (hσi : Function.Involutive σ)
    {T : E →L[ℂ] Fd} (hT : ∀ x, T (σ x) = star (T x)) {H : Y → E}
    (hH : ∀ w, H (star w) = σ (H w)) {D : E → Y} {U : Set E} (hU : IsOpen U)
    (hD : ∀ y ∈ U, D (σ y) = star (D y)) {Act : Fd → ℂ}
    (hAct : ∀ Z, Act (star Z) = starRingEnd ℂ (Act Z)) {P : Fd →L[ℂ] Fd →L[ℂ] ℂ}
    (hP : ∀ Z Z', P (star Z) (star Z') = starRingEnd ℂ (P Z Z')) {K : E → E}
    (hK : ∀ B, K (σ B) = σ (K B)) {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - H (D B))) +
      (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
      (Act (T (B - H (D B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (D B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (D B))) (T (B - H (D B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))
    {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℂ V (σ x) (σ v) = starRingEnd ℂ (fderiv ℂ V x v) := by
  let τc : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hτc : ∀ w, τc w = starRingEnd ℂ w := fun w ↦ Complex.conjCLE_apply w
  have hτ : ∀ (c w : ℂ), τc (c • w) = starRingEnd ℂ c • τc w := fun c w ↦ by
    rw [hτc, hτc, smul_eq_mul, smul_eq_mul, map_mul]
  have hτi : Function.Involutive τc := fun w ↦ by rw [hτc, hτc, Complex.conj_conj]
  have hloc : ∀ᶠ y in 𝓝 x, V (σ y) = τc (V y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
      (apply_semiconj_of_chart hT hH hAct hP hK hV (hD y hy)).trans (hτc _).symm
  have h := fderiv_apply_semiconj (𝕜 := ℂ) hσ hτ hσi hτi hloc v
  rw [hτc] at h
  exact h

end Functional

end LatticeGauge

namespace LatticeGauge.Multiscale

open Finset _root_.Matrix Metric
open scoped ComplexOrder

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

include htr hb in
/-- **The objects of (111) are real** (T. Bałaban, CMP 102 (1985), 277, (45)–(55), (99)–(111), on
configurations with values in `𝔤^c`): in the regime of
`exists_linearizingMap_sub_regime_lift_of_rows`, with `σ Z = Z⋆` fieldwise and a radius `r` chosen
before the volume: `σ` is an isometry of the norm (43), `H` and the linearising map `D` (for
`‖B‖ < r`) commute with the adjoint,
`G (σ x) = (G x)⋆`, the form `β` of (99) and the derivative of the action at `0` are real, and
`V′(σ x) (σ u) = conj (V′(x) u)` for `‖x‖ < r`. -/
theorem exists_star_objects_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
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
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
            (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖) ∧
            (∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))) ∧
            (∀ B : ScaledSup S, ‖B‖ < r →
              Dl (ScaledSup.ofFun S (star (ScaledSup.toFun B))) = star (Dl B)) ∧
            (∀ x, G (ScaledSup.ofFun S (star (ScaledSup.toFun x))) =
              (star (G x).1, star (G x).2)) ∧
            (∀ δ x, β (ScaledSup.ofFun S (star (ScaledSup.toFun δ)))
              (ScaledSup.ofFun S (star (ScaledSup.toFun x))) = starRingEnd ℂ (β δ x)) ∧
            (∀ Z, fderiv ℂ Act 0 (star Z) = starRingEnd ℂ (fderiv ℂ Act 0 Z)) ∧
            ∀ x : ScaledSup S, ‖x‖ < r → ∀ u,
              fderiv ℂ V (ScaledSup.ofFun S (star (ScaledSup.toFun x)))
                (ScaledSup.ofFun S (star (ScaledSup.toFun u))) =
                  starRingEnd ℂ (fderiv ℂ V x u) := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_star_covariantGrad (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun r₂ h' ↦ h'.elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦ h'.elim fun νs₂ h' ↦ ?_
  obtain ⟨α₄, hα₄, ρ, hρ, _M, -, ν₄, H4⟩ :=
    LatticeGauge.exists_structureNewCoordC_star_of_layer (ι := ι) (A := A) hL2
  refine ⟨r₂, min αs₂ α₄, max ϱs₂ (2 * (Fintype.card ι + 1) * L), max νs₂ ν₄, h'.1,
    lt_min h'.2.1 hα₄,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  -- the rows, the Hessian and the trace are real
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  have hM : (gaugeComplementHessian L K Ω b τ htr hb W Q' a).map (starRingEnd ℂ) =
      gaugeComplementHessian L K Ω b τ htr hb W Q' a :=
    map_starRingEnd_gaugeComplementHessian L K Ω b τ htr hb W hQ'r a
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hreg := h'.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α
    hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  intro Φ Dl P hP Act T H V β G hGdef
  have hreg' : (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖) ∧
      (∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))) ∧
      ∀ B : ScaledSup S, ‖B‖ < r₂ →
        Dl (ScaledSup.ofFun S (star (ScaledSup.toFun B))) = star (Dl B) := hreg
  have hSs := hreg'.1
  have hHs := hreg'.2.1
  have hDs := hreg'.2.2
  -- the action and the form `P` are real
  have hAct : ∀ Z, Act (star Z) = starRingEnd ℂ (Act Z) := fun Z ↦
    LatticeGauge.weightedWilsonActionC_unitary_star
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) _ hτs (fun _ ↦ 1)
      (fun _ ↦ map_one _) W Z
  have hv : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr ((star Y) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Y ⟨r.1.1, r.1.2⟩) r.2 := fun Y ↦ funext fun r ↦
    Module.Basis.ofSelfAdjoint_repr_star b _ _
  have hPs : ∀ Z Z', P (star Z) (star Z') = starRingEnd ℂ (P Z Z') := fun Z Z' ↦ by
    rw [hP, hP, hv, hv, mulVec_star_of_map_starRingEnd_eq hM, star_dotProduct_star,
      dotProduct_comm]
    rfl
  -- the adjoint of fields
  obtain ⟨σR, hσR, -, hσ, hσi⟩ := ScaledSup.exists_starCLM fun Z ↦ (hSs Z).le
  have hT : ∀ x, T (σR x) = star (T x) := fun x ↦ by
    rw [hσR]
    rfl
  have hH' : ∀ w, H (star w) = σR (H w) := fun w ↦ by
    rw [hσR, ← hHs w, ScaledSup.ofFun_toFun]
  -- the second derivative of the chart at `0` is real
  have hst := (H4 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α
    hα (hαα.trans (min_le_right _ _)) hWp _ S hSw fun Z ↦ (hSs Z).le).2.2.2
  let τΦ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :=
    (starL' ℝ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) ≃L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)).toContinuousLinearMap
  have hτΦ : ∀ (c : ℂ) w, τΦ (c • w) = starRingEnd ℂ c • τΦ w := fun c w ↦ star_smul c w
  have hτΦi : Function.Involutive τΦ := fun w ↦ star_star w
  have hevΦ : ∀ᶠ y in 𝓝 (0 : ScaledSup S), Φ (σR y) = τΦ (Φ y) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hρ) fun y hy ↦ by
      rw [hσR]
      exact hst y hy
  have hΦ2 : ∀ w u, fderiv ℂ (fderiv ℂ Φ) 0 (σR w) (σR u) =
      star (fderiv ℂ (fderiv ℂ Φ) 0 w u) := fun w u ↦ by
    have h := fderiv_fderiv_apply_semiconj (𝕜 := ℂ) hσ hτΦ hσi hτΦi hevΦ u w
    rw [map_zero] at h
    exact h
  have hK : ∀ B, H (fderiv ℂ (fderiv ℂ Φ) 0 (σR B) (σR B)) =
      σR (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)) := fun B ↦ by
    rw [hΦ2, hH']
  -- the derivative of the action at `0` and the derivative of `V` are real
  have hA1 : ∀ Z, fderiv ℂ Act 0 (star Z) = starRingEnd ℂ (fderiv ℂ Act 0 Z) :=
    LatticeGauge.fderiv_zero_apply_star_eq_conj hAct
  have hDσ : ∀ y ∈ ball (0 : ScaledSup S) r₂, Dl (σR y) = star (Dl y) := fun y hy ↦ by
    rw [hσR]
    exact hDs y (mem_ball_zero_iff.1 hy)
  have hVd : ∀ x : ScaledSup S, ‖x‖ < r₂ → ∀ u,
      fderiv ℂ V (σR x) (σR u) = starRingEnd ℂ (fderiv ℂ V x u) := fun x hx u ↦
    LatticeGauge.fderiv_semiconj_apply_semiconj_of_chart (D := Dl)
      (K := fun B ↦ H (fderiv ℂ (fderiv ℂ Φ) 0 B B)) (V := V) hσ hσi hT hH' isOpen_ball hDσ hAct
      hPs hK (fun _ ↦ rfl) (mem_ball_zero_iff.2 hx) u
  -- the rows and the form `β` are real
  have hvσ : ∀ x, (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (σR x) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := fun x ↦ by
    rw [hT]
    exact hv (T x)
  have hG : ∀ x, G (σR x) = (star (G x).1, star (G x).2) := fun x ↦ by
    rw [hGdef, hGdef, hvσ, mulVec_star_of_map_starRingEnd_eq hQbr,
      mulVec_star_of_map_starRingEnd_eq hRDr]
  have hβ : ∀ δ x, β (σR δ) (σR x) = starRingEnd ℂ (β δ x) := fun δ x ↦ by
    simp only [β]
    rw [hT, hT, hPs, hPs, hΦ2, hΦ2, ← star_add, hH', hT, hA1]
    simp only [map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat]
  refine ⟨hSs, hHs, hDs, fun x ↦ ?_, fun δ x ↦ ?_, hA1, fun x hx u ↦ ?_⟩
  · rw [← hσR]
    exact hG x
  · rw [← hσR, ← hσR]
    exact hβ δ x
  · rw [← hσR, ← hσR]
    exact hVd x hx u

include htr hb in
/-- **The adjoint maps solutions of (111) at a real offset to solutions, and `H₁ B` of a real datum
is real** (T. Bałaban, CMP 102 (1985), 277, (101)–(103), (111), on configurations with values in
`𝔤^c`): in the regime of `exists_linearizingMap_sub_regime_lift_of_rows`, for every operator `𝔊`
with (G1)–(G2), with a radius `r` chosen before the volume: the adjoint is an isometry of the norm
(43); every `β`-orthogonal `HB` with `G HB = (v, 0)` for a real datum `v` is Hermitian; if `𝔄` is
Hermitian, `‖A₁ + 𝔄‖ < r` and `A₁` solves (111) at `𝔄`, so does `A₁⋆`; and `B - H D(B)` is Hermitian
for Hermitian `B` with `‖B‖ < r`. Proof: the objects of (111) are real
(`exists_star_objects_of_rows`), `β` is nondegenerate on `ker G`
(`exists_eq_zero_of_forall_apply_eq_zero_of_rows`), so `𝔊` commutes with the adjoint
(`apply_conj_eq_conj_apply_of_nondegenerate`) and `HB` is real (`conj_eq_self_of_nondegenerate`). -/
theorem exists_star_solution_and_isSelfAdjoint_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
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
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖) ∧
            (∀ v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ,
              star v = v → ∀ HB : ScaledSup S, G HB = (v, 0) → (∀ δ, G δ = 0 → β δ HB = 0) →
                ∀ l, IsSelfAdjoint (ScaledSup.toFun HB l)) ∧
            (∀ 𝔄 A₁ : ScaledSup S, (∀ l, IsSelfAdjoint (ScaledSup.toFun 𝔄 l)) → ‖A₁ + 𝔄‖ < r →
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 →
              ScaledSup.ofFun S (star (ScaledSup.toFun A₁)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  (fderiv ℂ V (ScaledSup.ofFun S (star (ScaledSup.toFun A₁)) + 𝔄))) = 0) ∧
            ∀ B : ScaledSup S, (∀ l, IsSelfAdjoint (ScaledSup.toFun B l)) → ‖B‖ < r →
              ∀ l, IsSelfAdjoint (ScaledSup.toFun (B - H (Dl B)) l) := by
  obtain ⟨r, αs₁, ϱs₁, νs₁, hr, hαs₁, H1⟩ :=
    exists_star_objects_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨αs₃, ϱs₃, νs₃, hαs₃, H3⟩ :=
    exists_eq_zero_of_forall_apply_eq_zero_of_rows (ι := ι) b τ htr hb hL ha proj hproj
  refine ⟨r, min αs₁ αs₃, max ϱs₁ ϱs₃, max νs₁ νs₃, hr, lt_min hαs₁ hαs₃,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊
  have hob := H1 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
  have hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0 :=
    H3 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
  have hSs : ∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖ := hob.1
  -- the adjoint of fields and its fixed points
  obtain ⟨σR, hσR, -, -, hσi⟩ := ScaledSup.exists_starCLM fun Z ↦ (hSs Z).le
  obtain ⟨σY, hσY⟩ : ∃ σY : ScaledSup Y₃ → ScaledSup Y₃,
      ∀ w, σY w = ScaledSup.ofFun Y₃ (star (ScaledSup.toFun w)) := ⟨_, fun _ ↦ rfl⟩
  have hσYi : ∀ w, σY (σY w) = w := fun w ↦ by
    rw [hσY, hσY, ScaledSup.toFun_ofFun, star_star, ScaledSup.ofFun_toFun]
  have hsa : ∀ Z : ScaledSup S, (∀ l, IsSelfAdjoint (ScaledSup.toFun Z l)) → σR Z = Z :=
    fun Z hZ ↦ (hσR Z).trans (congrArg (ScaledSup.ofFun S) (funext fun l ↦ (hZ l).star_eq))
  have hsa' : ∀ Z : ScaledSup S, σR Z = Z → ∀ l, IsSelfAdjoint (ScaledSup.toFun Z l) :=
    fun Z hZ l ↦ by
      have h1 := congrArg (fun z ↦ ScaledSup.toFun z l) hZ
      rw [hσR] at h1
      exact h1
  have hbe : ∀ k, star ((b k : selfAdjoint A) : A) = (b k : A) :=
    fun k ↦ selfAdjoint.mem_iff.1 (b k).2
  have hstar : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (k : κ),
      star (Pi.single l (b k : A) : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) =
        Pi.single l (b k : A) := fun l k ↦ by
    rw [← Pi.single_star, hbe]
  have hσu : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (k : κ),
      σR (ScaledSup.ofFun S (Pi.single l (b k : A))) = ScaledSup.ofFun S (Pi.single l (b k : A)) :=
    fun l k ↦ by
      rw [hσR, ScaledSup.toFun_ofFun, ← Pi.single_star, hbe]
  -- the objects of (111) are real
  have hHs : ∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w)) := hob.2.1
  have hH' : ∀ w, H (star w) = σR (H w) := fun w ↦ by
    rw [hσR, ← hHs w, ScaledSup.ofFun_toFun]
  have hDσ : ∀ B : ScaledSup S, ‖B‖ < r → Dl (σR B) = star (Dl B) := fun B hB ↦ by
    rw [hσR]
    exact hob.2.2.1 B hB
  have hGσ : ∀ x, G (σR x) = (star (G x).1, star (G x).2) := fun x ↦ by
    rw [hσR]
    exact hob.2.2.2.1 x
  have hGk : ∀ x, G x = 0 → G (σR x) = 0 := fun x hx ↦ by
    rw [hGσ, hx, Prod.fst_zero, Prod.snd_zero, star_zero, star_zero, Prod.mk_zero_zero]
  have hβσ : ∀ δ x, β (σR δ) (σR x) = starRingEnd ℂ (β δ x) := fun δ x ↦ by
    rw [hσR, hσR]
    exact hob.2.2.2.2.1 δ x
  have hA1 : ∀ Z, fderiv ℂ Act 0 (star Z) = starRingEnd ℂ (fderiv ℂ Act 0 Z) := hob.2.2.2.2.2.1
  have hVd : ∀ x : ScaledSup S, ‖x‖ < r → ∀ u,
      fderiv ℂ V (σR x) (σR u) = starRingEnd ℂ (fderiv ℂ V x u) := fun x hx u ↦ by
    rw [hσR, hσR]
    exact hob.2.2.2.2.2.2 x hx u
  have hβsub : ∀ δ x y, β δ (x - y) = β δ x - β δ y := fun δ x y ↦ by
    simp only [β, map_sub, _root_.sub_apply, map_add]
    ring
  -- the pairing of (G2) is real
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have htrC : ∀ x y : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (x * y) =
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (y * x) := fun x y ↦ htr x y
  have hp : ∀ (δ : ScaledSup S) (w : ScaledSup Y₃),
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun (σR δ) l * ScaledSup.toFun (σY w) l) =
      starRingEnd ℂ (∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l)) := fun δ w ↦ by
    rw [hσR, hσY, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ScaledSup.toFun_ofFun, ScaledSup.toFun_ofFun, Pi.star_apply, Pi.star_apply, ← star_mul,
      hτs, htrC]
  -- `𝔊` commutes with the adjoint
  have h𝔊σ : ∀ w, 𝔊 (σY w) = σR (𝔊 w) := apply_conj_eq_conj_apply_of_nondegenerate
    (σ := ⇑σR) (σY := σY) (G := G.toLinearMap.toAddMonoidHom) (β := β)
    (p := fun δ w ↦ ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (ScaledSup.toFun δ l * ScaledSup.toFun w l)) (𝔊 := ⇑𝔊) hσi hσYi hGk hβsub hβσ hp hnd h𝔊K
    h𝔊
  -- the dual gradients of the source and of `V′` are real
  have hJ : σY (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)) =
      ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T) := by
    have h := ScaledSup.toFun_dualGradient_eq_star_of_apply_single S Y₃ (e := fun c ↦ (b c : A))
      hbe (f := (fderiv ℂ Act 0).comp T) (g := (fderiv ℂ Act 0).comp T) fun l k ↦
        (congrArg (fderiv ℂ Act 0) (hstar l k)).symm.trans (hA1 _)
    rw [hσY, ← h, ScaledSup.ofFun_toFun]
  have hdV : ∀ y : ScaledSup S, ‖y‖ < r →
      ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (σR y)) =
        σY (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V y)) := fun y hy ↦ by
    have h := ScaledSup.toFun_dualGradient_eq_star_of_apply_single S Y₃ (e := fun c ↦ (b c : A))
      hbe (f := fderiv ℂ V y) (g := fderiv ℂ V (σR y)) fun l k ↦
        (congrArg (fderiv ℂ V (σR y)) (hσu l k)).symm.trans (hVd y hy _)
    rw [hσY, ← h, ScaledSup.ofFun_toFun]
  refine ⟨hSs, fun v hv HB hHB hβ0 ↦ ?_, fun 𝔄 A₁ h𝔄 hA hsol ↦ ?_, fun B hB hBr ↦ ?_⟩
  · -- the `β`-orthogonal representative of a real datum is real
    refine hsa' HB (conj_eq_self_of_nondegenerate (σ := ⇑σR) (σF := fun q ↦ (star q.1, star q.2))
      (G := G.toLinearMap.toAddMonoidHom) (β := β) hσi hGσ ?_ hβsub hβσ hnd ?_ hβ0)
    · simp only [Prod.fst_zero, Prod.snd_zero, star_zero, Prod.mk_zero_zero]
    · change (star (G HB).1, star (G HB).2) = G HB
      rw [hHB]
      simp only [hv, star_zero]
  · -- the adjoint of a solution at a real offset is a solution
    have hσ𝔄 := hsa 𝔄 h𝔄
    rw [← hσR A₁]
    have hy : σR A₁ + 𝔄 = σR (A₁ + 𝔄) := by rw [map_add, hσ𝔄]
    rw [hy, hdV (A₁ + 𝔄) hA, h𝔊σ, ← hJ, h𝔊σ, ← map_add σR, ← map_add σR, hsol, map_zero]
  · -- the transformation (47) maps real fields of the ball to real fields
    refine hsa' _ ?_
    rw [map_sub, ← hH', ← hDσ B hBr, hsa B hB]

include htr hb in
/-- **For real data, the configurations `A₁′` and `A₁′ - H D(A₁′)` of Proposition 6 are real**
(T. Bałaban, CMP 102 (1985), 277, (19)–(21), (47), (101)–(103), (111), Proposition 6, on
configurations with values in `𝔤^c`): `exists_linearizingMap_sub_regime_lift_of_rows` (a
REDUCTION to (128) for the two bounds of (19) in `|·|_{(-3)}`, with its readings), with the
thresholds `a₄`, `a₁` lowered before the volume, and in addition: for a real datum `v`, the
critical configuration `A₁′ = 𝒜₁ (H₁ B) + H₁ B` and `A₀ = A₁′ - H D(A₁′)` are Hermitian. Proof:
`H₁ B` is real and the adjoint of `𝒜₁ (H₁ B)` solves (111) at `H₁ B`
(`exists_star_solution_and_isSelfAdjoint_of_rows`), so it is `𝒜₁ (H₁ B)` by the uniqueness
clause. -/
theorem exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ CJ E : ℝ, 0 < B₀ ∧ 0 ≤ CJ ∧ 0 ≤ E ∧ ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ →
    CJ ≤ C₁ * B₃ →
    ∃ a₄ a₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₄ ∧ 0 < a₁ ∧ 0 < αs ∧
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
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → ε₁ ≤ a₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
            ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
              AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
              (∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
                ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
                𝒜₁ 𝔄 + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
                ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                  A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃
                      (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄) ∧
              ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
                (Bv : ℝ), (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
                Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
                ∃ HB : ScaledSup S, ((G HB = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB = 0) ∧
                  ∀ HB' : ScaledSup S, (G HB' = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB' = 0) → HB' = HB) ∧
                  HB ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁) ∧
                  (star v = v → (∀ l, IsSelfAdjoint (ScaledSup.toFun (𝒜₁ HB + HB) l)) ∧
                    ∀ A₀ : ScaledSup S, A₀ = 𝒜₁ HB + HB - H (Dl (𝒜₁ HB + HB)) →
                      ∀ l, IsSelfAdjoint (ScaledSup.toFun A₀ l)) ∧
                  (let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    b.ofSelfAdjoint.repr (ScaledSup.toFun (𝒜₁ HB + HB) ⟨r.1.1, r.1.2⟩) r.2
                  let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
                        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                          (T (B - H (Dl B)))) (𝒜₁ HB + HB)
                      (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
                    (torusHessianMatrix b τᵣ W *ᵥ x) r
                  Qb *ᵥ x = v ∧ Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 ∧
                  ∀ A₀ : ScaledSup S, A₀ = 𝒜₁ HB + HB - H (Dl (𝒜₁ HB + HB)) →
                    ‖A₀‖ < E * (1 + C₁ + C₁ * B₃) * ε₁ ∧
                    (∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
                      (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
                          b.ofSelfAdjoint.repr (Φ A₀ q.1.1 q.1.2) q.2 =
                        v (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) ∧
                    Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                      b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
                    ((∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W +
                        D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ x + f) = 0) →
                      (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
                        ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
                          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
                          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                            (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
                          E * (1 + C₁ + C₁ * B₃) * ε₁ * (layerScale L K Ω y ^ 3)⁻¹) ∧
                      ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
                        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
                          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                            (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) z‖ ≤
                          E * (1 + C₁ + C₁ * B₃) * ε₁ * (layerScale L K Ω z ^ 3)⁻¹)) := by
  obtain ⟨B₀, CJ, E, hB₀, hCJ, hE, H11⟩ := exists_linearizingMap_sub_regime_lift_of_rows b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨r, αs₂, ϱs₂, νs₂, hr, hαs₂, H2⟩ := exists_star_solution_and_isSelfAdjoint_of_rows b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj
  refine ⟨B₀, CJ, E, hB₀, hCJ, hE, fun C₁ B₃ hC₁ hB₃ hCJ₁ ↦ ?_⟩
  obtain ⟨a₄, a₁, αs, ϱs, νs, ha₄, ha₁, hαs, H11b⟩ := H11 C₁ B₃ hC₁ hB₃ hCJ₁
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hden : 0 < 4 * (Fintype.card ι : ℝ) * L * B₀ * C₁ :=
    mul_pos (mul_pos (mul_pos (mul_pos four_pos hd) hL0) hB₀) hC₁
  refine ⟨min a₄ (r / 2), min a₁ (r / (4 * Fintype.card ι * L * B₀ * C₁)), min αs αs₂,
    max ϱs ϱs₂, max νs νs₂, lt_min ha₄ (half_pos hr), lt_min ha₁ (div_pos hr hden),
    lt_min hαs hαs₂,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε hε₁a hε₄ hε₄'
  obtain ⟨𝒜₁, han, hsol, hlift⟩ := H11b N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W α hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε (hε₁a.trans (min_le_left _ _))
    hε₄ (hε₄'.trans (min_le_left _ _))
  have hR := H2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊
    h𝔊K h𝔊
  refine ⟨𝒜₁, han, hsol, fun v Bv hv hBv ↦ ?_⟩
  obtain ⟨HB, hHB, hball, hx⟩ := hlift v Bv hv hBv
  refine ⟨HB, hHB, hball, fun hvr ↦ ?_, hx⟩
  -- the scale: `‖𝒜₁ (H₁ B)‖ + ‖H₁ B‖ < r`
  have hs := hsol HB hball
  have h3 := (le_div_iff₀ hden).1 (hε₁a.trans (min_le_right _ _))
  have h4 : 2 * (Fintype.card ι : ℝ) * L * B₀ * C₁ * ε₁ ≤ r / 2 :=
    calc 2 * (Fintype.card ι : ℝ) * L * B₀ * C₁ * ε₁ =
        ε₁ * (4 * Fintype.card ι * L * B₀ * C₁) / 2 := by ring
      _ ≤ r / 2 := by linarith only [h3]
  have h5 : ε₄ ≤ r / 2 := hε₄'.trans (min_le_right _ _)
  have h6 : ‖HB‖ < 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ := mem_ball_zero_iff.1 hball
  have hA'r : ‖𝒜₁ HB + HB‖ < r :=
    (norm_add_le _ _).trans_lt (by linarith only [hs.1, h4, h5, h6])
  -- `H₁ B` is real, hence so is `𝒜₁ (H₁ B)` by uniqueness
  have hHBsa := hR.2.1 v hvr HB hHB.1.1 hHB.1.2
  have hstar := hR.2.2.1 HB (𝒜₁ HB) hHBsa hA'r hs.2.2.1
  have hnorm : ‖ScaledSup.ofFun S (star (ScaledSup.toFun (𝒜₁ HB)))‖ < ε₄ := by
    rw [hR.1]
    exact hs.1
  have heq := hs.2.2.2 _ hnorm hstar
  have hAsa : ∀ l, IsSelfAdjoint (ScaledSup.toFun (𝒜₁ HB) l) := fun l ↦ by
    have h1 := congrArg (fun z ↦ ScaledSup.toFun z l) heq
    exact h1
  have hA'sa : ∀ l, IsSelfAdjoint (ScaledSup.toFun (𝒜₁ HB + HB) l) := fun l ↦ by
    rw [ScaledSup.toFun_add, Pi.add_apply]
    exact (hAsa l).add (hHBsa l)
  refine ⟨hA'sa, fun A₀ hA₀ ↦ ?_⟩
  rw [hA₀]
  exact hR.2.2.2 _ hA'sa hA'r

end Regime


end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.apply_semiconj_of_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.apply_semiconj_of_chart

/-- info:
'LatticeGauge.fderiv_zero_apply_star_eq_conj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_zero_apply_star_eq_conj

/-- info:
'LatticeGauge.fderiv_semiconj_apply_semiconj_of_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_semiconj_apply_semiconj_of_chart

/-- info:
'LatticeGauge.Multiscale.exists_star_objects_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_star_objects_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_star_solution_and_isSelfAdjoint_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_star_solution_and_isSelfAdjoint_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows
