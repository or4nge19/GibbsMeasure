/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRows

/-!
# The operator `𝔊` of CMP 102 (111) at the rows (75)–(76)

T. Bałaban, CMP 102 (1985), 277, (99)–(112): at the rows `G x = (Q v(x), R D⋆ v(x))` the form
`β` of (99) is nondegenerate on `ker G` ((G3), from the positivity at the rows), so the operator
`𝔊` of (110)–(111) exists ((G1)–(G2), `Submodule.exists_forall_mem_and_forall_apply_apply_eq`), and
Proposition 5 in the print's form holds with it, up to the reality of the chart.

* `exists_eq_zero_of_forall_apply_eq_zero_of_rows`: (G3) as nondegeneracy on `ker G`;
* `exists_forall_mem_ker_and_forall_apply_eq_of_rows`: (G1)–(G2);
* `exists_inverse_and_forall_critical_twistField_ball_covariantGrad`: Proposition 5 (112) with `𝔊`
  constructed, reduced to the reality of the chart and of `𝔉′`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

section Rows

variable {κ : Type*} [PartialOrder A] [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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
/-- **(G3) at the rows (75)–(76) as nondegeneracy** (T. Bałaban, CMP 102 (1985), 277, (99)–(102)):
in the regime of `exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`, the symmetric
form `β` of (99) is nondegenerate on the kernel of `G x = (Q v(x), R D⋆ v(x))`: its real part is
positive on the nonzero Hermitian points of the kernel, which is stable under the adjoint because
`Q` and `R D⋆` are real (`Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos`). -/
theorem exists_eq_zero_of_forall_apply_eq_zero_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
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
          ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0 := by
  refine (exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun αs h ↦ h.elim fun ϱs h ↦ h.elim fun νs h ↦ ⟨αs, ϱs, νs, h.1,
      fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
      subst hQ'
      exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
        (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S,
      ∀ x, σ₀ x = ScaledSup.ofFun S (star (ScaledSup.toFun x)) :=
    ⟨{ toFun := fun x ↦ ScaledSup.ofFun S (star (ScaledSup.toFun x))
       map_add' := fun x y ↦ congrArg (ScaledSup.ofFun S)
         (star_add (ScaledSup.toFun x) (ScaledSup.toFun y))
       map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun S) (star_smul c (ScaledSup.toFun x)) },
      fun _ ↦ rfl⟩
  have hσ₀σ₀ : ∀ x, σ₀ (σ₀ x) = x := fun x ↦ by
    rw [hσ₀, hσ₀]
    exact congrArg (ScaledSup.ofFun S) (star_star (ScaledSup.toFun x))
  have hvσ : ∀ x, (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (σ₀ x) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := fun x ↦ funext fun r ↦ by
    rw [hσ₀]
    exact Module.Basis.ofSelfAdjoint_repr_star b _ _
  have hGσ₀ : ∀ x, x ∈ LinearMap.ker G.toLinearMap → σ₀ x ∈ LinearMap.ker G.toLinearMap := by
    intro x hx
    have hx' : G x = 0 := LinearMap.mem_ker.1 hx
    rw [hGdef, Prod.mk_eq_zero] at hx'
    refine LinearMap.mem_ker.2 (?_ : G (σ₀ x) = 0)
    rw [hGdef, hvσ, mulVec_star_of_map_starRingEnd_eq hQbr,
      mulVec_star_of_map_starRingEnd_eq hRDr, hx'.1, hx'.2, star_zero, star_zero, Prod.mk_zero_zero]
  obtain ⟨βL, hβL⟩ : ∃ βL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, βL δ x = β δ x :=
    ⟨LinearMap.mk₂ ℂ β
      (fun m₁ m₂ n ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  have hβsymm : ∀ x y, βL x y = βL y x := fun x y ↦ by
    rw [hβL, hβL]
    simp only [β]
    rw [add_comm ((fderiv ℂ (fderiv ℂ Φ) 0) y x)]
    ring
  have hpos : ∀ x ∈ LinearMap.ker G.toLinearMap, σ₀ x = x → x ≠ 0 → 0 < (βL x x).re := by
    intro x hx hσx hx0
    have hx' : G x = 0 := LinearMap.mem_ker.1 hx
    rw [hGdef, Prod.mk_eq_zero] at hx'
    have hsa : ∀ l, IsSelfAdjoint (T x l) := fun l ↦ by
      have h1 := congrArg (fun z ↦ ScaledSup.toFun z l) hσx
      rw [hσ₀] at h1
      exact h1
    have hb := h.2 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
      S hS P hP x hsa hx'.1 hx'.2 hx0
    have e : β x x = P (T x) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x))) := by
      simp only [β, map_add]
      ring
    rw [hβL, e]
    exact hb
  exact fun x hx hβx ↦
    Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos hσ₀σ₀ hGσ₀ hβsymm hpos
      (LinearMap.mem_ker.2 hx) fun δ hδ ↦ (hβL δ x).trans (hβx δ (LinearMap.mem_ker.1 hδ))

open scoped Matrix.Norms.L2Operator in
/-- **(G1)–(G2) at the rows (75)–(76)** (T. Bałaban, CMP 102 (1985), 277, (108)–(111); CMP 99
(1985), 389, (3.148)): in the regime of `exists_eq_zero_of_forall_apply_eq_zero_of_rows`, there
is an operator `𝔊` from the currents of the scale `ℓ⁻³` to the fields with values in the kernel of
`G x = (Q v(x), R D⋆ v(x))` and `β(δ, 𝔊 w) = ⟨δ, w⟩` for every `δ` in the kernel: the print's
`𝔊 = G₁ 𝔓⋆`, unique by `Submodule.eq_of_forall_mem_and_forall_apply_apply_eq`. -/
theorem exists_forall_mem_ker_and_forall_apply_eq_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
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
          ∃ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
            ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l) := by
  refine (exists_eq_zero_of_forall_apply_eq_zero_of_rows (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun αs h ↦ h.elim fun ϱs h ↦ h.elim fun νs h ↦ ⟨αs, ϱs, νs, h.1,
      fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef Y₃
  have hβ := h.2 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP G hGdef
  obtain ⟨βL, hβL⟩ : ∃ βL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, βL δ x = β δ x :=
    ⟨LinearMap.mk₂ ℂ β
      (fun m₁ m₂ n ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ScaledSup S →ₗ[ℂ] ScaledSup Y₃ →ₗ[ℂ] ℂ, ∀ δ w, q δ w =
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l) :=
    ⟨LinearMap.mk₂ ℂ (fun δ w ↦ ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l))
      (fun m₁ m₂ n ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
      (fun c m n ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul,
          Finset.mul_sum])
      (fun m n₁ n₂ ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
      (fun c m n ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul,
          Finset.mul_sum]),
      fun _ _ ↦ rfl⟩
  obtain ⟨𝔊₀, h𝔊K, h𝔊⟩ := Submodule.exists_forall_mem_and_forall_apply_apply_eq
    (U := LinearMap.ker G.toLinearMap) (b := βL) (fun A' hA hAβ ↦ hβ A' (LinearMap.mem_ker.1 hA)
      fun δ hδ ↦ (hβL δ A').symm.trans (hAβ δ (LinearMap.mem_ker.2 hδ))) q
  refine ⟨LinearMap.toContinuousLinearMap 𝔊₀, fun w ↦ LinearMap.mem_ker.1 (h𝔊K w),
    fun δ hδ w ↦ ?_⟩
  rw [← hβL, ← hq]
  exact h𝔊 δ (LinearMap.mem_ker.2 hδ) w

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 (112), in the print's form, to the reality of the chart,
with the operator `𝔊` of (111) constructed** (T. Bałaban, CMP 102 (1985), 277, (19)–(21),
(99)–(112), Proposition 5): the `𝔊` of `exists_forall_mem_ker_and_forall_apply_eq_of_rows` has
(G1)–(G2), and with it every Hermitian critical configuration of the ball (19) is given by (112)
from a solution of (111)
(`exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad`).
The premises left are on `σ`, the reality of the chart on the ball of radius `2 ε₂` and the
reality of `𝔉′` at its real points. -/
theorem exists_inverse_and_forall_critical_twistField_ball_covariantGrad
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
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          let 𝔉 : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) +
            V B
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∃ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
          ∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ r →
          ∀ σ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S, (∀ x, T (σ x) = star (T x)) →
            (∀ x, ‖σ x‖ = ‖x‖) → (∀ x, G x = 0 → G (σ x) = 0) →
            (∀ x, ‖x‖ < 2 * ε₂ → σ (x - H (Dl x)) = σ x - H (Dl (σ x))) →
            (∀ A' : ScaledSup S, ‖A'‖ < 2 * ε₂ → σ A' = A' → ∀ δ, G δ = 0 →
              fderiv ℂ 𝔉 A' (σ δ) = starRingEnd ℂ (fderiv ℂ 𝔉 A' δ)) →
          ∀ (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
            (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
            IsCriticalConfiguration id
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)))
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                (structureNewCoordC contourFamily W (retainedBonds L N K Ω) Z,
                  (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                    b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2))
              ({Z | ∀ l, IsSelfAdjoint (Z l)} ∩ {Z | ‖ScaledSup.ofFun S Z‖ < ε₂}) (Bd, 0) Z →
            ∃ A₁ HB : ScaledSup S, ‖A₁ + HB‖ < 2 * ε₂ ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧
              G A₁ = 0 ∧ (‖HB‖ < 2 * ε₂ → ‖A₁‖ < 2 * (2 * ε₂)) ∧
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) = 0 ∧
              Z = T (A₁ + HB - H (Dl (A₁ + HB))) := by
  refine (exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad (ι := ι) b τ
    htr hb hL ha proj hproj).elim fun r₁ h ↦ h.elim fun αs₁ h ↦ h.elim fun ϱs₁ h ↦
      h.elim fun νs₁ h ↦ ?_
  refine (exists_forall_mem_ker_and_forall_apply_eq_of_rows (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦ h'.elim fun νs₂ h' ↦ ?_
  refine ⟨r₁, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, h.1, lt_min h.2.1 h'.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β 𝔉 G hGdef
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := h'.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    ((le_max_right _ _).trans hϱ) W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
  exact ⟨𝔊, h𝔊K, h𝔊, fun ε₂ hε₂ hε₂r ↦ h.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W α hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef ε₂ hε₂ hε₂r 𝔊 h𝔊K h𝔊⟩

end Rows

/-- info:
'LatticeGauge.Multiscale.exists_eq_zero_of_forall_apply_eq_zero_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_eq_zero_of_forall_apply_eq_zero_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_forall_mem_ker_and_forall_apply_eq_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_forall_mem_ker_and_forall_apply_eq_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_inverse_and_forall_critical_twistField_ball_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_inverse_and_forall_critical_twistField_ball_covariantGrad

end LatticeGauge.Multiscale
