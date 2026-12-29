/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurrentSecondJetLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerLiftSubspace

/-!
# The operator of the critical equation with the part of the current on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (45), (46), (99)–(111), (117), at a real subspace `𝔤` of the
self-adjoint elements which is invariant under the conjugations, for every `L ≥ 2`. The operator
`Δ₁` of the print is `Δ_π` minus the part of the current, which is read through the lift `H` of the
constrained minimiser. At a background of the class of (14) with a small constant this part is a
small perturbation of `Δ_π` on the constrained fields.

* `exists_apply_eq_apply_add_apply_of_norm_le`: a perturbed inverse by a Neumann series;
* `exists_minimizer_lift_norm_le_subrepresentation`: the lift `H` as a bounded operator;
* `exists_criticalOperator_norm_le_subrepresentation`: the operator `𝔊` of (111).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ]
  [DecidableEq κ] [𝔤.IsUnitaryConjInvariant] in
/-- **A perturbed inverse**: if `‖G₀ Ξ‖ ≤ 1/2` there is a bounded `G` with
`G w = G₀ (w + Ξ (G w))`. -/
theorem exists_apply_eq_apply_add_apply_of_norm_le {M N : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [CompleteSpace M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    (G₀ : N →L[ℂ] M) (Ξ : M →L[ℂ] N) (h : ‖G₀.comp Ξ‖ ≤ 1 / 2) :
    ∃ G : N →L[ℂ] M, ∀ w, G w = G₀ (w + Ξ (G w)) := by
  let u := Units.oneSub (G₀.comp Ξ) (h.trans_lt (by norm_num))
  refine ⟨(↑u⁻¹ : M →L[ℂ] M).comp G₀, fun w ↦ ?_⟩
  have h1 : (1 - G₀.comp Ξ) ((↑u⁻¹ : M →L[ℂ] M) (G₀ w)) = G₀ w :=
    congrArg (fun T : M →L[ℂ] M ↦ T (G₀ w)) u.mul_inv
  rw [_root_.sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply] at h1
  rw [ContinuousLinearMap.comp_apply, map_add]
  exact sub_eq_iff_eq_add.1 h1

open scoped Matrix.Norms.L2Operator in
/-- **The lift of the constrained minimiser as a bounded operator on a colour subspace, every
`L ≥ 2`** (T. Bałaban, CMP 102 (1985), 277, (45), (46), p. 285): in the situation of
`exists_constrainedGreen_lift_norm_le_subrepresentation` there is an operator `H` from the
`A`-valued data on the retained rows to the fields, `H X = ∑_i (M₀ c(X))(·, i) b_i`, which commutes
with the star, with `‖H‖ ≤ η`, with the data `X`, `Q c(H X) = L^{d (K - j)} c(X)` on the row
`(j, b)`, with `R Dᴴ c(H X) = 0`, orthogonal to the constrained fields for `Δ_π`, and with a kernel
which decays exponentially from the rows. The constants are bound before the volume, the depth, the
domain sequence and the background. -/
theorem exists_minimizer_lift_norm_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ₀ η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 ≤ η₁ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X l, ScaledSup.toFun (Hl X) l =
        ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * X q.1.1 q.1.2)) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧ (∀ X, ScaledSup.toFun (Hl (star X)) = star (ScaledSup.toFun (Hl X))) ∧
      (∀ X (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) i,
        (Q *ᵥ c (ScaledSup.toFun (Hl X))) (retainedLevelBond hΩ p.1 p.2, i) =
          (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) * τ ((b i : A) * X p.1 p.2)) ∧
      (∀ X, (R * Dᴴ) *ᵥ c (ScaledSup.toFun (Hl X)) = 0) ∧
      (∀ δ, con δ → ∀ X, c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun (Hl X))) = 0) ∧
      ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (Hl fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          η₁ * Real.exp (-(δ₀ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨δ₀, η₀, η₁, εs, εJs, ϱs, νs, hδ₀, hη₀, hη₁, hεs, hεJs, HN⟩ :=
    exists_norm_lift_pullbackGauge_constrainedMinimizer_le_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 (.id ℂ A) (fun _ _ _ ↦ rfl) hL ha
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨δ₀, η₀ + η₁ * εJs, min (min ε₀ εs) (min 1 (εJs / X)), max ϱ₀ ϱs, max ν₀ νs, hδ₀,
    by positivity, lt_min (lt_min hε₀ hεs) (lt_min one_pos (div_pos hεJs hX0)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hα₀, hαε⟩, hα1, hαJ⟩ := hαs
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 (.id ℂ A) hW
  have hJ : X * α ≤ εJs := (le_div_iff₀' hX0).1 hαJ
  have hηJ : η₀ + η₁ * (X * α) ≤ η₀ + η₁ * εJs :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hη₁)
  obtain ⟨-, -, -, hHr, -, -, -, -, hQH, hRH, horth⟩ := HP N K Ω hΩ.isMultiscaleGeometry hN.1 ϱ hϱ.1
    hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα₀ (sq_nonneg _))) Q hQ
  obtain ⟨hn, hker⟩ := HN N K Mc hN.2 ϱ Ω hΩ hϱ.2 W α hα hαε hWp (X * α) (by positivity) hJ
    (by rw [hX]; exact hWJ) Q hQ
  intro Q' H D R Sπ Δπ Tπ M₀ S c con
  -- the data in the trace coordinates
  obtain ⟨cr, hcr⟩ : ∃ cr : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →ₗ[ℂ]
      ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ → ℂ), ∀ X,
        cr X = fun q ↦ τ ((b q.2 : A) * X q.1.1 q.1.2) :=
    ⟨{ toFun := fun X q ↦ τ ((b q.2 : A) * X q.1.1 q.1.2)
       map_add' := fun X Z ↦ funext fun q ↦ by
         simp only [Pi.add_apply, mul_add, map_add]
       map_smul' := fun s X ↦ funext fun q ↦ by
         simp only [Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply] }, fun _ ↦ rfl⟩
  obtain ⟨Hl, hHl⟩ := exists_clm_toFun_eq_sum_mulVec_smul S (fun i ↦ (b i : A)) M₀ cr
  have hHl' : ∀ X l, ScaledSup.toFun (Hl X) l =
      ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        τ ((b q.2 : A) * X q.1.1 q.1.2)) ((l.site, l.dir), i) • (b i : A) := fun X l ↦ by
    rw [hHl, hcr]
  have hsa : ∀ i, star (b i : A) = b i := fun i ↦ h𝔤 (b i).2
  have hc : ∀ X, c (ScaledSup.toFun (Hl X)) = M₀ *ᵥ cr X := fun X ↦ by
    funext p
    change τ ((b p.2 : A) * ScaledSup.toFun (Hl X) ⟨p.1.1, p.1.2⟩) = _
    rw [hHl]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hM₀ : ∀ v, M₀ *ᵥ v = constrainedMinimizer Tπ⁻¹ Q *ᵥ fun r ↦
      ∑ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
        if (retainedLevelBond hΩ q.1.1 q.1.2, q.2) = r then
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * v q else 0 := fun v ↦ by
    funext e
    simp only [M₀, mulVec, dotProduct, mul_diagonal, submatrix_apply, id_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
  have hM₀r : M₀.map (starRingEnd ℂ) = M₀ :=
    Matrix.map_mul.trans (congrArg₂ (· * ·)
      ((Matrix.submatrix_map (starRingEnd ℂ) id _ (constrainedMinimizer Tπ⁻¹ Q)).symm.trans
        (congrArg (fun M ↦ Matrix.submatrix M id _) hHr))
      ((Matrix.diagonal_map (map_zero (starRingEnd ℂ))).trans (congrArg Matrix.diagonal
        (funext fun q ↦ by simp only [map_pow, map_natCast]))))
  have hηp : 0 ≤ η₀ + η₁ * εJs := by positivity
  refine ⟨Hl, hHl', ContinuousLinearMap.opNorm_le_bound _ hηp fun X ↦ ?_, fun X ↦ ?_,
    fun X p i ↦ ?_, fun X ↦ ?_, fun δ hδ X ↦ ?_, fun p w l ↦ ?_⟩
  · have h1 : ‖Hl X‖ ≤ (η₀ + η₁ * (_ * α)) * ‖X‖ :=
      (congrArg (fun y ↦ ‖ScaledSup.ofFun S y‖) (funext (hHl' X))).trans_le (hn X)
    exact h1.trans (mul_le_mul_of_nonneg_right hηJ (norm_nonneg X))
  · have h1 : cr (star X) = star (cr X) := by
      rw [hcr, hcr]
      funext q
      change τ ((b q.2 : A) * star (X q.1.1 q.1.2)) =
        starRingEnd ℂ (τ ((b q.2 : A) * X q.1.1 q.1.2))
      rw [htr (b q.2 : A), ← map_star_of_forall_mul_star_nonneg τ
        (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)), star_mul, hsa]
    funext l
    rw [hHl, h1, mulVec_star_of_map_starRingEnd_eq hM₀r, Pi.star_apply, hHl, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_smul, hsa, Pi.star_apply]
  · rw [hc, hM₀, mulVec_mulVec, hQH, one_mulVec]
    refine (Finset.sum_eq_single (p, i) (fun q _ hq ↦ ite_eq_right fun h ↦ hq ?_)
      fun h ↦ absurd (Finset.mem_univ _) h).trans ((ite_eq_left rfl).trans (by rw [hcr]))
    exact Prod.ext (retainedLevelBond_injective hΩ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · rw [hc, hM₀, mulVec_mulVec, hRH, zero_mulVec]
  · rw [hc, hM₀]
    exact horth _ hδ.1 hδ.2.1 _
  · rw [hHl']
    refine (hker p w l).trans ?_
    gcongr

open scoped Matrix.Norms.L2Operator in
/-- **The operator `𝔊` of the critical equation on a colour subspace, every `L ≥ 2`** (T. Bałaban,
CMP 102 (1985), 277, (99)–(111), (117), pp. 293–295; CMP 99 (1985), 389, Theorem 3.13, p. 426): `𝔤`
is a real subspace of the self-adjoint elements invariant under the conjugations. There are
`C, η₁ ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain sequence
and the background, with the following property at every background of the class `𝔘_K({Ω_j}, α)`
of (14), p. 280, `α ≤ α_*`. Let `H` be the lift of the constrained minimiser, `‖H‖ ≤ η₁`, and
`β(δ, x) = c(δ) ⬝ Δ_π c(x) - ½ J (H (Φ″(0)(x, δ) + Φ″(0)(δ, x)))` the form of `Δ₁`, `J` the pairing
with the current and `Φ` the coordinates of the averages. There is an operator `𝔊` from the sources
with the norm `sup ℓ³ ‖w‖` to the fields with the norm `sup (L^{j(l)} ‖x‖, L^{2 j(l)} ‖∇ x‖)`, with
constrained values, with `β(δ, 𝔊 w) = ∑_l τ(δ(l) w(l))` for the constrained `δ`, and with
`‖𝔊‖ ≤ C`; and `β` is nondegenerate on the constrained fields, so `𝔊` is unique. The form of `Δ₁`
contains the part `Δ_π^(2)` of CMP 99, (3.153). The other readings against the print are those of
`exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`. -/
theorem exists_criticalOperator_norm_le_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 ≤ η₁ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X l, ScaledSup.toFun (Hl X) l =
        ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * X q.1.1 q.1.2)) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧
      (∀ X (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) i,
        (Q *ᵥ c (ScaledSup.toFun (Hl X))) (retainedLevelBond hΩ p.1 p.2, i) =
          (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) * τ ((b i : A) * X p.1 p.2)) ∧
    let Φ := fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let J := fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
    let β := fun δ x : ScaledSup S ↦ c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      (1 / 2 : ℂ) * J (ScaledSup.toFun (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x)))
    ∃ 𝔊 : ScaledSup Y →L[ℂ] ScaledSup S, (∀ w, con (𝔊 w)) ∧
      (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ‖𝔊‖ ≤ C ∧ ∀ x, con x → (∀ δ, con δ → β δ x = 0) → x = 0 := by
  obtain ⟨η, _, _, B₀, hB₀⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hτ0
  obtain ⟨C₀, α₀, ϱ₀, ν₀, hC₀, hα₀, -, H0⟩ :=
    exists_constrainedGreen_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨δ₀, η₁, α₁, ϱ₁, ν₁, hδ₀, hη₁, hα₁, H1⟩ :=
    exists_minimizer_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨K₀, α₂, ϱ₂, ν₂, hK₀, hα₂, H2⟩ :=
    exists_currentSecondJet_trace_and_norm_le_of_kernel (ι := ι) B₀ τ htr hB₀ hL hδ₀ hη₁
  have hCK : 0 < 2 * (C₀ * K₀) + 1 := by positivity
  refine ⟨2 * C₀, η₁, min (min α₀ α₁) (min α₂ (1 / (2 * (C₀ * K₀) + 1))), max ϱ₀ (max ϱ₁ ϱ₂),
    max ν₀ (max ν₁ ν₂), by positivity, hη₁,
    lt_min (lt_min hα₀ hα₁) (lt_min hα₂ (one_div_pos.2 hCK)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨𝔊₀, hcon, hinv, hnd, hn₀⟩ := H0 N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hαs.1.1 hW Q hQ
  obtain ⟨Hl, hHl, hHn, hHs, hHQ, -, -, hker⟩ :=
    H1 N K Mc hN.2.1 ϱ Ω hΩ hϱ.2.1 W α hα hαs.1.2 hW Q hQ
  intro Q' H D R Sπ Δπ Tπ M₀ S Y c con
  refine ⟨Hl, hHl, hHn, hHQ, ?_⟩
  intro Φ J β
  obtain ⟨Ξ, hΞ, hΞn⟩ := H2 N K Mc hN.2.2 ϱ Ω hΩ hϱ.2.2 W α hα hαs.2.1 hW S
    (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l) Hl hHs hker
  -- the part of the current is a contraction
  have hCe : C₀ * (α * K₀) ≤ 1 / 2 := by
    have h1 : α * (2 * (C₀ * K₀) + 1) ≤ 1 := (le_div_iff₀ hCK).1 hαs.2.2
    linarith [h1, hα]
  have hcomp : ∀ x, ‖𝔊₀ (Ξ x)‖ ≤ 1 / 2 * ‖x‖ := fun x ↦ by
    refine (hn₀ _).trans ((mul_le_mul_of_nonneg_left (hΞn x) hC₀).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCe (norm_nonneg x)
  obtain ⟨𝔊, h𝔊⟩ := exists_apply_eq_apply_add_apply_of_norm_le 𝔊₀
    (LinearMap.toContinuousLinearMap Ξ) (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hcomp)
  have h𝔊' : ∀ w, 𝔊 w = 𝔊₀ (w + Ξ (𝔊 w)) := h𝔊
  have hβ : ∀ δ x, β δ x = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun (Ξ x) l) := fun δ x ↦
    congrArg (_ - ·) (hΞ δ x).symm
  refine ⟨𝔊, fun w ↦ by rw [h𝔊']; exact hcon _, fun δ hδ w ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_, fun x hx h0 ↦ ?_⟩
  · have h1 := hinv δ hδ (w + Ξ (𝔊 w))
    rw [← h𝔊'] at h1
    rw [hβ, h1, ScaledSup.toFun_add]
    simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib, add_sub_cancel_right]
  · have h1 : ‖𝔊 w‖ ≤ C₀ * ‖w‖ + 1 / 2 * ‖𝔊 w‖ := by
      conv_lhs => rw [h𝔊', map_add]
      exact (norm_add_le _ _).trans (add_le_add (hn₀ w) (hcomp _))
    linarith
  · -- `x` and `𝔊₀ (Ξ x)` have the same products with the constrained fields
    have hcs : ∀ y z : ScaledSup S, c (ScaledSup.toFun (y - z)) =
        c (ScaledSup.toFun y) - c (ScaledSup.toFun z) := fun y z ↦ funext fun p ↦ by
      simp only [c, ScaledSup.toFun_sub, Pi.sub_apply, mul_sub, map_sub]
    have h1 : x - 𝔊₀ (Ξ x) = 0 := by
      refine hnd _ ⟨?_, ?_, fun l ↦ ?_⟩ fun δ hδ ↦ ?_
      · exact (congrArg (Q *ᵥ ·) (hcs _ _)).trans ((mulVec_sub _ _ _).trans
          (sub_eq_zero.2 (hx.1.trans (hcon _).1.symm)))
      · exact (congrArg ((R * Dᴴ) *ᵥ ·) (hcs _ _)).trans ((mulVec_sub _ _ _).trans
          (sub_eq_zero.2 (hx.2.1.trans (hcon _).2.1.symm)))
      · rw [ScaledSup.toFun_sub]
        exact Submodule.sub_mem _ (hx.2.2 l) ((hcon _).2.2 l)
      · exact (congrArg (fun v ↦ c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ v)) (hcs _ _)).trans
          ((congrArg (c (ScaledSup.toFun δ) ⬝ᵥ ·) (mulVec_sub _ _ _)).trans
            ((dotProduct_sub _ _ _).trans ((congrArg (_ - ·) (hinv δ hδ (Ξ x))).trans
              ((hβ δ x).symm.trans (h0 δ hδ)))))
    have h2 : ‖x‖ ≤ 1 / 2 * ‖x‖ := by
      conv_lhs => rw [sub_eq_zero.1 h1]
      exact hcomp x
    exact norm_le_zero_iff.1 (by linarith)

end LatticeGauge.Multiscale
