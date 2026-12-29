/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRows
public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# Coercivity of `Δ₁` on the kernel of the rows, in the scale norm and the curl

T. Bałaban, CMP 102 (1985), 277, (79), (99)–(102), (141)–(142); CMP 99 (1985), 389, (3.10),
(3.111): on the real points of the kernel of the rows `(Q, R D⋆)` the form `⟨A′, Δ₁ A′⟩` bounds
`c (∑ ℓ⁻² |A′|² + |C A′|²)` from below, with `c` chosen before the volume.

* `sum_mul_norm_sq_add_sum_norm_sq_le_re_star_dotProduct_sub_mulVec`: the absorption at one
  vector, from the lower bound of `Δ_a`, the form bound of `Δ - ½ Cᴴ C` and that of `Ξ`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **Coercivity in the scale norm and the curl at one vector**: if
`∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, M v⟩` on the `1`-forms, `|⟨v, (H - ½ Cᴴ C) v⟩| ≤ δ ∑ ℓ⁻² ‖v‖²`,
`|⟨v, Ξ v⟩| ≤ e ∑ ℓ⁻² ‖v‖²`, `2 K₃ e ≤ 1/4`, `2 K₃ δ ≤ 1/2`, and `⟨w, M w⟩ = ⟨w, H w⟩`, then
`∑ ℓ⁻² ‖w‖² + ‖C w‖² ≤ 4 (K₃ + 2) Re ⟨w, (H - Ξ) w⟩`. -/
theorem sum_mul_norm_sq_add_sum_norm_sq_le_re_star_dotProduct_sub_mulVec
    {ι κ R : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [Fintype R] {n : ℕ} [NeZero n]
    {M H Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {C : Matrix R (((ι → ZMod n) × ι) × κ) ℂ} {ℓ : (ι → ZMod n) → ℝ} {K₃ e δ : ℝ}
    (hK₃ : 0 < K₃) (he0 : 0 ≤ e) (hδ0 : 0 ≤ δ) (he : 2 * K₃ * e ≤ 1 / 4)
    (hδ : 2 * K₃ * δ ≤ 1 / 2)
    (hM : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        2 * K₃ * RCLike.re (star v ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ v)))
    (hH : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖star v ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v)‖ ≤
        δ * ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2)
    (hΞ : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖star v ⬝ᵥ (Ξ *ᵥ v)‖ ≤ e * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖v b‖ ^ 2)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (hw : star w ⬝ᵥ (M *ᵥ w) = star w ⬝ᵥ (H *ᵥ w)) :
    ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 + ∑ i, ‖(C *ᵥ w) i‖ ^ 2 ≤
      4 * (K₃ + 2) * (star w ⬝ᵥ ((H - Ξ) *ᵥ w)).re := by
  have hsum : ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖w ((l.site, l.dir), i)‖ ^ 2) /
      ℓ l.site ^ 2 = ∑ x : ((ι → ZMod n) × ι) × κ, (ℓ x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    rw [div_eq_inv_mul, Finset.mul_sum]
    rfl
  -- the lower bound of `M` at `w`
  have hinj : Function.Injective (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ →
      ((ι → ZMod n) × ι) × κ) := Subtype.val_injective
  have hext : Function.extend Subtype.val
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ w i.1) 0 = w :=
    funext fun b ↦ hinj.extend_apply (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ w i.1) 0
      ⟨b, Or.inl (mem_univ _)⟩
  have h1 := hM fun i ↦ w i.1
  rw [Matrix.star_dotProduct_submatrix_mulVec hinj M, hext,
    ← Matrix.sum_mul_norm_sq_extend hinj (fun x ↦ (ℓ x.1.1 ^ 2)⁻¹)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ w i.1), hext, hw,
    RCLike.re_to_complex] at h1
  -- the curl part and the defect
  have hC : (star w ⬝ᵥ ((Cᴴ * C) *ᵥ w)).re = ∑ i, ‖(C *ᵥ w) i‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      ← RCLike.re_to_complex, Matrix.re_star_dotProduct_self]
  have hD : star w ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ w) =
      star w ⬝ᵥ (H *ᵥ w) - ((1 / 2 : ℝ) : ℂ) * star w ⬝ᵥ ((Cᴴ * C) *ᵥ w) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hDre := (Complex.abs_re_le_norm _).trans (hH w)
  rw [hD, hsum, Complex.sub_re, Complex.re_ofReal_mul, hC] at hDre
  have hR : star w ⬝ᵥ ((H - Ξ) *ᵥ w) = star w ⬝ᵥ (H *ᵥ w) - star w ⬝ᵥ (Ξ *ᵥ w) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hΞre := (Complex.abs_re_le_norm _).trans (hΞ w)
  rw [hR, Complex.sub_re]
  -- the arithmetic
  have hY : 0 ≤ ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 :=
    sum_nonneg fun b _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have hZ : 0 ≤ ∑ i, ‖(C *ᵥ w) i‖ ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hX : 0 ≤ (star w ⬝ᵥ (H *ᵥ w)).re := by
    by_contra hneg
    have : 2 * K₃ * (star w ⬝ᵥ (H *ᵥ w)).re < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (lt_of_not_ge hneg)
    linarith
  have heY : e * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 ≤ (star w ⬝ᵥ (H *ᵥ w)).re / 4 := by
    calc e * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2
        ≤ e * (2 * K₃ * (star w ⬝ᵥ (H *ᵥ w)).re) := mul_le_mul_of_nonneg_left h1 he0
      _ = (2 * K₃ * e) * (star w ⬝ᵥ (H *ᵥ w)).re := by ring
      _ ≤ (1 / 4) * (star w ⬝ᵥ (H *ᵥ w)).re := mul_le_mul_of_nonneg_right he hX
      _ = (star w ⬝ᵥ (H *ᵥ w)).re / 4 := by ring
  have hδY : δ * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 ≤ (star w ⬝ᵥ (H *ᵥ w)).re / 2 := by
    calc δ * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2
        ≤ δ * (2 * K₃ * (star w ⬝ᵥ (H *ᵥ w)).re) := mul_le_mul_of_nonneg_left h1 hδ0
      _ = (2 * K₃ * δ) * (star w ⬝ᵥ (H *ᵥ w)).re := by ring
      _ ≤ (1 / 2) * (star w ⬝ᵥ (H *ᵥ w)).re := mul_le_mul_of_nonneg_right hδ hX
      _ = (star w ⬝ᵥ (H *ᵥ w)).re / 2 := by ring
  have hZX : ∑ i, ‖(C *ᵥ w) i‖ ^ 2 ≤ 3 * (star w ⬝ᵥ (H *ᵥ w)).re := by
    have := (abs_le.1 hDre).1
    linarith
  have hKX : 0 ≤ K₃ * (star w ⬝ᵥ (H *ᵥ w)).re := mul_nonneg hK₃.le hX
  have hΞX := (abs_le.1 hΞre).2
  have h4 := mul_le_mul_of_nonneg_left (show (star w ⬝ᵥ (H *ᵥ w)).re * 3 / 4 ≤
    (star w ⬝ᵥ (H *ᵥ w)).re - (star w ⬝ᵥ (Ξ *ᵥ w)).re by linarith)
    (by linarith : (0 : ℝ) ≤ 4 * (K₃ + 2))
  linarith

section Rows

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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
/-- **The current part of `Δ₁` is `O(α)` in the scale norm** (T. Bałaban, CMP 102 (1985), 277,
(79), (99)–(102)): in the regime of
`exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows` there are `M₂ ≥ 0` and
`α_* > 0`, chosen before the volume, and at every background of the class a
Hermitian-form matrix `Ξ` with `|⟨w, Ξ w⟩| ≤ M₂ α ∑ ℓ⁻² ‖w‖²` whose form is the current part
`Re 𝒜′(0) T H Φ″(0)(x, x)` at every Hermitian `x`. -/
theorem exists_norm_star_dotProduct_secondJet_mulVec_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ M₂ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ M₂ ∧ 0 < αs ∧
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
        let Act := weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
            (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
          (∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, ‖star w ⬝ᵥ (Ξ *ᵥ w)‖ ≤
            M₂ * α * ∑ r, (layerScale L K Ω r.1.1 ^ 2)⁻¹ * ‖w r‖ ^ 2) ∧
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re =
              (star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
                (Ξ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)).re := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun _rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨hμ, hB₀, hB₁, -, -, -, -, -, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL2
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  -- the constants
  have hδ₀0 : 0 < μ / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  have hS0 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) :=
    layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
  have hsb : 0 ≤ ∑ i, ‖(b i : A)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i : A)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
      (B₀ + B₁ * εJc) * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i, ‖(b i : A)‖ := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    have h1 : 0 ≤ B₀ + B₁ * εJc := add_nonneg hB₀ (mul_nonneg hB₁ hεJc.le)
    have h2 : 0 ≤ ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
        Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) h1) (Nat.cast_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg h2 hS0) hsb
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨(L : ℝ) * √(Fintype.card κ : ℝ) * CΞ * M₁,
    min (min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι))))) (min α₃ α₁),
    max (max ϱc ϱ₁) (max (2 * (Fintype.card ι + 1) * L)
      (max (2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
        8 * Fintype.card ι * Real.log L) / (μ / 8 / 32))
        (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))),
    max (max νc ν₃) ν₁,
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hCΞ) hM₁0,
    lt_min (lt_min hεc (lt_min one_pos (div_pos hεJc hd1))) (lt_min hα₃ hα₁),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Act T H
  -- the regime
  have hαc : α ≤ εc := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα3 : α ≤ α₃ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαq : α ≤ α₁ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱq : ϱ₁ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : 2 * (Fintype.card ι + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : 2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L) / (μ / 8 / 32) ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱR : 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hNc : νc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : ν₃ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNq : ν₁ ≤ N := (le_max_right _ _).trans hN
  -- the background: plaquettes and current (as in
  -- `exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet`)
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJc := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJc := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJc := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (by linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hsp := HC N K Mc hNc ϱ Ω hΩ hϱc W α hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  -- the separation conditions of the current bound through `H`
  have hX0 : 0 ≤ ((Fintype.card ι : ℝ) + 3) * Real.log L := mul_nonneg (by positivity) hlog
  have hY0 : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hq0 : 0 ≤ (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L) / (μ / 8 / 32) := by
    refine div_nonneg ?_ hδ₀0.le
    linarith
  have ht : 0 < ϱ - 1 := by linarith
  have hXY : 2 * ((Fintype.card ι : ℝ) + 3) * Real.log L + 8 * Fintype.card ι * Real.log L ≤
      (ϱ - 2) * (μ / 8 / 32) := (div_le_iff₀ hδ₀0).1 (by linarith)
  have hmono : (ϱ - 2) * (μ / 8 / 32) ≤ (ϱ - 1) * (μ / 8 / 32) :=
    mul_le_mul_of_nonneg_right (by linarith) hδ₀0.le
  have hνδ : μ / 8 / 32 / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤
      μ / 8 / 32 := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 32 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ ht]
      have e : μ / 8 / 32 / 2 * (ϱ - 1) = (ϱ - 1) * (μ / 8 / 32) / 2 := by ring
      rw [e]
      linarith
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 32 / 2 / 2 * (ϱ - 1) := by
    have e : μ / 8 / 32 / 2 / 2 * (ϱ - 1) = (ϱ - 1) * (μ / 8 / 32) / 4 := by ring
    rw [e]
    linarith
  have hϱ1 : 1 < ϱ := by linarith
  -- the columns of the current through `H`
  have hB₀' : 0 ≤ B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) :=
    add_nonneg hB₀ (mul_nonneg hB₁ hεJ0)
  have hcol := fun p w ↦
    norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet hΩ hϱ1
      S H hB₀' hsp.2.2.2.1 (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun x y ↦ htr x y) hα (fun _ _ ↦ le_rfl) hW (half_pos hδ₀0) hνδ hcond p w
  -- the multiplier from the current: its class and its reality
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
      (B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))) * Fintype.card ι *
        (L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hα) hB₀')
      (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) hS0
  have hcol' : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A),
      ‖fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
      M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := fun p w ↦ by
    rw [hM]
    exact hcol p w
  obtain ⟨φm, hφm⟩ : ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ) := ⟨_, fun _ _ ↦ rfl⟩
  have hclass : ∀ c i, ‖φm c i‖ ≤ (M * ∑ i', ‖(b i' : A)‖) *
      (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) :=
    fun c i ↦ by
      rw [hφm]
      exact norm_le_of_norm_apply_toFun_single_le b hΩ S H (fderiv ℂ Act 0) hM0 hcol' c i
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have hBφ0 : 0 ≤ M * ∑ i', ‖(b i' : A)‖ := mul_nonneg hM0 hsb
  have hBφα : M * ∑ i', ‖(b i' : A)‖ ≤ α * M₁ := by
    have hεJ : B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) ≤ B₀ + B₁ * εJc :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hB₁)
    have hrest : 0 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        hS0) hsb
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεJ
      (norm_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))) hrest
    have h3 := mul_le_mul_of_nonneg_left h2 hα
    have h1 : M * ∑ i', ‖(b i' : A)‖ ≤ α * M₁ := by
      rw [hM, hM₁]
      calc _ = α * (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
            (B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))) *
            ((Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
              layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖)) := by
            ring
        _ ≤ α * (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
            ((Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
              layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖)) := h3
        _ = _ := by ring
    exact h1
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) := ⟨_, rfl⟩
  have hWq : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hαq (sq_nonneg _))
  have Hc := H7q N K K Ω hΩ.isMultiscaleGeometry le_rfl hNq ϱ hϱq hΩ.separated_of_one_le
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W hWq Qb hQb
  have hM₂ : (L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ * (M * ∑ i', ‖(b i' : A)‖)) ≤
      (L : ℝ) * √(Fintype.card κ : ℝ) * CΞ * M₁ * α := by
    have h0 : 0 ≤ (L : ℝ) * √(Fintype.card κ : ℝ) * CΞ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hCΞ
    calc (L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ * (M * ∑ i', ‖(b i' : A)‖))
        = ((L : ℝ) * √(Fintype.card κ : ℝ) * CΞ) * (M * ∑ i', ‖(b i' : A)‖) := by ring
      _ ≤ ((L : ℝ) * √(Fintype.card κ : ℝ) * CΞ) * (α * M₁) := mul_le_mul_of_nonneg_left hBφα h0
      _ = (L : ℝ) * √(Fintype.card κ : ℝ) * CΞ * M₁ * α := by ring
  have hΞh : Ξ.IsHermitian := by
    rw [hΞ]
    exact Hc.2.2.2.2.2 φm hreal
  have hΞe : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (y : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (Ξ *ᵥ v) y‖ ≤ CΞ * (M * ∑ i', ‖(b i' : A)‖) / layerScale L K Ω y.1 ^ 2 *
        ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 y.1 : ℝ) ≤
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L K Ω y.1},
          ‖euclideanField v b'.1‖ := by
    rw [hΞ]
    exact Hc.2.2.2.2.1 φm _ hBφ0 hclass
  refine ⟨Ξ, fun w ↦ ?_, fun x hx ↦ ?_⟩
  · have hw := norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (e := CΞ * (M * ∑ i', ‖(b i' : A)‖))
      hΩ.isMultiscaleGeometry.one_le hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le
      (Nat.cast_nonneg _) hϱR (mul_nonneg hCΞ hBφ0) Ξ hΞh hΞe w
    exact hw.trans (mul_le_mul_of_nonneg_right hM₂
      (sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)))
  · -- the field and its coordinates
    obtain ⟨u, hu⟩ : ∃ u : FineField ι A L N K, ∀ l, (u l : A) = T x l :=
      ⟨fun l ↦ realPart (T x l), fun l ↦ (hx l).coe_realPart⟩
    have hxu : x = ScaledSup.ofFun S fun l ↦ (u l : A) :=
      congrArg (ScaledSup.ofFun S) (funext fun l ↦ (hu l).symm)
    have hy : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        fderiv ℂ (fderiv ℂ Φ) 0 x x j c = ((fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
          towerNewCoord contourFamily W j Y c.1)) 0 u u : selfAdjoint A) : A) := by
      intro j c
      rw [hxu]
      exact H3 N K Mc hN3 ϱ Ω hΩ hϱ2 W α hα hα3 hWp S u u j c
    have h5 := re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec b hΩ W S H (fderiv ℂ Act 0) u
      (fderiv ℂ (fderiv ℂ Φ) 0 x x) hy φm hφm Ξ hΞ
    have hvc : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
        fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) :=
      funext fun r ↦ by rw [← hu, Module.Basis.ofSelfAdjoint_repr_coe]
    rw [hvc]
    exact h5

include htr hb in
/-- **Coercivity of `⟨A′, Δ₁ A′⟩` on the real points of the kernel of the rows** (T. Bałaban,
CMP 102 (1985), 277, (79), (99)–(102); CMP 99 (1985), 389, (3.10), (3.111)): in the regime of
`exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`, with `c > 0` chosen before the
volume, every Hermitian `x` with `Q v(x) = 0` and `R D⋆ v(x) = 0` has
`c (∑ ℓ⁻² ‖v(x)‖² + ‖C v(x)‖²) ≤ Re (P(x, x) - 𝒜′(0) T H Φ″(0)(x, x))`, `C` the covariant curl:
the premise `hcoer` of `LatticeGauge.re_apply_zero_le_re_apply_of_coercive` in the weight
`w = ∑ ℓ⁻² ‖v‖² + ‖C v‖²`. -/
theorem exists_mul_sum_add_le_re_sub_fderiv_weightedWilsonActionC_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ c αs ϱs : ℝ, ∃ νs : ℕ, 0 < c ∧ 0 < αs ∧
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
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            c * (∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L K Ω r.1.1 ^ 2)⁻¹ *
                ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 +
              ∑ i, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)) *ᵥ
                fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) i‖ ^ 2) ≤
            (P (T x) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨M₂, αa, ϱa, νa, hM₂, hαa, HA⟩ := exists_norm_star_dotProduct_secondJet_mulVec_le_of_rows
    b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₃, ϱ₃, ε₃, hK₃, hε₃, HCv⟩ :=
    exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hδc : 0 < 32 * K₃ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) := by positivity
  have hec : 0 < 8 * K₃ * (M₂ + 1) := by positivity
  have hc4 : (0 : ℝ) < 4 * (K₃ + 2) := by linarith
  refine ⟨(4 * (K₃ + 2))⁻¹, min (min αa ε₃)
      (min (32 * K₃ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹
        (8 * K₃ * (M₂ + 1))⁻¹),
    max (max ϱa ϱ₃) (4 * (L : ℝ)), max νa (12 * L + 16 * Fintype.card ι + 16), inv_pos.2 hc4,
    lt_min (lt_min hαa hε₃) (lt_min (inv_pos.2 hδc) (inv_pos.2 hec)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H x hx hQx hRx
  -- the regime
  have hαa' : α ≤ αa := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα3 : α ≤ ε₃ := hαα.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαδ : α ≤ (32 * K₃ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαe : α ≤ (8 * K₃ * (M₂ + 1))⁻¹ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱa : ϱa ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hNa : νa ≤ N := (le_max_left _ _).trans hN
  have hNv : 12 * L + 16 * Fintype.card ι + 16 ≤ N := (le_max_right _ _).trans hN
  have h8 : 8 * K₃ * (M₂ + 1) * α ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hαe hec.le
    rwa [mul_inv_cancel₀ hec.ne'] at h
  have h32 : 32 * K₃ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) * α ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hαδ hδc.le
    rwa [mul_inv_cancel₀ hδc.ne'] at h
  have he : 2 * K₃ * (M₂ * α) ≤ 1 / 4 := by
    have h1 : 0 ≤ K₃ * α := mul_nonneg hK₃.le hα
    have h2 : 2 * K₃ * (M₂ * α) = (8 * K₃ * (M₂ + 1) * α) / 4 - 2 * (K₃ * α) := by ring
    rw [h2]
    linarith
  have hδ : 2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * α) ≤ 1 / 2 := by
    have h1 : 0 ≤ K₃ * α := mul_nonneg hK₃.le hα
    have h2 : 2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * α) =
        (32 * K₃ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) * α) / 2 -
          16 * (K₃ * α) := by ring
    rw [h2]
    linarith
  -- the current part, the lower bound of `Δ_a` and the defect of the curl
  obtain ⟨Ξ, hΞb, hΞx⟩ := HA N K Mc hNa ϱ Ω hΩ hϱa W α hα hαa' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hW₃ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₃ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hα3 (sq_nonneg _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) (le_refl K) hNv
  have hM := HCv N K hV.1 hV.2.1 K Ω univ.toList le_rfl hΩ.isMultiscaleGeometry hV.2.2.1
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱ3 hΩ.separated_of_one_le
    contourFamily isContourChoice_contourFamily W hW₃ Qb hQb
  rw [← hQ', ← hRℓ, ← hD, ← hWb] at hM
  have hH := norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq L K Ω b τ htr hb W hα
    hL1 hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ4 hWp
  -- the field: real coordinates, the Landau gauge and the kernel of the rows
  obtain ⟨u, hu⟩ : ∃ u : FineField ι A L N K, ∀ l, (u l : A) = T x l :=
    ⟨fun l ↦ realPart (T x l), fun l ↦ (hx l).coe_realPart⟩
  have hvc : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by rw [← hu, Module.Basis.ofSelfAdjoint_repr_coe]
  have hstarv : star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := by
    rw [hvc]
    exact funext fun r ↦ Complex.conj_ofReal _
  have hLan : Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
    rw [Matrix.mulVec_mulVec]
    exact hRx
  have hπ := star_dotProduct_add_hessianCurlCorrection_mulVec_eq_of_landau L K Ω b τ htr hb W Q'
    a (by rw [← hRℓ, ← hD]; exact hLan)
  simp only [hessianCurlCorrection, add_sub_cancel] at hπ
  have hMw : star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
        fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
      star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (torusHessianMatrix b τᵣ W *ᵥ fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) := by
    have h1 : (D * Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero]
    have h2 : (Qbᴴ * Wb * Qb) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
      rw [← Matrix.mulVec_mulVec, hQx, Matrix.mulVec_zero]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, h1, h2, add_zero, add_zero]
  have key := sum_mul_norm_sq_add_sum_norm_sq_le_re_star_dotProduct_sub_mulVec
    (M := torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)
    (H := torusHessianMatrix b τᵣ W) (Ξ := Ξ)
    (C := covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) (ℓ := layerScale L K Ω)
    (K₃ := K₃) (e := M₂ * α) (δ := 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * α) hK₃
    (mul_nonneg hM₂ hα) (mul_nonneg (by positivity) hα) he hδ hM hH hΞb _ hMw
  -- `Re β(x, x)` is the form of `Δ - Ξ`
  have hΞx' : (fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re =
      (star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)).re := hΞx x hx
  have hPx : P (T x) (T x) = star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
          fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) := by
    rw [hP, hstarv]
  have hβ : (P (T x) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re =
      (star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          ((torusHessianMatrix b τᵣ W - Ξ) *ᵥ
            fun r ↦ b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)).re := by
    rw [Complex.sub_re, hΞx', hPx, hπ, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hβ]
  exact (mul_le_mul_of_nonneg_left key (inv_nonneg.2 hc4.le)).trans_eq
    (inv_mul_cancel_left₀ hc4.ne' _)

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_add_sum_norm_sq_le_re_star_dotProduct_sub_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_add_sum_norm_sq_le_re_star_dotProduct_sub_mulVec

/-- info:
'LatticeGauge.Multiscale.exists_norm_star_dotProduct_secondJet_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_star_dotProduct_secondJet_mulVec_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_mul_sum_add_le_re_sub_fderiv_weightedWilsonActionC_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_sum_add_le_re_sub_fderiv_weightedWilsonActionC_of_rows
