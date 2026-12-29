/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverage

/-!
# The flat source estimate in the algebra norm

Line sums of the chart derivative carry the block volume. Applying the scalar constrained
estimate to norming functionals recovers the three readouts without a colour dimension loss.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
  {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

local notation "T" => towerSize L N K
local notation "X" => ι → ZMod T
local notation "E" => LatticeLink (X) ι
local notation "e" => (fun μ ↦ (Pi.single μ 1 : X))
local notation "U" => (1 : E → unitary A)
local notation "I₁" => (1 : E → unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
local notation "R" => BondOn (univ : Finset (X)) Unit
local notation "Q(" o ", " Ω ")" =>
  Matrix.submatrix (levelLineSumMatrix univ o L K Ω I₁) id (Subtype.val : R → _)
local notation "q(" Ω ")" =>
  fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
    structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0


attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- The differential at zero becomes the line-sum matrix after weighting each retained
row by the volume of its block. -/
theorem levelLineSumMatrix_mulVec_eq_map_fderiv_structureNewCoordC
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (o : List ι) (Z : ScaledSup (layerCurlScaling A L K N Ω)) (φ : A →ₗ[ℂ] ℂ)
    (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) :
    (Q(o, Ω) *ᵥ (fun b : R ↦ φ (ScaledSup.toFun Z ⟨b.1.1.1, b.1.1.2⟩))
      ) (retainedLevelBond hΩ j b, ()) =
      ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * φ (q(Ω) Z j b) := by
  rw [submatrix_id_bondOn_univ_mulVec, levelLineSumMatrix_mulVec,
    fderiv_structureNewCoordC_one_layer A contourFamily N K Ω (retainedBonds L N K Ω)]
  simp only [retainedLevelBond, levelLineSum_one_eq_blockLineSum, blockLineSum,
    euclideanField, WithLp.ofLp_sum, Finset.sum_apply]
  rw [towerBlockSumAverage_one_realPart_add_imaginaryPart j.is_le, map_smul, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, ← pow_mul,
    mul_comm (K - (j : ℕ)), mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))]
  simp only [map_sum]

omit [FiniteDimensional ℂ A] in
/-- The one-colour curl matrix on the whole-root bond space computes any coordinate
of the algebra-valued curl-curl. -/
theorem map_curlAdjointCurl_one_eq_mulVec (φ : A →ₗ[ℂ] ℂ) (Y : E → A) (b : R) :
    φ (curlAdjointCurl e U 1 Y ⟨b.1.1.1, b.1.1.2⟩) =
      (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e I₁)ᴴ *
        covariantCurlMatrix e 1))).submatrix (Subtype.val : R → _) Subtype.val *ᵥ
          fun r : R ↦ φ (Y ⟨r.1.1.1, r.1.1.2⟩)) b := by
  rw [map_curlAdjointCurl_one, submatrix_val_val_bondOn_univ_mulVec]
  exact (curlForm_unit_mulVec_apply (fun c ↦ φ (Y ⟨c.1.1, c.1.2⟩)) b.1.1.1 b.1.1.2).symm

variable (ι L A) in
/-- The first term of (165) in the ambient norm. The equation is tested on scalar
null directions and takes values in the algebra, so it only tests the colours present
in the field and the source. -/
theorem exists_norm_sub_towerFlatVariationalH_le_of_source [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Z : ScaledSup (layerCurlScaling A L K N Ω))
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (F : ℝ),
      let Y := ScaledSup.toFun Z
      let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
      let e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U' := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      let Q := (levelLineSumMatrix univ o L K Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : S → _)
      (∀ φ : A →ₗ[ℂ] ℂ, flatLandauCodiff Unit o L K Ω *ᵥ
        (fun b : S ↦ φ (Y ⟨b.1.1.1, b.1.1.2⟩)) = 0) →
      (∀ δ, Q *ᵥ δ = 0 → ∑ b : S, star (δ b) •
        (curlAdjointCurl e' U' 1 Y ⟨b.1.1.1, b.1.1.2⟩ + f ⟨b.1.1.1, b.1.1.2⟩) = 0) →
      (∀ l, ‖f l‖ ≤ F * (layerScale L K Ω l.site ^ 3)⁻¹) →
      let w := fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily U' (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 Z
      let V := Y - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)
      ∀ l, ‖V l‖ ≤ B * F * (layerScale L K Ω l.site)⁻¹ ∧
        (∀ μ, ‖covariantGrad e' 1 U' V μ l‖ ≤ B * F * (layerScale L K Ω l.site ^ 2)⁻¹) ∧
        ‖curlAdjointCurl e' U' 1 V l‖ ≤ B * F * (layerScale L K Ω l.site ^ 3)⁻¹ := by
  obtain ⟨B₀, B, P, ϱ₀, hB₀, -, -, H⟩ :=
    exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source ι hL
  let C := max B₀ (1 + B + P * B₀)
  refine ⟨C, le_max_of_le_left hB₀, ϱ₀, ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ h0 o ho ho' Z f F Y S e' U' Q hr hc hf w V l
  let v := fun (φ : A →ₗ[ℂ] ℂ) (g : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (b : S) ↦ φ (g ⟨b.1.1.1, b.1.1.2⟩)
  have scalar (φ : A →ₗ[ℂ] ℂ) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
      ‖φ (V l)‖ ≤ C * F * (layerScale L K Ω l.site)⁻¹ ∧
      (∀ μ, ‖φ (covariantGrad e' 1 U' V μ l)‖ ≤ C * F * (layerScale L K Ω l.site ^ 2)⁻¹) ∧
      ‖φ (curlAdjointCurl e' U' 1 V l)‖ ≤ C * F * (layerScale L K Ω l.site ^ 3)⁻¹ := by
    have hV : v φ V = v φ Y - flatVariationalH Unit o L K Ω *ᵥ (Q *ᵥ v φ Y) := by
      funext b
      exact (map_sub φ _ _).trans (congrArg (φ (Y ⟨b.1.1.1, b.1.1.2⟩) - ·)
        (map_towerFlatVariationalH_eq_mulVec_of_retainedLevelBond hΩ h0 o w
          (fun _ : Unit ↦ φ) (Q *ᵥ v φ Y)
          (fun j b _ ↦ levelLineSumMatrix_mulVec_eq_map_fderiv_structureNewCoordC hΩ o Z φ j b)
          ⟨b.1.1.1, b.1.1.2⟩ ()))
    have hh := H ϱ hϱ _ K Ω o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le
      (v φ f) (v φ Y) (v φ V) (Q *ᵥ v φ Y) F rfl (hr φ) (fun δ hδ ↦ by
        have h := congrArg φ (hc δ hδ)
        simp only [map_sum, map_smul, smul_eq_mul, map_add, map_zero] at h
        refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) h
        exact congrArg (fun z ↦ star (δ b) * (z + v φ f b))
          (map_curlAdjointCurl_one_eq_mulVec φ Y b).symm) hV (fun x ν ↦ (hφ _).trans (hf ⟨x, ν⟩))
    refine ⟨hh.1 l.site l.dir, fun μ ↦ ?_, ?_⟩
    · unfold U'
      rw [covariantGrad_one, latticeGrad_apply, inv_one, one_smul, map_sub]
      exact hh.2.1 l.site l.dir μ
    · exact (congrArg norm (map_curlAdjointCurl_one_eq_mulVec φ V
        ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩)).le.trans (hh.2.2.1 l.site l.dir)
  have bound (z : A) (r : ℝ)
      (h : ∀ φ : A →ₗ[ℂ] ℂ, (∀ a, ‖φ a‖ ≤ ‖a‖) → ‖φ z‖ ≤ r) : ‖z‖ ≤ r := by
    obtain ⟨φ, hφ, hz⟩ := exists_dual_vector'' ℂ z
    have hx := h φ.toLinearMap (fun a ↦ (φ.le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) hφ))
    change ‖φ z‖ ≤ r at hx
    rw [hz, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hx
    exact hx
  exact ⟨bound _ _ (fun φ hφ ↦ (scalar φ hφ).1),
    fun μ ↦ bound _ _ (fun φ hφ ↦ (scalar φ hφ).2.1 μ),
    bound _ _ (fun φ hφ ↦ (scalar φ hφ).2.2)⟩

end LatticeGauge
