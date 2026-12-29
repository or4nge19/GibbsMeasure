/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer

/-!
# The one-colour flat curl form is the curl-curl of `A`-valued fields

At the flat background the one-colour curl form `Δ₁ = ½ Cᴴ C` and `curlAdjointCurl e 1 1` are
the same operator on fields with values in any `C⋆`-algebra
(`curlAdjointCurl_one_eq_sum_curlForm_smul`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

/-- **The flat curl-curl commutes with `ℂ`-linear maps**: at the flat background,
`φ (∂⋆∂ h l) = ∂⋆∂ (φ ∘ h) l` for every `ℂ`-linear map `φ` between `C⋆`-algebras. -/
theorem map_curlAdjointCurl_one {X ι A B : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] [CStarAlgebra B] (e : ι → X) (φ : A →ₗ[ℂ] B) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    φ (curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1 h l) =
      curlAdjointCurl e (1 : LatticeLink X ι → unitary B) 1 (fun l ↦ φ (h l)) l := by
  simp only [curlAdjointCurl_eq, covariantSquareCurl_apply, Pi.one_apply, inv_one,
    unitaryConj_apply, OneMemClass.coe_one, star_one, one_mul, mul_one, one_pow, one_smul,
    map_sum, map_sub, map_add]

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The one-colour flat curl form is the scalar curl-curl**: for a scalar `1`-form `f` on the
torus, `(Δ₁ f)((x, ν), ()) = (∂⋆∂ f)(x, ν)`, `Δ₁ = ½ Cᴴ C` with the flat `covariantCurlMatrix`
at one colour and `∂⋆∂ = curlAdjointCurl e 1 1` with values in `ℂ`. -/
theorem curlForm_unit_mulVec_apply (f : ((ι → ZMod n) × ι) × Unit → ℂ) (x : ι → ZMod n)
    (ν : ι) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ f) ((x, ν), ()) =
      curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary ℂ) 1
        (fun l ↦ f ((l.site, l.dir), ())) ⟨x, ν⟩ := by
  rw [smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, conjTranspose_covariantCurlMatrix_mulVec]
  simp only [conjTranspose_covariantStep_one_mulVec, covariantCurlMatrix_mulVec,
    covariantStep_one_mulVec, curlAdjointCurl_eq, covariantSquareCurl_apply, Pi.one_apply,
    inv_one, unitaryConj_apply, OneMemClass.coe_one, star_one, one_mul, mul_one, one_pow,
    one_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  push_cast
  ring

/-- **The flat curl-curl of an `A`-valued `1`-form through the one-colour curl form**:
`∂⋆∂ h (x, ν) = ∑_b Δ₁((x, ν), ()) b • h b`, `Δ₁ = ½ Cᴴ C` at one colour. -/
theorem curlAdjointCurl_one_eq_sum_curlForm_smul {A : Type*} [CStarAlgebra A]
    (h : LatticeLink (ι → ZMod n) ι → A) (x : ι → ZMod n) (ν : ι) :
    curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary A) 1 h ⟨x, ν⟩ =
      ∑ b : ((ι → ZMod n) × ι) × Unit,
        ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) :
            Matrix (((ι → ZMod n) × ι) × Unit) (((ι → ZMod n) × ι) × Unit) ℂ)
          ((x, ν), ()) b) • h ⟨b.1.1, b.1.2⟩ := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun g ↦ ?_
  have h1 := map_curlAdjointCurl_one (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
    (g : A →ₗ[ℂ] ℂ) h ⟨x, ν⟩
  have h2 := curlForm_unit_mulVec_apply (fun b ↦ g (h ⟨b.1.1, b.1.2⟩)) x ν
  refine h1.trans (h2.symm.trans ?_)
  simp only [mulVec, dotProduct, map_sum, map_smul, smul_eq_mul]

variable (ι) in
/-- **CMP 102b (161), the `∂⋆∂` entry, as a kernel bound at one colour** (F.md:123, `U = 1`):
`|(Δ₁ H)((x, ν), c)| ≤ B₀ ℓ(x)⁻² m_c^{-d} e^{-δ₀ D(y, c₋)} m_c⁻¹` for separated domains, with
`B₀, δ₀, ϱ₀` from `d` and `L` only. -/
theorem exists_norm_curlForm_flatVariationalH_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (x : ι → ZMod n) (ν : ι) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
          fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ())) ((x, ν), ())‖ ≤
        B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B₀, δ₀, max ϱ₀ ϱP, hB₀, hδ₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep x ν c ↦ ?_⟩
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hT := HP ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
  have hmin := isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho'
    zero_le_one hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) hT (Pi.single (c, ()) 1)
  have hcol : flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1 =
      fun b ↦ flatVariationalH Unit o L k Ω b (c, ()) := by
    rw [mulVec_single_one]
    rfl
  have hH := (H ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
    (Pi.single (c, ()) 1) (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)
    hmin.1.1 hmin.1.2 (fun A' hA' hRA' ↦ hmin.2.1.2 ⟨A', ⟨hA', hRA'⟩, rfl⟩) x ν).2.2.1
  simp only [sqrt_sum_norm_single_unit_sq, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true] at hH
  rw [norm_euclideanField_unit, hcol] at hH
  exact hH

end LatticeGauge.Multiscale
