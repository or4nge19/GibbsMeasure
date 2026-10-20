/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Block
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Data.Int.Interval

/-!
# The double-contour block average of a gauge field

Let a gauge field take values in the unitary group of a C⋆-algebra `A` (for `U(N)`, the unitary
`N × N` matrices). For a block centre `y`, a direction `μ` and blocks of side `L`, the coarse link
from `y` to `y + L e μ` carries the **block average**

  `Ū = exp (i ∑ₙ L^{-d} ∑_{Γ ∈ 𝐆(n)} |𝐆(n)|⁻¹ ∑_{Γ' ∈ 𝐆(n)} |𝐆(n)|⁻¹ (1/i) log U(loop)) · U(c)`

(`blockAverage`). Here `n` runs over the offsets of the sites `x = y + n` of the block
(`blockOffsets`, `L^d` of them), `𝐆(n)` is the contour family (`contourFamily`), `U(c)` the
transport along the straight path of the coarse link, and the loop
(`blockLoopWord`) runs from `y` along `Γ` to `x`, `L` steps along `μ` to `x' = x + L e μ`, back
along `Γ'` reversed to `y + L e μ` and back along the coarse link: it closes at `y`
(`pathEnd_blockLoopWord`). The logarithm is the principal one, `cfc Complex.log`; for a unitary
its value is skew-adjoint (`CStarAlgebra.cfc_log_mem_skewAdjoint`), so the exponent `(1/i) log` is
self-adjoint (`blockAverageGenerator`) and the block average is unitary.

**Gauge covariance** (`blockAverage_gaugeTransform`). Under a gauge transformation `u` of the fine
field, the block average is transformed by the frames at the two ends of the coarse link:
`Ū(u • U) = u(y) Ū(U) u(y + L e μ)⁻¹`. Every loop is conjugated by `u(y)`; the logarithm commutes
with unitary conjugation (`CStarAlgebra.cfc_unitary_conj`), and so do the weighted sums and the
exponential. On the torus the block-averaging map `torusBlockAverageMap` sends fine fields to
coarse fields, and transforming the fine field by `u` transforms the coarse one by `u` at the
block centres (`torusBlockAverageMap_gaugeTransform`).

## References

* T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, Comm. Math.
  Phys. 109 (1987), (0.4).
-/

@[expose] public section

open Finset Function Complex

namespace LatticeGauge

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι]

/-- The offsets `n` of the sites of a block of side `L` from its centre:
`-⌊L/2⌋ ≤ n μ < L - ⌊L/2⌋`; for odd `L`, `|n μ| ≤ (L - 1)/2`. -/
def blockOffsets (L : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))

theorem mem_blockOffsets {L : ℕ} {n : ι → ℤ} :
    n ∈ blockOffsets L ↔ ∀ μ, -((L / 2 : ℕ) : ℤ) ≤ n μ ∧ n μ < (L : ℤ) - (L / 2 : ℕ) := by
  simp [blockOffsets, Fintype.mem_piFinset]

/-- A block of side `L` has `L ^ d` sites. -/
theorem card_blockOffsets (L : ℕ) : #(blockOffsets L : Finset (ι → ℤ)) = L ^ Fintype.card ι := by
  simp only [blockOffsets, Fintype.card_piFinset, Int.card_Ico, prod_const, card_univ]
  congr 1
  omega

/-- The closed contour of the double-contour average: from the centre along `Γ`, `L` steps
along `μ`, back along `Γ'` reversed, and back along the coarse link. -/
def blockLoopWord (L : ℕ) (μ : ι) (Γ Γ' : List (ι × Bool)) : List (ι × Bool) :=
  Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ' ++
    FreeGroup.invRev (List.replicate L (μ, true))

section Path

variable [AddCommGroup X] {e : ι → X}

omit [Fintype ι] [DecidableEq ι] in
theorem pathEnd_replicate (y : X) (k : ℕ) (μ : ι) :
    pathEnd e y (List.replicate k (μ, true)) = y + k • e μ := by
  simp [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate]

/-- The loop of the double-contour average closes at the centre. -/
theorem pathEnd_blockLoopWord {L : ℕ} {μ : ι} {n : ι → ℤ} {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (y : X) :
    pathEnd e y (blockLoopWord L μ Γ Γ') = y := by
  have h₁ := pathEnd_of_mem_contourFamily (e := e) hΓ' (y + L • e μ)
  have h₂ := pathEnd_replicate (e := e) y L μ
  simp only [blockLoopWord, pathEnd_append, pathEnd_of_mem_contourFamily hΓ,
    pathEnd_replicate]
  rw [show y + ∑ μ, n μ • e μ + L • e μ = pathEnd e (y + L • e μ) Γ' by rw [h₁]; abel,
    pathEnd_invRev, ← h₂, pathEnd_invRev]

end Path

variable [CStarAlgebra A]

/-- The generator `∑ₙ L^{-d} ∑_Γ |𝐆(n)|⁻¹ ∑_{Γ'} |𝐆(n)|⁻¹ (1/i) log U(loop n Γ Γ')` of the block
average, before exponentiation. -/
noncomputable def blockAverageGeneratorVal [AddGroup X] (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) : A :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ •
      ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ •
        -(I • cfc Complex.log ((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A))

theorem blockAverageGeneratorVal_mem_selfAdjoint [AddGroup X] (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) :
    blockAverageGeneratorVal e L U y μ ∈ selfAdjoint A := by
  have hlog (a : unitary A) : -(I • cfc Complex.log (a : A)) ∈ selfAdjoint A := by
    have h := skewAdjoint.mem_iff.1 (CStarAlgebra.cfc_log_mem_skewAdjoint a.prop)
    rw [selfAdjoint.mem_iff, star_neg, star_smul, h, Complex.star_def, conj_I, smul_neg,
      neg_smul, neg_neg]
  have hsmul (r : ℝ) {x : A} (hx : x ∈ selfAdjoint A) : r • x ∈ selfAdjoint A :=
    (IsSelfAdjoint.all r).smul hx
  exact sum_mem fun n _ ↦ hsmul _ (sum_mem fun Γ _ ↦ hsmul _
    (sum_mem fun Γ' _ ↦ hsmul _ (hlog _)))

/-- The self-adjoint generator of the block average. -/
noncomputable def blockAverageGenerator [AddGroup X] (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) : selfAdjoint A :=
  ⟨blockAverageGeneratorVal e L U y μ, blockAverageGeneratorVal_mem_selfAdjoint e L U y μ⟩

/-- **The block average** of a unitary gauge field on the coarse link from the block centre `y`
in the direction `μ`: `exp (i Y) · U(c)`, `Y` the self-adjoint generator (the average over the
sites of the block and over pairs of contours of `(1/i) log` of the transport around the loop)
and `U(c)` the transport along the straight path from `y` to `y + L e μ`. -/
noncomputable def blockAverage [AddGroup X] (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) : unitary A :=
  selfAdjoint.expUnitary (blockAverageGenerator e L U y μ) *
    pathHolonomy e U y (List.replicate L (μ, true))

section Covariance

variable [AddCommGroup X] {e : ι → X}

theorem blockAverageGeneratorVal_gaugeTransform (L : ℕ) (u : X → unitary A)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) :
    blockAverageGeneratorVal e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
      (u y : A) * blockAverageGeneratorVal e L U y μ * star (u y : A) := by
  simp only [blockAverageGeneratorVal, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  refine sum_congr rfl fun n _ ↦ congrArg _ (sum_congr rfl fun Γ hΓ ↦ congrArg _
    (sum_congr rfl fun Γ' hΓ' ↦ congrArg _ ?_))
  rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ', ← Unitary.star_eq_inv,
    Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, CStarAlgebra.cfc_unitary_conj,
    mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]

/-- **Gauge covariance of the block average**: transforming the fine field by `u` transforms the
block average on the coarse link from `y` to `y + L e μ` by the frames at its ends. -/
theorem blockAverage_gaugeTransform (L : ℕ) (u : X → unitary A)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) :
    blockAverage e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ =
      u y * blockAverage e L U y μ * (u (y + L • e μ))⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hexp : selfAdjoint.expUnitary
      (blockAverageGenerator e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ)
        = u y * selfAdjoint.expUnitary (blockAverageGenerator e L U y μ) * (u y)⁻¹ := by
    ext
    simp only [selfAdjoint.expUnitary_coe, blockAverageGenerator,
      blockAverageGeneratorVal_gaugeTransform, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star]
    rw [show I • ((u y : A) * blockAverageGeneratorVal e L U y μ * star (u y : A)) =
        (u y : A) * (I • blockAverageGeneratorVal e L U y μ) * star (u y : A) by
      rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj (Unitary.toUnits (u y)) _
  rw [blockAverage, blockAverage, hexp, pathHolonomy_gaugeTransform, pathEnd_replicate]
  group

end Covariance

/-! ### The block-averaging map of the torus -/

section Torus

variable {L N : ℕ}

omit [Fintype ι] in
theorem torusBlockCenter_add_single [NeZero L] [NeZero N] (z : ι → ZMod N) (μ : ι) :
    torusBlockCenter L N (z + Pi.single μ 1) =
      torusBlockCenter L N z + L • (Pi.single μ 1 : ι → ZMod (L * N)) := by
  have hmod (k : ℕ) : ((L * (k % N) : ℕ) : ZMod (L * N)) = ((L * k : ℕ) : ZMod (L * N)) := by
    conv_rhs => rw [← Nat.mod_add_div k N]
    rw [mul_add, Nat.cast_add, ← mul_assoc, Nat.cast_mul (L * N), ZMod.natCast_self, zero_mul,
      add_zero]
  have key : ((L * (z μ + 1).val + L / 2 : ℕ) : ZMod (L * N)) =
      ((L * (z μ).val + L / 2 : ℕ) : ZMod (L * N)) + L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.cast_add, hmod]
    push_cast
    ring
  ext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [torusBlockCenter, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    exact key
  · simp [torusBlockCenter, Pi.single_eq_of_ne hν]

/-- **The block-averaging map of the torus** `(ℤ/LN)^ι → (ℤ/N)^ι`: the block average of the fine
field on every coarse link, read from the centre of its initial block. -/
noncomputable def torusBlockAverageMap (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) : LatticeLink (ι → ZMod N) ι → unitary A :=
  fun c ↦ blockAverage (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir

/-- **Gauge covariance of the block-averaging map**: transforming the fine field by `u`
transforms the coarse field by the restriction of `u` to the block centres. -/
theorem torusBlockAverageMap_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → unitary A) (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    torusBlockAverageMap L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (torusBlockAverageMap L N U) := by
  ext1 c
  simp only [torusBlockAverageMap, blockAverage_gaugeTransform, gaugeTransform_apply,
    LatticeLink.target, comp_apply, torusBlockCenter_add_single]

end Torus

end LatticeGauge
