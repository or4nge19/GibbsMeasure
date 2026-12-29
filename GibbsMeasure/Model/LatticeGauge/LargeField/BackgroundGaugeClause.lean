/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstraintCorrection
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTransposeVariation
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage

/-!
# The gauge clause of the physical lift of a background system

T. Bałaban, CMP 102 (1985), 255, p. 285, (45) (PDF p. 285): the source operator `H` "giving a
minimum of the quadratic form ½⟨A,ΔA⟩ under the restrictions L^jηQ_jA = B on Λ_j, j = 0,1,…,k,
RD*A = 0" has the properties `L^jηQ_jHB = B on Λ_j, RD*HB = 0`. CMP 99 (1985), 389, p. 420
(PDF p. 420), with `G⁻¹ = Δ_π + DRD* + Q*aQ` ((3.122)): "RD*GQ* = 0, hence QGDR = 0" (3.124) and
"HB = GQ*(QGQ*)⁻¹B" (3.126). The proof of the print is by Gaussian integrals (3.125); here it is
the linear algebra behind it, on any `BackgroundSystem` (the carrier's operator data, with the
physical lift `𝖧 = 𝖦 Qᵀ (Q 𝖦 Qᵀ)⁻¹`, `𝖦 = 𝓛₀⁻¹`).

NOT HERE, said first: the bound (46); `InversesDefined` at any non-empty concrete system; no
witness. The three facts the print uses are HYPOTHESES of the gauge clause, not shown for any
concrete system: (3.115) in the form "QA is gauge invariant with respect to gauge transformations
satisfying Q′λ = 0" (p. 420), the gauge invariance of `Δ_π = Δ − Δ′_π` under `λ ∈ N(Q′)` (p. 419:
"The quadratic form is invariant with respect to gauge transformations determined by λ ∈ N(Q′)"),
and `Δ = D*D` on `N(Q′)` (p. 419: "RD*(A − Dλ) = RD*A − RΔλ = RD*A − Δλ"). Without the second
the clause fails on a system with all its inverses and with the first (on paper; not
compiled).

* the transposition calculus of the weighted bilinear transpose `pairingTranspose`:
  `pairingTranspose_pairingTranspose`, `pairingTranspose_pairingOperator`,
  `pairingTranspose_weightMul`, `pairingTranspose_ringInverse`, `pairingOperator_zero`;
* `BackgroundSystem.secondMeanOperator_zero`: `Δ^{(2)}[0] = 0`, so `𝓛₀ = Δ − Δ′_π + D𝖱Dᵀ + Qᵀ𝗆⁻²Q`;
* the symmetry of `𝖦′`, `𝖢′`, `𝖯`, `𝖱`, `𝓛₀`, `𝖦` when `Δ°` is symmetric and no weight vanishes;
* `BackgroundSystem.physicalInverse_comp_gradient_comp_meanComplement`: `𝖦 D 𝖱 = D 𝖦′ 𝖱`;
* `BackgroundSystem.physicalMean_comp_physicalInverse_comp_gradient_comp_meanComplement`:
  `Q 𝖦 D 𝖱 = 0` (the second form of (3.124));
* `BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`: `𝖱 Dᵀ 𝖧 = 0` (the
  gauge clause of (45); its first clause `Q 𝖧 = 1` is `physicalMean_comp_physicalLift`);
* the first form of (3.124), `𝖱 Dᵀ 𝖦 Qᵀ = 0`:
  `meanComplement_comp_gradientTranspose_comp_physicalInverse_comp_physicalMeanTranspose`;
* `BackgroundSystem.hessian_sub_currentOperator_apply_gradient_eq_zero`: the second fact from the
  identity (3.119) = (3.120) (a hypothesis), `Δ'_a` a unit and `Dᵀ D = Δ°` on `ker Q′`;
* `LatticeGauge.towerBlockSumAverage_gaugeDirection_eq_zero`: the kernel form of (3.115) for the
  carrier's tower operators (block-sum average and average of gauge functions, every level).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Transpose

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*} [Fintype α] [Fintype β]

/-- **The transpose of the transpose** is the map itself (no weight vanishes). -/
theorem pairingTranspose_pairingTranspose {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) {wβ : β → ℝ}
    (hβ : ∀ b, wβ b ≠ 0) (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wβ wα (pairingTranspose wα wβ T) = T :=
  (eq_pairingTranspose hβ wα (pairingTranspose wα wβ T) T fun g f ↦ by
    rw [weightedPairing_comm wα, weightedPairing_pairingTranspose hα,
      weightedPairing_comm wβ]).symm

/-- **The symmetric operator of a bilinear form is its own transpose.** -/
theorem pairingTranspose_pairingOperator {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) :
    pairingTranspose w w (pairingOperator w B) = pairingOperator w B :=
  (eq_pairingTranspose hw w (pairingOperator w B) (pairingOperator w B) fun f g ↦ by
    rw [weightedPairing_comm w (pairingOperator w B f), weightedPairing_pairingOperator hw,
      weightedPairing_pairingOperator hw]
    ring).symm

/-- **A multiplication by a scalar function is its own transpose.** -/
theorem pairingTranspose_weightMul {w : α → ℝ} (hw : ∀ a, w a ≠ 0) (c : α → ℂ) :
    pairingTranspose w w (weightMul n c) = weightMul n c :=
  (eq_pairingTranspose hw w (weightMul n c) (weightMul n c) fun f g ↦ by
    simp only [weightedPairing_apply, weightMul_apply, Submodule.coe_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]).symm

/-- **The transpose of the native inverse is the native inverse of the transpose**, at a unit and
off the units (where both are `0`). -/
theorem pairingTranspose_ringInverse {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (T : Module.End ℂ (α → tracelessSubmodule n)) :
    pairingTranspose w w (Ring.inverse T) = Ring.inverse (pairingTranspose w w T) := by
  by_cases hT : IsUnit T
  · have hT' := isUnit_pairingTranspose hw hT
    have h1 : pairingTranspose w w (Ring.inverse T) * pairingTranspose w w T = 1 := by
      rw [Module.End.mul_eq_comp, ← pairingTranspose_comp hw hw, ← Module.End.mul_eq_comp,
        Ring.mul_inverse_cancel T hT, pairingTranspose_one hw]
    calc pairingTranspose w w (Ring.inverse T)
        = pairingTranspose w w (Ring.inverse T) *
            (pairingTranspose w w T * Ring.inverse (pairingTranspose w w T)) := by
          rw [Ring.mul_inverse_cancel _ hT', mul_one]
      _ = Ring.inverse (pairingTranspose w w T) := by rw [← mul_assoc, h1, one_mul]
  · have hT' : ¬IsUnit (pairingTranspose w w T) := fun h ↦ hT (by
      simpa only [pairingTranspose_pairingTranspose hw hw] using isUnit_pairingTranspose hw h)
    rw [Ring.inverse_non_unit _ hT, Ring.inverse_non_unit _ hT', pairingTranspose_zero]

/-- **The symmetric operator of the zero form is zero.** -/
theorem pairingOperator_zero {w : α → ℝ} (hw : ∀ a, w a ≠ 0) :
    pairingOperator w (0 : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) = 0 :=
  LinearMap.ext fun g ↦ by
    rw [LinearMap.zero_apply]
    exact (nondegenerate_weightedPairing hw).2 _ fun f ↦ by
      rw [weightedPairing_pairingOperator hw]
      simp

end Transpose

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] (S : BackgroundSystem n σ β τ ρ)

omit [Fintype σ] [Fintype τ] in
/-- **The mean Hessian at the zero row datum vanishes**, `Δ^{(2)}[0] = 0`: the reduced operator
`𝓛₀` is `Δ(𝐔) − Δ′_π[𝐉] + D 𝖱 Dᵀ + Qᵀ 𝗆⁻² Q`. -/
theorem secondMeanOperator_zero (hβ : ∀ b, S.bondWeight b ≠ 0) : S.secondMeanOperator 0 = 0 := by
  have h : S.meanSecond.compr₂ ((weightedPairing S.rowWeight).flip 0) = 0 :=
    LinearMap.ext₂ fun A A' ↦ by simp
  rw [secondMeanOperator, h, pairingOperator_zero hβ]

/-- **The reduced operator at the zero row datum**, `𝓛₀ = Δ(𝐔) − Δ′_π[𝐉] + D 𝖱 Dᵀ + Qᵀ 𝗆⁻² Q`. -/
theorem reducedOperator_zero_eq (hβ : ∀ b, S.bondWeight b ≠ 0) :
    S.reducedOperator 0 = S.hessian - S.currentOperator +
      S.gradient ∘ₗ S.meanComplement ∘ₗ S.gradientTranspose +
      S.physicalMeanTranspose ∘ₗ weightMul n (fun c ↦ ((S.rowScale c : ℂ) ^ 2)⁻¹) ∘ₗ
        S.physicalMean :=
  LinearMap.ext fun A ↦ by
    simp only [reducedOperator, S.secondMeanOperator_zero hβ, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, sub_zero]

omit [Fintype β] [Fintype ρ] in
/-- **`Δ'_a` is symmetric** when `Δ°` is and no site or top weight vanishes. -/
theorem pairingTranspose_scalarOperator (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.siteWeight S.siteWeight S.scalarOperator = S.scalarOperator := by
  simp only [scalarOperator, scalarMeanTranspose, pairingTranspose_add hσ, hsym,
    pairingTranspose_comp hσ hτ, pairingTranspose_pairingTranspose hσ hτ,
    pairingTranspose_weightMul hτ, LinearMap.comp_assoc]

omit [Fintype β] [Fintype ρ] in
/-- **`𝖦'` is symmetric** when `Δ°` is and no site or top weight vanishes. -/
theorem pairingTranspose_scalarInverse (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.siteWeight S.siteWeight S.scalarInverse = S.scalarInverse := by
  rw [scalarInverse, pairingTranspose_ringInverse hσ,
    S.pairingTranspose_scalarOperator hσ hτ hsym]

omit [Fintype β] [Fintype ρ] in
/-- **`Q' 𝖦'² Q'ᵀ` is symmetric** when `Δ°` is and no site or top weight vanishes. -/
theorem pairingTranspose_scalarGram (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.topWeight S.topWeight S.scalarGram = S.scalarGram := by
  simp only [scalarGram, scalarMeanTranspose, pairingTranspose_comp hτ hσ,
    pairingTranspose_pairingTranspose hσ hτ, S.pairingTranspose_scalarInverse hσ hτ hsym,
    LinearMap.comp_assoc]

omit [Fintype β] [Fintype ρ] in
/-- **`𝖢'` is symmetric** when `Δ°` is and no site or top weight vanishes. -/
theorem pairingTranspose_scalarSchur (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.topWeight S.topWeight S.scalarSchur = S.scalarSchur := by
  rw [scalarSchur, pairingTranspose_ringInverse hτ, S.pairingTranspose_scalarGram hσ hτ hsym]

omit [Fintype β] [Fintype ρ] in
/-- **`𝖯` is symmetric** when `Δ°` is and no site or top weight vanishes. -/
theorem pairingTranspose_meanProjection (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.siteWeight S.siteWeight S.meanProjection = S.meanProjection := by
  simp only [meanProjection, scalarMeanTranspose, pairingTranspose_comp hσ hσ,
    pairingTranspose_comp hσ hτ, pairingTranspose_pairingTranspose hσ hτ,
    S.pairingTranspose_scalarInverse hσ hτ hsym, S.pairingTranspose_scalarSchur hσ hτ hsym,
    LinearMap.comp_assoc]

omit [Fintype β] [Fintype ρ] in
/-- **`𝖱` is symmetric** when `Δ°` is and no site or top weight vanishes (the print's `R` is an
orthogonal projection, CMP 99b (3.21)–(3.25)). -/
theorem pairingTranspose_meanComplement (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.siteWeight S.siteWeight S.meanComplement = S.meanComplement := by
  rw [meanComplement, pairingTranspose_sub hσ, pairingTranspose_one hσ,
    S.pairingTranspose_meanProjection hσ hτ hsym]

/-- **`𝓛₀` is symmetric** when `Δ°` is and no weight vanishes. -/
theorem pairingTranspose_reducedOperator_zero (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hβ : ∀ b, S.bondWeight b ≠ 0) (hτ : ∀ y, S.topWeight y ≠ 0)
    (hρ : ∀ c, S.rowWeight c ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.bondWeight S.bondWeight (S.reducedOperator 0) = S.reducedOperator 0 := by
  rw [S.reducedOperator_zero_eq hβ]
  simp only [pairingTranspose_add hβ,
    pairingTranspose_sub hβ, hessian, currentOperator, pairingTranspose_pairingOperator hβ,
    gradientTranspose, physicalMeanTranspose, pairingTranspose_comp hβ hσ,
    pairingTranspose_comp hβ hρ, pairingTranspose_pairingTranspose hσ hβ,
    pairingTranspose_pairingTranspose hβ hρ, pairingTranspose_weightMul hρ,
    S.pairingTranspose_meanComplement hσ hτ hsym, LinearMap.comp_assoc]

/-- **`𝖦 = 𝓛₀⁻¹` is symmetric** when `Δ°` is and no weight vanishes. -/
theorem pairingTranspose_physicalInverse (hσ : ∀ x, S.siteWeight x ≠ 0)
    (hβ : ∀ b, S.bondWeight b ≠ 0) (hτ : ∀ y, S.topWeight y ≠ 0)
    (hρ : ∀ c, S.rowWeight c ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian) :
    pairingTranspose S.bondWeight S.bondWeight S.physicalInverse = S.physicalInverse := by
  rw [physicalInverse, pairingTranspose_ringInverse hβ,
    S.pairingTranspose_reducedOperator_zero hσ hβ hτ hρ hsym]

/-- RV158-b. Compiled: `𝖦 D 𝖱 = D 𝖦′ 𝖱` and `Q 𝖦 D 𝖱 = 0` on any `BackgroundSystem` with
non-vanishing bond weights, with `Δ'_a`, `Q' 𝖦'² Q'ᵀ` and `𝓛₀` units, under the same three facts
on the kernel of `Q′`; no symmetry of `Δ°` is used. The second is the second form of CMP 99b
(3.124) (PDF p. 420); the print derives it from the first form `R D* G Q* = 0`; here the order
is the reverse, and the first form is the statement
`meanComplement_comp_gradientTranspose_comp_physicalInverse_comp_physicalMeanTranspose` of this
file. Not compiled: the three facts for a concrete system.

Said first: NOT the bound (46) and no witness; the three facts of the print are hypotheses
(`hQ`: (3.115) on `N(Q′)`; `hπ`: the gauge invariance of `Δ − Δ′_π` under `λ ∈ N(Q′)`;
`hlap`: `Dᵀ D = Δ°` on `N(Q′)`).

**`𝖦` maps the gauge directions of `𝖱` to gauge directions**, `𝖦 D 𝖱 = D 𝖦′ 𝖱` (CMP 99b p. 420,
the step behind "RD*GQ* = 0, hence QGDR = 0" (3.124), with `G⁻¹ = Δ_π + DRD* + Q*aQ` (3.122)):
for `χ = 𝖦′ 𝖱 f` one has `Q′ χ = 0` and `Δ° χ = 𝖱 f`, hence `𝓛₀ D χ = D 𝖱 Dᵀ D χ = D 𝖱 f`. -/
theorem physicalInverse_comp_gradient_comp_meanComplement (hβ : ∀ b, S.bondWeight b ≠ 0)
    (hΔ : IsUnit S.scalarOperator) (hC : IsUnit S.scalarGram)
    (hL : IsUnit (S.reducedOperator 0))
    (hQ : ∀ χ, S.scalarMean χ = 0 → S.physicalMean (S.gradient χ) = 0)
    (hπ : ∀ χ, S.scalarMean χ = 0 → (S.hessian - S.currentOperator) (S.gradient χ) = 0)
    (hlap : ∀ χ, S.scalarMean χ = 0 → S.gradientTranspose (S.gradient χ) = S.laplacian χ) :
    S.physicalInverse ∘ₗ S.gradient ∘ₗ S.meanComplement =
      S.gradient ∘ₗ S.scalarInverse ∘ₗ S.meanComplement := by
  refine LinearMap.ext fun f ↦ ?_
  have hχ : S.scalarMean (S.scalarInverse (S.meanComplement f)) = 0 :=
    LinearMap.congr_fun (S.scalarMean_comp_scalarInverse_comp_meanComplement hC) f
  have hΔχ : S.laplacian (S.scalarInverse (S.meanComplement f)) = S.meanComplement f :=
    LinearMap.congr_fun (S.laplacian_comp_scalarInverse_comp_meanComplement hΔ hC) f
  have hRR : S.meanComplement (S.meanComplement f) = S.meanComplement f :=
    LinearMap.congr_fun (S.meanComplement_mul_self hC) f
  have hπχ := hπ _ hχ
  rw [LinearMap.sub_apply, sub_eq_zero] at hπχ
  have hL0 : S.reducedOperator 0 (S.gradient (S.scalarInverse (S.meanComplement f))) =
      S.gradient (S.meanComplement f) := by
    simp only [reducedOperator, S.secondMeanOperator_zero hβ, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, hπχ, sub_self,
      hlap _ hχ, hΔχ, hRR, hQ _ hχ, zero_add, add_zero]
  have hG : S.physicalInverse (S.reducedOperator 0
      (S.gradient (S.scalarInverse (S.meanComplement f)))) =
        S.gradient (S.scalarInverse (S.meanComplement f)) :=
    LinearMap.congr_fun (Ring.inverse_mul_cancel _ hL) _
  rw [hL0] at hG
  simpa only [LinearMap.comp_apply] using hG

/-- RV158-b. Compiled: `𝖦 D 𝖱 = D 𝖦′ 𝖱` and `Q 𝖦 D 𝖱 = 0` on any `BackgroundSystem` with
non-vanishing bond weights, with `Δ'_a`, `Q' 𝖦'² Q'ᵀ` and `𝓛₀` units, under the same three facts
on the kernel of `Q′`; no symmetry of `Δ°` is used. The second is the second form of CMP 99b
(3.124) (PDF p. 420); the print derives it from the first form `R D* G Q* = 0`; here the order
is the reverse, and the first form is the statement
`meanComplement_comp_gradientTranspose_comp_physicalInverse_comp_physicalMeanTranspose` of this
file. Not compiled: the three facts for a concrete system.

Said first: NOT the bound (46) and no witness; the three facts of the print are hypotheses
(`hQ`, `hπ`, `hlap` as in `physicalInverse_comp_gradient_comp_meanComplement`).

**`Q 𝖦 D 𝖱 = 0`**: the second form of CMP 99b (3.124) (PDF p. 420, "RD*GQ* = 0, hence
QGDR = 0"), with no symmetry and no weight condition but `Δ^{(2)}[0] = 0`. -/
theorem physicalMean_comp_physicalInverse_comp_gradient_comp_meanComplement
    (hβ : ∀ b, S.bondWeight b ≠ 0) (hΔ : IsUnit S.scalarOperator) (hC : IsUnit S.scalarGram)
    (hL : IsUnit (S.reducedOperator 0))
    (hQ : ∀ χ, S.scalarMean χ = 0 → S.physicalMean (S.gradient χ) = 0)
    (hπ : ∀ χ, S.scalarMean χ = 0 → (S.hessian - S.currentOperator) (S.gradient χ) = 0)
    (hlap : ∀ χ, S.scalarMean χ = 0 → S.gradientTranspose (S.gradient χ) = S.laplacian χ) :
    S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.gradient ∘ₗ S.meanComplement = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hf := LinearMap.congr_fun
    (S.physicalInverse_comp_gradient_comp_meanComplement hβ hΔ hC hL hQ hπ hlap) f
  simp only [LinearMap.comp_apply] at hf
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hf]
  exact hQ _ (LinearMap.congr_fun (S.scalarMean_comp_scalarInverse_comp_meanComplement hC) f)

/-- RV158-a. Compiled: on any `BackgroundSystem` with no vanishing weight and `Δ°` equal to its own
transpose, with `Δ'_a`, `Q' 𝖦'² Q'ᵀ` and `𝓛₀` units, `𝖱 Dᵀ 𝖧 = 0` follows from three facts on
the kernel of `Q′`: `Q D χ = 0`, `(Δ − Δ′_π) D χ = 0`, `Dᵀ D χ = Δ° χ`; by linear algebra,
where the print uses the Gaussian integrals (3.125). The three facts are CMP 99b (3.115) with
its sentence on `N(Q′)` (PDF pp. 418, 420), the invariance of `⟨A, Δ_π A⟩` under `λ ∈ N(Q′)`
(PDF p. 419) read through (3.120), and `Δ = D*D` ((3.23), PDF p. 394) on `N(Q′)`. Not compiled:
any of the three facts or the symmetry of `Δ°` for a concrete system; the units at a region with
a row; the identity (3.120); that the bilinear transposes are the print's adjoints on Hermitian
fields; that the second fact is necessary; any bound. Where `Q 𝖦 Qᵀ` is not a unit the lift is
`0` and the statement says nothing.

Said first: NOT the bound (46) of CMP 102b and no witness; `InversesDefined` is not shown for
any non-empty concrete system; the three facts of the print are hypotheses (`hQ`: (3.115) on
`N(Q′)`, p. 420 "QA is gauge invariant with respect to gauge transformations satisfying this
condition"; `hπ`: p. 419 "The quadratic form is invariant with respect to gauge transformations
determined by λ ∈ N(Q′)", read for `Δ − Δ′_π` by (3.120); `hlap`: `Dᵀ D = Δ°` on `N(Q′)`, p. 419
"RD*(A − Dλ) = RD*A − RΔλ = RD*A − Δλ"), with `Δ°` symmetric and no weight vanishing. The
transposes are those of the bilinear pairings `½ tr` (the print's adjoints on Hermitian fields).

**The gauge clause of the physical lift**, `𝖱 Dᵀ 𝖧 = 0`: CMP 102b (45) (PDF p. 285,
"L^jηQ_jHB = B on Λ_j, RD*HB = 0", the second clause; the first is
`physicalMean_comp_physicalLift`), from CMP 99b (3.124) (PDF p. 420, "RD*GQ* = 0") and
(3.126) "HB = GQ*(QGQ*)⁻¹B": the transpose of `Q 𝖦 D 𝖱 = 0`, with `𝖱` and `𝖦` symmetric. -/
theorem meanComplement_comp_gradientTranspose_comp_physicalLift
    (hσ : ∀ x, S.siteWeight x ≠ 0) (hβ : ∀ b, S.bondWeight b ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0) (hρ : ∀ c, S.rowWeight c ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian)
    (hΔ : IsUnit S.scalarOperator) (hC : IsUnit S.scalarGram)
    (hL : IsUnit (S.reducedOperator 0))
    (hQ : ∀ χ, S.scalarMean χ = 0 → S.physicalMean (S.gradient χ) = 0)
    (hπ : ∀ χ, S.scalarMean χ = 0 → (S.hessian - S.currentOperator) (S.gradient χ) = 0)
    (hlap : ∀ χ, S.scalarMean χ = 0 → S.gradientTranspose (S.gradient χ) = S.laplacian χ) :
    S.meanComplement ∘ₗ S.gradientTranspose ∘ₗ S.physicalLift = 0 := by
  have h0 := S.physicalMean_comp_physicalInverse_comp_gradient_comp_meanComplement hβ hΔ hC hL
    hQ hπ hlap
  have h1 := congrArg (pairingTranspose S.siteWeight S.rowWeight) h0
  rw [pairingTranspose_zero, pairingTranspose_comp hσ hβ, pairingTranspose_comp hσ hβ,
    pairingTranspose_comp hσ hσ, S.pairingTranspose_meanComplement hσ hτ hsym,
    S.pairingTranspose_physicalInverse hσ hβ hτ hρ hsym] at h1
  refine LinearMap.ext fun r ↦ ?_
  have h2 := LinearMap.congr_fun h1
    (Ring.inverse (S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose) r)
  simpa only [physicalLift, gradientTranspose, physicalMeanTranspose, LinearMap.comp_apply,
    LinearMap.zero_apply] using h2


/-- Said first: NOT the bound (46) and no witness; the three facts of the print are hypotheses
(`hQ`, `hπ`, `hlap` as in `meanComplement_comp_gradientTranspose_comp_physicalLift`), with `Δ°`
symmetric and no weight vanishing.

**The first form of CMP 99b (3.124)**, `𝖱 Dᵀ 𝖦 Qᵀ = 0` (PDF p. 420, "RD*GQ* = 0"): the transpose
of `Q 𝖦 D 𝖱 = 0`, with `𝖱` and `𝖦` symmetric. -/
theorem meanComplement_comp_gradientTranspose_comp_physicalInverse_comp_physicalMeanTranspose
    (hσ : ∀ x, S.siteWeight x ≠ 0) (hβ : ∀ b, S.bondWeight b ≠ 0)
    (hτ : ∀ y, S.topWeight y ≠ 0) (hρ : ∀ c, S.rowWeight c ≠ 0)
    (hsym : pairingTranspose S.siteWeight S.siteWeight S.laplacian = S.laplacian)
    (hΔ : IsUnit S.scalarOperator) (hC : IsUnit S.scalarGram)
    (hL : IsUnit (S.reducedOperator 0))
    (hQ : ∀ χ, S.scalarMean χ = 0 → S.physicalMean (S.gradient χ) = 0)
    (hπ : ∀ χ, S.scalarMean χ = 0 → (S.hessian - S.currentOperator) (S.gradient χ) = 0)
    (hlap : ∀ χ, S.scalarMean χ = 0 → S.gradientTranspose (S.gradient χ) = S.laplacian χ) :
    S.meanComplement ∘ₗ S.gradientTranspose ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose =
      0 := by
  have h0 := S.physicalMean_comp_physicalInverse_comp_gradient_comp_meanComplement hβ hΔ hC hL
    hQ hπ hlap
  have h1 := congrArg (pairingTranspose S.siteWeight S.rowWeight) h0
  rw [pairingTranspose_zero, pairingTranspose_comp hσ hβ, pairingTranspose_comp hσ hβ,
    pairingTranspose_comp hσ hσ, S.pairingTranspose_meanComplement hσ hτ hsym,
    S.pairingTranspose_physicalInverse hσ hβ hτ hρ hsym] at h1
  simpa only [gradientTranspose, physicalMeanTranspose, LinearMap.comp_assoc] using h1

/-- Said first: the identity `Δ(𝐔) − Δ′_π[𝐉] = 𝖲ᵀ Δ(𝐔) 𝖲` is a hypothesis (CMP 99b (3.119) =
(3.120), PDF p. 419); for a concrete system it holds only when the current is the first-order
coefficient of the action at the background, which is not shown here.

**The second fact from the identity (3.119) = (3.120)**: if `Δ − Δ′_π = 𝖲ᵀ Δ 𝖲`, `Δ'_a` is a unit
and `Dᵀ D = Δ°` on `ker Q′`, then `(Δ − Δ′_π) D χ = 0` for every `χ` with `Q′ χ = 0`: there
`𝖵 D χ = 𝖦′ 𝖱 Δ° χ = χ`, so `𝖲 D χ = 0`. -/
theorem hessian_sub_currentOperator_apply_gradient_eq_zero
    (hS : S.hessian - S.currentOperator =
      pairingTranspose S.bondWeight S.bondWeight S.gaugeComplement ∘ₗ S.hessian ∘ₗ
        S.gaugeComplement)
    (hΔ : IsUnit S.scalarOperator)
    (hlap : ∀ χ, S.scalarMean χ = 0 → S.gradientTranspose (S.gradient χ) = S.laplacian χ)
    {χ : σ → tracelessSubmodule n} (hχ : S.scalarMean χ = 0) :
    (S.hessian - S.currentOperator) (S.gradient χ) = 0 := by
  have hV : S.gaugeLift (S.gradient χ) = χ := by
    simp only [gaugeLift, LinearMap.comp_apply, hlap χ hχ,
      S.meanComplement_laplacian_of_scalarMean_eq_zero hΔ hχ,
      S.scalarInverse_laplacian_of_scalarMean_eq_zero hΔ hχ]
  have hSD : S.gaugeComplement (S.gradient χ) = 0 := by
    simp only [gaugeComplement, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
      hV, sub_self]
  rw [hS, LinearMap.comp_apply, LinearMap.comp_apply, hSD, map_zero, map_zero]

end BackgroundSystem

end LatticeGauge.LargeField

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- RV158-c. Compiled: at a level `i ≤ K`, for a contour choice and a background at which the
one-step coordinates of the averaged fields are differentiable, a Hermitian gauge function `ω`
whose average `Q′_i(U) ω` vanishes at EVERY site of level `i` has `Q^B_i(U) D(U) ω = 0`; a
corollary of the covariance `Q^B_i D = D̄ Q′_i`. The hypothesis is stronger than the print's
`λ ∈ N(Q′)` (CMP 99b PDF pp. 418, 420), which asks `Q′_j λ = 0` at the sites of `Λ_j` only; at
the finest level it forces `ω = 0`. Not compiled: the statement for the rows of a
`BackgroundSystem` (it needs the average at the two end points of a row only), nor for the
complex-linear operators.

Said first: the carrier's tower operators on Hermitian fields (the block-sum average `Q^B_i`
and the average of gauge functions `Q′_i`, a READING of the print's `Q_j`, `Q′_j`), not the
operators of a `BackgroundSystem`; level by level.

**The kernel form of CMP 99b (3.115)** (PDF p. 420: "They imply that QA is gauge invariant with
respect to gauge transformations satisfying this condition", the condition `Q′λ = 0`): at every
level `i ≤ K`, a gauge direction `D(U) ω` with `Q′_i(U) ω = 0` is annihilated by `Q^B_i(U)`;
from (L2) `towerBlockSumAverage_gaugeDirection`. -/
theorem towerBlockSumAverage_gaugeDirection_eq_zero (hF : IsContourChoice F)
    (hV : ∀ i < K,
      DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    {i : ℕ} (hi : i ≤ K) {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hω : towerGaugeAverage F U i ω = 0) :
    towerBlockSumAverage F U i (gaugeDirection (Pi.single · 1) U ω) = 0 := by
  rw [towerBlockSumAverage_gaugeDirection (U := U) hF hV hi ω, hω, map_zero]

end LatticeGauge
