/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FluctuationForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The colour conjugation of the field spaces and of the background system

`YM3/YM3_main.tex` @5d883a6, Proposition II-147-20 (L43800–43803, "its terms are gauge invariant";
L43871–43873, "each operation preserves … gauge invariance"). A unitary gauge acts on every field
space of a step pointwise by the adjoint action `Ad(g(a)) X = g(a) X g(a)⁻¹` (`tracelessConj`).
This file proves that the pairings `(·, ·)_w = ∑ w ½ tr` (L17926–17928) are invariant, hence that
transposes, symmetric operators and native inverses are conjugated, and that every operation of
the constrained background system (L25769–25826) and the fluctuation part `Δ_k` (eq:cv-form,
L31387–31393) is conjugated when its data are.

* `colourConj n g`: `(Ad(g) f)(a) = Ad(g(a)) f(a)` on `α → 𝔰𝔩(n, ℂ)`, `g` unitary-valued, with
  inverse `colourConj n (star g)` (`colourConjUnits`);
* `weightedPairing_colourConj`, `pairingTranspose_colourConj`, `pairingOperator_colourConj`,
  `ringInverse_colourConj`: the pairings are invariant; `Tᵀ`, the symmetric operator of a form
  and the native inverse `Ring.inverse` are conjugated;
* `BackgroundSystem.colourTransform`: the system with every operator conjugated (weights,
  coefficients and scales unchanged), and its operations: `𝖦′`, `𝖢′`, `𝖯`, `𝖱`, `𝖵`, `𝖲`,
  `Δ′_π[𝐉]`, `𝓛_j`, `𝖦`, `𝖧`, `𝗃_*`, `𝖦₁`, `𝖧₁`, `𝗃_{1*}` are conjugated, and the domain
  `InversesDefined` is invariant;
* `fluctuationCorrection_colourTransform`: `Δ_k` is conjugated when `S`, `𝖩` and `𝖣^{(2)}` are.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Colour

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*}

variable (n) in
/-- **The colour conjugation of a field** `(Ad(g) f)(a) = g(a) f(a) g(a)⁻¹` on the
`𝔰𝔩(n, ℂ)`-valued fields of `α`, by a unitary-valued family `g` (the action of a gauge on a field
space, L37132–37136). -/
noncomputable def colourConj (g : α → unitary (Matrix n n ℂ)) :
    Module.End ℂ (α → tracelessSubmodule n) :=
  LinearMap.pi fun a ↦ tracelessConj n (g a : Matrix n n ℂ) ∘ₗ LinearMap.proj a

@[simp]
theorem colourConj_apply (g : α → unitary (Matrix n n ℂ)) (f : α → tracelessSubmodule n)
    (a : α) : colourConj n g f a = tracelessConj n (g a : Matrix n n ℂ) (f a) :=
  rfl

/-- `Ad(g⋆) Ad(g) = 1`. -/
theorem colourConj_star_mul (g : α → unitary (Matrix n n ℂ)) :
    colourConj n (star g) * colourConj n g = 1 :=
  LinearMap.ext fun f ↦ funext fun a ↦ tracelessConj_star_tracelessConj (g a) (f a)

/-- `Ad(g) Ad(g⋆) = 1`. -/
theorem colourConj_mul_star (g : α → unitary (Matrix n n ℂ)) :
    colourConj n g * colourConj n (star g) = 1 :=
  LinearMap.ext fun f ↦ funext fun a ↦ tracelessConj_tracelessConj_star (g a) (f a)

variable (n) in
/-- **The colour conjugation as a unit** of the endomorphisms, with inverse `Ad(g⋆)`. -/
noncomputable def colourConjUnits (g : α → unitary (Matrix n n ℂ)) :
    (Module.End ℂ (α → tracelessSubmodule n))ˣ :=
  ⟨colourConj n g, colourConj n (star g), colourConj_mul_star g, colourConj_star_mul g⟩

/-- `Ad(g⋆) (Ad(g) f) = f`. -/
@[simp]
theorem colourConj_star_colourConj (g : α → unitary (Matrix n n ℂ))
    (f : α → tracelessSubmodule n) : colourConj n (star g) (colourConj n g f) = f :=
  LinearMap.congr_fun (colourConj_star_mul g) f

/-- `Ad(g) (Ad(g⋆) f) = f`. -/
@[simp]
theorem colourConj_colourConj_star (g : α → unitary (Matrix n n ℂ))
    (f : α → tracelessSubmodule n) : colourConj n g (colourConj n (star g) f) = f :=
  LinearMap.congr_fun (colourConj_mul_star g) f

/-- **The colour pairing is invariant under the adjoint action of a unit**:
`½ tr (Ad(g) X Ad(g) Y) = ½ tr (X Y)`. -/
theorem colourPairing_tracelessConj_units (g : (Matrix n n ℂ)ˣ) (X Y : tracelessSubmodule n) :
    colourPairing n (tracelessConj n (g : Matrix n n ℂ) X : Matrix n n ℂ)
      (tracelessConj n (g : Matrix n n ℂ) Y : Matrix n n ℂ) =
      colourPairing n (X : Matrix n n ℂ) (Y : Matrix n n ℂ) := by
  rw [colourPairing_apply, colourPairing_apply, coe_tracelessConj_apply, coe_tracelessConj_apply,
    Ring.inverse_unit]
  congr 1
  have e : (g : Matrix n n ℂ) * ((X : Matrix n n ℂ) * ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) *
      ((g : Matrix n n ℂ) * ((Y : Matrix n n ℂ) * ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) =
      (g : Matrix n n ℂ) * ((X : Matrix n n ℂ) * (Y : Matrix n n ℂ)) *
        ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [e, Matrix.trace_units_conj]

/-- **The colour pairing is invariant under the adjoint action of a unitary.** -/
theorem colourPairing_tracelessConj (u : unitary (Matrix n n ℂ)) (X Y : tracelessSubmodule n) :
    colourPairing n (tracelessConj n (u : Matrix n n ℂ) X : Matrix n n ℂ)
      (tracelessConj n (u : Matrix n n ℂ) Y : Matrix n n ℂ) =
      colourPairing n (X : Matrix n n ℂ) (Y : Matrix n n ℂ) :=
  colourPairing_tracelessConj_units (Unitary.toUnits u) X Y

variable [Fintype α] [Fintype β]

/-- **The weighted pairings are invariant**: `(Ad(g) f, Ad(g) f')_w = (f, f')_w`. -/
theorem weightedPairing_colourConj (w : α → ℝ) (g : α → unitary (Matrix n n ℂ))
    (f f' : α → tracelessSubmodule n) :
    weightedPairing w (colourConj n g f) (colourConj n g f') = weightedPairing w f f' := by
  simp only [weightedPairing_eq_sum_colourPairing, colourConj_apply, colourPairing_tracelessConj]

/-- The representative for the unweighted pairing of a functional precomposed with `Ad(g⋆)` is the
conjugate of the representative. -/
theorem toDual_symm_comp_colourConj (g : α → unitary (Matrix n n ℂ))
    (φ : Module.Dual ℂ (α → tracelessSubmodule n)) :
    ((weightedPairing fun _ : α ↦ (1 : ℝ)).toDual nondegenerate_weightedPairing_one).symm
        (φ ∘ₗ colourConj n (star g)) =
      colourConj n g (((weightedPairing fun _ : α ↦ (1 : ℝ)).toDual
        nondegenerate_weightedPairing_one).symm φ) := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.BilinForm.toDual_def, ← weightedPairing_colourConj _ (star g),
    colourConj_star_colourConj, LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

omit [Fintype α] [Fintype β] in
/-- The scalar weights commute with the colour conjugation. -/
theorem weightMul_colourConj (c : α → ℂ) (g : α → unitary (Matrix n n ℂ))
    (f : α → tracelessSubmodule n) :
    weightMul n c (colourConj n g f) = colourConj n g (weightMul n c f) :=
  funext fun a ↦ ((tracelessConj n (g a : Matrix n n ℂ)).map_smul (c a) (f a)).symm

/-- **The transpose of a conjugated map is conjugated**:
`(Ad(g_β) T Ad(g_α)⁻¹)ᵀ = Ad(g_α) Tᵀ Ad(g_β)⁻¹` for the weighted pairings (`Ad` invariance of
`(·, ·)_w`, L17926–17928). -/
theorem pairingTranspose_colourConj (wα : α → ℝ) (wβ : β → ℝ) (gα : α → unitary (Matrix n n ℂ))
    (gβ : β → unitary (Matrix n n ℂ))
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wα wβ (colourConj n gβ ∘ₗ T ∘ₗ colourConj n (star gα)) =
      colourConj n gα ∘ₗ pairingTranspose wα wβ T ∘ₗ colourConj n (star gβ) := by
  refine LinearMap.ext fun g ↦ ?_
  have hφ : ((weightedPairing wβ).compl₁₂ (colourConj n gβ ∘ₗ T ∘ₗ colourConj n (star gα))
      LinearMap.id).flip g =
      ((weightedPairing wβ).compl₁₂ T LinearMap.id).flip (colourConj n (star gβ) g) ∘ₗ
        colourConj n (star gα) := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [← weightedPairing_colourConj wβ (star gβ), colourConj_star_colourConj]
  simp only [pairingTranspose, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hφ, toDual_symm_comp_colourConj, weightMul_colourConj]

/-- **The symmetric operator of a conjugated form is conjugated**: the operator of
`B(Ad(g)⁻¹ ·, Ad(g)⁻¹ ·)` is `Ad(g) T_B Ad(g)⁻¹` (L19294–19306). -/
theorem pairingOperator_colourConj (w : α → ℝ) (g : α → unitary (Matrix n n ℂ))
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) :
    pairingOperator w (B.compl₁₂ (colourConj n (star g)) (colourConj n (star g))) =
      colourConj n g ∘ₗ pairingOperator w B ∘ₗ colourConj n (star g) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [pairingOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← weightMul_colourConj, ← toDual_symm_comp_colourConj]
  congr 2

omit [Fintype α] [Fintype β] in
/-- **The native inverse of a conjugated endomorphism is conjugated**:
`(Ad(g) T Ad(g)⁻¹)⁻¹ʳ = Ad(g) T⁻¹ʳ Ad(g)⁻¹` (`Ring.inverse_units_conj`). -/
theorem ringInverse_colourConj (g : α → unitary (Matrix n n ℂ))
    (T : Module.End ℂ (α → tracelessSubmodule n)) :
    Ring.inverse (colourConj n g ∘ₗ T ∘ₗ colourConj n (star g)) =
      colourConj n g ∘ₗ Ring.inverse T ∘ₗ colourConj n (star g) := by
  have h := Ring.inverse_units_conj (colourConjUnits n g) T
  simp only [colourConjUnits, Units.inv_mk] at h
  exact h

omit [Fintype α] [Fintype β] in
/-- **The invertibility of a conjugated endomorphism** is that of the endomorphism. -/
theorem isUnit_colourConj_iff (g : α → unitary (Matrix n n ℂ))
    (T : Module.End ℂ (α → tracelessSubmodule n)) :
    IsUnit (colourConj n g ∘ₗ T ∘ₗ colourConj n (star g)) ↔ IsUnit T := by
  have e : colourConj n g ∘ₗ T ∘ₗ colourConj n (star g) =
      ((colourConjUnits n g : Module.End ℂ (α → tracelessSubmodule n)) * T) *
        (((colourConjUnits n g)⁻¹ : (Module.End ℂ (α → tracelessSubmodule n))ˣ) :
          Module.End ℂ (α → tracelessSubmodule n)) := rfl
  rw [e, Units.isUnit_mul_units, Units.isUnit_units_mul]

end Colour

/-- **Witness: the trivial colour conjugation is the identity.** -/
@[simp]
theorem colourConj_one {n α : Type*} [Fintype n] [DecidableEq n] :
    colourConj n (1 : α → unitary (Matrix n n ℂ)) = 1 :=
  LinearMap.ext fun f ↦ funext fun a ↦ Subtype.ext (by simp [coe_tracelessConj_apply])

/-! ### The colour transform of a background system -/

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ]

/-- **The colour transform of a background system** by unitary families on its sites, inner bonds,
tops and rows (the action of a gauge on its four field spaces, L37132–37136): every operator is
conjugated (`Δ° ↦ Ad(g_σ) Δ° Ad(g_σ)⁻¹`, `D ↦ Ad(g_β) D Ad(g_σ)⁻¹`, `Q′ ↦ Ad(g_τ) Q′ Ad(g_σ)⁻¹`,
`Q ↦ Ad(g_ρ) Q Ad(g_β)⁻¹`), the forms are precomposed with `Ad⁻¹` and the quadratic mean term
postcomposed with `Ad(g_ρ)`, the current is conjugated; the weights, the coefficients `𝖺′` and
the row scales `𝗆` are unchanged. -/
noncomputable def colourTransform (S : BackgroundSystem n σ β τ ρ)
    (gσ : σ → unitary (Matrix n n ℂ)) (gβ : β → unitary (Matrix n n ℂ))
    (gτ : τ → unitary (Matrix n n ℂ)) (gρ : ρ → unitary (Matrix n n ℂ)) :
    BackgroundSystem n σ β τ ρ where
  siteWeight := S.siteWeight
  bondWeight := S.bondWeight
  topWeight := S.topWeight
  rowWeight := S.rowWeight
  laplacian := colourConj n gσ ∘ₗ S.laplacian ∘ₗ colourConj n (star gσ)
  gradient := colourConj n gβ ∘ₗ S.gradient ∘ₗ colourConj n (star gσ)
  scalarMean := colourConj n gτ ∘ₗ S.scalarMean ∘ₗ colourConj n (star gσ)
  topCoefficient := S.topCoefficient
  physicalMean := colourConj n gρ ∘ₗ S.physicalMean ∘ₗ colourConj n (star gβ)
  rowScale := S.rowScale
  actionForm := S.actionForm.compl₁₂ (colourConj n (star gβ)) (colourConj n (star gβ))
  meanSecond := (S.meanSecond.compl₁₂ (colourConj n (star gβ)) (colourConj n (star gβ))).compr₂
    (colourConj n gρ)
  currentBondForm :=
    S.currentBondForm.compl₁₂ (colourConj n (star gβ)) (colourConj n (star gσ))
  currentSiteForm :=
    S.currentSiteForm.compl₁₂ (colourConj n (star gσ)) (colourConj n (star gσ))
  current := colourConj n gβ S.current

variable (S : BackgroundSystem n σ β τ ρ) (gσ : σ → unitary (Matrix n n ℂ))
  (gβ : β → unitary (Matrix n n ℂ)) (gτ : τ → unitary (Matrix n n ℂ))
  (gρ : ρ → unitary (Matrix n n ℂ))

omit [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ] in
/-- **Witness: the trivial colour transform is the identity.** -/
@[simp]
theorem colourTransform_one : S.colourTransform 1 1 1 1 = S := by
  cases S
  simp only [colourTransform, star_one, colourConj_one, Module.End.one_eq_id, LinearMap.id_comp,
    LinearMap.comp_id, LinearMap.compl₁₂_id_id, LinearMap.compr₂_id, LinearMap.id_apply]

omit [Fintype τ] [Fintype ρ] in
theorem gradientTranspose_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).gradientTranspose =
      colourConj n gσ ∘ₗ S.gradientTranspose ∘ₗ colourConj n (star gβ) :=
  pairingTranspose_colourConj _ _ gσ gβ S.gradient

omit [Fintype β] [Fintype ρ] in
theorem scalarMeanTranspose_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).scalarMeanTranspose =
      colourConj n gσ ∘ₗ S.scalarMeanTranspose ∘ₗ colourConj n (star gτ) :=
  pairingTranspose_colourConj _ _ gσ gτ S.scalarMean

omit [Fintype σ] [Fintype τ] in
theorem physicalMeanTranspose_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).physicalMeanTranspose =
      colourConj n gβ ∘ₗ S.physicalMeanTranspose ∘ₗ colourConj n (star gρ) :=
  pairingTranspose_colourConj _ _ gβ gρ S.physicalMean

omit [Fintype β] [Fintype ρ] in
/-- `Δ′_a` is conjugated. -/
theorem scalarOperator_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).scalarOperator =
      colourConj n gσ ∘ₗ S.scalarOperator ∘ₗ colourConj n (star gσ) := by
  rw [scalarOperator, scalarOperator, scalarMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.add_apply, LinearMap.comp_apply, weightMul_colourConj,
    colourConj_star_colourConj, map_add]

omit [Fintype β] [Fintype ρ] in
/-- `𝖦′` is conjugated. -/
theorem scalarInverse_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).scalarInverse =
      colourConj n gσ ∘ₗ S.scalarInverse ∘ₗ colourConj n (star gσ) := by
  rw [scalarInverse, scalarOperator_colourTransform, ringInverse_colourConj]
  rfl

omit [Fintype β] [Fintype ρ] in
/-- `Q′ 𝖦′² Q′ᵀ` is conjugated. -/
theorem scalarGram_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).scalarGram =
      colourConj n gτ ∘ₗ S.scalarGram ∘ₗ colourConj n (star gτ) := by
  rw [scalarGram, scalarGram, scalarInverse_colourTransform,
    scalarMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.comp_apply, colourConj_star_colourConj]

omit [Fintype β] [Fintype ρ] in
/-- `𝖢′` is conjugated. -/
theorem scalarSchur_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).scalarSchur =
      colourConj n gτ ∘ₗ S.scalarSchur ∘ₗ colourConj n (star gτ) := by
  rw [scalarSchur, scalarGram_colourTransform, ringInverse_colourConj]
  rfl

omit [Fintype β] [Fintype ρ] in
/-- `𝖯` is conjugated. -/
theorem meanProjection_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).meanProjection =
      colourConj n gσ ∘ₗ S.meanProjection ∘ₗ colourConj n (star gσ) := by
  rw [meanProjection, meanProjection, scalarInverse_colourTransform,
    scalarMeanTranspose_colourTransform, scalarSchur_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.comp_apply, colourConj_star_colourConj]

omit [Fintype β] [Fintype ρ] in
/-- `𝖱 = I - 𝖯` is conjugated. -/
theorem meanComplement_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).meanComplement =
      colourConj n gσ ∘ₗ S.meanComplement ∘ₗ colourConj n (star gσ) := by
  rw [meanComplement, meanComplement, meanProjection_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply, map_sub,
    colourConj_colourConj_star]

omit [Fintype ρ] in
/-- `𝖵 = 𝖦′ 𝖱 Dᵀ` is conjugated. -/
theorem gaugeLift_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).gaugeLift =
      colourConj n gσ ∘ₗ S.gaugeLift ∘ₗ colourConj n (star gβ) := by
  rw [gaugeLift, gaugeLift, scalarInverse_colourTransform, meanComplement_colourTransform,
    gradientTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, colourConj_star_colourConj]

omit [Fintype ρ] in
/-- `𝖲 = I - D 𝖵` is conjugated. -/
theorem gaugeComplement_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).gaugeComplement =
      colourConj n gβ ∘ₗ S.gaugeComplement ∘ₗ colourConj n (star gβ) := by
  rw [gaugeComplement, gaugeComplement, gaugeLift_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply,
    map_sub, colourConj_colourConj_star, colourConj_star_colourConj]

omit [Fintype ρ] in
/-- `Δ′_π[𝐉]` is conjugated. -/
theorem currentOperator_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).currentOperator =
      colourConj n gβ ∘ₗ S.currentOperator ∘ₗ colourConj n (star gβ) := by
  rw [currentOperator, currentOperator, gaugeLift_colourTransform, ← pairingOperator_colourConj]
  congr 1
  refine LinearMap.ext₂ fun f f' ↦ ?_
  simp only [colourTransform, LinearMap.add_apply, LinearMap.compl₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, colourConj_star_colourConj]

omit [Fintype ρ] [Fintype σ] [Fintype τ] in
/-- `Δ(𝐔)` is conjugated. -/
theorem hessian_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).hessian =
      colourConj n gβ ∘ₗ S.hessian ∘ₗ colourConj n (star gβ) :=
  pairingOperator_colourConj _ gβ S.actionForm

omit [Fintype σ] [Fintype τ] in
/-- `Δ^{(2)}[j]` at the conjugated row field is conjugated. -/
theorem secondMeanOperator_colourTransform (j : ρ → tracelessSubmodule n) :
    (S.colourTransform gσ gβ gτ gρ).secondMeanOperator (colourConj n gρ j) =
      colourConj n gβ ∘ₗ S.secondMeanOperator j ∘ₗ colourConj n (star gβ) := by
  rw [secondMeanOperator, secondMeanOperator, ← pairingOperator_colourConj]
  congr 1
  refine LinearMap.ext₂ fun f f' ↦ ?_
  simp only [colourTransform, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.BilinForm.flip_apply, weightedPairing_colourConj]

/-- **The reduced operator `𝓛_j` at the conjugated row field is conjugated**
(eq:bg-reduced-operator, L25804–25808). -/
theorem reducedOperator_colourTransform (j : ρ → tracelessSubmodule n) :
    (S.colourTransform gσ gβ gτ gρ).reducedOperator (colourConj n gρ j) =
      colourConj n gβ ∘ₗ S.reducedOperator j ∘ₗ colourConj n (star gβ) := by
  rw [reducedOperator, reducedOperator, hessian_colourTransform, currentOperator_colourTransform,
    gaugeComplement_colourTransform, secondMeanOperator_colourTransform,
    pairingTranspose_colourConj, meanComplement_colourTransform,
    gradientTranspose_colourTransform, physicalMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    colourConj_star_colourConj, weightMul_colourConj, map_add, map_sub]

/-- `𝖦 = 𝓛_0⁻¹` is conjugated. -/
theorem physicalInverse_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).physicalInverse =
      colourConj n gβ ∘ₗ S.physicalInverse ∘ₗ colourConj n (star gβ) := by
  have hz := S.reducedOperator_colourTransform gσ gβ gτ gρ 0
  rw [map_zero] at hz
  rw [physicalInverse, hz, ringInverse_colourConj]
  rfl

omit [Fintype σ] [Fintype τ] in
/-- `Q 𝖦_• Qᵀ` is conjugated when `𝖦_•` is. -/
theorem physicalMean_comp_comp_transpose_colourTransform
    (G : Module.End ℂ (β → tracelessSubmodule n)) :
    (S.colourTransform gσ gβ gτ gρ).physicalMean ∘ₗ
        (colourConj n gβ ∘ₗ G ∘ₗ colourConj n (star gβ)) ∘ₗ
          (S.colourTransform gσ gβ gτ gρ).physicalMeanTranspose =
      colourConj n gρ ∘ₗ (S.physicalMean ∘ₗ G ∘ₗ S.physicalMeanTranspose) ∘ₗ
        colourConj n (star gρ) := by
  rw [physicalMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [colourTransform, LinearMap.comp_apply, colourConj_star_colourConj]

/-- `𝖧 = 𝖦 Qᵀ (Q 𝖦 Qᵀ)⁻¹` is conjugated. -/
theorem physicalLift_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).physicalLift =
      colourConj n gβ ∘ₗ S.physicalLift ∘ₗ colourConj n (star gρ) := by
  rw [physicalLift, physicalLift, physicalInverse_colourTransform,
    physicalMean_comp_comp_transpose_colourTransform, ringInverse_colourConj,
    physicalMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, colourConj_star_colourConj]

/-- `𝗃_* = 𝖧ᵀ 𝐉` is conjugated. -/
theorem rowCurrent_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).rowCurrent = colourConj n gρ S.rowCurrent := by
  rw [rowCurrent, rowCurrent, physicalLift_colourTransform, pairingTranspose_colourConj]
  simp only [colourTransform, LinearMap.comp_apply, colourConj_star_colourConj]

/-- `𝖦₁ = 𝓛_{𝗃_*}⁻¹` is conjugated. -/
theorem physicalInverseOne_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).physicalInverseOne =
      colourConj n gβ ∘ₗ S.physicalInverseOne ∘ₗ colourConj n (star gβ) := by
  rw [physicalInverseOne, rowCurrent_colourTransform, reducedOperator_colourTransform,
    ringInverse_colourConj]
  rfl

/-- `𝖧₁ = 𝖦₁ Qᵀ (Q 𝖦₁ Qᵀ)⁻¹` is conjugated. -/
theorem physicalLiftOne_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).physicalLiftOne =
      colourConj n gβ ∘ₗ S.physicalLiftOne ∘ₗ colourConj n (star gρ) := by
  rw [physicalLiftOne, physicalLiftOne, physicalInverseOne_colourTransform,
    physicalMean_comp_comp_transpose_colourTransform, ringInverse_colourConj,
    physicalMeanTranspose_colourTransform]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, colourConj_star_colourConj]

/-- `𝗃_{1*} = 𝖧₁ᵀ 𝐉` is conjugated. -/
theorem rowCurrentOne_colourTransform :
    (S.colourTransform gσ gβ gτ gρ).rowCurrentOne = colourConj n gρ S.rowCurrentOne := by
  rw [rowCurrentOne, rowCurrentOne, physicalLiftOne_colourTransform, pairingTranspose_colourConj]
  simp only [colourTransform, LinearMap.comp_apply, colourConj_star_colourConj]

/-- **The domain of the background inverses is invariant** (L25779–25780, L25822–25825). -/
theorem inversesDefined_colourTransform_iff :
    (S.colourTransform gσ gβ gτ gρ).InversesDefined ↔ S.InversesDefined := by
  have hz := S.reducedOperator_colourTransform gσ gβ gτ gρ 0
  rw [map_zero] at hz
  rw [InversesDefined, InversesDefined, scalarOperator_colourTransform,
    scalarGram_colourTransform, hz, physicalInverse_colourTransform,
    physicalMean_comp_comp_transpose_colourTransform, rowCurrent_colourTransform,
    reducedOperator_colourTransform, physicalInverseOne_colourTransform,
    physicalMean_comp_comp_transpose_colourTransform]
  simp only [isUnit_colourConj_iff]

end BackgroundSystem

/-! ### The fluctuation part -/

section Fluctuation

variable {n σ β τ ρ χ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] [Fintype χ]

omit [Fintype β] [Fintype σ] [Fintype τ] in
/-- **`𝖤^{(2)}[j₁]` is conjugated** (L31382–31385) when the system, the extension `𝖩` and the
second-order correction `𝖣^{(2)}` are, at the conjugated row field. -/
theorem secondMeanCorrection_colourTransform (S : BackgroundSystem n σ β τ ρ)
    (gσ : σ → unitary (Matrix n n ℂ)) (gβ : β → unitary (Matrix n n ℂ))
    (gτ : τ → unitary (Matrix n n ℂ)) (gρ : ρ → unitary (Matrix n n ℂ))
    (gχ : χ → unitary (Matrix n n ℂ))
    (J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n)
    (D2 : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n) (j : ρ → tracelessSubmodule n) :
    secondMeanCorrection (S.colourTransform gσ gβ gτ gρ)
        (colourConj n gρ ∘ₗ J ∘ₗ colourConj n (star gχ))
        ((D2.compl₁₂ (colourConj n (star gχ)) (colourConj n (star gχ))).compr₂
          (colourConj n gχ)) (colourConj n gρ j) =
      colourConj n gχ ∘ₗ secondMeanCorrection S J D2 j ∘ₗ colourConj n (star gχ) := by
  rw [secondMeanCorrection, secondMeanCorrection, ← pairingOperator_colourConj]
  congr 1
  refine LinearMap.ext₂ fun f f' ↦ ?_
  simp only [BackgroundSystem.colourTransform, LinearMap.smul_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.BilinForm.flip_apply,
    colourConj_star_colourConj, weightedPairing_colourConj]

/-- **The fluctuation part `Δ_k` is conjugated** (eq:cv-form, L31387–31393) when the background
system, the extension `𝖩` of the bond fields to its rows and the second-order correction
`𝖣^{(2)}` are: `Δ_k(S^g, Ad 𝖩 Ad⁻¹, Ad 𝖣^{(2)}(Ad⁻¹ ·, Ad⁻¹ ·)) = Ad(g_χ) Δ_k Ad(g_χ)⁻¹`. -/
theorem fluctuationCorrection_colourTransform (S : BackgroundSystem n σ β τ ρ)
    (gσ : σ → unitary (Matrix n n ℂ)) (gβ : β → unitary (Matrix n n ℂ))
    (gτ : τ → unitary (Matrix n n ℂ)) (gρ : ρ → unitary (Matrix n n ℂ))
    (gχ : χ → unitary (Matrix n n ℂ))
    (J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n)
    (D2 : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n) :
    fluctuationCorrection (S.colourTransform gσ gβ gτ gρ)
        (colourConj n gρ ∘ₗ J ∘ₗ colourConj n (star gχ))
        ((D2.compl₁₂ (colourConj n (star gχ)) (colourConj n (star gχ))).compr₂
          (colourConj n gχ)) =
      colourConj n gχ ∘ₗ fluctuationCorrection S J D2 ∘ₗ colourConj n (star gχ) := by
  rw [fluctuationCorrection, fluctuationCorrection,
    BackgroundSystem.physicalInverseOne_colourTransform,
    BackgroundSystem.physicalMean_comp_comp_transpose_colourTransform, ringInverse_colourConj,
    BackgroundSystem.rowCurrentOne_colourTransform, secondMeanCorrection_colourTransform,
    pairingTranspose_colourConj]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply, map_sub,
    colourConj_star_colourConj, colourConj_colourConj_star]
  rfl

end Fluctuation

end LatticeGauge.LargeField
