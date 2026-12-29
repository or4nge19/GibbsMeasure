/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Weighted bilinear transposes and the background inverses

`YM3/YM3_main.tex` @5d883a6 (YM3). The field spaces of the constrained background system are
`𝔤ᶜ`-valued functions on finite index sets (sites, inner bonds, tops, rows), `𝔤ᶜ = 𝔰𝔩(n, ℂ)`
the traceless complex matrices, with the complex **bilinear** pairings "the sums of `½ tr(XY)`
with weights `ξ³, ξ³, ξ_y³, ξ_c³`" (L17921–17928); "all transposes `Tᵀ` below use these
pairings". Symmetric operators are "defined by their quadratic forms ... Polarization and the
nondegenerate bilinear pairings give unique symmetric operators" (L19294–19306).

* `weightedPairing w`: `(f, g)_w = ∑_a w(a) ½ tr(f(a) g(a))`, a bilinear form;
  `nondegenerate_weightedPairing`: nondegenerate when no weight vanishes;
* `weightMul c`: the multiplication of a field by a scalar function (the weights `𝖺'`, `𝗆⁻²`);
* `pairingTranspose wα wβ T`: the bilinear weighted transpose `Tᵀ`,
  `weightedPairing_pairingTranspose`: `(f, Tᵀ g)_{wα} = (T f, g)_{wβ}`;
* `pairingOperator w B`: the symmetric operator of the bilinear form `B` (the polarisation of its
  quadratic form), `weightedPairing_pairingOperator`: `(f, T g)_w = ½ (B(f, g) + B(g, f))`.

**The background system** (L25769–25826, `sec:background-inverses`; rs113 (3.1)).
`BackgroundSystem` is the product of the operator data of the system — weights, the Dirichlet
Laplacian `Δ°`, the covariant gradient `D`, the ordered scalar mean `Q'`, its coefficients `𝖺'`,
the physical average `Q`, the row scale `𝗆`, the action Hessian form, the second derivative of the
physical constraint, the two parts of the current form `𝔮_𝐉` and the current `𝐉` — and no claim
about them. Its operations are the sequential formulas of the source, with the native inverse
`Ring.inverse` (a true inverse exactly on `IsUnit`; `0` otherwise):

* `scalarOperator` `Δ'_a = Δ° + Q'ᵀ 𝖺' Q'` (L19312), `scalarInverse` `𝖦' = (Δ'_a)⁻¹`,
  `scalarSchur` `𝖢' = (Q' 𝖦'² Q'ᵀ)⁻¹`, `meanProjection` `𝖯 = 𝖦' Q'ᵀ 𝖢' Q' 𝖦'`,
  `meanComplement` `𝖱 = I - 𝖯`, `gaugeLift` `𝖵 = 𝖦' 𝖱 Dᵀ`, `gaugeComplement` `𝖲 = I - D 𝖵`
  (eq:bg-projection-operators, L25781–25789);
* `currentOperator` `Δ'_π[𝐉]` (eq:bg-current-form, L25792–25801), `hessian` `Δ(𝐔)` and
  `secondMeanOperator j` `Δ^{(2)}[j]` (eq:small-system-quadratic-operators, L19294–19300);
* `reducedOperator j` `𝓛_j = Δ(𝐔) - Δ'_π[𝐉] - 𝖲ᵀ Δ^{(2)}[j] 𝖲 + D 𝖱 Dᵀ + Qᵀ 𝗆⁻² Q`
  (eq:bg-reduced-operator, L25804–25808);
* `physicalInverse` `𝖦 = 𝓛_0⁻¹`, `physicalLift` `𝖧 = 𝖦 Qᵀ (Q 𝖦 Qᵀ)⁻¹`, `rowCurrent`
  `𝗃_* = 𝖧ᵀ 𝐉`, `physicalInverseOne` `𝖦₁ = 𝓛_{𝗃_*}⁻¹`, `physicalLiftOne` `𝖧₁`, `rowCurrentOne`
  `𝗃_{1*} = 𝖧₁ᵀ 𝐉` (eq:bg-physical-inverses, L25812–25821);
* `InversesDefined`: every inverse of the sequence is taken at a unit (the source's "whenever
  the indicated inverses exist").

Proved: the scalar identities of YM3 L27833–27846 (`meanProjection_mul_self` `𝖯² = 𝖯`,
`meanComplement_mul_self` `𝖱² = 𝖱`, `scalarMean_comp_scalarInverse_comp_meanComplement`
`Q' 𝖦' 𝖱 = 0`, on `ker Q'`: `Δ'_a χ = Δ° χ`, `𝖦' Δ° χ = χ`, `𝖱 Δ° χ = Δ° χ`, and
`laplacian_comp_scalarInverse_comp_meanComplement` `Δ° 𝖦' 𝖱 = 𝖱`), `scalarMean_comp_gaugeLift`
(`Q' 𝖵 = 0`), `physicalMean_comp_physicalLift`,
`physicalMean_comp_physicalLiftOne` (`Q 𝖧 = I`, `Q 𝖧₁ = I`), and the witness
`inversesDefined_of_isEmpty`. The concrete system of a region sequence and a complex
configuration is built in `LargeField/BackgroundSystem`. NOT here: Proposition I-84-25 (existence
of the inverses with their bounds), owed (lgt Divergences YM3-BG-OPERATORS).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Pairing

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*} [Fintype α] [Fintype β]

/-- **The weighted colour pairing** `(f, g)_w = ∑_a w(a) ½ tr(f(a) g(a))` of `𝔰𝔩(n, ℂ)`-valued
fields on a finite set (YM3 L17926–17928: "the sums of `½ tr(XY)` with weights ...; they are
complex bilinear"). -/
noncomputable def weightedPairing (w : α → ℝ) :
    LinearMap.BilinForm ℂ (α → tracelessSubmodule n) :=
  ∑ a, ((w a : ℂ) / 2) • ((LinearMap.mul ℂ (Matrix n n ℂ)).compr₂
    (Matrix.traceLinearMap n ℂ ℂ)).compl₁₂ ((tracelessSubmodule n).subtype ∘ₗ LinearMap.proj a)
      ((tracelessSubmodule n).subtype ∘ₗ LinearMap.proj a)

theorem weightedPairing_apply (w : α → ℝ) (f g : α → tracelessSubmodule n) :
    weightedPairing w f g =
      ∑ a, (w a : ℂ) * ((1 / 2 : ℂ) * ((f a : Matrix n n ℂ) * g a).trace) := by
  simp only [weightedPairing, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem weightedPairing_comm (w : α → ℝ) (f g : α → tracelessSubmodule n) :
    weightedPairing w f g = weightedPairing w g f := by
  simp only [weightedPairing_apply, Matrix.trace_mul_comm (f _ : Matrix n n ℂ)]

open scoped ComplexOrder in
/-- **The weighted pairing is nondegenerate** when no weight vanishes: the traceless matrices are
closed under `star` and `tr (X Xᴴ) = 0` only at `X = 0`. -/
theorem nondegenerate_weightedPairing {w : α → ℝ} (hw : ∀ a, w a ≠ 0) :
    (weightedPairing (n := n) w).Nondegenerate := by
  classical
  have hleft : (weightedPairing (n := n) w).SeparatingLeft := by
    intro f hf
    funext a
    set x : tracelessSubmodule n :=
      ⟨star (f a : Matrix n n ℂ), star_mem_tracelessSubmodule (f a).2⟩
    have h := hf (Pi.single a x)
    rw [weightedPairing_apply, Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb])
      (fun h ↦ (h (Finset.mem_univ a)).elim)] at h
    have hx : ((f a : Matrix n n ℂ) * (f a : Matrix n n ℂ).conjTranspose).trace = 0 := by
      simpa [x, hw a, Matrix.star_eq_conjTranspose] using h
    exact Subtype.ext (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 hx)
  refine ⟨hleft, fun g hg ↦ hleft g fun f ↦ ?_⟩
  rw [weightedPairing_comm]
  exact hg f

omit [Fintype α] [Fintype β] in
variable (n) in
/-- **The multiplication of a field by a scalar function** `(c f)(a) = c(a) f(a)` (the weights
`𝖺'` of the tops and `𝗆⁻²` of the rows, L13775–13779, L25808). -/
noncomputable def weightMul (c : α → ℂ) : Module.End ℂ (α → tracelessSubmodule n) :=
  LinearMap.pi fun a ↦ c a • LinearMap.proj a

omit [Fintype α] [Fintype β] in
@[simp]
theorem weightMul_apply (c : α → ℂ) (f : α → tracelessSubmodule n) (a : α) :
    weightMul n c f a = c a • f a :=
  rfl

/-- The unweighted pairing is nondegenerate. -/
theorem nondegenerate_weightedPairing_one :
    (weightedPairing (n := n) fun _ : α ↦ (1 : ℝ)).Nondegenerate :=
  nondegenerate_weightedPairing fun _ ↦ one_ne_zero

theorem weightedPairing_weightMul_inv {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (f u : α → tracelessSubmodule n) :
    weightedPairing w f (weightMul n (fun a ↦ ((w a : ℂ))⁻¹) u) =
      weightedPairing (fun _ ↦ (1 : ℝ)) f u := by
  simp only [weightedPairing_apply, weightMul_apply, Submodule.coe_smul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have : (w a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw a)
  field_simp

/-- **The bilinear weighted transpose** `Tᵀ` of a linear map between field spaces (YM3 L17928:
"All transposes `Tᵀ` below use these pairings"): `(f, Tᵀ g)_{wα} = (T f, g)_{wβ}`
(`weightedPairing_pairingTranspose`). It is the inverse weight times the representative, for the
unweighted pairing, of the functional `f ↦ (T f, g)_{wβ}`. -/
noncomputable def pairingTranspose (wα : α → ℝ) (wβ : β → ℝ)
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    (β → tracelessSubmodule n) →ₗ[ℂ] α → tracelessSubmodule n :=
  weightMul n (fun a ↦ ((wα a : ℂ))⁻¹) ∘ₗ
    (LinearMap.BilinForm.toDual _ nondegenerate_weightedPairing_one).symm.toLinearMap ∘ₗ
      ((weightedPairing wβ).compl₁₂ T LinearMap.id).flip

theorem weightedPairing_pairingTranspose {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (f : α → tracelessSubmodule n) (g : β → tracelessSubmodule n) :
    weightedPairing wα f (pairingTranspose wα wβ T g) = weightedPairing wβ (T f) g := by
  simp only [pairingTranspose, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [weightedPairing_weightMul_inv hα, weightedPairing_comm,
    LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- **The symmetric operator of a bilinear form** (YM3 L19294–19306: "Polarization and the
nondegenerate bilinear pairings give unique symmetric operators"): the operator `T` with
`(f, T g)_w = ½ (B(f, g) + B(g, f))` (`weightedPairing_pairingOperator`); its quadratic form is
`(f, T f)_w = B(f, f)`. -/
noncomputable def pairingOperator (w : α → ℝ)
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) :
    Module.End ℂ (α → tracelessSubmodule n) :=
  weightMul n (fun a ↦ ((w a : ℂ))⁻¹) ∘ₗ
    (LinearMap.BilinForm.toDual _ nondegenerate_weightedPairing_one).symm.toLinearMap ∘ₗ
      ((2 : ℂ)⁻¹ • (B + B.flip)).flip

theorem weightedPairing_pairingOperator {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) (f g : α → tracelessSubmodule n) :
    weightedPairing w f (pairingOperator w B g) = (2 : ℂ)⁻¹ * (B f g + B g f) := by
  simp only [pairingOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [weightedPairing_weightMul_inv hw, weightedPairing_comm,
    LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- The quadratic form of the symmetric operator of `B` is the diagonal of `B`. -/
theorem weightedPairing_pairingOperator_self {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) (f : α → tracelessSubmodule n) :
    weightedPairing w f (pairingOperator w B f) = B f f := by
  rw [weightedPairing_pairingOperator hw]
  ring

end Pairing

section System

variable (n σ β τ ρ : Type*) [Fintype n] [DecidableEq n]

/-- **The operator data of the constrained background system** (YM3 L25769–25826 on the spaces
and pairings of L17921–17948): the pairing weights, the Dirichlet Laplacian `Δ°`, the covariant
gradient `D`, the ordered scalar mean `Q'` and its coefficients `𝖺'`, the physical average `Q` and
the row scale `𝗆`, the bilinear forms whose quadratic forms define the action Hessian and the mean
Hessian, the two parts of the current form `𝔮_𝐉`, and the current `𝐉`. Data only: the source
operators of a region sequence and a complex configuration are built in
`LargeField/BackgroundSystem`. `σ, β, τ, ρ` index the sites of `Ω₀`, its positive inner bonds, the
tops `Λ_*` and the rows `Γ`. -/
structure BackgroundSystem where
  /-- The weight `ξ³` of the site pairing (L17926). -/
  siteWeight : σ → ℝ
  /-- The weight `ξ³` of the bond pairing (L17926). -/
  bondWeight : β → ℝ
  /-- The weight `ξ_y³` of the top pairing (L17927). -/
  topWeight : τ → ℝ
  /-- The weight `ξ_c³` of the row pairing (L17927). -/
  rowWeight : ρ → ℝ
  /-- The Dirichlet Laplacian `Δ°` with its full diagonal (I-63-28, L19269–19275). -/
  laplacian : Module.End ℂ (σ → tracelessSubmodule n)
  /-- The covariant gradient `D` on the inner bonds (L19256–19268). -/
  gradient : (σ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n
  /-- The ordered scalar mean `Q'` (L19290–19292, eq:flat-complex-scalar-transport). -/
  scalarMean : (σ → tracelessSubmodule n) →ₗ[ℂ] τ → tracelessSubmodule n
  /-- The coefficient `𝖺'(y) = a_n ξ_n⁻²` of a top `y ∈ Λ_n` (L13775–13780). -/
  topCoefficient : τ → ℝ
  /-- The physical average `Q` (eq:small-system-physical-averages, L19282–19286). -/
  physicalMean : (β → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n
  /-- The row scale `𝗆(c) = ξ_c` (L17939–17941; `𝗆⁻²(c) = ξ_c⁻²`, L25808). -/
  rowScale : ρ → ℝ
  /-- The bilinear form whose quadratic form is the action Hessian
  `d²/ds² ξ⁻¹ ∑_p a_p(e^{isξA} 𝐔)` (eq:small-system-quadratic-operators, first line). -/
  actionForm : LinearMap.BilinForm ℂ (β → tracelessSubmodule n)
  /-- The second derivative of the physical constraint: its quadratic Taylor term is
  `C^{(2)}(A) = ½ meanSecond A A` (L19280–19283). -/
  meanSecond : (β → tracelessSubmodule n) →ₗ[ℂ] (β → tracelessSubmodule n) →ₗ[ℂ]
    ρ → tracelessSubmodule n
  /-- The part `(A, v) ↦ (i[v₋, A] - i[A, v₊], 𝐉)_ξ` of the current form `𝔮_𝐉`
  (eq:bg-current-form, L25792–25796). -/
  currentBondForm : (β → tracelessSubmodule n) →ₗ[ℂ] (σ → tracelessSubmodule n) →ₗ[ℂ] ℂ
  /-- The part `(v, v') ↦ (-i[v₋, D v'], 𝐉)_ξ` of the current form `𝔮_𝐉` (its diagonal is the
  term `-i[v₋, Dv]`). -/
  currentSiteForm : LinearMap.BilinForm ℂ (σ → tracelessSubmodule n)
  /-- The current `𝐉` on the inner bonds (L19244–19248). -/
  current : β → tracelessSubmodule n

namespace BackgroundSystem

variable {n σ β τ ρ} [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ]
variable (S : BackgroundSystem n σ β τ ρ)

/-- The transpose `Dᵀ` of the gradient for the site and bond pairings. -/
noncomputable def gradientTranspose : (β → tracelessSubmodule n) →ₗ[ℂ] σ → tracelessSubmodule n :=
  pairingTranspose S.siteWeight S.bondWeight S.gradient

/-- The transpose `Q'ᵀ` of the scalar mean for the site and top pairings. -/
noncomputable def scalarMeanTranspose :
    (τ → tracelessSubmodule n) →ₗ[ℂ] σ → tracelessSubmodule n :=
  pairingTranspose S.siteWeight S.topWeight S.scalarMean

/-- The transpose `Qᵀ` of the physical average for the bond and row pairings. -/
noncomputable def physicalMeanTranspose :
    (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n :=
  pairingTranspose S.bondWeight S.rowWeight S.physicalMean

/-- **The scalar operator** `Δ'_a = Δ° + Q'ᵀ 𝖺' Q'` (L19312). -/
noncomputable def scalarOperator : Module.End ℂ (σ → tracelessSubmodule n) :=
  S.laplacian +
    S.scalarMeanTranspose ∘ₗ weightMul n (fun y ↦ (S.topCoefficient y : ℂ)) ∘ₗ S.scalarMean

/-- **The scalar inverse** `𝖦' = (Δ'_a)⁻¹` (eq:bg-projection-operators). -/
noncomputable def scalarInverse : Module.End ℂ (σ → tracelessSubmodule n) :=
  Ring.inverse S.scalarOperator

/-- The operator `Q' 𝖦'² Q'ᵀ` inverted by `𝖢'`. -/
noncomputable def scalarGram : Module.End ℂ (τ → tracelessSubmodule n) :=
  S.scalarMean ∘ₗ S.scalarInverse ∘ₗ S.scalarInverse ∘ₗ S.scalarMeanTranspose

/-- **The scalar Schur inverse** `𝖢' = (Q' 𝖦'² Q'ᵀ)⁻¹` (eq:bg-projection-operators). -/
noncomputable def scalarSchur : Module.End ℂ (τ → tracelessSubmodule n) :=
  Ring.inverse S.scalarGram

/-- **The mean projection** `𝖯 = 𝖦' Q'ᵀ 𝖢' Q' 𝖦'` (eq:bg-projection-operators). -/
noncomputable def meanProjection : Module.End ℂ (σ → tracelessSubmodule n) :=
  S.scalarInverse ∘ₗ S.scalarMeanTranspose ∘ₗ S.scalarSchur ∘ₗ S.scalarMean ∘ₗ S.scalarInverse

/-- **The complementary projection** `𝖱 = I - 𝖯` (eq:bg-projection-operators). -/
noncomputable def meanComplement : Module.End ℂ (σ → tracelessSubmodule n) :=
  1 - S.meanProjection

/-- **The gauge lift** `𝖵 = 𝖦' 𝖱 Dᵀ` (eq:bg-projection-operators). -/
noncomputable def gaugeLift : (β → tracelessSubmodule n) →ₗ[ℂ] σ → tracelessSubmodule n :=
  S.scalarInverse ∘ₗ S.meanComplement ∘ₗ S.gradientTranspose

/-- **The gauge complement** `𝖲 = I - D 𝖵` (eq:bg-projection-operators). -/
noncomputable def gaugeComplement : Module.End ℂ (β → tracelessSubmodule n) :=
  1 - S.gradient ∘ₗ S.gaugeLift

/-- **The current operator** `Δ'_π[𝐉]` (eq:bg-current-form, L25792–25801): the symmetric
operator of the quadratic form `A ↦ 𝔮_𝐉(A, 𝖵A)`, by polarisation. -/
noncomputable def currentOperator : Module.End ℂ (β → tracelessSubmodule n) :=
  pairingOperator S.bondWeight
    (S.currentBondForm.compl₂ S.gaugeLift + S.currentSiteForm.compl₁₂ S.gaugeLift S.gaugeLift)

/-- **The action Hessian** `Δ(𝐔)` (eq:small-system-quadratic-operators, first line): the
symmetric operator of the action form. -/
noncomputable def hessian : Module.End ℂ (β → tracelessSubmodule n) :=
  pairingOperator S.bondWeight S.actionForm

/-- **The mean Hessian** `Δ^{(2)}[j]` (eq:small-system-quadratic-operators, second line):
`(A, Δ^{(2)}[j] A)_ξ = 2 (C^{(2)}(A), j)_𝐁 = (meanSecond A A, j)_𝐁`, by polarisation. -/
noncomputable def secondMeanOperator (j : ρ → tracelessSubmodule n) :
    Module.End ℂ (β → tracelessSubmodule n) :=
  pairingOperator S.bondWeight (S.meanSecond.compr₂ ((weightedPairing S.rowWeight).flip j))

/-- **The reduced operator** `𝓛_j = Δ(𝐔) - Δ'_π[𝐉] - 𝖲ᵀ Δ^{(2)}[j] 𝖲 + D 𝖱 Dᵀ + Qᵀ 𝗆⁻² Q`
(eq:bg-reduced-operator, L25804–25808). -/
noncomputable def reducedOperator (j : ρ → tracelessSubmodule n) :
    Module.End ℂ (β → tracelessSubmodule n) :=
  S.hessian - S.currentOperator -
    pairingTranspose S.bondWeight S.bondWeight S.gaugeComplement ∘ₗ S.secondMeanOperator j ∘ₗ
      S.gaugeComplement +
    S.gradient ∘ₗ S.meanComplement ∘ₗ S.gradientTranspose +
    S.physicalMeanTranspose ∘ₗ weightMul n (fun c ↦ ((S.rowScale c : ℂ) ^ 2)⁻¹) ∘ₗ
      S.physicalMean

/-- **The physical inverse** `𝖦 = 𝓛_0⁻¹` (eq:bg-physical-inverses). -/
noncomputable def physicalInverse : Module.End ℂ (β → tracelessSubmodule n) :=
  Ring.inverse (S.reducedOperator 0)

/-- **The physical lift** `𝖧 = 𝖦 Qᵀ (Q 𝖦 Qᵀ)⁻¹` (eq:bg-physical-inverses). -/
noncomputable def physicalLift : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n :=
  S.physicalInverse ∘ₗ S.physicalMeanTranspose ∘ₗ
    Ring.inverse (S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose)

/-- **The row current** `𝗃_* = 𝖧ᵀ 𝐉` (eq:bg-physical-inverses). -/
noncomputable def rowCurrent : ρ → tracelessSubmodule n :=
  pairingTranspose S.rowWeight S.bondWeight S.physicalLift S.current

/-- **The second physical inverse** `𝖦₁ = 𝓛_{𝗃_*}⁻¹` (eq:bg-physical-inverses). -/
noncomputable def physicalInverseOne : Module.End ℂ (β → tracelessSubmodule n) :=
  Ring.inverse (S.reducedOperator S.rowCurrent)

/-- **The second physical lift** `𝖧₁ = 𝖦₁ Qᵀ (Q 𝖦₁ Qᵀ)⁻¹` (eq:bg-physical-inverses). -/
noncomputable def physicalLiftOne : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n :=
  S.physicalInverseOne ∘ₗ S.physicalMeanTranspose ∘ₗ
    Ring.inverse (S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose)

/-- **The second row current** `𝗃_{1*} = 𝖧₁ᵀ 𝐉` (eq:bg-physical-inverses). -/
noncomputable def rowCurrentOne : ρ → tracelessSubmodule n :=
  pairingTranspose S.rowWeight S.bondWeight S.physicalLiftOne S.current

/-- **The domain of the background inverses** (L25779–25780, L25822–25825: "Whenever the indicated
inverses exist", "existence in this order"): `Δ'_a`, `Q' 𝖦'² Q'ᵀ`, `𝓛_0`, `Q 𝖦 Qᵀ`, `𝓛_{𝗃_*}` and
`Q 𝖦₁ Qᵀ` are invertible. -/
def InversesDefined : Prop :=
  IsUnit S.scalarOperator ∧ IsUnit S.scalarGram ∧ IsUnit (S.reducedOperator 0) ∧
    IsUnit (S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose :
      Module.End ℂ (ρ → tracelessSubmodule n)) ∧
    IsUnit (S.reducedOperator S.rowCurrent) ∧
    IsUnit (S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose :
      Module.End ℂ (ρ → tracelessSubmodule n))

/-- **`𝖯` is a projection** where `Q' 𝖦'² Q'ᵀ` is invertible: `𝖯² = 𝖯`. -/
theorem meanProjection_mul_self (h : IsUnit S.scalarGram) :
    S.meanProjection * S.meanProjection = S.meanProjection := by
  refine LinearMap.ext fun f ↦ ?_
  have hy := LinearMap.congr_fun (Ring.inverse_mul_cancel _ h)
    (S.scalarSchur (S.scalarMean (S.scalarInverse f)))
  simp only [Module.End.mul_apply, meanProjection, scalarSchur, scalarGram,
    LinearMap.comp_apply, Module.End.one_apply] at hy ⊢
  rw [hy]

/-- **`𝖧` is a right inverse of `Q`** where `Q 𝖦 Qᵀ` is invertible. -/
theorem physicalMean_comp_physicalLift
    (h : IsUnit (S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose :
      Module.End ℂ (ρ → tracelessSubmodule n))) :
    S.physicalMean ∘ₗ S.physicalLift = LinearMap.id := by
  refine LinearMap.ext fun r ↦ ?_
  have hr := LinearMap.congr_fun (Ring.mul_inverse_cancel _ h) r
  simpa only [Module.End.mul_apply, physicalLift, LinearMap.comp_apply,
    Module.End.one_apply, LinearMap.id_apply] using hr

/-- **`𝖧₁` is a right inverse of `Q`** where `Q 𝖦₁ Qᵀ` is invertible. -/
theorem physicalMean_comp_physicalLiftOne
    (h : IsUnit (S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose :
      Module.End ℂ (ρ → tracelessSubmodule n))) :
    S.physicalMean ∘ₗ S.physicalLiftOne = LinearMap.id := by
  refine LinearMap.ext fun r ↦ ?_
  have hr := LinearMap.congr_fun (Ring.mul_inverse_cancel _ h) r
  simpa only [Module.End.mul_apply, physicalLiftOne, LinearMap.comp_apply,
    Module.End.one_apply, LinearMap.id_apply] using hr

/-- **The gauge lift satisfies the scalar mean constraint**: `Q' 𝖦' 𝖱 = 0` where `Q' 𝖦'² Q'ᵀ` is
invertible (`Q' 𝖦' 𝖯 = (Q' 𝖦'² Q'ᵀ) 𝖢' Q' 𝖦' = Q' 𝖦'`). -/
theorem scalarMean_comp_scalarInverse_comp_meanComplement (h : IsUnit S.scalarGram) :
    S.scalarMean ∘ₗ S.scalarInverse ∘ₗ S.meanComplement = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hy : S.scalarMean (S.scalarInverse (S.scalarInverse (S.scalarMeanTranspose
      (Ring.inverse S.scalarGram (S.scalarMean (S.scalarInverse f)))))) =
        S.scalarMean (S.scalarInverse f) :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ h) _
  simp only [meanComplement, meanProjection, scalarSchur, LinearMap.comp_apply,
    LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.zero_apply]
  rw [hy, sub_self]

/-- **`Q' 𝖵 = 0`** where `Q' 𝖦'² Q'ᵀ` is invertible: the gauge lift `𝖵 = 𝖦' 𝖱 Dᵀ` takes values in
the kernel of the scalar mean. -/
theorem scalarMean_comp_gaugeLift (h : IsUnit S.scalarGram) :
    S.scalarMean ∘ₗ S.gaugeLift = 0 := by
  have h0 := S.scalarMean_comp_scalarInverse_comp_meanComplement h
  refine LinearMap.ext fun A ↦ ?_
  have := LinearMap.congr_fun h0 (S.gradientTranspose A)
  simpa only [gaugeLift, LinearMap.comp_apply, LinearMap.zero_apply] using this

/-- **`𝖱² = 𝖱`** where `Q' 𝖦'² Q'ᵀ` is invertible (YM3 L27833–27834). -/
theorem meanComplement_mul_self (h : IsUnit S.scalarGram) :
    S.meanComplement * S.meanComplement = S.meanComplement := by
  refine LinearMap.ext fun f ↦ ?_
  have hP := LinearMap.congr_fun (S.meanProjection_mul_self h) f
  simp only [Module.End.mul_apply] at hP ⊢
  simp only [meanComplement, LinearMap.sub_apply, Module.End.one_apply, map_sub, hP]
  abel

/-- **On `ker Q'`, `Δ'_a χ = Δ° χ`** (YM3 L27835–27836). -/
theorem scalarOperator_apply_of_scalarMean_eq_zero {χ : σ → tracelessSubmodule n}
    (hχ : S.scalarMean χ = 0) : S.scalarOperator χ = S.laplacian χ := by
  simp [scalarOperator, hχ]

/-- **On `ker Q'`, `𝖦' Δ° χ = χ`** where `Δ'_a` is invertible (YM3 L27836–27838). -/
theorem scalarInverse_laplacian_of_scalarMean_eq_zero (hΔ : IsUnit S.scalarOperator)
    {χ : σ → tracelessSubmodule n} (hχ : S.scalarMean χ = 0) :
    S.scalarInverse (S.laplacian χ) = χ := by
  rw [← S.scalarOperator_apply_of_scalarMean_eq_zero hχ]
  exact LinearMap.congr_fun (Ring.inverse_mul_cancel _ hΔ) χ

/-- **On `ker Q'`, `𝖱 Δ° χ = Δ° χ`** where `Δ'_a` and `Q' 𝖦'² Q'ᵀ` are invertible (YM3
L27836–27838). -/
theorem meanComplement_laplacian_of_scalarMean_eq_zero (hΔ : IsUnit S.scalarOperator)
    {χ : σ → tracelessSubmodule n} (hχ : S.scalarMean χ = 0) :
    S.meanComplement (S.laplacian χ) = S.laplacian χ := by
  have hG := S.scalarInverse_laplacian_of_scalarMean_eq_zero hΔ hχ
  simp only [meanComplement, meanProjection, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.comp_apply]
  rw [hG, hχ, map_zero, map_zero, map_zero, sub_zero]

/-- **`Δ° 𝖦' 𝖱 = 𝖱`** where `Δ'_a` and `Q' 𝖦'² Q'ᵀ` are invertible (eq:critical-scalar-projection,
YM3 L27839–27846: `χ_f = 𝖦' 𝖱 f` lies in `ker Q'` and `Δ° χ_f = 𝖱 f`). -/
theorem laplacian_comp_scalarInverse_comp_meanComplement (hΔ : IsUnit S.scalarOperator)
    (h : IsUnit S.scalarGram) :
    S.laplacian ∘ₗ S.scalarInverse ∘ₗ S.meanComplement = S.meanComplement := by
  refine LinearMap.ext fun f ↦ ?_
  have hχ : S.scalarMean (S.scalarInverse (S.meanComplement f)) = 0 :=
    LinearMap.congr_fun (S.scalarMean_comp_scalarInverse_comp_meanComplement h) f
  have hG : S.scalarOperator (S.scalarInverse (S.meanComplement f)) = S.meanComplement f :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ hΔ) (S.meanComplement f)
  rw [S.scalarOperator_apply_of_scalarMean_eq_zero hχ] at hG
  simpa only [LinearMap.comp_apply] using hG

omit [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ] in
theorem isUnit_of_isEmpty {α : Type*} [IsEmpty α]
    (T : Module.End ℂ (α → tracelessSubmodule n)) : IsUnit T := by
  haveI : Subsingleton (Module.End ℂ (α → tracelessSubmodule n)) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
  exact isUnit_of_subsingleton T

/-- **Witness of the domain**: a system on empty index sets (an empty region) has all its
inverses. -/
theorem inversesDefined_of_isEmpty [IsEmpty σ] [IsEmpty β] [IsEmpty τ] [IsEmpty ρ] :
    S.InversesDefined :=
  ⟨isUnit_of_isEmpty _, isUnit_of_isEmpty _, isUnit_of_isEmpty _, isUnit_of_isEmpty _,
    isUnit_of_isEmpty _, isUnit_of_isEmpty _⟩

end BackgroundSystem

end System

end LatticeGauge.LargeField
