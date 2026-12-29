/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealitySpecial
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemGauge

/-!
# The real structure of the background system at the flat pair and at special pairs

YM3_main.tex (upstream `5d883a6`), L59285–59286 ("The real logarithm series and the real pivot
value give reality", (II-45-65)). The constrained background system of a region sequence
(`backgroundSystemIn`, `sec:background-inverses` L25769–25826) at the flat pair `P₀ = (𝟏, 0)`
is **Schwarz-symmetric**: every operator of its data intertwines the pointwise adjoint
`formStar`, every form of its data is conjugated by it, and the current is fixed. The sequential
operations of `BackgroundInverses` preserve this symmetry.

* `weightedPairing_formStar`: `(f⋆, g⋆)_w = conj (f, g)_w` (the weights are real);
  `pairingTranspose_formStar`, `pairingOperator_formStar`, `ringInverse_apply_formStar`: the
  weighted transpose, the symmetric operator of a conjugation-symmetric form and the native inverse
  of an adjoint-intertwining endomorphism intertwine the adjoint.
* `BackgroundSystem.IsSchwarzPair S S′`: `S′` is the adjoint-conjugate of `S` (the systems at `Q`
  and `Θ Q`); `IsSchwarz S = IsSchwarzPair S S`. `IsSchwarzPair.scalarInverse`, …,
  `IsSchwarzPair.rowCurrentOne`: every operation of `S′` is the adjoint-conjugate of that of `S`
  (`𝖦'`, `𝖢'`, `𝖯`, `𝖱`, `𝖵`, `𝖲`, `Δ'_π[𝐉]`, `Δ(𝐔)`, `Δ^{(2)}[j]`, `𝓛_j`, `𝖦`, `𝖧`, `𝗃_*`,
  `𝖦₁`, `𝖧₁`, `𝗃_{1*}`); for `S′ = S` they intertwine the adjoint or are fixed by it.
* At the flat field: `regionGradientOp_one_formStar`, `regionLaplacianOp_one_formStar` (`D` and
  `Δ°` at `𝐔 = 𝟏`, `Ad 𝟏 = id`), `orderedScalarMean_one_formStar` (`Q'` at `𝟏`,
  `scalarTransport_one`), `eventually_straightenedIterate_one_formStar` (the straightened
  iterates `𝒬_k(𝟏; ·)` intertwine the adjoint near `a = 0`: each one-step straightened average
  does, `straighteningAngle_one_eq_contourLog`, and is continuous at `0`),
  `eventually_physicalConstraint_one_formStar`, `regionActionIn_one_formStar` (the holomorphic
  Wilson action at `𝟏` is conjugation real: `e^{iZ⋆} = Θ e^{iZ}` and `½ tr` of the adjoint),
  `currentBondPairing_zero`, `currentSitePairing_zero` (the current forms vanish at `𝐉 = 0`).
* `backgroundSystemIn_isSchwarzPair`: **the background systems at `Q` and `Θ Q` are
  adjoint-conjugate** if the ordered scalar mean `Q'` and the physical constraint near `A = 0` are
  (reduction; every other datum is adjoint-conjugate at every pair; `Q`, `C^{(2)}` and the Hessian
  by the semiconjugation of the total derivatives, `fderiv_apply_semiconj`,
  `fderiv_fderiv_apply_semiconj`); `backgroundSystemIn_isSchwarz_one_zero`: **the background
  system of every region sequence at `P₀ = (𝟏, 0)` is Schwarz-symmetric** (`Θ P₀ = P₀`,
  `configPairConj_one_zero`, and both premises hold at the flat field).
* At an `SL(2, ℂ)`-valued field `𝐔` (`Gᶜ`, L1226–1230), on the source domains of the local maps
  ("These definitions are made wherever the local maps exist", L19288–19290):
  `straighteningAngle_unitsConjHom_formStar_of_det`,
  `straighteningStep_unitsConjHom_formStar_of_det` (`𝒬¹(Θ W, a⋆)(c) = 𝒬¹(W, a)(c)⋆` on
  `straighteningStepDefined`, with no logarithm-disc condition),
  `straightenedIterate_unitsConjHom_formStar_of_det` (on `straightenedIterateDefined`),
  `isUnit_scalarTransport`, `scalarTransport_unitsConjHom_of_det` (`T_{Θ𝐔} = Θ T_𝐔` on
  `complexLevelAverageDefined`), `orderedScalarMean_unitsConjHom_formStar_of_det`,
  `physicalConstraint_unitsConjHom_formStar_of_det` (on `physicalConstraintDefined`), and
  `backgroundSystemIn_isSchwarzPair_of_det`: **the background systems at a special pair `Q` and at
  `Θ Q` are adjoint-conjugate** where the complex iterates exist at the tops and the physical
  constraint is defined near `A = 0` (the domains of `orderedScalarMean_gaugeTransform` and
  `physicalConstraint_gaugeTransform`, clauses of `regionalFormDefined`).

Consumer: the fluctuation part `Δ_k` and the regional forms at `P₀` (`StepRealityNormalizer`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped ComplexConjugate

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### The pairings and the native inverse -/

section Pairing

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*}

omit [DecidableEq n] in
theorem _root_.Matrix.trace_star_mul_star (X Y : Matrix n n ℂ) :
    (star X * star Y).trace = conj ((X * Y).trace) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rfl

/-- **The weighted pairing is conjugated by the adjoint** (real weights):
`(f⋆, g⋆)_w = conj (f, g)_w`. -/
theorem weightedPairing_formStar [Fintype α] (w : α → ℝ) (f g : α → tracelessSubmodule n) :
    weightedPairing w (formStar n α f) (formStar n α g) = conj (weightedPairing w f g) := by
  simp only [weightedPairing_apply, formStar_apply, coe_slStar_apply, Matrix.trace_star_mul_star,
    map_sum, map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]

theorem weightedPairing_formStar_left [Fintype α] (w : α → ℝ) (f g : α → tracelessSubmodule n) :
    weightedPairing w (formStar n α f) g = conj (weightedPairing w f (formStar n α g)) := by
  conv_lhs => rw [← formStar_formStar g]
  exact weightedPairing_formStar w f _

theorem formStar_real_smul (r : ℝ) (f : α → tracelessSubmodule n) :
    formStar n α ((r : ℂ) • f) = (r : ℂ) • formStar n α f := by
  rw [formStar_smul, Complex.conj_ofReal]

/-- The multiplication by a real scalar function intertwines the adjoint. -/
theorem weightMul_formStar {c : α → ℂ} (hc : ∀ a, conj (c a) = c a)
    (f : α → tracelessSubmodule n) :
    weightMul n c (formStar n α f) = formStar n α (weightMul n c f) := by
  funext a
  rw [weightMul_apply, formStar_apply, formStar_apply, weightMul_apply, slStar_smul, hc]

/-- The representative, for the unweighted pairing, of the conjugate functional
`f ↦ conj (φ f⋆)` is the adjoint of the representative of `φ`. -/
theorem toDual_symm_formStar [Fintype α] {φ ψ : Module.Dual ℂ (α → tracelessSubmodule n)}
    (h : ∀ f, ψ f = conj (φ (formStar n α f))) :
    (LinearMap.BilinForm.toDual _ (nondegenerate_weightedPairing_one (n := n) (α := α))).symm ψ =
      formStar n α ((LinearMap.BilinForm.toDual _
        (nondegenerate_weightedPairing_one (n := n) (α := α))).symm φ) := by
  set D := (LinearMap.BilinForm.toDual _
    (nondegenerate_weightedPairing_one (n := n) (α := α))).symm
  refine sub_eq_zero.1 ((nondegenerate_weightedPairing_one (n := n) (α := α)).1 _ fun g ↦ ?_)
  rw [LinearMap.map_sub₂, LinearMap.BilinForm.apply_toDual_symm_apply, h,
    weightedPairing_formStar_left, LinearMap.BilinForm.apply_toDual_symm_apply, sub_self]

/-- **The weighted transposes of adjoint-conjugate maps are adjoint-conjugate**: if
`T′(f⋆) = (T f)⋆`, then `T′ᵀ(g⋆) = (Tᵀ g)⋆` (real weights). -/
theorem pairingTranspose_formStar [Fintype α] [Fintype β] (wα : α → ℝ) (wβ : β → ℝ)
    {T T' : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n}
    (hT : ∀ f, T' (formStar n α f) = formStar n β (T f)) (g : β → tracelessSubmodule n) :
    pairingTranspose wα wβ T' (formStar n β g) = formStar n α (pairingTranspose wα wβ T g) := by
  simp only [pairingTranspose, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [toDual_symm_formStar (φ := ((weightedPairing wβ).compl₁₂ T LinearMap.id).flip g),
    weightMul_formStar]
  · intro a
    rw [map_inv₀, Complex.conj_ofReal]
  · intro f
    simp only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
    have key := hT (formStar n α f)
    rw [formStar_formStar] at key
    rw [key, weightedPairing_formStar]

/-- **The symmetric operators of adjoint-conjugate forms are adjoint-conjugate**: if
`B′(f⋆, g⋆) = conj B(f, g)`, then `𝖡′(g⋆) = (𝖡 g)⋆` (real weights). -/
theorem pairingOperator_formStar [Fintype α] (w : α → ℝ)
    {B B' : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)}
    (hB : ∀ f g, B' (formStar n α f) (formStar n α g) = conj (B f g))
    (g : α → tracelessSubmodule n) :
    pairingOperator w B' (formStar n α g) = formStar n α (pairingOperator w B g) := by
  simp only [pairingOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [toDual_symm_formStar (φ := ((2 : ℂ)⁻¹ • (B + B.flip)).flip g), weightMul_formStar]
  · intro a
    rw [map_inv₀, Complex.conj_ofReal]
  · intro f
    change (2 : ℂ)⁻¹ * (B' f (formStar n α g) + B' (formStar n α g) f) =
      conj ((2 : ℂ)⁻¹ * (B (formStar n α f) g + B g (formStar n α f)))
    have h₁ := hB (formStar n α f) g
    have h₂ := hB g (formStar n α f)
    rw [formStar_formStar] at h₁ h₂
    rw [map_mul, map_inv₀, map_ofNat, map_add, h₁, h₂]

/-- **The native inverses of adjoint-conjugate endomorphisms are adjoint-conjugate** (`0` off the
units; `T′ = ⋆ ∘ T ∘ ⋆` is a unit exactly when `T` is): if `T′(f⋆) = (T f)⋆`, then
`T′⁻¹(f⋆) = (T⁻¹ f)⋆`. -/
theorem ringInverse_apply_formStar {T T' : Module.End ℂ (α → tracelessSubmodule n)}
    (hT : ∀ f, T' (formStar n α f) = formStar n α (T f)) (f : α → tracelessSubmodule n) :
    Ring.inverse T' (formStar n α f) = formStar n α (Ring.inverse T f) := by
  have hfun : (T' : (α → tracelessSubmodule n) → α → tracelessSubmodule n) =
      formStar n α ∘ T ∘ formStar n α := funext fun g ↦ by
    have h := hT (formStar n α g)
    rwa [formStar_formStar] at h
  have hσ : Function.Bijective (formStar n α) := (formStar_involutive (n := n) α).bijective
  have hiff : IsUnit T' ↔ IsUnit T := by
    rw [Module.End.isUnit_iff, Module.End.isUnit_iff, hfun]
    refine ⟨fun h ↦ ?_, fun h ↦ hσ.comp (h.comp hσ)⟩
    have h' := hσ.comp (h.comp hσ)
    have he : formStar n α ∘ (formStar n α ∘ ⇑T ∘ formStar n α) ∘ formStar n α = ⇑T := by
      funext g
      simp only [Function.comp_apply, formStar_formStar]
    rwa [he] at h'
  by_cases hu : IsUnit T
  · have hu' := hiff.2 hu
    have hinj : Function.Injective T' := ((Module.End.isUnit_iff T').1 hu').1
    refine hinj ?_
    have h₁ : T' (Ring.inverse T' (formStar n α f)) = formStar n α f :=
      congrArg (fun S : Module.End ℂ (α → tracelessSubmodule n) ↦ S (formStar n α f))
        (Ring.mul_inverse_cancel T' hu')
    have h₂ : T (Ring.inverse T f) = f :=
      congrArg (fun S : Module.End ℂ (α → tracelessSubmodule n) ↦ S f)
        (Ring.mul_inverse_cancel T hu)
    rw [h₁, hT, h₂]
  · have hu' : ¬IsUnit T' := fun h ↦ hu (hiff.1 h)
    simp only [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', LinearMap.zero_apply,
      map_zero]

end Pairing

/-! ### Schwarz-symmetric background systems -/

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] (S S' : BackgroundSystem n σ β τ ρ)

omit [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ] in
/-- **Adjoint-conjugate background systems** (the real structure of `sec:background-inverses`
relating the systems at a pair `Q` and at `Θ Q`): `S′` has the real data of `S` (the weights, the
top coefficients and the row scale), its operators are the adjoint-conjugates of those of `S`
(`S′.op (f⋆) = (S.op f)⋆`), its forms are conjugated (`S′.form (f⋆, g⋆) = conj (S.form f g)`) and
its current is the adjoint of that of `S`. Witness: `backgroundSystemIn_isSchwarz_one_zero`
(`S′ = S` at the flat pair). -/
structure IsSchwarzPair : Prop where
  siteWeight : S'.siteWeight = S.siteWeight
  bondWeight : S'.bondWeight = S.bondWeight
  topWeight : S'.topWeight = S.topWeight
  rowWeight : S'.rowWeight = S.rowWeight
  topCoefficient : S'.topCoefficient = S.topCoefficient
  rowScale : S'.rowScale = S.rowScale
  laplacian : ∀ f, S'.laplacian (formStar n σ f) = formStar n σ (S.laplacian f)
  gradient : ∀ f, S'.gradient (formStar n σ f) = formStar n β (S.gradient f)
  scalarMean : ∀ f, S'.scalarMean (formStar n σ f) = formStar n τ (S.scalarMean f)
  physicalMean : ∀ f, S'.physicalMean (formStar n β f) = formStar n ρ (S.physicalMean f)
  actionForm : ∀ f g, S'.actionForm (formStar n β f) (formStar n β g) = conj (S.actionForm f g)
  meanSecond : ∀ f g,
    S'.meanSecond (formStar n β f) (formStar n β g) = formStar n ρ (S.meanSecond f g)
  currentBondForm : ∀ f g,
    S'.currentBondForm (formStar n β f) (formStar n σ g) = conj (S.currentBondForm f g)
  currentSiteForm : ∀ f g,
    S'.currentSiteForm (formStar n σ f) (formStar n σ g) = conj (S.currentSiteForm f g)
  current : S'.current = formStar n β S.current

/-- **A Schwarz-symmetric background system** (the real structure of `sec:background-inverses` at
a `Θ`-fixed pair): `S` is adjoint-conjugate to itself (`IsSchwarzPair S S`). Witness:
`backgroundSystemIn_isSchwarz_one_zero`. -/
abbrev IsSchwarz : Prop :=
  S.IsSchwarzPair S

namespace IsSchwarzPair

variable {S S'} (h : S.IsSchwarzPair S')
include h

omit [Fintype τ] [Fintype ρ] in
theorem gradientTranspose (f : β → tracelessSubmodule n) :
    S'.gradientTranspose (formStar n β f) = formStar n σ (S.gradientTranspose f) := by
  rw [BackgroundSystem.gradientTranspose, h.siteWeight, h.bondWeight]
  exact pairingTranspose_formStar _ _ h.gradient f

omit [Fintype β] [Fintype ρ] in
theorem scalarMeanTranspose (f : τ → tracelessSubmodule n) :
    S'.scalarMeanTranspose (formStar n τ f) = formStar n σ (S.scalarMeanTranspose f) := by
  rw [BackgroundSystem.scalarMeanTranspose, h.siteWeight, h.topWeight]
  exact pairingTranspose_formStar _ _ h.scalarMean f

omit [Fintype σ] [Fintype τ] in
theorem physicalMeanTranspose (f : ρ → tracelessSubmodule n) :
    S'.physicalMeanTranspose (formStar n ρ f) = formStar n β (S.physicalMeanTranspose f) := by
  rw [BackgroundSystem.physicalMeanTranspose, h.bondWeight, h.rowWeight]
  exact pairingTranspose_formStar _ _ h.physicalMean f

omit [Fintype β] [Fintype ρ] in
theorem scalarOperator (f : σ → tracelessSubmodule n) :
    S'.scalarOperator (formStar n σ f) = formStar n σ (S.scalarOperator f) := by
  rw [BackgroundSystem.scalarOperator, BackgroundSystem.scalarOperator, h.topCoefficient]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, h.laplacian, h.scalarMean,
    weightMul_formStar fun _ ↦ Complex.conj_ofReal _, h.scalarMeanTranspose, map_add]

omit [Fintype β] [Fintype ρ] in
theorem scalarInverse (f : σ → tracelessSubmodule n) :
    S'.scalarInverse (formStar n σ f) = formStar n σ (S.scalarInverse f) :=
  ringInverse_apply_formStar h.scalarOperator f

omit [Fintype β] [Fintype ρ] in
theorem scalarGram (f : τ → tracelessSubmodule n) :
    S'.scalarGram (formStar n τ f) = formStar n τ (S.scalarGram f) := by
  simp only [BackgroundSystem.scalarGram, LinearMap.comp_apply, h.scalarMeanTranspose,
    h.scalarInverse, h.scalarMean]

omit [Fintype β] [Fintype ρ] in
theorem scalarSchur (f : τ → tracelessSubmodule n) :
    S'.scalarSchur (formStar n τ f) = formStar n τ (S.scalarSchur f) :=
  ringInverse_apply_formStar h.scalarGram f

omit [Fintype β] [Fintype ρ] in
theorem meanProjection (f : σ → tracelessSubmodule n) :
    S'.meanProjection (formStar n σ f) = formStar n σ (S.meanProjection f) := by
  simp only [BackgroundSystem.meanProjection, LinearMap.comp_apply, h.scalarInverse,
    h.scalarMean, h.scalarSchur, h.scalarMeanTranspose]

omit [Fintype β] [Fintype ρ] in
theorem meanComplement (f : σ → tracelessSubmodule n) :
    S'.meanComplement (formStar n σ f) = formStar n σ (S.meanComplement f) := by
  simp only [BackgroundSystem.meanComplement, LinearMap.sub_apply, Module.End.one_apply,
    h.meanProjection, map_sub]

omit [Fintype ρ] in
theorem gaugeLift (f : β → tracelessSubmodule n) :
    S'.gaugeLift (formStar n β f) = formStar n σ (S.gaugeLift f) := by
  simp only [BackgroundSystem.gaugeLift, LinearMap.comp_apply, h.gradientTranspose,
    h.meanComplement, h.scalarInverse]

omit [Fintype ρ] in
theorem gaugeComplement (f : β → tracelessSubmodule n) :
    S'.gaugeComplement (formStar n β f) = formStar n β (S.gaugeComplement f) := by
  simp only [BackgroundSystem.gaugeComplement, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.comp_apply, h.gaugeLift, h.gradient, map_sub]

omit [Fintype ρ] in
theorem currentOperator (f : β → tracelessSubmodule n) :
    S'.currentOperator (formStar n β f) = formStar n β (S.currentOperator f) := by
  rw [BackgroundSystem.currentOperator, BackgroundSystem.currentOperator, h.bondWeight]
  refine pairingOperator_formStar _ (fun f g ↦ ?_) f
  simp only [LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply, h.gaugeLift,
    h.currentBondForm, h.currentSiteForm, map_add]

omit [Fintype ρ] [Fintype σ] [Fintype τ] in
theorem hessian (f : β → tracelessSubmodule n) :
    S'.hessian (formStar n β f) = formStar n β (S.hessian f) := by
  rw [BackgroundSystem.hessian, BackgroundSystem.hessian, h.bondWeight]
  exact pairingOperator_formStar _ h.actionForm f

omit [Fintype σ] [Fintype τ] in
theorem secondMeanOperator {j j' : ρ → tracelessSubmodule n} (hj : j' = formStar n ρ j)
    (f : β → tracelessSubmodule n) :
    S'.secondMeanOperator j' (formStar n β f) = formStar n β (S.secondMeanOperator j f) := by
  rw [BackgroundSystem.secondMeanOperator, BackgroundSystem.secondMeanOperator, h.bondWeight,
    h.rowWeight]
  refine pairingOperator_formStar _ (fun f g ↦ ?_) f
  simp only [LinearMap.compr₂_apply, h.meanSecond, hj]
  exact weightedPairing_formStar _ _ _

theorem reducedOperator {j j' : ρ → tracelessSubmodule n} (hj : j' = formStar n ρ j)
    (f : β → tracelessSubmodule n) :
    S'.reducedOperator j' (formStar n β f) = formStar n β (S.reducedOperator j f) := by
  rw [BackgroundSystem.reducedOperator, BackgroundSystem.reducedOperator, h.bondWeight,
    h.rowScale]
  simp only [LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, h.hessian, h.currentOperator, h.gaugeComplement,
    h.secondMeanOperator hj, pairingTranspose_formStar _ _ h.gaugeComplement,
    h.gradientTranspose, h.meanComplement, h.gradient, h.physicalMean,
    weightMul_formStar (c := fun c ↦ ((S.rowScale c : ℂ) ^ 2)⁻¹)
      fun _ ↦ by rw [map_inv₀, map_pow, Complex.conj_ofReal],
    h.physicalMeanTranspose, map_add, map_sub]

theorem physicalInverse (f : β → tracelessSubmodule n) :
    S'.physicalInverse (formStar n β f) = formStar n β (S.physicalInverse f) :=
  ringInverse_apply_formStar (h.reducedOperator (map_zero _).symm) f

theorem physicalLift (f : ρ → tracelessSubmodule n) :
    S'.physicalLift (formStar n ρ f) = formStar n β (S.physicalLift f) := by
  simp only [BackgroundSystem.physicalLift, LinearMap.comp_apply]
  rw [ringInverse_apply_formStar
    (T := S.physicalMean ∘ₗ S.physicalInverse ∘ₗ S.physicalMeanTranspose)
    (T' := S'.physicalMean ∘ₗ S'.physicalInverse ∘ₗ S'.physicalMeanTranspose) (fun g ↦ by
    simp only [LinearMap.comp_apply, h.physicalMeanTranspose, h.physicalInverse,
      h.physicalMean]), h.physicalMeanTranspose, h.physicalInverse]

theorem rowCurrent : S'.rowCurrent = formStar n ρ S.rowCurrent := by
  rw [BackgroundSystem.rowCurrent, BackgroundSystem.rowCurrent, h.rowWeight, h.bondWeight,
    h.current, pairingTranspose_formStar _ _ h.physicalLift]

theorem physicalInverseOne (f : β → tracelessSubmodule n) :
    S'.physicalInverseOne (formStar n β f) = formStar n β (S.physicalInverseOne f) :=
  ringInverse_apply_formStar (h.reducedOperator h.rowCurrent) f

theorem physicalLiftOne (f : ρ → tracelessSubmodule n) :
    S'.physicalLiftOne (formStar n ρ f) = formStar n β (S.physicalLiftOne f) := by
  simp only [BackgroundSystem.physicalLiftOne, LinearMap.comp_apply]
  rw [ringInverse_apply_formStar
    (T := S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose)
    (T' := S'.physicalMean ∘ₗ S'.physicalInverseOne ∘ₗ S'.physicalMeanTranspose) (fun g ↦ by
    simp only [LinearMap.comp_apply, h.physicalMeanTranspose, h.physicalInverseOne,
      h.physicalMean]), h.physicalMeanTranspose, h.physicalInverseOne]

theorem rowCurrentOne : S'.rowCurrentOne = formStar n ρ S.rowCurrentOne := by
  rw [BackgroundSystem.rowCurrentOne, BackgroundSystem.rowCurrentOne, h.rowWeight, h.bondWeight,
    h.current, pairingTranspose_formStar _ _ h.physicalLiftOne]

end IsSchwarzPair

end BackgroundSystem

/-! ### The region operators at the flat field -/

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

/-- `Ad 𝟏 = id` on `𝔰𝔩(n, ℂ)`. -/
theorem tracelessConj_one : tracelessConj n (1 : Matrix n n ℂ) = LinearMap.id :=
  LinearMap.ext fun X ↦ Subtype.ext (by
    rw [coe_tracelessConj_apply, Ring.inverse_one, one_mul, mul_one]
    rfl)

omit [DecidableEq ι] in
/-- **The covariant gradient at `𝐔 = 𝟏` intertwines the adjoint.** -/
theorem regionGradientOp_one_formStar (Y : Finset X) (ξ : ℝ) (f : ↥Y → tracelessSubmodule n) :
    regionGradientOp e Y ξ (1 : LatticeLink X ι → (Matrix n n ℂ)ˣ) (formStar n _ f) =
      formStar n _ (regionGradientOp e Y ξ 1 f) := by
  funext b
  simp only [regionGradientOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.one_apply, Units.val_one, tracelessConj_one,
    LinearMap.id_apply, formStar_apply, map_sub, slStar_smul, Complex.conj_ofReal]

omit [Fintype X] [DecidableEq ι] in
/-- **The Dirichlet Laplacian at `𝐔 = 𝟏` intertwines the adjoint.** -/
theorem regionLaplacianOp_one_formStar (Y : Finset X) (ξ : ℝ) (f : ↥Y → tracelessSubmodule n) :
    regionLaplacianOp e Y ξ (1 : LatticeLink X ι → (Matrix n n ℂ)ˣ) (formStar n _ f) =
      formStar n _ (regionLaplacianOp e Y ξ 1 f) := by
  funext x
  simp only [regionLaplacianOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.add_apply, Pi.one_apply, Units.val_one, inv_one,
    tracelessConj_one, formStar_apply, map_sub, map_sum, map_add, slStar_smul,
    Complex.conj_ofReal, map_natCast, map_mul, map_ofNat]
  congr 2
  refine sum_congr rfl fun ν _ ↦ ?_
  congr 1 <;> split_ifs <;> simp

/-- The commutator pairing with the zero current vanishes. -/
theorem commutatorPairing_zero : commutatorPairing (0 : Matrix n n ℂ) = 0 := by
  ext X Y
  simp [commutatorPairing_apply]

omit [DecidableEq ι] in
/-- **The bond part of the current form vanishes at `𝐉 = 0`.** -/
theorem currentBondPairing_zero (Y : Finset X) (w : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    currentBondPairing e Y w U (0 : LatticeLink X ι → Matrix n n ℂ) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  simp [currentBondPairing, commutatorPairing_zero, LinearMap.compl₁₂_apply]

omit [DecidableEq ι] in
/-- **The site part of the current form vanishes at `𝐉 = 0`.** -/
theorem currentSitePairing_zero (Y : Finset X) (w ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    currentSitePairing e Y w ξ U (0 : LatticeLink X ι → Matrix n n ℂ) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  simp [currentSitePairing, commutatorPairing_zero, LinearMap.compl₁₂_apply]

omit [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] in
/-- **`Ad (Θ u)` is the adjoint-conjugate of `Ad u`**: `(Θ u) X⋆ (Θ u)⁻¹ = (u X u⁻¹)⋆` for
`Θ u = (u⋆)⁻¹`. -/
theorem tracelessConj_unitsConjHom (u : (Matrix n n ℂ)ˣ) (X : tracelessSubmodule n) :
    tracelessConj n ((unitsConjHom u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) (slStar n X) =
      slStar n (tracelessConj n (u : Matrix n n ℂ) X) := by
  refine Subtype.ext ?_
  rw [coe_tracelessConj_apply, coe_slStar_apply, coe_slStar_apply, coe_tracelessConj_apply,
    Ring.inverse_unit, Ring.inverse_unit, unitsConjHom_apply, inv_inv, Units.coe_star_inv,
    Units.coe_star]
  simp only [star_mul, mul_assoc]

omit [DecidableEq ι] in
/-- **The covariant gradients at `U` and `Θ U` are adjoint-conjugate.** -/
theorem regionGradientOp_unitsConjHom_formStar (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : ↥Y → tracelessSubmodule n) :
    regionGradientOp e Y ξ (fun l ↦ unitsConjHom (U l)) (formStar n _ f) =
      formStar n _ (regionGradientOp e Y ξ U f) := by
  funext b
  simp only [regionGradientOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, formStar_apply, tracelessConj_unitsConjHom,
    map_sub, slStar_smul, Complex.conj_ofReal]

omit [Fintype X] [DecidableEq ι] in
/-- **The Dirichlet Laplacians at `U` and `Θ U` are adjoint-conjugate.** -/
theorem regionLaplacianOp_unitsConjHom_formStar (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : ↥Y → tracelessSubmodule n) :
    regionLaplacianOp e Y ξ (fun l ↦ unitsConjHom (U l)) (formStar n _ f) =
      formStar n _ (regionLaplacianOp e Y ξ U f) := by
  funext x
  simp only [regionLaplacianOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.add_apply, formStar_apply, map_sub, map_sum, map_add,
    slStar_smul, Complex.conj_ofReal, map_natCast, map_mul, map_ofNat]
  congr 2
  refine sum_congr rfl fun ν _ ↦ ?_
  congr 1 <;> split_ifs <;>
    simp [tracelessConj_unitsConjHom, ← map_inv]

/-- **The commutator pairing with the adjoint current is conjugated by the adjoint**:
`½ tr (i [X⋆, Y⋆] J⋆) = conj (½ tr (i [X, Y] J))`. -/
theorem commutatorPairing_star (J : Matrix n n ℂ) (X Y : tracelessSubmodule n) :
    commutatorPairing (star J) (slStar n X) (slStar n Y) = conj (commutatorPairing J X Y) := by
  have key : ((star (X : Matrix n n ℂ) * star (Y : Matrix n n ℂ) -
      star (Y : Matrix n n ℂ) * star (X : Matrix n n ℂ)) * star J).trace =
      -conj ((((X : Matrix n n ℂ) * Y - Y * X) * J).trace) := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
      star_mul, star_sub, star_mul, star_mul, Matrix.trace_mul_comm (star J), ← Matrix.trace_neg,
      ← neg_mul, neg_sub]
  rw [commutatorPairing_apply, commutatorPairing_apply, coe_slStar_apply, coe_slStar_apply, key,
    map_mul, map_div₀, Complex.conj_I, map_ofNat]
  ring

omit [DecidableEq ι] in
/-- **The bond parts of the current forms at `(U, J)` and `(Θ U, J⋆)` are conjugated by the
adjoint** (real weights). -/
theorem currentBondPairing_unitsConjHom_formStar (Y : Finset X) (w : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (J : LatticeLink X ι → Matrix n n ℂ)
    (f : ↥(innerBonds e Y) → tracelessSubmodule n) (g : ↥Y → tracelessSubmodule n) :
    currentBondPairing e Y w (fun l ↦ unitsConjHom (U l)) (fun l ↦ star (J l))
        (formStar n _ f) (formStar n _ g) = conj (currentBondPairing e Y w U J f g) := by
  simp only [currentBondPairing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.BilinForm.flip_apply,
    LinearMap.proj_apply, LinearMap.comp_apply, formStar_apply, tracelessConj_unitsConjHom,
    commutatorPairing_star,
    map_sum, smul_eq_mul, map_mul, map_sub, Complex.conj_ofReal]

omit [DecidableEq ι] in
/-- **The site parts of the current forms at `(U, J)` and `(Θ U, J⋆)` are conjugated by the
adjoint** (real weights; `regionGradientOp_unitsConjHom_formStar`). -/
theorem currentSitePairing_unitsConjHom_formStar (Y : Finset X) (w ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (J : LatticeLink X ι → Matrix n n ℂ)
    (f g : ↥Y → tracelessSubmodule n) :
    currentSitePairing e Y w ξ (fun l ↦ unitsConjHom (U l)) (fun l ↦ star (J l))
        (formStar n _ f) (formStar n _ g) = conj (currentSitePairing e Y w ξ U J f g) := by
  have hD := regionGradientOp_unitsConjHom_formStar e Y ξ U g
  simp only [currentSitePairing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply, LinearMap.comp_apply,
    hD, formStar_apply, commutatorPairing_star, map_sum, smul_eq_mul, map_mul, map_neg,
    Complex.conj_ofReal]

/-- The zero extension of a bond field intertwines the adjoint. -/
theorem innerExtend_formStar (Y : Finset X) (A : ↥(innerBonds e Y) → tracelessSubmodule n) :
    innerExtend n e Y (formStar n _ A) = formStar n _ (innerExtend n e Y A) := by
  funext l
  simp only [innerExtend, LinearMap.pi_apply, formStar_apply]
  split_ifs
  · rfl
  · simp

end Region

/-! ### The holomorphic Wilson action at the flat field -/

section Wilson

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] {A : Type*}
  [CStarAlgebra A] (e : ι → X)

omit [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] in
/-- `e^{iZ⋆} = Θ e^{iZ}` linkwise. -/
theorem expField_star (Z : LatticeLink X ι → A) :
    expField (fun l ↦ star (Z l)) = unitsConjHom ∘ expField Z := by
  funext l
  rw [Function.comp_apply, expField, expField, unitsConjHom_expUnit, star_smul, Complex.star_def,
    Complex.conj_I, neg_smul, neg_neg]

/-- **The weighted holomorphic Wilson action at the backgrounds `U` and `Θ U` is conjugation real**
for a trace with `τ(x⋆) = conj τ(x)` and real weights: `A(Θ U; Z⋆) = conj A(U; Z)`, since the
plaquette transports of `e^{iZ⋆} Θ U` are the `Θ`-images of those of `e^{iZ} U`
(`plaquetteHolonomy_unitsConjHom`) and the plaquette term is symmetric under `g ↦ g⁻¹`. -/
theorem weightedWilsonActionC_unitsConjHom_star (τ : A →L[ℂ] ℂ)
    (hτ : ∀ x, τ (star x) = conj (τ x)) (c : LatticePlaquette X ι → ℂ)
    (hc : ∀ p, conj (c p) = c p) (U : LatticeLink X ι → Aˣ) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c (fun l ↦ unitsConjHom (U l)) (fun l ↦ star (Z l)) =
      conj (weightedWilsonActionC e τ c U Z) := by
  have hfield : expField (fun l ↦ star (Z l)) *
      ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ fun l ↦ unitsConjHom (U l)) =
      unitsConjHom ∘ (expField Z * ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ U)) := by
    rw [expField_star]
    funext l
    have hu (u : Aˣ) : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits u = u :=
      Units.ext (by simp [MonoidHom.toHomUnits, Units.smul_def])
    simp only [Pi.mul_apply, Function.comp_apply, hu, map_mul]
  rw [weightedWilsonActionC, weightedWilsonActionC, hfield, map_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy_unitsConjHom, unitsConjHom_apply, inv_inv, Units.coe_star_inv,
    Units.coe_star, hτ, hτ, map_mul, hc, map_sub, map_div₀, map_add, map_ofNat, add_comm (conj _),
    ← hτ (1 : A), star_one]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The weighted holomorphic Wilson action at the flat background with the trace `½ tr` and real
weights is conjugation real**: `A(Z⋆) = conj A(Z)`, since the plaquette transports of `e^{iZ⋆}` are
the `Θ`-images of those of `e^{iZ}` and `½ tr (u⋆) = conj (½ tr u)`. -/
theorem weightedWilsonActionC_half_trace_one_star (c : LatticePlaquette X ι → ℂ)
    (hc : ∀ p, conj (c p) = c p) (Z : LatticeLink X ι → Matrix n n ℂ) :
    weightedWilsonActionC e ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) c
        (1 : LatticeLink X ι → (Matrix n n ℂ)ˣ) (fun l ↦ star (Z l)) =
      conj (weightedWilsonActionC e
        ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) c
        (1 : LatticeLink X ι → (Matrix n n ℂ)ˣ) Z) := by
  set τ := (2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap with hτdef
  have hτ (x : Matrix n n ℂ) : τ (star x) = conj (τ x) := by
    simp only [hτdef, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply, smul_eq_mul, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, map_mul, map_inv₀, map_ofNat]
    rfl
  rw [weightedWilsonActionC_flat, weightedWilsonActionC_flat, map_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [expField_star, plaquetteHolonomy_unitsConjHom, unitsConjHom_apply, inv_inv,
    Units.coe_star_inv, Units.coe_star, hτ, hτ, map_mul, hc, map_sub, map_div₀, map_add,
    map_ofNat, add_comm (conj _), ← hτ (1 : Matrix n n ℂ), star_one]

end Wilson

/-! ### The straightened iterates at the flat field -/

section Straightening

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- **At the flat field the straightening angle is the contour logarithm**:
`ζ(𝟏, a)(y, x) = x_1(a)(y, x)` (eq:straightening-maps and L38833 read the same relative contour
variable). -/
theorem straighteningAngle_one_eq_contourLog (a : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N)
    (m : ι → ℤ) :
    straighteningAngle L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a y m =
      contourLog L N 1 a y m :=
  rfl

/-- **The straightening vertex of the adjoint form is the `Θ`-image where the angles are
adjoint** (eq:straightening-maps, L18743–18745): if `ζ(W', a⋆)(y, x) = ζ(W, a)(y, x)⋆` on the
block of `y`, then `𝗏(W', a⋆)(y) = Θ 𝗏(W, a)(y)` (`W' = W = 𝟏` at the flat field,
`W' = Θ W` at a special field). -/
theorem straighteningVertex_formStar_of
    {W W' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (L * N))} {y : ι → ZMod N}
    (hζ : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N W' (formStar n _ a) y m = star (straighteningAngle L N W a y m)) :
    straighteningVertex L N W' (formStar n _ a) y =
      unitsConjHom (straighteningVertex L N W a y) := by
  unfold straighteningVertex
  rw [sum_congr rfl hζ, ← star_sum, unitsConjHom_expUnit]
  congr 1
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg, ← Complex.coe_smul,
    ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

variable [NeZero L] [NeZero N]

/-- The contour logarithm at `𝟏` is holomorphic at `a = 0`. -/
theorem analyticAt_contourLog_one_zero [Nonempty n] (y : ι → ZMod N) (m : ι → ℤ) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦ contourLog L N 1 a y m) 0 := by
  have hA := analyticAt_complexContourMean (Pi.single · 1)
    (fun B : Form ι n (ι → ZMod (L * N)) ↦ expField fun l ↦ (B l : Matrix n n ℂ)) (p := 0)
    (fun l ↦ analyticAt_coe_expField_coe l 0) (torusBlockCenter L N y) m
    (fun Γ _ Γ' _ ↦ by rw [expField_coe_zero_form]; simp)
  have h0 : complexContourMean (Pi.single · 1)
      (expField fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) :
        Matrix n n ℂ)) (torusBlockCenter L N y) m = 1 := by
    rw [expField_coe_zero_form, complexContourMean_one]
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by rw [h0]; exact Metric.mem_ball_self one_pos)).comp
    hA
  refine (hlog.fun_const_smul (c := -Complex.I)).congr (Eventually.of_forall fun a ↦ ?_)
  unfold contourLog contourRatio
  beta_reduce
  rw [expUnit_smul_coe_mul_one, complexContourMean_one, Ring.inverse_one, mul_one]
  rfl

/-- The block average of `e^{ia}` is holomorphic at `a = 0`. -/
theorem analyticAt_coe_complexBlockAverage_expField_zero [Nonempty n]
    (c : LatticeLink (ι → ZMod N) ι) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦
      ((complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ)) 0 :=
  analyticAt_coe_complexBlockAverage (c := c)
    (fun B : Form ι n (ι → ZMod (L * N)) ↦ expField fun l ↦ (B l : Matrix n n ℂ)) (p := 0)
    (fun l ↦ analyticAt_coe_expField_coe l 0)
    (by rw [expField_coe_zero_form]; exact one_mem_complexBlockAverageDomain c)

/-- The argument of the logarithm of the one-step straightened average at `𝟏`,
`𝗏(c₋)⁻¹ 𝓜(e^{ia})(c) 𝗏(c₊)`, lies in the disc of the logarithm with `‖log‖ < log 2` for `a`
near `0`. -/
theorem eventually_straighteningStep_arg_one [Nonempty n] (c : LatticeLink (ι → ZMod N) ι) :
    ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      ‖(((straighteningVertex L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a
            c.site)⁻¹ *
          complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c *
          straighteningVertex L N 1 a (c.site + Pi.single c.dir 1) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) - 1‖ < 1 ∧
      ‖seriesLog ℂ (((straighteningVertex L N
            (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a c.site)⁻¹ *
          complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c *
          straighteningVertex L N 1 a (c.site + Pi.single c.dir 1) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)‖ < Real.log 2 := by
  have hv (y : ι → ZMod N) := analyticAt_straighteningVertex L
    (fun _ : Form ι n (ι → ZMod (L * N)) ↦ (1 : LatticeLink (ι → ZMod (L * N)) ι →
      (Matrix n n ℂ)ˣ)) id (p := 0) y (fun m _ ↦ by
        simpa only [straighteningAngle_one_eq_contourLog, id] using
          analyticAt_contourLog_one_zero (L := L) (N := N) y m)
  have hA : AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦
      (((straighteningVertex L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a
            c.site)⁻¹ *
          complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c *
          straighteningVertex L N 1 a (c.site + Pi.single c.dir 1) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)) 0 := by
    have h := ((hv c.site).2.mul (analyticAt_coe_complexBlockAverage_expField_zero c)).mul
      (hv (c.site + Pi.single c.dir 1)).1
    refine h.congr (Eventually.of_forall fun a ↦ ?_)
    simp only [Pi.mul_apply, id, Units.val_mul]
  have h0 : (((straighteningVertex L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
          (0 : Form ι n (ι → ZMod (L * N))) c.site)⁻¹ *
        complexBlockAverage L N (expField fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l :
          tracelessSubmodule n) : Matrix n n ℂ)) c *
        straighteningVertex L N 1 0 (c.site + Pi.single c.dir 1) : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) = 1 := by
    rw [expField_coe_zero_form, complexBlockAverage_one, straighteningVertex_one_zero,
      straighteningVertex_one_zero, inv_one, mul_one, mul_one, Units.val_one]
  have hc : Tendsto (fun a : Form ι n (ι → ZMod (L * N)) ↦
      (((straighteningVertex L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a
            c.site)⁻¹ *
          complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c *
          straighteningVertex L N 1 a (c.site + Pi.single c.dir 1) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)) (𝓝 0) (𝓝 1) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [h0] at h
  have hlog : Tendsto (seriesLog ℂ) (𝓝 (1 : Matrix n n ℂ)) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ) (Metric.mem_ball_self one_pos))
      |>.continuousAt
    rwa [ContinuousAt, seriesLog_one] at h
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) one_pos),
    (hlog.comp hc).eventually (Metric.ball_mem_nhds (0 : Matrix n n ℂ)
      (Real.log_pos one_lt_two))] with a h1 h2
  exact ⟨by simpa [dist_eq_norm] using h1, by simpa [dist_eq_norm] using h2⟩

/-- **The one-step straightened average at `𝟏` intertwines the adjoint near `a = 0`**:
`𝒬¹(𝟏, a⋆) = 𝒬¹(𝟏, a)⋆` (eq:straightening-maps with the real logarithm series). -/
theorem eventually_straighteningStep_one_formStar :
    ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      straighteningStep L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
        (formStar n _ a) = formStar n _ (straighteningStep L N 1 a) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun a ↦ Subsingleton.elim _ _
  have hζ : ∀ᶠ a : Form ι n (ι → ZMod (L * N)) in 𝓝 0, ∀ y, ∀ m ∈ (blockOffsets L :
      Finset (ι → ℤ)), straighteningAngle L N (1 : LatticeLink (ι → ZMod (L * N)) ι →
        (Matrix n n ℂ)ˣ) (formStar n _ a) y m = star (straighteningAngle L N 1 a y m) := by
    rw [eventually_all]
    intro y
    rw [eventually_all_finset]
    intro m _
    simpa only [straighteningAngle_one_eq_contourLog] using
      eventually_contourLog_one_formStar (L := L) (N := N) y m
  filter_upwards [hζ, eventually_all.2 fun c ↦
      eventually_complexBlockLoop_expField (L := L) (N := N) c,
    eventually_all.2 fun c ↦ eventually_straighteningStep_arg_one (L := L) (N := N) c]
    with a hζ hW harg
  funext c
  have hv (y : ι → ZMod N) : straighteningVertex L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (formStar n _ a) y =
        unitsConjHom (straighteningVertex L N 1 a y) :=
    straighteningVertex_formStar_of (hζ y)
  have hM : complexBlockAverage L N (expField (fun l ↦ (formStar n _ a l : Matrix n n ℂ)) *
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)) c =
        unitsConjHom (complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c) := by
    rw [mul_one, expField_coe_formStar]
    exact complexBlockAverage_unitsConjHom _ c (hW c)
  obtain ⟨u, hu⟩ : ∃ u, (straighteningVertex L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) a c.site)⁻¹ *
        complexBlockAverage L N (expField fun l ↦ (a l : Matrix n n ℂ)) c *
        straighteningVertex L N 1 a (c.site + Pi.single c.dir 1) = u := ⟨_, rfl⟩
  have harg' := harg c
  rw [hu] at harg'
  unfold straighteningStep
  rw [formStar_apply, hv, hv, hM, complexBlockAverage_one, inv_one, mul_one, mul_one, mul_one,
    ← map_inv, ← map_mul, ← map_mul, hu, coe_unitsConjHom, Ring.inverse_unit, seriesLog_star,
    seriesLog_units_inv harg'.1 harg'.2, ← toTraceless_star]
  congr 1
  simp only [star_neg, smul_neg, neg_smul, neg_neg, star_smul, Complex.star_def, Complex.conj_I]

/-- The one-step straightened average at `𝟏` is continuous at `a = 0`, with `𝒬¹(𝟏, 0) = 0`. -/
theorem tendsto_straighteningStep_one_zero [Nonempty n] :
    Tendsto (straighteningStep L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ))
      (𝓝 0) (𝓝 0) := by
  have hA : AnalyticAt ℂ (straighteningStep L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)) 0 :=
    analyticAt_pi_iff.2 fun c ↦ analyticAt_straighteningStep L
      (fun _ : Form ι n (ι → ZMod (L * N)) ↦ (1 : LatticeLink (ι → ZMod (L * N)) ι →
        (Matrix n n ℂ)ˣ)) id (fun _ ↦ analyticAt_const)
      (fun l ↦ ((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l)).analyticAt 0)
      (straighteningStepDefined_one_zero L N c)
  have h := hA.continuousAt
  rwa [ContinuousAt, straighteningStep_one_zero] at h

/-- **The straightened iterates at the flat field intertwine the adjoint near `a = 0`**:
`𝒬_k(𝟏; a⋆) = 𝒬_k(𝟏; a)⋆` (eq:flat-straightened-recursion at `𝐔 = 𝟏`, every step
`𝒬¹(𝟏, ·)` intertwining the adjoint near `0` and continuous there). -/
theorem eventually_straightenedIterate_one_formStar (m : ℕ) : ∀ k : ℕ,
    ∀ᶠ a : Form ι n (ι → ZMod (towerSize L N (m + k))) in 𝓝 0,
      straightenedIterate L N m k
          (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
          (formStar n _ a) =
        formStar n _ (straightenedIterate L N m k 1 a)
  | 0 => Eventually.of_forall fun _ ↦ rfl
  | k + 1 => by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Eventually.of_forall fun a ↦ Subsingleton.elim _ _
    have ih := eventually_straightenedIterate_one_formStar m k
    have hstep := eventually_straighteningStep_one_formStar (L := L) (N := towerSize L N (m + k))
      (ι := ι) (n := n)
    have hcont := tendsto_straighteningStep_one_zero (L := L) (N := towerSize L N (m + k))
      (ι := ι) (n := n)
    filter_upwards [hstep, hcont.eventually ih] with a ha hia
    change straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ))
        (straighteningStep L (towerSize L N (m + k)) 1 (formStar n _ a)) =
      formStar n _ (straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ))
        (straighteningStep L (towerSize L N (m + k)) 1 a))
    rw [complexBlockAverage_one_eq, ha, hia]

end Straightening

/-! ### The background system at the flat pair -/

section Flat

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (L N K : ℕ) [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem cast_one_field {a b : ℕ} (h : a = b) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h)
      (1 : LatticeLink (ι → ZMod a) ι → (Matrix n n ℂ)ˣ) = 1 := by
  subst h
  rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem cast_formStar {a b : ℕ} (h : a = b) (v : Form ι n (ι → ZMod a)) :
    cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) (formStar n _ v) =
      formStar n _ (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) v) := by
  subst h
  rfl

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] [NeZero L] [NeZero N] in
theorem tendsto_cast_form_zero {a b : ℕ} (h : a = b) :
    Tendsto (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h)) (𝓝 0) (𝓝 0) := by
  subst h
  exact tendsto_id

omit [NeZero L] [NeZero N] in
/-- **The ordered scalar mean at `𝐔 = 𝟏` intertwines the adjoint** (`T_𝟏 = 𝟏`,
`scalarTransport_one`). -/
theorem orderedScalarMean_one_formStar (Ω : ℕ → Finset (BareSite ι L N K))
    (f : ↥(Ω 0) → tracelessSubmodule n) :
    orderedScalarMean L N K Ω (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
        (formStar n _ f) =
      formStar n _ (orderedScalarMean L N K Ω 1 f) := by
  funext y
  simp only [orderedScalarMean, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply,
    cast_one_field (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2)), scalarTransport_one,
    tracelessConj_one, LinearMap.id_apply, formStar_apply, map_sum, slStar_smul,
    Complex.conj_ofReal]

/-- **The physical constraint at `𝐔 = 𝟏` intertwines the adjoint near `A = 0`**
(`eventually_straightenedIterate_one_formStar` at every row). -/
theorem eventually_physicalConstraint_one_formStar (Ω : ℕ → Finset (BareSite ι L N K)) :
    ∀ᶠ A : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) in 𝓝 0,
      physicalConstraint L N K Ω (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
          (formStar n _ A) =
        formStar n _ (physicalConstraint L N K Ω 1 A) := by
  have hcont (c : RowIndex (reducedRows L N K Ω)) :
      Tendsto (fun A : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) ↦
        cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s))
          (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)))
          (((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A)) (𝓝 0)
        (𝓝 0) := by
    have h1 : Tendsto (fun A : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) ↦
        ((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A) (𝓝 0) (𝓝 0) := by
      have h := ((LinearMap.toContinuousLinearMap (innerExtend n (Pi.single · 1) (Ω 0))).continuous
        |>.const_smul ((levelSpacing L K : ℝ) : ℂ)).tendsto 0
      rw [Pi.smul_apply, map_zero, smul_zero] at h
      exact h
    exact (tendsto_cast_form_zero (ι := ι) (n := n)
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2))).comp h1
  refine (eventually_all.2 fun c ↦ (hcont c).eventually
    (eventually_straightenedIterate_one_formStar (L := L) (N := N) c.1 (K - c.1))).mono
    fun A hA ↦ ?_
  funext c
  simp only [physicalConstraint, formStar_apply,
    cast_one_field (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2))]
  rw [innerExtend_formStar, ← formStar_real_smul,
    cast_formStar (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)), hA c, formStar_apply,
    slStar_smul, Complex.conj_ofReal]

/-- **The region action at `𝐔 = 𝟏` is conjugation real**: `S(A⋆) = conj S(A)`
(eq:small-system-quadratic-operators at the flat field). -/
theorem regionActionIn_one_formStar (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    regionActionIn L N K Ω amb (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
        (formStar n _ A) =
      conj (regionActionIn L N K Ω amb 1 A) := by
  unfold regionActionIn
  have hZ : (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
      (innerExtend n (Pi.single · 1) (Ω 0) (formStar n _ A) l : Matrix n n ℂ)) =
      fun l ↦ star (((levelSpacing L K : ℝ) : ℂ) •
        (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) := by
    funext l
    rw [innerExtend_formStar, formStar_apply, coe_slStar_apply, star_smul, Complex.star_def,
      Complex.conj_ofReal]
  rw [hZ]
  exact weightedWilsonActionC_half_trace_one_star _ _ (fun p ↦ by
    split_ifs <;> simp) _

/-- **The region actions at `U` and `Θ U` are conjugation real**: `A ↦ ξ⁻¹ ∑ a_p(e^{iξA} 𝐔)` at
`(Θ 𝐔, A⋆)` is the conjugate of its value at `(𝐔, A)` (the trace `½ tr`, real weights). -/
theorem regionActionIn_unitsConjHom_formStar (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    regionActionIn L N K Ω amb (fun l ↦ unitsConjHom (U l)) (formStar n _ A) =
      conj (regionActionIn L N K Ω amb U A) := by
  unfold regionActionIn
  have hZ : (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
      (innerExtend n (Pi.single · 1) (Ω 0) (formStar n _ A) l : Matrix n n ℂ)) =
      fun l ↦ star (((levelSpacing L K : ℝ) : ℂ) •
        (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) := by
    funext l
    rw [innerExtend_formStar, formStar_apply, coe_slStar_apply, star_smul, Complex.star_def,
      Complex.conj_ofReal]
  have hτ (x : Matrix n n ℂ) :
      ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) (star x) =
        conj (((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) x) := by
    simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply, smul_eq_mul, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, map_mul, map_inv₀, map_ofNat]
    rfl
  rw [hZ]
  exact weightedWilsonActionC_unitsConjHom_star _ _ hτ _ (fun p ↦ by split_ifs <;> simp) _ _

/-- **The background systems at `Q` and `Θ Q` are adjoint-conjugate if the ordered scalar mean and
the physical constraint are** (the real structure of `sec:background-inverses`, L25769–25826, at a
general pair `Q = (𝐔, 𝐉)`, `Θ Q = ((𝐔⋆)⁻¹, 𝐉⋆)`; reduction to `hscalar` and `hphys`): the
weights, the top coefficients and the row scale are those of `Q`; `Δ°`, `D`
(`regionLaplacianOp_unitsConjHom_formStar`, `regionGradientOp_unitsConjHom_formStar`), the
Hessian form (`regionActionIn_unitsConjHom_formStar`, `fderiv_fderiv_apply_semiconj`), the current
forms (`currentBondPairing_unitsConjHom_formStar`, `currentSitePairing_unitsConjHom_formStar`) and
the current (`toTraceless_star`) are adjoint-conjugate at every pair; the ordered scalar mean `Q'`
is `hscalar`; the physical average `Q` and the second derivative `C^{(2)}` follow from `hphys`, the
physical constraint near `A = 0` (`fderiv_apply_semiconj`, `fderiv_fderiv_apply_semiconj`).
Witness: at `P₀ = (𝟏, 0)` both premises hold (`backgroundSystemIn_isSchwarz_one_zero`); at every
`SL(2, ℂ)`-valued pair they hold on the source domains of the local maps
(`backgroundSystemIn_isSchwarzPair_of_det`). -/
theorem backgroundSystemIn_isSchwarzPair (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (Q : Pair ι n (BareSite ι L N K))
    (hscalar : ∀ f : ↥(Ω 0) → tracelessSubmodule n,
      orderedScalarMean L N K Ω (configPairConj Q).1 (formStar n _ f) =
        formStar n _ (orderedScalarMean L N K Ω Q.1 f))
    (hphys : ∀ᶠ A : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) in 𝓝 0,
      physicalConstraint L N K Ω (configPairConj Q).1 (formStar n _ A) =
        formStar n _ (physicalConstraint L N K Ω Q.1 A)) :
    (backgroundSystemIn L N K Ω amb Q).IsSchwarzPair
      (backgroundSystemIn L N K Ω amb (configPairConj Q)) where
  siteWeight := rfl
  bondWeight := rfl
  topWeight := rfl
  rowWeight := rfl
  topCoefficient := rfl
  rowScale := rfl
  laplacian f := regionLaplacianOp_unitsConjHom_formStar _ _ _ Q.1 f
  gradient f := regionGradientOp_unitsConjHom_formStar _ _ _ Q.1 f
  scalarMean := hscalar
  physicalMean f := by
    have := fderiv_apply_semiconj (𝕜 := ℂ)
      (σ := formStar n ↥(innerBonds (Pi.single · 1) (Ω 0)))
      (τ := formStar n (RowIndex (reducedRows L N K Ω))) formStar_smul formStar_smul
      (formStar_involutive _) (formStar_involutive _)
      (f₁ := physicalConstraint L N K Ω (configPairConj Q).1)
      (f₂ := physicalConstraint L N K Ω Q.1) (x := 0) hphys f
    rw [map_zero] at this
    exact this
  actionForm f g := by
    have := fderiv_fderiv_apply_semiconj (𝕜 := ℂ)
      (σ := formStar n ↥(innerBonds (Pi.single · 1) (Ω 0)))
      (τ := Complex.conjCLE.toContinuousLinearMap) formStar_smul
      (fun c w ↦ by simp [smul_eq_mul]) (formStar_involutive _)
      (fun z ↦ by simp) (f₁ := regionActionIn L N K Ω amb (configPairConj Q).1)
      (f₂ := regionActionIn L N K Ω amb Q.1) (x := 0)
      (Eventually.of_forall fun A ↦ by
        change regionActionIn L N K Ω amb (fun l ↦ unitsConjHom (Q.1 l)) (formStar n _ A) =
          conj (regionActionIn L N K Ω amb Q.1 A)
        exact regionActionIn_unitsConjHom_formStar L N K Ω amb Q.1 A) g f
    rw [map_zero] at this
    change (fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb (configPairConj Q).1)) 0)
        (formStar n _ f) (formStar n _ g) =
      conj ((fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb Q.1)) 0) f g)
    simpa using this
  meanSecond f g := by
    have := fderiv_fderiv_apply_semiconj (𝕜 := ℂ)
      (σ := formStar n ↥(innerBonds (Pi.single · 1) (Ω 0)))
      (τ := formStar n (RowIndex (reducedRows L N K Ω))) formStar_smul formStar_smul
      (formStar_involutive _) (formStar_involutive _)
      (f₁ := physicalConstraint L N K Ω (configPairConj Q).1)
      (f₂ := physicalConstraint L N K Ω Q.1) (x := 0) hphys g f
    rw [map_zero] at this
    exact this
  currentBondForm f g := currentBondPairing_unitsConjHom_formStar _ _ _ Q.1 Q.2 f g
  currentSiteForm f g := currentSitePairing_unitsConjHom_formStar _ _ _ _ Q.1 Q.2 f g
  current := funext fun b ↦ toTraceless_star (Q.2 b.1)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The trivial pair is fixed by `Θ`: `Θ (𝟏, 0) = ((𝟏⋆)⁻¹, 0⋆) = (𝟏, 0)`. -/
theorem configPairConj_one_zero :
    configPairConj ((1, 0) : Pair ι n (BareSite ι L N K)) = (1, 0) :=
  Prod.ext (funext fun _ ↦ by simp [configPairConj]) (funext fun _ ↦ by simp [configPairConj])

/-- **The background system of every region sequence at the flat pair `P₀ = (𝟏, 0)` is
Schwarz-symmetric** (L59285–59286: the real structure of the step at `P₀`;
`backgroundSystemIn_isSchwarzPair` at `Θ P₀ = P₀`, with `orderedScalarMean_one_formStar` and
`eventually_physicalConstraint_one_formStar`). -/
theorem backgroundSystemIn_isSchwarz_one_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) :
    (backgroundSystemIn L N K Ω amb ((1, 0) : Pair ι n (BareSite ι L N K))).IsSchwarz := by
  have h := backgroundSystemIn_isSchwarzPair L N K Ω amb ((1, 0) : Pair ι n (BareSite ι L N K))
    (by rw [configPairConj_one_zero]; exact orderedScalarMean_one_formStar L N K Ω)
    (by rw [configPairConj_one_zero]; exact eventually_physicalConstraint_one_formStar L N K Ω)
  rwa [configPairConj_one_zero] at h

end Flat

/-! ### The background system at a special pair -/

section SpecialTower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The straightening angle at `Θ W` and `a⋆` is the adjoint where the contour means are
special** (eq:straightening-maps, L18741–18742; `Gᶜ = SL(2, ℂ)`, L1226–1230): the contour means of
`Θ W` and of `e^{ia⋆} Θ W = Θ (e^{ia} W)` are `Θ W(y, x)` and `Θ W̃(y, x)`
(`complexContourMean_unitsConjHom`, `expField_coe_formStar`), so the relative contour variable is
`Θ (W̃(y, x) W(y, x)⁻¹)`, special, and `log (Θ u) = -(log u)⋆`
(`seriesLog_coe_unitsConjHom_of_det_eq_one`): `ζ(Θ W, a⋆)(y, x) = ζ(W, a)(y, x)⋆`. -/
theorem straighteningAngle_unitsConjHom_formStar_of_det
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (a : Form ι (Fin 2) (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ)
    (hd₁ : (complexContourMean (Pi.single · 1)
      (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) (torusBlockCenter L N y) m).det = 1)
    (hd₂ : (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m).det = 1) :
    straighteningAngle L N (fun l ↦ unitsConjHom (W l)) (formStar (Fin 2) _ a) y m =
      star (straighteningAngle L N W a y m) := by
  obtain ⟨u, hu⟩ := isUnit_complexContourMean_of_units (Pi.single · 1)
    (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) (torusBlockCenter L N y) m
  obtain ⟨v, hv⟩ :=
    isUnit_complexContourMean_of_units (Pi.single · 1) W (torusBlockCenter L N y) m
  have hW : expField (fun l ↦ (formStar (Fin 2) _ a l : Matrix (Fin 2) (Fin 2) ℂ)) *
      (fun l ↦ unitsConjHom (W l)) =
      fun l ↦ unitsConjHom ((expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) l) := by
    rw [expField_coe_formStar]
    funext l
    simp only [Pi.mul_apply, map_mul]
  have hdet : ((u * v⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, hu, hd₁, det_coe_inv_eq_one (by rw [hv]; exact hd₂),
      one_mul]
  unfold straighteningAngle
  rw [hW, complexContourMean_unitsConjHom, complexContourMean_unitsConjHom, ← hu, ← hv,
    ← coe_unitsConjHom, ← coe_unitsConjHom, Ring.inverse_unit, Ring.inverse_unit,
    ← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul,
    seriesLog_coe_unitsConjHom_of_det_eq_one hdet]
  simp only [star_neg, smul_neg, neg_smul, neg_neg, star_smul, Complex.star_def, Complex.conj_I]

/-- **The one-step straightened average of a special field is `Θ`-equivariant on its domain**
(eq:straightening-maps, L18741–18749; its domain L18737–18739; `Gᶜ = SL(2, ℂ)`, L1226–1230):
`𝒬¹(Θ W, a⋆)(c) = 𝒬¹(W, a)(c)⋆` for every `SL(2, ℂ)`-valued field `W` and form `a` with
`𝒬¹(W, a)(c)` defined (`straighteningStepDefined`). The contour means at both end points are special
(`det_complexContourMean_eq_one`), so the angles are adjoint
(`straighteningAngle_unitsConjHom_formStar_of_det`) and traceless, and the vertices are special
`Θ`-images; the block averages of `W` and `e^{ia} W` are special and `Θ`-equivariant
(`det_coe_complexBlockAverage_eq_one`, `complexBlockAverage_unitsConjHom_of_mem_domain`); so the
argument of the logarithm is `Θ u` for a special `u`
(`seriesLog_coe_unitsConjHom_of_det_eq_one`). -/
theorem straighteningStep_unitsConjHom_formStar_of_det
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    {a : Form ι (Fin 2) (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (hdet : ∀ l, (W l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hst : straighteningStepDefined L N W a c) :
    straighteningStep L N (fun l ↦ unitsConjHom (W l)) (formStar (Fin 2) _ a) c =
      slStar (Fin 2) (straighteningStep L N W a c) := by
  obtain ⟨hW, hW', hR, -⟩ := hst
  have hdet' (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ((expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) l :
        Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul,
      det_coe_expField_eq_one (Z := fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ))
        (fun l ↦ LinearMap.mem_ker.1 (a l).2), hdet, one_mul]
  have hcm (y : ι → ZMod N) (hy : y ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N)))
      (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      (complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) *
          W) (torusBlockCenter L N y) m).det = 1 ∧
        (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m).det = 1 := by
    rcases hy with rfl | hy
    · exact ⟨det_complexContourMean_eq_one _ hdet' _ m
          (fun Γ hΓ Γ' hΓ' ↦ ((hW' m hm).1 Γ hΓ Γ' hΓ').le) (by simp),
        det_complexContourMean_eq_one _ hdet _ m
          (fun Γ hΓ Γ' hΓ' ↦ ((hW m hm).1 Γ hΓ Γ' hΓ').le) (by simp)⟩
    · rw [Set.mem_singleton_iff.1 hy, torusBlockCenter_add_single]
      exact ⟨det_complexContourMean_eq_one _ hdet' _ m
          (fun Γ hΓ Γ' hΓ' ↦ ((hW' m hm).2.1 Γ hΓ Γ' hΓ').le) (by simp),
        det_complexContourMean_eq_one _ hdet _ m
          (fun Γ hΓ Γ' hΓ' ↦ ((hW m hm).2.1 Γ hΓ Γ' hΓ').le) (by simp)⟩
  have hv (y : ι → ZMod N) (hy : y ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N))) :
      straighteningVertex L N (fun l ↦ unitsConjHom (W l)) (formStar (Fin 2) _ a) y =
        unitsConjHom (straighteningVertex L N W a y) :=
    straighteningVertex_formStar_of fun m hm ↦
      straighteningAngle_unitsConjHom_formStar_of_det W a y m (hcm y hy m hm).1 (hcm y hy m hm).2
  have hvdet (y : ι → ZMod N)
      (hy : y ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N))) :
      ((straighteningVertex L N W a y : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    have htr : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        (straighteningAngle L N W a y m).trace = 0 := fun m hm ↦ by
      have hd : (complexContourMean (Pi.single · 1)
          (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) (torusBlockCenter L N y) m *
          Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m)).det =
            1 := by
        rw [Matrix.det_mul, (hcm y hy m hm).1, ← Matrix.nonsing_inv_eq_ringInverse,
          Matrix.det_nonsing_inv, (hcm y hy m hm).2, Ring.inverse_one, one_mul]
      unfold straighteningAngle
      rw [Matrix.trace_smul,
        Matrix.trace_seriesLog_eq_zero_of_det_eq_one (hR y hy m hm) hd (by simp), smul_zero]
    unfold straighteningVertex
    rw [coe_expUnit, Matrix.det_exp_l2Op, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_sum, Finset.sum_eq_zero htr, smul_zero, smul_zero, Complex.exp_zero]
  have hlo : c.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N)) :=
    Set.mem_insert _ _
  have hhi : c.site + Pi.single c.dir 1 ∈
      ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N)) :=
    Set.mem_insert_of_mem _ rfl
  have hWe : expField (fun l ↦ (formStar (Fin 2) _ a l : Matrix (Fin 2) (Fin 2) ℂ)) *
      (fun l ↦ unitsConjHom (W l)) =
      fun l ↦ unitsConjHom ((expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) l) := by
    rw [expField_coe_formStar]
    funext l
    simp only [Pi.mul_apply, map_mul]
  have hM := complexBlockAverage_unitsConjHom_of_mem_domain W c (fun l _ ↦ hdet l) hW
  have hM' := complexBlockAverage_unitsConjHom_of_mem_domain
    (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) c (fun l _ ↦ hdet' l) hW'
  have hu : (((straighteningVertex L N W a c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix (Fin 2) (Fin 2) ℂ)) * W) c *
      straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
      (complexBlockAverage L N W c)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp only [Units.val_mul, Matrix.det_mul, det_coe_inv_eq_one (hvdet _ hlo),
      det_coe_complexBlockAverage_eq_one hdet' hW' (by simp), hvdet _ hhi,
      det_coe_inv_eq_one (det_coe_complexBlockAverage_eq_one hdet hW (by simp)), mul_one]
  simp only [straighteningStep]
  rw [hWe, hv _ hlo, hv _ hhi, hM', hM, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    seriesLog_coe_unitsConjHom_of_det_eq_one hu, ← toTraceless_star]
  congr 1
  simp only [star_neg, smul_neg, neg_smul, neg_neg, star_smul, Complex.star_def, Complex.conj_I]

/-- **The straightened iterates of a special field are `Θ`-equivariant on their domain**
(eq:flat-straightened-recursion, L18780–18784, with
`straighteningStep_unitsConjHom_formStar_of_det` at every step and
`complexBlockAverage_unitsConjHom_of_mem_domain` for the bases `𝓜^j 𝐔`):
`𝒬_k(Θ 𝐔; a⋆)(c) = 𝒬_k(𝐔; a)(c)⋆` on `straightenedIterateDefined` for every `SL(2, ℂ)`-valued
field `𝐔` (the bases are special on the determining links, `det_coe_complexBlockAverage_eq_one`,
and the iterate reads them only there, `straightenedIterate_congr_field`). -/
theorem straightenedIterate_unitsConjHom_formStar_of_det (m : ℕ) : ∀ (k : ℕ)
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    {a : Form ι (Fin 2) (ι → ZMod (towerSize L N (m + k)))}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
    straightenedIterateDefined L N m k U a c →
    straightenedIterate L N m k (fun l ↦ unitsConjHom (U l)) (formStar (Fin 2) _ a) c =
      slStar (Fin 2) (straightenedIterate L N m k U a c)
  | 0, _, _, _, _, _ => rfl
  | k + 1, U, a, c, hU, hdef => by
    classical
    obtain ⟨hst, hdef'⟩ := hdef
    let V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      fun l ↦ if l ∈ determiningLinks L N m k c then
        complexBlockAverage L (towerSize L N (m + k)) U l else 1
    have hVW : ∀ l ∈ determiningLinks L N m k c,
        V l = complexBlockAverage L (towerSize L N (m + k)) U l := fun l hl ↦ by
      simp [V, hl]
    have hV : ∀ l, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · rw [hVW l hl]
        exact det_coe_complexBlockAverage_eq_one hU (hst l hl).1 (by simp)
      · simp [V, hl]
    have hM : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) (fun l ↦ unitsConjHom (U l)) l =
          unitsConjHom (V l) := fun l hl ↦ by
      rw [hVW l hl]
      exact complexBlockAverage_unitsConjHom_of_mem_domain U l (fun l' _ ↦ hU l') (hst l hl).1
    have hS : ∀ l ∈ determiningLinks L N m k c,
        straighteningStep L (towerSize L N (m + k)) (fun l ↦ unitsConjHom (U l))
            (formStar (Fin 2) _ a) l =
          formStar (Fin 2) _ (straighteningStep L (towerSize L N (m + k)) U a) l := fun l hl ↦
      straighteningStep_unitsConjHom_formStar_of_det (L := L) (N := towerSize L N (m + k)) hU
        (hst l hl)
    have hc := straightenedIterate_congr_field m k hM hS
    have hc' := straightenedIterate_congr_field m k hVW
      (fun _ _ ↦ rfl : ∀ l ∈ determiningLinks L N m k c,
        straighteningStep L (towerSize L N (m + k)) U a l =
          straighteningStep L (towerSize L N (m + k)) U a l)
    have ih := straightenedIterate_unitsConjHom_formStar_of_det m k hV (hc'.2.2 hdef')
    change straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k))
        (fun l ↦ unitsConjHom (U l)))
        (straighteningStep L (towerSize L N (m + k)) (fun l ↦ unitsConjHom (U l))
          (formStar (Fin 2) _ a)) c =
      slStar (Fin 2) (straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k)) U)
        (straighteningStep L (towerSize L N (m + k)) U a) c)
    rw [hc.1, ih, hc'.1]

omit [NeZero L] [NeZero N] in
/-- **The ordered scalar transport is a unit**: a product of averaged contour variables of unit
fields (eq:flat-complex-scalar-transport, L18835–18838; `isUnit_complexContourMean_of_units`). -/
theorem isUnit_scalarTransport {n : Type*} [Fintype n] [DecidableEq n] (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (x : ι → ZMod (towerSize L N (m + k))), IsUnit (scalarTransport L N m k U x)
  | 0, _, _ => isUnit_one
  | k + 1, U, x => by
    change IsUnit (scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (torusBlockIndex L (towerSize L N (m + k)) x) *
      complexContourMean (Pi.single · 1) U
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x))
    exact (isUnit_scalarTransport m k _ _).mul (isUnit_complexContourMean_of_units _ _ _ _)

/-- **The ordered scalar transport of a special field is `Θ`-equivariant where the complex
iterates exist** (eq:flat-complex-scalar-transport, L18835–18838: every factor is an averaged
contour variable of `W_j = 𝓜^j 𝐔`; `complexContourMean_unitsConjHom` for the factors and
`complexBlockAverage_unitsConjHom_of_mem_domain` for the bases; the domain of
`scalarTransport_gaugeTransform`): `T_{Θ𝐔}(y, x) = Θ T_𝐔(y, x) = (T_𝐔(y, x)⋆)⁻¹` for every
`SL(2, ℂ)`-valued field `𝐔` whose `k`-fold complex iterate is defined at a link `c` at the block
of `x` (`complexLevelAverageDefined`). -/
theorem scalarTransport_unitsConjHom_of_det (m : ℕ) : ∀ (k : ℕ)
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    {x : ι → ZMod (towerSize L N (m + k))} {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    c.site = towerIndex L N (m + k) m x →
    (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
    complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N m k U c →
    scalarTransport L N m k (fun l ↦ unitsConjHom (U l)) x =
      star (Ring.inverse (scalarTransport L N m k U x))
  | 0, _, _, _, _, _, _ => by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = star (Ring.inverse 1)
    rw [Ring.inverse_one, star_one]
  | k + 1, U, x, c, hx, hU, hdef => by
    classical
    obtain ⟨hst, hdef'⟩ := hdef
    have hb : c.site = towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) x) :=
      hx.trans (towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_add_right m k) x)
    let V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      fun l ↦ if l ∈ determiningLinks L N m k c then
        complexBlockAverage L (towerSize L N (m + k)) U l else 1
    have hVW : ∀ l ∈ determiningLinks L N m k c,
        V l = complexBlockAverage L (towerSize L N (m + k)) U l := fun l hl ↦ by
      simp [V, hl]
    have hV : ∀ l, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · rw [hVW l hl]
        exact det_coe_complexBlockAverage_eq_one hU (hst l hl) (by simp)
      · simp [V, hl]
    have hM : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) (fun l ↦ unitsConjHom (U l)) l =
          unitsConjHom (V l) := fun l hl ↦ by
      rw [hVW l hl]
      exact complexBlockAverage_unitsConjHom_of_mem_domain U l (fun l' _ ↦ hU l') (hst l hl)
    have hc1 := complexLevelAverage_congr (A := Matrix (Fin 2) (Fin 2) ℂ) m k (c := c) hVW
    have e1 := scalarTransport_congr_field m k hb hM
    have e2 := scalarTransport_congr_field m k hb hVW
    have ih := scalarTransport_unitsConjHom_of_det m k hb hV (hc1.2.2 hdef')
    have hW := complexContourMean_unitsConjHom (Pi.single · 1) U
      (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
      (torusBlockOffset L (towerSize L N (m + k)) x)
    change scalarTransport L N m k
        (complexBlockAverage L (towerSize L N (m + k)) (fun l ↦ unitsConjHom (U l)))
        (torusBlockIndex L (towerSize L N (m + k)) x) *
      complexContourMean (Pi.single · 1) (fun l ↦ unitsConjHom (U l))
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x) =
      star (Ring.inverse (scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (torusBlockIndex L (towerSize L N (m + k)) x) *
      complexContourMean (Pi.single · 1) U
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x)))
    rw [e1, ih, e2, hW]
    exact (star_ringInverse_mul (isUnit_scalarTransport m k _ _)
      (isUnit_complexContourMean_of_units _ _ _ _)).symm

end SpecialTower

section SpecialPair

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- The transport of `Θ 𝐔` along `s = t` is `Θ` of the transported field. -/
theorem cast_unitsConjHom_field {n : Type*} [Fintype n] [DecidableEq n] {s t : ℕ} (h : s = t)
    (U : LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h)
        (fun l ↦ unitsConjHom (U l)) =
      fun l ↦ unitsConjHom
        (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h) U l) := by
  subst h
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The transport of a special field along `s = t` is special. -/
theorem det_cast_field_eq_one {n : Type*} [Fintype n] [DecidableEq n] {s t : ℕ} (h : s = t)
    {U : LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, (U l : Matrix n n ℂ).det = 1) (l : LatticeLink (ι → ZMod t) ι) :
    ((cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h) U l :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  subst h
  exact hU l

variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- **The ordered scalar means at a special field `𝐔` and at `Θ 𝐔` are adjoint-conjugate where
the complex iterates exist** (YM3 L19290–19292 with eq:flat-complex-scalar-transport,
L18835–18838; "These definitions are made wherever the local maps exist", L19288–19290, the domain
of `orderedScalarMean_gaugeTransform`): `Q′(Θ 𝐔) λ⋆ = (Q′(𝐔) λ)⋆` for every `SL(2, ℂ)`-valued
field `𝐔` whose complex iterate from the bare level is defined at some link from every top
(`scalarTransport_unitsConjHom_of_det`, `tracelessConj_unitsConjHom`). -/
theorem orderedScalarMean_unitsConjHom_formStar_of_det (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hdet : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hU : ∀ y : TopIndex ι L N K Ω, ∃ μ : ι,
      finestComplexAverageDefined L N K y.1 U ⟨y.2.1, μ⟩)
    (f : ↥(Ω 0) → tracelessSubmodule (Fin 2)) :
    orderedScalarMean L N K Ω (fun l ↦ unitsConjHom (U l)) (formStar (Fin 2) _ f) =
      formStar (Fin 2) _ (orderedScalarMean L N K Ω U f) := by
  funext y
  obtain ⟨μ, hμ⟩ := hU y
  have hle : (y.1 : ℕ) ≤ K := Nat.le_of_lt_succ y.1.2
  have e := towerSize_eq_add_sub L N K hle
  have hμ' : complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N y.1 (K - y.1)
      (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
        (towerSize_eq_add_sub L N K hle)) U) ⟨y.2.1, μ⟩ := by
    have h := hμ
    rw [finestComplexAverageDefined, dite_eq_left hle] at h
    exact h
  rw [formStar_apply, orderedScalarMean_apply, orderedScalarMean_apply, slStar_smul,
    Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsite : (⟨y.2.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N y.1)) ι).site =
      towerIndex L N (y.1 + (K - y.1)) y.1 (cast (congrArg (fun s : ℕ ↦ ι → ZMod s)
        (towerSize_eq_add_sub L N K hle)) x.1) := by
    rw [towerIndex_castSite_eq hle, cast_site_eq_castSite e, castSite_castSite e]
    exact (mem_filter.1 hx).2.symm
  have hT := scalarTransport_unitsConjHom_of_det (L := L) (N := N) y.1 (K - y.1) hsite
    (det_cast_field_eq_one e hdet) hμ'
  obtain ⟨u, hu⟩ := isUnit_scalarTransport (L := L) (N := N) y.1 (K - y.1)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
      (towerSize_eq_add_sub L N K hle)) U)
    (cast (congrArg (fun s : ℕ ↦ ι → ZMod s) (towerSize_eq_add_sub L N K hle)) x.1)
  rw [cast_unitsConjHom_field e, hT, formStar_apply, ← hu, ← coe_unitsConjHom,
    tracelessConj_unitsConjHom]

/-- **The physical constraints at a special field `𝐔` and at `Θ 𝐔` are adjoint-conjugate on the
domain** (YM3 L19278–19281, the straightened iterates of `ξ A` read through the tower casts;
`straightenedIterate_unitsConjHom_formStar_of_det` at every row): `𝒬^{Θ𝐔}(A⋆) = 𝒬^𝐔(A)⋆` for every
`SL(2, ℂ)`-valued field `𝐔` and `A` with `physicalConstraintDefined` (the domain of
`physicalConstraint_gaugeTransform`). -/
theorem physicalConstraint_unitsConjHom_formStar_of_det (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hdet : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule (Fin 2)}
    (hA : physicalConstraintDefined L N K Ω U A) :
    physicalConstraint L N K Ω (fun l ↦ unitsConjHom (U l)) (formStar (Fin 2) _ A) =
      formStar (Fin 2) _ (physicalConstraint L N K Ω U A) := by
  funext c
  have hle : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  have e := towerSize_eq_add_sub L N K hle
  simp only [physicalConstraint, formStar_apply]
  rw [cast_unitsConjHom_field e, innerExtend_formStar, ← formStar_real_smul, cast_formStar e,
    straightenedIterate_unitsConjHom_formStar_of_det (L := L) (N := N) c.1 (K - c.1)
      (det_cast_field_eq_one e hdet) (hA c), slStar_smul, Complex.conj_ofReal]

/-- **The background systems at a special pair `Q` and at `Θ Q` are adjoint-conjugate where the
local maps exist** (`sec:background-inverses`, L25769–25826; "These definitions are made wherever
the local maps exist", L19288–19290): for an `SL(2, ℂ)`-valued configuration `Q.1` whose complex
iterates exist at some link from every top (the domain of `orderedScalarMean_gaugeTransform`) and
whose physical constraint is defined near `A = 0` (`physicalConstraintDefined`; both are clauses of
`regionalFormDefined`), the two premises of `backgroundSystemIn_isSchwarzPair` hold
(`orderedScalarMean_unitsConjHom_formStar_of_det`,
`physicalConstraint_unitsConjHom_formStar_of_det`). The premises hold at the flat pair
(`finestComplexAverageDefined_one`, `eventually_physicalConstraintDefined_one` at `L ≥ 2`). -/
theorem backgroundSystemIn_isSchwarzPair_of_det (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (Q : Pair ι (Fin 2) (BareSite ι L N K))
    (hdet : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (htop : ∀ y : TopIndex ι L N K Ω, ∃ μ : ι,
      finestComplexAverageDefined L N K y.1 Q.1 ⟨y.2.1, μ⟩)
    (hphys : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule (Fin 2)),
      physicalConstraintDefined L N K Ω Q.1 A) :
    (backgroundSystemIn L N K Ω amb Q).IsSchwarzPair
      (backgroundSystemIn L N K Ω amb (configPairConj Q)) :=
  backgroundSystemIn_isSchwarzPair L N K Ω amb Q
    (orderedScalarMean_unitsConjHom_formStar_of_det L N K Ω Q.1 hdet htop)
    (hphys.mono fun _ hA ↦ physicalConstraint_unitsConjHom_formStar_of_det L N K Ω Q.1 hdet hA)

end SpecialPair

end LatticeGauge.LargeField
