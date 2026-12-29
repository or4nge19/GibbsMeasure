/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundInverses
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The nonlinear response and its current

`YM3/YM3_main.tex` @5d883a6 (YM3), `sec:nonlinear-response` (L26172–26371) and the response and
current of `sec:decoupled-response` (L32893–33182). The source sets the response up for arbitrary
maps: "The letters `Q, 𝖧, 𝖲, 𝖪, 𝖦` below denote maps satisfying the stated assumptions"
(L26200–26201). The field spaces are the `𝔤ᶜ`-valued functions `𝒜` on the bare bonds `β` and `𝒳` on
the rows `ρ`, with the bilinear pairings `(A, f)_ξ = ξ³ ∑_b ⟨A(b), f(b)⟩` and
`(X, Y)_1 = ∑_c ξ_c⁻¹ ⟨X(c), Y(c)⟩` (I-86-6; `weightedPairing`, every transpose `pairingTranspose`),
the matrix norm the operator norm (L824).

* `ResponseMaps`: the data of the response — the pairing weights, the placement `y_b` of the bonds
  over the tops, the spacings `ξ_y` and the seminorms `𝗀_y` of the response norm, the linear average
  `Q`, the nonlinear maps `𝖢` and `𝒱`, the row coefficient `𝖺`, the current `𝐉`, the bilinear energy
  `E` and the operator `Δ'` of the energy identity (L32971–33016), the bare spacing `η` — and no
  claim about them (the estimates (i)–(iii), (I-86-50) are hypotheses of the theorems, not fields);
* `ResponseMaps.responseNorm`: `‖A‖ = sup_y max {|A|_y, 𝗀_y(A)}`, `|A|_y = ξ_y max_{y_b=y} |A(b)|`,
  an empty maximum zero (L26205–26211);
* `ResponseMaps.constraintCorrection` `𝖣(A')`: the unique solution of `X = 𝖢(A' - 𝖧X)` with
  `sup|X| ≤ r` (I-86-53), `ResponseMaps.responseMap` `𝓛(A') = A' - 𝖧𝖣(A')`, the derivative
  `𝔇(A') = 𝖣'(A')` (`constraintDeriv`), `𝖢''[A'] = d/dt 𝖢'_{tA'}|_{t=0}` (`meanRemainderSecond`) and
  the reduced field `𝖶(A')` (`reducedField`, I-86-62);
* `parameterSum`: `O(s) = ∑_{P(ω) ⊂ 𝖸} (∏_{Δ ∈ P(ω)} s_Δ) O_ω` (L32459–32468);
* `PropagatorOperators`: the five operators `(H_s, K_s, S_s, 𝔊_s, P_s)` of a local response
  structure (L32476–32485), a product of linear maps (no bound stored);
* `ResponseMaps.decoupledTriple`: the unique triple `(X, 𝐀, 𝐇)` in the balls `sup|X| ≤ r_X`,
  `‖𝐀‖ ≤ r_𝐀` of Proposition I-88-110 (L33160–33174), `decoupledResponse` `𝐇(s; B')`,
  `decoupledProjectedResponse` `𝐇^P = P_s 𝐇`;
* the energy dual `energyDual` `H^⊛(A)` (L33019–33023), the multiplier `responseMultiplier`
  `ω_s(A)` and the current `responseCurrent` `j_s(A)` (eq:decoupled-current-definition,
  L33091–33100) with `f_A⁻¹` bondwise (`bondExpFactorInv`, `f(z) = (eᶻ - 1)/z` =
  `expSubOneDiv`), and `decoupledCurrent` `j(s; B') = j_s(𝐇(s; B'))` (L33181).

Proved: `expSubOneDiv_zero`; `parameterSum_univ_one` (`O(1) = ∑_ω O_ω`); the witnesses at the
linear data (`𝖢 = 0`, `𝒱 = 0`, `𝐉 = 0`): the response is defined and equals `K_s B'`
(`decoupledResponseDefined_of_linear`,
`decoupledResponse_of_linear`); `responseCurrent_zero`: `j_s(0) = 0` under `𝖢'_0 = 0`, `𝒱(0) = 0`
(L33149–33151). Proposition I-86-52 at the weight `w = 1` (existence and uniqueness of `𝖣` in the
ball, its quadratic bound, holomorphy, `𝖣'(0) = 0`, the first differences, (I-86-59)) is in
`ConstraintCorrection` (`constraintCorrection_source`). NOT here: its weighted bounds, Propositions
I-87-35 and I-88-110 (existence and uniqueness of the triple and their bounds) and the source's
instance — the localized maps of L32906–32922 and the decoupled walk sums of
`prop:decoupled-local-propagators` — owed (lgt Divergences YM3-DECOUPLED-RESPONSE).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Series

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **`f(x) = (eˣ - 1)/x`** with its removable value at zero (YM3 L33099–33100), the everywhere
convergent series `∑ₖ xᵏ / (k + 1)!`. -/
noncomputable def expSubOneDiv (x : 𝔸) : 𝔸 :=
  ∑' k : ℕ, (((k + 1).factorial : ℂ))⁻¹ • x ^ k

@[simp]
theorem expSubOneDiv_zero : expSubOneDiv (0 : 𝔸) = 1 := by
  rw [expSubOneDiv, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
  simp

end Series

section Parameters

variable {Ω Δ E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]

/-- **The decoupling-parameter sum** (YM3 L32459–32468): for terms `O_ω` and the finite sets
`P(ω)` of partition cubes meeting their hulls, `O(s) = ∑_{P(ω) ⊂ 𝖸} (∏_{Δ ∈ P(ω)} s_Δ) O_ω` (the
native `tsum`; the source's absolute convergence is a theorem). -/
noncomputable def parameterSum (P : Ω → Finset Δ) (O : Ω → E) (Y : Set Δ) (s : Δ → ℂ) : E :=
  ∑' ω : {ω // (↑(P ω) : Set Δ) ⊆ Y}, (∏ c ∈ P ω.1, s c) • O ω.1

/-- At `s ≡ 1` on the whole partition the parameter sum is the sum of all terms (YM3
L32473–32474: "At `s ≡ 1` on the whole partition they equal the five global operators"). -/
theorem parameterSum_univ_one (P : Ω → Finset Δ) (O : Ω → E) :
    parameterSum P O Set.univ 1 = ∑' ω, O ω := by
  simp only [parameterSum, Pi.one_apply, Finset.prod_const_one, one_smul]
  exact (Equiv.subtypeUnivEquiv fun ω ↦ Set.subset_univ _).tsum_eq O

end Parameters

section Colour

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The adjoint action** `ad X = [X, ·]` on `𝔰𝔩(n, ℂ)` (a commutator is traceless). -/
noncomputable def tracelessAd (X : Matrix n n ℂ) : Module.End ℂ (tracelessSubmodule n) :=
  (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X).restrict fun Y _ ↦ by
    simp [tracelessSubmodule, Matrix.trace_mul_comm X]

theorem coe_tracelessAd_apply (X : Matrix n n ℂ) (Y : tracelessSubmodule n) :
    (tracelessAd n X Y : Matrix n n ℂ) = X * Y - Y * X :=
  rfl

end Colour

section Dual

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Fintype α]

/-- **The dual of a functional for a weighted pairing**: the unique field `X₀` with
`(X₀, X)_w = φ(X)` for all `X` (`weightedPairing_pairingDual`; the source's "The nondegenerate row
pairing defines it uniquely", L33024). -/
noncomputable def pairingDual (w : α → ℝ) (φ : (α → tracelessSubmodule n) →ₗ[ℂ] ℂ) :
    α → tracelessSubmodule n :=
  weightMul n (fun a ↦ ((w a : ℂ))⁻¹)
    ((LinearMap.BilinForm.toDual _ nondegenerate_weightedPairing_one).symm φ)

theorem weightedPairing_pairingDual {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    (φ : (α → tracelessSubmodule n) →ₗ[ℂ] ℂ) (X : α → tracelessSubmodule n) :
    weightedPairing w (pairingDual w φ) X = φ X := by
  rw [pairingDual, weightedPairing_comm, weightedPairing_weightMul_inv hw, weightedPairing_comm,
    LinearMap.BilinForm.apply_toDual_symm_apply]

/-- The transpose of the zero map is zero. -/
theorem pairingTranspose_zero {β : Type*} [Fintype β] (wα : α → ℝ) (wβ : β → ℝ) :
    pairingTranspose (n := n) wα wβ 0 = 0 := by
  refine LinearMap.ext fun g ↦ ?_
  have h : ((weightedPairing wβ).compl₁₂
      (0 : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) LinearMap.id).flip g = 0 :=
    LinearMap.ext fun f ↦ by simp
  simp only [pairingTranspose, LinearMap.comp_apply, h, map_zero, LinearMap.zero_apply]

end Dual

section Response

open scoped Matrix.Norms.L2Operator

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Fintype β] [Fintype ρ]

variable (n β ρ τ) in
/-- **The data of the nonlinear response** (YM3 `sec:nonlinear-response`, L26185–26303, with the
energy data of L32971–33016): no claim about the maps (the estimates (i)–(iii) and (I-86-50) are
hypotheses of the response theorems). -/
structure ResponseMaps where
  /-- The bare pairing weight `ξ³` of `(A, f)_ξ` (I-86-6). -/
  bondWeight : β → ℝ
  /-- The dimensionless row pairing weight `ξ_c⁻¹` of `(X, Y)_1` (I-86-6). -/
  rowWeight : ρ → ℝ
  /-- The top `y_b` over which a bare bond lies (L26186–26188). -/
  bondTop : β → τ
  /-- The spacing `ξ_y` of a top. -/
  topSpacing : τ → ℝ
  /-- The finite seminorms `𝗀_y` of the response norm (L26209–26211). -/
  seminorm : τ → Seminorm ℂ (β → tracelessSubmodule n)
  /-- The linear average `Q : 𝒜 → 𝒳`. -/
  mean : (β → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n
  /-- The nonlinear part `𝖢` of the average. -/
  meanRemainder : (β → tracelessSubmodule n) → ρ → tracelessSubmodule n
  /-- The action remainder `𝒱`. -/
  actionRemainder : (β → tracelessSubmodule n) → β → tracelessSubmodule n
  /-- The row coefficient `𝖺`, acting on rows by multiplication. -/
  rowCoefficient : ρ → ℝ
  /-- The current `𝐉`. -/
  current : β → tracelessSubmodule n
  /-- The bilinear energy `E(A, δ)` (L32975–32978). -/
  energy : LinearMap.BilinForm ℂ (β → tracelessSubmodule n)
  /-- The operator `Δ'` of the energy identity (L32915, eq:response-energy-identity). -/
  actionCorrection : Module.End ℂ (β → tracelessSubmodule n)
  /-- The bare spacing `η`. -/
  spacing : ℝ

variable (n β ρ) in
/-- **The operators of a local response structure** `(H_s, K_s, S_s, 𝔊_s, P_s)` (YM3 L32476–32485;
the letters `𝖧, 𝖪, 𝖲, 𝖦` of L26285–26290 and the projection `P_s`): a product of linear maps, no
bound stored. -/
structure PropagatorOperators where
  /-- `H_s : 𝒳 → 𝒜`. -/
  lift : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n
  /-- `K_s : 𝒳 → 𝒜`. -/
  datumLift : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n
  /-- `S_s : 𝒳 → 𝒳`. -/
  rowOperator : Module.End ℂ (ρ → tracelessSubmodule n)
  /-- `𝔊_s : 𝒜 → 𝒜`. -/
  propagator : Module.End ℂ (β → tracelessSubmodule n)
  /-- `P_s : 𝒜 → 𝒜`. -/
  projection : Module.End ℂ (β → tracelessSubmodule n)

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

/-- `|A|_y = ξ_y max_{y_b = y} |A(b)|`, an empty maximum zero (YM3 L26205–26209). -/
noncomputable def topNorm (y : τ) (A : β → tracelessSubmodule n) : ℝ :=
  M.topSpacing y * ⨆ b : {b // M.bondTop b = y}, ‖A b‖

/-- **The response norm** `‖A‖ = sup_y max {|A|_y, 𝗀_y(A)}` (YM3 L26211–26221, at the weight
`w = 1`). -/
noncomputable def responseNorm (A : β → tracelessSubmodule n) : ℝ :=
  ⨆ y, max (M.topNorm y A) (M.seminorm y A)

/-- **The constraint equation** (I-86-53): `X = 𝖢(A' - 𝖧X)` with `sup|X| ≤ r`. -/
def IsConstraintCorrection (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (r : ℝ) (A' : β → tracelessSubmodule n) (X : ρ → tracelessSubmodule n) : Prop :=
  ‖X‖ ≤ r ∧ X = M.meanRemainder (A' - H X)

/-- The domain of `𝖣`: the constraint equation has exactly one solution in the ball. -/
def constraintCorrectionDefined (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (r : ℝ) (A' : β → tracelessSubmodule n) : Prop :=
  ∃! X, M.IsConstraintCorrection H r A' X

open Classical in
/-- **The constraint correction** `𝖣(A')` (I-86-53, Proposition I-86-52): the unique solution of
`X = 𝖢(A' - 𝖧X)` with `sup|X| ≤ r` (the source's `r = ε₃ / 𝖻̂`); `0` off the domain. -/
noncomputable def constraintCorrection
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) (r : ℝ)
    (A' : β → tracelessSubmodule n) : ρ → tracelessSubmodule n :=
  if h : M.constraintCorrectionDefined H r A' then h.exists.choose else 0

/-- **The response map** `𝓛(A') = A' - 𝖧 𝖣(A')` (L26181, L26329). -/
noncomputable def responseMap (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (r : ℝ) (A' : β → tracelessSubmodule n) : β → tracelessSubmodule n :=
  A' - H (M.constraintCorrection H r A')

/-- `𝔇(A') = 𝖣'(A')` (L26342), the native `fderiv`. -/
noncomputable def constraintDeriv
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) (r : ℝ)
    (A' : β → tracelessSubmodule n) :
    (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n :=
  fderiv ℂ (M.constraintCorrection H r) A'

/-- `𝖢''[A'] = d/dt 𝖢'_{tA'}|_{t=0}` (L26368). -/
noncomputable def meanRemainderSecond (A' : β → tracelessSubmodule n) :
    (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n :=
  deriv (fun t : ℂ ↦ fderiv ℂ M.meanRemainder (t • A')) 0

/-- **The reduced field** (I-86-62): with `𝖣 = 𝖣(A')`, `T = 𝓛(A')`, `𝔇 = 𝔇(A')`,
`𝖶(A') = -(𝔇ᵀ - 𝖢''[A']ᵀ) 𝖧ᵀ 𝐉 - Qᵀ (𝖲 - 𝖺) 𝖣 - 𝔇ᵀ (𝖲 - 𝖺) Q A' + 𝔇ᵀ (𝖲 - 𝖺) 𝖣 + 𝒱(T)
- 𝔇ᵀ 𝖧ᵀ 𝒱(T)`, every transpose for the pairings (I-86-6). -/
noncomputable def reducedField (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (S : Module.End ℂ (ρ → tracelessSubmodule n)) (r : ℝ) (A' : β → tracelessSubmodule n) :
    β → tracelessSubmodule n :=
  -(pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H r A').toLinearMap -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A').toLinearMap)
      (pairingTranspose M.rowWeight M.bondWeight H M.current) -
    pairingTranspose M.bondWeight M.rowWeight M.mean
      ((S - weightMul n fun c ↦ (M.rowCoefficient c : ℂ)) (M.constraintCorrection H r A')) -
    pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H r A').toLinearMap
      ((S - weightMul n fun c ↦ (M.rowCoefficient c : ℂ)) (M.mean A')) +
    pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H r A').toLinearMap
      ((S - weightMul n fun c ↦ (M.rowCoefficient c : ℂ)) (M.constraintCorrection H r A')) +
    M.actionRemainder (M.responseMap H r A') -
    pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H r A').toLinearMap
      (pairingTranspose M.rowWeight M.bondWeight H (M.actionRemainder (M.responseMap H r A')))

/-- **The equations of the decoupled response** (Proposition I-88-110, L33160–33174): with
`A' = K_s B' + 𝐀`, the triple `(X, 𝐀, 𝐇)` lies in the balls `sup|X| ≤ r_X`, `‖𝐀‖ ≤ r_𝐀` and solves
`X = 𝖢(A' - H_s X)`, `𝐀 + 𝔊_s 𝖶_s(A') = 0`, `𝐇 = A' - H_s X`; `𝖶_s` is (I-86-62) at the operators
(L32963–32964) with `𝖣` in the same ball. -/
def IsDecoupledTriple (O : PropagatorOperators n β ρ) (rX rA : ℝ) (B' : ρ → tracelessSubmodule n)
    (t : (ρ → tracelessSubmodule n) × (β → tracelessSubmodule n) × (β → tracelessSubmodule n)) :
    Prop :=
  ‖t.1‖ ≤ rX ∧ M.responseNorm t.2.1 ≤ rA ∧
    t.1 = M.meanRemainder (O.datumLift B' + t.2.1 - O.lift t.1) ∧
    t.2.1 + O.propagator (M.reducedField O.lift O.rowOperator rX (O.datumLift B' + t.2.1)) = 0 ∧
    t.2.2 = O.datumLift B' + t.2.1 - O.lift t.1

/-- The domain of the decoupled response: the equations have exactly one triple in the balls. -/
def decoupledResponseDefined (O : PropagatorOperators n β ρ) (rX rA : ℝ)
    (B' : ρ → tracelessSubmodule n) : Prop :=
  ∃! t, M.IsDecoupledTriple O rX rA B' t

open Classical in
/-- **The decoupled triple** `(X, 𝐀, 𝐇)` of Proposition I-88-110 (the source's radii
`r_X = c_W 𝖻̂⁻²`, `r_𝐀 = ε_D b_D e^{-24ϰ}`); `0` off the domain. -/
noncomputable def decoupledTriple (O : PropagatorOperators n β ρ) (rX rA : ℝ)
    (B' : ρ → tracelessSubmodule n) :
    (ρ → tracelessSubmodule n) × (β → tracelessSubmodule n) × (β → tracelessSubmodule n) :=
  if h : M.decoupledResponseDefined O rX rA B' then h.exists.choose else 0

/-- **The decoupled response** `𝐇(s; B')` (L33174–33181). -/
noncomputable def decoupledResponse (O : PropagatorOperators n β ρ) (rX rA : ℝ)
    (B' : ρ → tracelessSubmodule n) : β → tracelessSubmodule n :=
  (M.decoupledTriple O rX rA B').2.2

/-- **The projected response** `𝐇^P(s; B') = P_s 𝐇(s; B')` (L33182). -/
noncomputable def decoupledProjectedResponse (O : PropagatorOperators n β ρ) (rX rA : ℝ)
    (B' : ρ → tracelessSubmodule n) : β → tracelessSubmodule n :=
  O.projection (M.decoupledResponse O rX rA B')

/-- **The energy dual** `H^⊛(A)` (L33019–33023): `(H^⊛(A), X)_1 = E(A, HX) + (Δ'A + 𝒱(A), HX)_η`
(`weightedPairing_pairingDual`). -/
noncomputable def energyDual (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (A : β → tracelessSubmodule n) : ρ → tracelessSubmodule n :=
  pairingDual M.rowWeight (M.energy A ∘ₗ H +
    weightedPairing M.bondWeight (M.actionCorrection A + M.actionRemainder A) ∘ₗ H)

/-- **The response multiplier** (eq:decoupled-current-definition, L33092–33094):
`ω_s(A) = (I + H_sᵀ 𝖢'_Aᵀ)⁻¹ [H_sᵀ 𝐉 + H_s^⊛(A)]`, `𝖢'_A` the native `fderiv`, the native
inverse `Ring.inverse`. -/
noncomputable def responseMultiplier
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (A : β → tracelessSubmodule n) : ρ → tracelessSubmodule n :=
  Ring.inverse (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
      pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder A).toLinearMap)
    (pairingTranspose M.rowWeight M.bondWeight H M.current + M.energyDual H A)

end ResponseMaps

variable (n) in
/-- **`f_A⁻¹`** (L33099–33100): bondwise the inverse of `f(-i η ad A(b))` on `𝔰𝔩(n, ℂ)`,
`f(z) = (eᶻ - 1)/z` (`expSubOneDiv`), the native inverse in the operator algebra. -/
noncomputable def bondExpFactorInv (η : ℝ) (A : β → tracelessSubmodule n) :
    Module.End ℂ (β → tracelessSubmodule n) :=
  LinearMap.pi fun b ↦ (Ring.inverse (expSubOneDiv (LinearMap.toContinuousLinearMap
      ((-(Complex.I * η)) • tracelessAd n (A b : Matrix n n ℂ))))).toLinearMap ∘ₗ
    LinearMap.proj b

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

/-- **The response current** (eq:decoupled-current-definition, L33096–33098):
`j_s(A) = f_A⁻¹ (Q + 𝖢'_A)ᵀ ω_s(A) - Qᵀ H_sᵀ 𝐉`, `f_A = f(-i η ad A)` bondwise. -/
noncomputable def responseCurrent (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (A : β → tracelessSubmodule n) : β → tracelessSubmodule n :=
  bondExpFactorInv n M.spacing A
      (pairingTranspose M.bondWeight M.rowWeight (M.mean + (fderiv ℂ M.meanRemainder A).toLinearMap)
        (M.responseMultiplier H A)) -
    pairingTranspose M.bondWeight M.rowWeight M.mean
      (pairingTranspose M.rowWeight M.bondWeight H M.current)

/-- **The decoupled current** `j(s; B') = j_s(𝐇(s; B'))` (L33181). -/
noncomputable def decoupledCurrent (O : PropagatorOperators n β ρ) (rX rA : ℝ)
    (B' : ρ → tracelessSubmodule n) : β → tracelessSubmodule n :=
  M.responseCurrent O.lift (M.decoupledResponse O rX rA B')

/-! ### Witnesses -/

variable {M}

omit [Fintype β] [Fintype ρ] in
theorem responseNorm_zero : M.responseNorm 0 = 0 := by
  simp [responseNorm, topNorm, Real.iSup_const_zero]

omit [Fintype β] in
theorem constraintCorrectionDefined_of_meanRemainder_eq_zero (hC : M.meanRemainder = 0)
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) {r : ℝ} (hr : 0 ≤ r)
    (A' : β → tracelessSubmodule n) : M.constraintCorrectionDefined H r A' :=
  ⟨0, ⟨by simpa using hr, by simp [hC]⟩, fun _ hX ↦ hX.2.trans (by simp [hC])⟩

omit [Fintype β] in
theorem constraintCorrection_of_meanRemainder_eq_zero (hC : M.meanRemainder = 0)
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) {r : ℝ} (hr : 0 ≤ r) :
    M.constraintCorrection H r = 0 := by
  funext A'
  have h := constraintCorrectionDefined_of_meanRemainder_eq_zero hC H hr A'
  rw [constraintCorrection, dite_eq_left h]
  exact h.exists.choose_spec.2.trans (by simp [hC])

/-- At the linear data (`𝖢 = 0`, `𝒱 = 0`, `𝐉 = 0`) the reduced field vanishes. -/
theorem reducedField_of_linear (hC : M.meanRemainder = 0) (hV : M.actionRemainder = 0)
    (hJ : M.current = 0) (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (S : Module.End ℂ (ρ → tracelessSubmodule n)) {r : ℝ} (hr : 0 ≤ r)
    (A' : β → tracelessSubmodule n) : M.reducedField H S r A' = 0 := by
  have hD : M.constraintDeriv H r A' = 0 := by
    rw [constraintDeriv, constraintCorrection_of_meanRemainder_eq_zero hC H hr]
    exact fderiv_const_apply _
  have h2 : (fun t : ℂ ↦ fderiv ℂ M.meanRemainder (t • A')) = fun _ ↦ 0 := by
    rw [hC]
    funext t
    exact fderiv_const_apply (𝕜 := ℂ) (0 : ρ → tracelessSubmodule n)
  have hS : M.meanRemainderSecond A' = 0 := by
    rw [meanRemainderSecond, h2]
    exact deriv_const (0 : ℂ)
      (0 : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n)
  simp [reducedField, hD, hS, constraintCorrection_of_meanRemainder_eq_zero hC H hr, hV, hJ,
    pairingTranspose_zero]

/-- **Witness**: at the linear data, `(0, 0, K_s B')` solves the decoupled equations. -/
theorem isDecoupledTriple_of_linear (hC : M.meanRemainder = 0) (hV : M.actionRemainder = 0)
    (hJ : M.current = 0) (O : PropagatorOperators n β ρ) {rX rA : ℝ} (hrX : 0 ≤ rX)
    (hrA : 0 ≤ rA) (B' : ρ → tracelessSubmodule n) :
    M.IsDecoupledTriple O rX rA B' (0, 0, O.datumLift B') := by
  refine ⟨by simpa using hrX, ?_, by simp [hC], ?_, by simp⟩
  · rw [responseNorm_zero]
    exact hrA
  · simp [reducedField_of_linear hC hV hJ _ _ hrX]

/-- **Witness of the domain of the decoupled response**: at the linear data the triple is unique. -/
theorem decoupledResponseDefined_of_linear (hC : M.meanRemainder = 0)
    (hV : M.actionRemainder = 0) (hJ : M.current = 0) (O : PropagatorOperators n β ρ)
    {rX rA : ℝ} (hrX : 0 ≤ rX) (hrA : 0 ≤ rA) (B' : ρ → tracelessSubmodule n) :
    M.decoupledResponseDefined O rX rA B' := by
  refine ⟨(0, 0, O.datumLift B'), isDecoupledTriple_of_linear hC hV hJ O hrX hrA B', ?_⟩
  rintro ⟨X, A, R⟩ ⟨-, -, hX, hA, hR⟩
  change X = M.meanRemainder (O.datumLift B' + A - O.lift X) at hX
  change A + O.propagator (M.reducedField O.lift O.rowOperator rX (O.datumLift B' + A)) = 0 at hA
  change R = O.datumLift B' + A - O.lift X at hR
  have hX0 : X = 0 := hX.trans (by simp [hC])
  rw [reducedField_of_linear hC hV hJ _ _ hrX, map_zero, add_zero] at hA
  subst hX0 hA
  rw [hR]
  simp

/-- At the linear data the decoupled response is the linear one, `𝐇(s; B') = K_s B'`. -/
theorem decoupledResponse_of_linear (hC : M.meanRemainder = 0) (hV : M.actionRemainder = 0)
    (hJ : M.current = 0) (O : PropagatorOperators n β ρ) {rX rA : ℝ} (hrX : 0 ≤ rX)
    (hrA : 0 ≤ rA) (B' : ρ → tracelessSubmodule n) :
    M.decoupledResponse O rX rA B' = O.datumLift B' := by
  have h := decoupledResponseDefined_of_linear hC hV hJ O hrX hrA B'
  have key := h.unique h.exists.choose_spec (isDecoupledTriple_of_linear hC hV hJ O hrX hrA B')
  rw [decoupledResponse, decoupledTriple, dite_eq_left h, key]

end ResponseMaps

omit [Fintype β] [Fintype ρ] in
theorem tracelessAd_zero : tracelessAd n (0 : Matrix n n ℂ) = 0 :=
  LinearMap.ext fun Y ↦ Subtype.ext (by simp [coe_tracelessAd_apply])

omit [Fintype β] [Fintype ρ] in
/-- `f_0 = I`. -/
theorem bondExpFactorInv_zero (η : ℝ) :
    bondExpFactorInv n η (0 : β → tracelessSubmodule n) = 1 := by
  have h0 : LinearMap.toContinuousLinearMap
      ((-(Complex.I * η)) • tracelessAd n ((0 : tracelessSubmodule n) : Matrix n n ℂ)) = 0 := by
    rw [ZeroMemClass.coe_zero, tracelessAd_zero, smul_zero, map_zero]
  have h : expSubOneDiv (LinearMap.toContinuousLinearMap
      ((-(Complex.I * η)) • tracelessAd n ((0 : tracelessSubmodule n) : Matrix n n ℂ))) = 1 :=
    (congrArg expSubOneDiv h0).trans expSubOneDiv_zero
  refine LinearMap.ext fun g ↦ funext fun b ↦ ?_
  simp only [bondExpFactorInv, LinearMap.pi_apply, Pi.zero_apply, h, Ring.inverse_one,
    LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_one, LinearMap.proj_apply,
    Module.End.one_apply]

namespace ResponseMaps

variable {M : ResponseMaps n β ρ τ}

/-- **`j_s(0) = 0`** (YM3 L33149–33151) under `𝖢'_0 = 0` (hypothesis (ii)) and `𝒱(0) = 0`
(hypothesis (iii)): `Ψ_0 = I`, `H_s^⊛(0) = 0`, `f_0 = I`, and the subtraction cancels. -/
theorem responseCurrent_zero (hC' : fderiv ℂ M.meanRemainder 0 = 0)
    (hV : M.actionRemainder 0 = 0)
    (H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    M.responseCurrent H 0 = 0 := by
  have hE : M.energyDual H 0 = 0 := by
    simp [energyDual, hV, pairingDual]
  have hω : M.responseMultiplier H 0 = pairingTranspose M.rowWeight M.bondWeight H M.current := by
    simp [responseMultiplier, hC', hE, pairingTranspose_zero]
  simp [responseCurrent, hω, hC', bondExpFactorInv_zero]

end ResponseMaps

end Response

end LatticeGauge.LargeField
