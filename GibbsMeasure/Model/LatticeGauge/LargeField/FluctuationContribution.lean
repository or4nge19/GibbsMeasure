/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MayerActivity
public import GibbsMeasure.Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The cutoff allocation, the interpolation and the fluctuation contribution of a step

`YM3/YM3_main.tex` @5d883a6 (YM3), at a renormalisation step `k → k + 1` (fine level `k`, big
level `k + 1`), on the Mayer activities and cluster sums of `MayerActivity.lean`:

* the sharp-cutoff difference `E^χ(X, b)` by its refined integral allocation (II-20-79,
  L36840–36846; rs113 (6.3)): `cutoffRatio` (`θ(y) = min{1, 𝔟/|y|}`, `θ(0) = 1`, L36791–36793),
  `activityDensity` (the finite-difference density `g^γ(Z_∘; 𝕏, B)` of `T(γ, ι)`, L36848–36854;
  `activityTerm_eq_integral_activityDensity` on the domain),
  `RefinedSpace`, `refinedDensity` (`d_α`, `c_α = ρ^T/n!`), `leadingRatio`, `otherRatio`
  (`θ^b`, `θ'^b`, the second maximum `0` when empty), `cutoffBondTerm`;
* the field interpolation (II-20-95, L36924–36959; rs113 (6.4)): `scaleCoord` (`v·B`),
  `interpolatedPotential` (`𝕍^int_𝐯`, the `σ`-integral of the second `ε`-derivative, also at
  `𝐯 = 0`), `bondDerivative` (`∂_{v_b}` at the diagonal); on the diagonal
  `interpolatedPotential_const` (the ray `g(x) = [𝕍^G + τ𝕍^A](Y; x B)`),
  `interpolatedPotential_const_of_ne_zero` ((II-20-105): `𝕍^J(Y; vB) + v^{-2} g(v)` when `g` is
  `C²` on `[0, v]` with `g(0) = g′(0) = 0`, Taylor with integral remainder),
  `interpolatedPotential_one` (`𝕍^int_1 = 𝕍^J + 𝕍^G + τ𝕍^A`, II-41-42) and
  `interpolatedPotential_zero` (`𝕍^J(Y; 0) + g″(0)/2`);
* the fluctuation contribution (II-20-115, II-53-23, L41542–41582; rs113 (6.5)): `StepOrigin`
  (the origins `{𝕍^q, 𝕍^int_v, 𝕍'_v}` with their sorts), `stepPotentials`,
  `interactionPathTerm` (`E^•[𝕍'](X, b)`, the `v`-integral of the cluster sum with the insertion
  `𝕍̇^int_{v,b} + 𝕍̇'_{v,b}`, all cutoff parameters `1`), `fluctuationBondTerm`
  (`E^χ + E^•`), `fluctuationSiteTerm` (`𝐅[𝕍'](X, z) = ∑_b h_z(b) (E^χ + E^•)(X, b)`, the tents
  `bondTent`), and `stepThreshold` (`𝔟(t) = A₁ (log t)^{𝔭₀}`, L43760).

The operations are the source's for every Gaussian structure and every potential family; the step
instantiates them at the local Gaussian data on `R = X` and the potentials at the restrictions of
the pair ("with the Gaussian data on `R = X` and the potentials evaluated at restrictions of `P`",
L41563–41564). At `τ = 1` (the canonical real progression, L43797) `𝕍^q = 0` and
`𝐆_τ = 0`; `E^χ[{𝕍^q}] = E^χ[0]` stays (the finite Gaussian cutoff, rs113 §8 item 1).

NOT here (owed): the domain of `E^χ` (absolute summability of the refined integrals, integrable
marginals and null ties, II-20-71/II-20-87) and its identification with the a.e. derivative
(eq:cutoff-bond-definition); the bounds of II-20-103 and II-53-39.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Type*} {n κ : Type*} [Fintype n]
  [DecidableEq n] [Fintype κ] [DecidableEq κ]

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

variable {J : Type*} [Fintype J]

/-! ### The sharp-cutoff difference (II-20-79) -/

open Classical in
/-- **The finite-difference density of an activity** `g^γ(Z_∘; 𝕏, B) = ∑_{𝒦' ⊂ 𝒦}
(-1)^{#𝒦 - #𝒦'} Θ_{C(Z_∘, 𝟏_{𝒦'}), Γ(Z_∘, 𝟏_{𝒦'})}(𝕏, B)`, `𝒦 = γ ∖ Z_∘^♯` (proof of II-20-87,
L36848–36854, with II-19-30): `T(γ, ι) = ∫∫ g^γ F_ι` (`activityTerm`, the conditional density
`ConditionalGaussianData.density` of II-19-83). -/
def activityDensity
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (γ : Region ι D.L N K D.M (k + 1)) (Z₀ : Region ι D.L N K D.M k) (X : J → ℝ)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ) : ℂ :=
  ∑ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
    (-1) ^ ((γ \ sharpRegion D.L N K D.M k Z₀).card - K'.card) *
      (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density X B

omit [Fintype n] [DecidableEq n] in
/-- **The activity is the integral of its density against the integrand** (II-19-30 with the proof
of II-20-87, L36848–36854): on the domain of every conditioning integral of the finite difference
(`ConditioningDefined`, joint integrability), `T(γ, ι) = ∫_𝕏 ∫_B g^γ(Z_∘; 𝕏, B) F(B)`. -/
theorem activityTerm_eq_integral_activityDensity
    {G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    {γ : Region ι D.L N K D.M (k + 1)} {Z₀ : Region ι D.L N K D.M k}
    {F : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ}
    (hF : ∀ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
      (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).ConditioningDefined F) :
    activityTerm D N K k G γ Z₀ F = ∫ X, ∫ B, activityDensity D N K k G γ Z₀ X B * F B := by
  classical
  have hint : ∀ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
      Integrable fun q : (J → ℝ) × (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) ↦
        (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density q.1 q.2 * F q.2 :=
    fun K' hK' ↦ (hF K' hK').2.2.2
  have hin : ∀ᵐ X : J → ℝ, ∀ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
      Integrable fun B ↦ (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density X B * F B :=
    (Filter.eventually_all_finset _).2 fun K' hK' ↦ (hint K' hK').prod_right_ae
  have h1 : ∀ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset, Integrable fun X : J → ℝ ↦
      (-1 : ℂ) ^ ((γ \ sharpRegion D.L N K D.M k Z₀).card - K'.card) *
        ∫ B, (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density X B * F B :=
    fun K' hK' ↦ (hint K' hK').integral_prod_left.const_mul _
  rw [activityTerm]
  simp only [ConditionalGaussianData.conditioningIntegral]
  calc _ = ∑ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset, ∫ X : J → ℝ,
        (-1 : ℂ) ^ ((γ \ sharpRegion D.L N K D.M k Z₀).card - K'.card) *
          ∫ B, (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density X B * F B :=
        Finset.sum_congr rfl fun K' _ ↦ (integral_const_mul _ _).symm
    _ = ∫ X : J → ℝ, ∑ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
        (-1 : ℂ) ^ ((γ \ sharpRegion D.L N K D.M k Z₀).card - K'.card) *
          ∫ B, (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).density X B * F B :=
        (integral_finsetSum _ h1).symm
    _ = _ := by
        refine integral_congr_ae (hin.mono fun X hX ↦ ?_)
        simp only [activityDensity, Finset.sum_mul, mul_assoc]
        rw [integral_finsetSum _ fun K' hK' ↦ (hX K' hK').const_mul _]
        exact Finset.sum_congr rfl fun K' _ ↦ (integral_const_mul _ _).symm

open Classical in
/-- **The cutoff ratio** `θ(y) = min{1, 𝔟/|y|}` for `y ≠ 0`, `θ(0) = 1` (L36791–36793), at the size
`r = |y| ≥ 0` and the finite threshold `𝔟`, in `ℝ≥0` (empty maxima are `0`). -/
def cutoffRatio (𝔟 r : ℝ) : ℝ≥0 :=
  if r = 0 then 1 else min 1 (𝔟 / r).toNNReal

omit [Fintype J] in
variable (κ J) in
/-- **The integration space of a refined index** `α = (m; (γ_i); (ι_i))` (proof of II-20-87,
L36848–36852): `ω = (𝕏_i, B_i)_{i < m}`, the auxiliary coordinates `ℝ^J` and the fields of
`Z_∘(ι_i)` of every factor. -/
abbrev RefinedSpace {m : ℕ} (ιs : Fin m → MayerIndex ι D.L N K D.M k O) : Type _ :=
  (i : Fin m) → (J → ℝ) ×
    (NonpivotIncidentCoord κ D N K k (mayerSupport D.L N K D.M k (ιs i)) → ℝ)

/-- **The leading ratio at a bond** `θ^b = max_{i : (i, b) ∈ Q_α} θ(B_i(b))` (L36808–36811). -/
def leadingRatio (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ) {m : ℕ}
    (ιs : Fin m → MayerIndex ι D.L N K D.M k O) (ω : RefinedSpace κ D N K k J ιs)
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℝ≥0 :=
  (univ.filter fun i ↦ c ∈ (ιs i).2).sup fun i ↦
    cutoffRatio 𝔟 (bondNorm D N K k b (mayerSupport D.L N K D.M k (ιs i)) (ω i).2 c)

/-- **The other ratios at a bond** `θ'^b = max_{(i, c') ∈ Q_α, c' ≠ b} θ(B_i(c'))`, zero if empty
(L36808–36811). -/
def otherRatio (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ) {m : ℕ}
    (ιs : Fin m → MayerIndex ι D.L N K D.M k O) (ω : RefinedSpace κ D N K k J ιs)
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℝ≥0 :=
  (univ.sigma fun i ↦ (ιs i).2.erase c).sup fun p ↦
    cutoffRatio 𝔟 (bondNorm D N K k b (mayerSupport D.L N K D.M k (ιs p.1)) (ω p.1).2 p.2)

/-- **The refined density** `d_α(ω) = c_α ∏_i g^{γ_i}(Z_∘(ι_i); 𝕏_i, B_i) F^𝟏_{ι_i}(B_i)`,
`c_α = ρ^T(γ_1, …, γ_m)/m!` (proof of II-20-87, L36848–36856): the Mayer integrands at the bond
parameters `𝟏`, the potentials of sort `Σ_q` (L36658–36660: no small-field test). -/
def refinedDensity (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    {m : ℕ} (γs : Fin m → Region ι D.L N K D.M (k + 1))
    (ιs : Fin m → MayerIndex ι D.L N K D.M k O) (ω : RefinedSpace κ D N K k J ιs) : ℂ :=
  (m.factorial : ℂ)⁻¹ *
    ((regionWallGraph ι (cubeCount (towerSize D.L N K) D.M D.L (k + 1))).clusterCoeff γs : ℂ) *
      ∏ i, activityDensity D N K k G (γs i) (mayerSupport D.L N K D.M k (ιs i)) (ω i).1 (ω i).2 *
        mayerIntegrand D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) (fun _ ↦ False) V (ιs i) (ω i).2

variable [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O]

open Classical in
/-- **The sharp-cutoff difference** `E^χ(X, b) = ∑_{α ∈ 𝒜^b(X)} ∫ d_α 𝟏{θ'^b ≤ θ^b}` (II-20-79,
L36840–36846; rs113 (6.3)) at the finite threshold `𝔟`, the potentials `𝕍` of sort `Σ_q` and the
Gaussian structure `G` on the big region `R`: the refined cluster indices `α = (m; (γ_i); (ι_i))`
(`γ_i ∈ 𝒟_{k+1}`, `γ_i ⊂ R`, `⋃ γ_i = X`, `ι_i ∈ 𝓘(γ_i)`) with at least one test at `b`, the
integral over `RefinedSpace` (Lebesgue measure), the sum over `m` a `tsum`. -/
def cutoffBondTerm (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (R X : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℂ :=
  ∑' m, ∑ γs ∈ (Fintype.piFinset fun _ : Fin m ↦ domainPolymers D N K k R).filter
      (fun γs ↦ univ.biUnion γs = X),
    ∑ ιs ∈ (Fintype.piFinset fun i ↦ mayerIndices D N K k (fun _ : O ↦ False) R (γs i)).filter
        (fun ιs ↦ ∃ i, c ∈ (ιs i).2),
      ∫ ω : RefinedSpace κ D N K k J ιs, refinedDensity D N K k b 𝔟 V G γs ιs ω *
        if otherRatio D N K k b 𝔟 ιs ω c ≤ leadingRatio D N K k b 𝔟 ιs ω c then 1 else 0

/-! ### The field interpolation (II-20-95) -/

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The scaled field** `(𝐯·B)(b) = v_b B(b)` at the positive bonds (L36929–36930), on the inner
coordinates of `Y`. -/
def scaleCoord (Y : Region ι D.L N K D.M k)
    (v : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (B : NonpivotCoord κ D N K k Y → ℂ) : NonpivotCoord κ D N K k Y → ℂ :=
  fun c ↦ (v c.1.1 : ℂ) * B c

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The interpolated interaction** (II-20-95, L36931–36938):
`𝕍^int_𝐯(Y; B) = 𝕍^J(Y; 𝐯·B) + ∫_0^1 (1 - σ) ∂_ε² [𝕍^G + τ 𝕍^A](Y; σ 𝐯·B + ε B)|_{ε=0} dσ`,
the second derivative along the real parameter `ε` (`iteratedDeriv 2`); at `𝐯 = 0` the integral
formula itself (rs113 (6.4)). -/
def interpolatedPotential (τ : ℂ)
    (VJ VG VA : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (v : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  VJ Y (scaleCoord D N K k Y v B) + ∫ σ in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) *
    iteratedDeriv 2 (fun ε : ℝ ↦ VG Y ((σ : ℂ) • scaleCoord D N K k Y v B + (ε : ℂ) • B) +
      τ * VA Y ((σ : ℂ) • scaleCoord D N K k Y v B + (ε : ℂ) • B)) 0

omit [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The diagonal interpolation reads the ray** `g(x) = [𝕍^G + τ𝕍^A](Y; x B)` (proof of
II-20-103, L37013–37017): at `𝐯 = (v, …, v)`, `𝐯·B = v B` and
`𝕍^int_v(Y; B) = 𝕍^J(Y; v B) + ∫_0^1 (1 - σ) g″(σ v) dσ`. -/
theorem interpolatedPotential_const (τ : ℂ)
    (VJ VG VA : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ) (v : ℝ)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ) :
    interpolatedPotential D N K k τ VJ VG VA (fun _ ↦ v) Y B = VJ Y ((v : ℂ) • B) +
      ∫ σ in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) * iteratedDeriv 2
        (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) (σ * v) := by
  have key (W : ℝ → ℂ) (s : ℝ) : iteratedDeriv 2 (fun ε ↦ W (s + ε)) 0 = iteratedDeriv 2 W s := by
    rw [iteratedDeriv_comp_const_add]
    simp only [add_zero]
  have hB (σ ε : ℝ) : (σ : ℂ) • ((v : ℂ) • B) + (ε : ℂ) • B = ((σ * v + ε : ℝ) : ℂ) • B := by
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hsc : scaleCoord D N K k Y (fun _ ↦ v) B = (v : ℂ) • B := by
    funext c
    simp only [scaleCoord, Pi.smul_apply, smul_eq_mul]
  rw [interpolatedPotential, hsc]
  congr 1
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [hB]
  congr 1
  exact key (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) (σ * v)

omit [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The interpolated interaction at `v > 0`** (II-20-105, L36975–36978): if
`g(x) = [𝕍^G + τ𝕍^A](Y; x B)` is `C²` on the segment `[0, v]` with `g(0) = 0` and `g′(0) = 0`
(the source's "`𝕍^G, 𝕍^A` vanish through degree two at zero", L36964–36965, implies both; the
source's potentials are holomorphic on the field polydisc), then for `v ≠ 0`
`𝕍^int_v(Y; B) = 𝕍^J(Y; v B) + v^{-2} [𝕍^G + τ𝕍^A](Y; v B)`: Taylor's formula with the integral
remainder (`map_eq_add_smul_deriv_add_integral_iteratedDeriv_two`). -/
theorem interpolatedPotential_const_of_ne_zero (τ : ℂ)
    (VJ VG VA : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ) {v : ℝ}
    (hv : v ≠ 0) (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hg : ∀ x ∈ Set.uIcc 0 v,
      ContDiffAt ℝ 2 (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) x)
    (h0 : VG Y 0 + τ * VA Y 0 = 0)
    (h1 : deriv (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) 0 = 0) :
    interpolatedPotential D N K k τ VJ VG VA (fun _ ↦ v) Y B = VJ Y ((v : ℂ) • B) +
      ((v : ℂ) ^ 2)⁻¹ * (VG Y ((v : ℂ) • B) + τ * VA Y ((v : ℂ) • B)) := by
  have hT := map_eq_add_smul_deriv_add_integral_iteratedDeriv_two hg
  simp only [Complex.ofReal_zero, zero_smul, h0, h1, smul_zero, zero_add] at hT
  rw [interpolatedPotential_const]
  congr 1
  have hv2 : (v : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hv)
  rw [eq_inv_mul_iff_mul_eq₀ hv2, hT, Complex.real_smul, Complex.ofReal_pow]
  congr 1

omit [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The interpolated interaction at `v = 1` is the interaction** `𝕍^J + 𝕍^G + τ𝕍^A`
(II-20-105 at `v = 1`; II-41-42, L39089–39091; "the interpolation must remove the interaction at
its initial endpoint", L36953–36955, and restore it at the final one), under the hypotheses of
`interpolatedPotential_const_of_ne_zero` on `[0, 1]`. -/
theorem interpolatedPotential_one (τ : ℂ)
    (VJ VG VA : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hg : ∀ x ∈ Set.uIcc 0 1,
      ContDiffAt ℝ 2 (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) x)
    (h0 : VG Y 0 + τ * VA Y 0 = 0)
    (h1 : deriv (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) 0 = 0) :
    interpolatedPotential D N K k τ VJ VG VA (fun _ ↦ 1) Y B = VJ Y B + VG Y B + τ * VA Y B := by
  rw [interpolatedPotential_const_of_ne_zero D N K k τ VJ VG VA one_ne_zero Y B hg h0 h1]
  simp only [Complex.ofReal_one, one_smul, one_pow, inv_one, one_mul, add_assoc]

omit [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The interpolated interaction at `v = 0`** (rs113 (6.4): the integral formula itself at
`𝐯 = 0`): `𝕍^int_0(Y; B) = 𝕍^J(Y; 0) + g″(0)/2`, `g(x) = [𝕍^G + τ𝕍^A](Y; x B)`; it vanishes when
`𝕍^J(Y; 0) = 0` and `g″(0) = 0` (II-20-103: "They vanish at `v = 0`", L36974). -/
theorem interpolatedPotential_zero (τ : ℂ)
    (VJ VG VA : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ) :
    interpolatedPotential D N K k τ VJ VG VA (fun _ ↦ 0) Y B = VJ Y 0 +
      iteratedDeriv 2 (fun x : ℝ ↦ VG Y ((x : ℂ) • B) + τ * VA Y ((x : ℂ) • B)) 0 / 2 := by
  have h12 : ∫ σ in (0 : ℝ)..1, (1 - σ) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) 1]
    norm_num [integral_id]
  rw [interpolatedPotential_const]
  simp only [Complex.ofReal_zero, zero_smul, mul_zero]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, h12]
  push_cast
  ring

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The bond derivative at the diagonal** `∂_{v_b} 𝕍_𝐯 |_{𝐯 = (v, …, v)}` (L36941–36946) of a
family `𝐯 ↦ 𝕍_𝐯`: the derivative in the parameter of the bond `b` alone. -/
def bondDerivative
    (P : (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ) →
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (v : ℝ) (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  deriv (fun s : ℝ ↦ P (Function.update (fun _ ↦ v) c s) Y B) v

/-! ### The fluctuation contribution (II-20-115, II-53-23) -/

/-- **The origins of the interaction path** `{𝕍^q, 𝕍^int_v, 𝕍'_v}` (II-20-115, L41569–41571). -/
inductive StepOrigin
  /-- The gauge quadratic potential `𝕍^q`, of sort `Σ_q`. -/
  | quadratic
  /-- The interpolated interaction `𝕍^int_v`, of sort `Σ_v` (L36924–36925). -/
  | interaction
  /-- The interpolated fourth potential `𝕍'_v`, of sort `Σ_v`. -/
  | fourth
  deriving DecidableEq

instance : Fintype StepOrigin :=
  ⟨{.quadratic, .interaction, .fourth}, fun o ↦ by cases o <;> simp⟩

/-- The sorts of the origins: `𝕍^int_v` and `𝕍'_v` restricted to `|B(b)| < 𝔟` have sort `Σ_v`
(L36923–36924), `𝕍^q` sort `Σ_q`. -/
def StepOrigin.Valued : StepOrigin → Prop
  | quadratic => False
  | interaction => True
  | fourth => True

instance : DecidablePred StepOrigin.Valued := fun o ↦ by
  cases o <;> unfold StepOrigin.Valued <;> infer_instance

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The potentials of the interaction path at `v`** (II-20-115, L41569–41571): `𝕍^q`, the
interpolated interaction `𝕍^int_{(v,…,v)}` and the interpolated fourth potential
`𝕍'_{(v,…,v)}(Y; B) = 𝕍'(Y; v B)`. -/
def stepPotentials (τ : ℂ)
    (Vq VJ VG VA V' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (v : ℝ) : StepOrigin → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ
  | .quadratic => Vq
  | .interaction => interpolatedPotential D N K k τ VJ VG VA fun _ ↦ v
  | .fourth => fun Y B ↦ V' Y (scaleCoord D N K k Y (fun _ ↦ v) B)

/-- **The interaction path term** `E^•[𝕍'](X, b) = ∫_0^1 E'[{𝕍^q, 𝕍^int_v, 𝕍'_v};
𝕍̇^int_{v,b} + 𝕍̇'_{v,b}](X) dv` (II-20-115, L41569–41572): the cluster sum with one insertion
(`localInsertion`, sort `Σ_v`) at the threshold `𝔟`, all cutoff parameters `1` (L36947–36948),
on the big region `R = X`. -/
def interactionPathTerm (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (τ : ℂ) (Vq VJ VG VA V' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (X : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℂ :=
  ∫ v in (0 : ℝ)..1, localInsertion D N K k b 𝔟 (fun _ ↦ 1) StepOrigin.Valued
    (stepPotentials D N K k τ Vq VJ VG VA V' v) True
    (fun Y B ↦ bondDerivative D N K k (interpolatedPotential D N K k τ VJ VG VA) v c Y B +
      bondDerivative D N K k (fun w Y B ↦ V' Y (scaleCoord D N K k Y w B)) v c Y B) G X X

/-- **The bond term of the fluctuation contribution** `(E^χ + E^•[𝕍'])(X, b)` (II-20-115,
II-53-23) at the finite threshold `𝔟`: the sharp-cutoff difference of the single origin `𝕍^q`
(`cutoffBondTerm`) and the interaction path term, on the big region `R = X`. -/
def fluctuationBondTerm (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ) (τ : ℂ)
    (Vq VJ VG VA V' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (X : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℂ :=
  cutoffBondTerm D N K k b 𝔟 (fun _ : Unit ↦ Vq) G X X c +
    interactionPathTerm D N K k b (ENNReal.ofReal 𝔟) τ Vq VJ VG VA V' G X c

/-- **The site term of the fluctuation contribution** `𝐅[𝕍'](X, z) = ∑_b h_z(b) (E^χ + E^•)(X, b)`
(II-53-23, L41578–41582): the bond terms distributed to the sites `z` of level `k + 1` by the tents
`h_z(b)` (`bondTent`, II-20-13). -/
def fluctuationSiteTerm (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ) (τ : ℂ)
    (Vq VJ VG VA V' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) : ℂ :=
  ∑ c, (bondTent D.L N K k z c : ℂ) * fluctuationBondTerm D N K k b 𝔟 τ Vq VJ VG VA V' G X c

omit [NeZero D.L] [NeZero N] [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O] in
/-- **The field threshold** `𝔟(t) = A₁ (log t)^{𝔭₀}` (L43756–43760) of the construction. -/
def stepThreshold (t : ℝ) : ℝ :=
  D.A₁ * Real.log t ^ D.p₀

end LatticeGauge.LargeField
