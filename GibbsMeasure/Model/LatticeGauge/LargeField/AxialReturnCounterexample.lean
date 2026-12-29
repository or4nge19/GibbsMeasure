/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.AffineAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The averaged returning gauge of a constant fluctuation

T. Bałaban, CMP 99 (1985), 75, §G, Proposition 7: the equality printed in (1.145) between the
averages of the returned axial representative and the coordinate `Q_j` of the input is false on
`Ω_j^{(j)}` (Divergences CMP99a-1.145; Codex rs34 §7.2). The witness at depth one is a constant
fluctuation `X` along a direction `μ` and the centred phase gauge `v(x) = exp (q(x) X)`, `q(x)` the
offset along `μ` of `x` from the centre of its block (`torusBlockOffset`, rs34 (B.14)).

* `exists_gaugeTransformAverage_centredPhase_eq_one` (rs34 (B.15) at depth one): for odd `L`, a
  contour choice `F` and `X` small, the one-step average of the centred phase gauge at the trivial
  background (`gaugeTransformAverage`, CMP 98 (78)) is `1`: the constraint (1.29) of the top level.
  The relative transports are `exp (n_μ X)`, their logarithms `n_μ X`, and the offsets of an odd
  block sum to `0` (`Abelian.sum_blockOffsets_apply_of_odd`).
* `pathHolonomy_gaugeTransform_centredPhase` (rs34 §7.2 at depth one): the gauge transform `W^v`
  of the field `W = exp X` on the links along `μ` (`1` on the others) has transport `1` along
  every contour from a block centre to an offset in the block: the transport of `W` is
  `exp (n_μ X)` (`pathHolonomy_ite_dir`, `expUnit_intCast_smul`), cancelled by `v` at the end.
  So the relative contour variables of `W^v` at the trivial background are `1` (the relative axial
  gauge (1.19) of depth one).
* `LargeField.exists_isAveragedGaugeConstraint_centredPhase`: on the full domains `Ω_j = T` at
  the trivial background, the centred phase gauge satisfies the constraints (1.29)
  (`IsAveragedGaugeConstraint`): `Λ₁` is the coarse torus and `Λ₀ = ∅`.
* `LargeField.isDomainRelativeAxial_one_of_centredPhase` (the relative axial gauge (1.19) at depth
  one): the gauge transform of `exp X` along `μ` by the centred phase gauge, read in `SU(n)`, is
  in the relative averaged axial gauge of the trivial background for every `r > 0`.
* `covariantGrad_one_dir`, `covariantCurlCurl_one_dir` (the bounds (1.140) of a constant
  fluctuation): at the flat background, a field depending only on the direction of the link has
  covariant gradient and covariant curl-curl `0`.
* `LargeField.not_forall_axialReturn_comparison` (**(1.145) is false**): for odd `L ≥ 3`,
  `SU(n)` with `n ≥ 2`, every radius `r > 0` and contour choice `F`, no thresholds `α₀, α₂` make
  the printed equality hold under (1.139), (1.140), (1.29) and (1.19). Witness `K = N = 1`,
  `Ω_j = T`, `U₀ = 1`, `Y = θ t₀` along `μ`: the returned field is `1` on the link from a block
  centre along `μ` while `Q₀ = θ t₀ ≠ 0`. The corrected identity keeping both endpoint gauges is
  `levelFieldN_gaugeTransform_twistField_mul_inv` (NewAverage).
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The centred phase gauge** (Codex rs34 (B.14) at depth one): `exp (q(x) X)`, `q(x)` the
offset along `μ` of `x` from the centre of its block of side `L`. -/
noncomputable def centredPhaseGauge (L N : ℕ) (μ : ι) (X : A) (x : ι → ZMod (L * N)) : Aˣ :=
  expUnit (((torusBlockOffset L N x μ : ℤ) : ℂ) • X)

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness: the centred phase gauge is `1` at the block centres.** -/
theorem centredPhaseGauge_torusBlockCenter {L N : ℕ} [NeZero L] [NeZero N] (μ : ι) (X : A)
    (z : ι → ZMod N) : centredPhaseGauge L N μ X (torusBlockCenter L N z) = 1 := by
  rw [centredPhaseGauge, torusBlockOffset_torusBlockCenter]
  simp [expUnit_zero]

/-- **The average of the centred phase gauge is `1`** (Codex rs34 (B.15) at depth one): for odd
`L`, a contour choice `F` and `‖X‖ L < δ`, the one-step average of the centred phase gauge at the
trivial background is `1` on every coarse site. -/
theorem exists_gaugeTransformAverage_centredPhase_eq_one : ∃ δ > 0, ∀ (L N : ℕ) [NeZero L]
    [NeZero N], Odd L → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (μ : ι) (X : A), ‖X‖ * L < δ →
        gaugeTransformAverage F L N 1 (centredPhaseGauge L N μ X) = 1 := by
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨δ, hδ, fun L N _ _ hL F hF μ X hX ↦ funext fun z ↦ ?_⟩
  have hterm : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      localLog ℂ A ((relTransport (Pi.single · 1) 1 (centredPhaseGauge L N μ X)
        (torusBlockCenter L N z) Γ : Aˣ) : A) = ((n μ : ℝ)) • X := by
    intro n hn Γ hΓ
    have hoff := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
      (mem_blockOffsets.1 hn)).2
    have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ =
        torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N)) := by
      rw [pathEnd_of_mem_contourFamily ((hF n).2 hΓ), sum_zsmul_single_one]
    have hn' : |(n μ : ℝ)| ≤ L := by
      have := (mem_blockOffsets.1 hn) μ
      have h2 : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
      rw [abs_le]
      constructor <;> push_cast <;> [exact_mod_cast (by omega : -(L : ℤ) ≤ n μ);
        exact_mod_cast (by omega : n μ ≤ (L : ℤ))]
    rw [relTransport, pathHolonomy_one, centredPhaseGauge_torusBlockCenter, hend]
    simp only [inv_one, one_mul, mul_one]
    rw [centredPhaseGauge, hoff, coe_expUnit]
    rw [show (((n μ : ℤ) : ℂ)) • X = ((n μ : ℝ)) • X by
      rw [← Complex.coe_smul]; push_cast; rfl]
    refine hlog _ (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |(n μ : ℝ)| * ‖X‖ ≤ L * ‖X‖ := by gcongr
      _ < δ := by rwa [mul_comm]
  have hsum : gaugeTransformAverageLog F L N 1 (centredPhaseGauge L N μ X) z = 0 := by
    rw [gaugeTransformAverageLog, contourAverage]
    have hin (n : ι → ℤ) (hn : n ∈ blockOffsets L) :
        ∑ Γ ∈ F n, ((#(F n) : ℝ))⁻¹ • localLog ℂ A ((relTransport (Pi.single · 1) 1
          (centredPhaseGauge L N μ X) (torusBlockCenter L N z) Γ : Aˣ) : A) =
          ((n μ : ℝ)) • X := by
      have hc : (#(F n) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (hF n).1).ne'
      rw [sum_congr rfl fun Γ hΓ ↦ by rw [hterm n hn Γ hΓ], sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [sum_congr rfl fun n hn ↦ by rw [hin n hn], ← smul_sum, ← sum_smul,
      Abelian.sum_blockOffsets_apply_of_odd hL μ, zero_smul, smul_zero]
  rw [gaugeTransformAverage, hsum, expUnit_zero, mul_one, centredPhaseGauge_torusBlockCenter]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **Integer multiples in the exponent** (home: beside `expUnit`, `RegularClass`):
`exp (k X) = (exp X)^k` in the units, `k ∈ ℤ`. -/
theorem expUnit_intCast_smul (X : A) (k : ℤ) : expUnit ((k : ℂ) • X) = expUnit X ^ k := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hinv : (expUnit X)⁻¹ = expUnit (-X) := by
    refine inv_eq_of_mul_eq_one_right (a := expUnit X) (b := expUnit (-X)) (Units.ext ?_)
    rw [Units.val_mul, coe_expUnit, coe_expUnit, ← exp_add_of_commute (Commute.neg_right
      (Commute.refl X)), add_neg_cancel, exp_zero, Units.val_one]
  induction k using Int.induction_on with
  | zero => simp [expUnit_zero]
  | succ k ih =>
    rw [zpow_add_one, ← ih]
    refine Units.ext ?_
    rw [Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit,
      ← exp_add_of_commute ((Commute.refl X).smul_left _)]
    congr 1
    push_cast
    rw [add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub_one, ← ih, hinv]
    refine Units.ext ?_
    rw [Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit,
      ← exp_add_of_commute (((Commute.refl X).neg_right).smul_left _)]
    congr 1
    push_cast
    rw [sub_smul, one_smul, sub_eq_add_neg]

omit [Fintype ι] [LinearOrder ι] in
/-- **The transport of a field along one direction** (home: `Path`): for `U = E` on the links
along `μ` and `1` on the others, the transport along a word is `E` to the power of its
displacement along `μ`. -/
theorem pathHolonomy_ite_dir {X G : Type*} [AddCommGroup X] [Group G] [DecidableEq ι]
    (e : ι → X) (μ : ι) (E : G) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ if l.dir = μ then E else 1) x w =
      E ^ (pathEnd (Pi.single · 1 : ι → ι → ℤ) 0 w μ) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, ih, pathEnd_cons]
    simp only [pathEnd_eq_add_sum]
    obtain ⟨ν, _ | _⟩ := s
    · by_cases h : ν = μ
      · subst h
        simp [stepTransport, stepTarget, zpow_add, zpow_neg]
      · simp [stepTransport, stepTarget, h, Ne.symm h]
    · by_cases h : ν = μ
      · subst h
        simp [stepTransport, stepTarget, zpow_add]
      · simp [stepTransport, stepTarget, h, Ne.symm h]

/-- **The returned field is `1` along the contours of the blocks** (Codex rs34 §7.2 at depth
one): for the constant fluctuation `exp X` on the links along `μ` and the centred phase gauge
`v`, the transport of `W^v` along every contour from the centre of a block to an offset in the
block is `1`. -/
theorem pathHolonomy_gaugeTransform_centredPhase {L N : ℕ} [NeZero L] [NeZero N] (μ : ι)
    (X : A) (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (centredPhaseGauge L N μ X)
        fun l ↦ if l.dir = μ then expUnit X else 1) (torusBlockCenter L N z) Γ = 1 := by
  have hoff := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
    (mem_blockOffsets.1 hn)).2
  have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ =
      torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N)) := by
    rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one]
  have hd : pathEnd (Pi.single · 1 : ι → ι → ℤ) 0 Γ μ = n μ := by
    rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one, zero_add]
    rfl
  rw [pathHolonomy_gaugeTransform, pathHolonomy_ite_dir, hd, centredPhaseGauge_torusBlockCenter,
    hend, centredPhaseGauge, hoff, ← expUnit_intCast_smul, one_mul, mul_inv_cancel]

section Flat

variable {X : Type*} [AddCommGroup X] (e : ι → X)

omit [Fintype ι] [LinearOrder ι] in
/-- **A field constant along the lattice has covariant gradient `0` at the flat background.** -/
theorem covariantGrad_one_dir (ξ : ℝ) (c : ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ (1 : LatticeLink X ι → unitary A) (fun l ↦ c l.dir) ν l = 0 := by
  rw [covariantGrad_one, latticeGrad_apply, sub_self, smul_zero]

omit [LinearOrder ι] in
/-- **A field constant along the lattice has covariant curl-curl `0` at the flat background**: the
linearised transport around each staple is `c μ ± c ν - c μ ∓ c ν = 0`. -/
theorem covariantCurlCurl_one_dir (ξ : ℝ) (c : ι → selfAdjoint A) (l : LatticeLink X ι) :
    covariantCurlCurl e ξ 1 (fun l ↦ c l.dir) l = 0 := by
  have h (μ ν : ι) (b : Bool) (x : X) :
      pathHolonomyDeriv 1 e (fun l ↦ c l.dir) x (stapleWord μ ν b) = 0 := by
    cases b <;> simp [pathHolonomyDeriv, stapleWord, stepTransportDeriv, stepTransport,
      unitaryConj_apply]
  simp [covariantCurlCurl, h]

end Flat

namespace LargeField

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The centred phase gauge satisfies the constraints (1.29)** (CMP 99a (1.29); Codex rs34
(B.15) at depth one) on the full domains `Ω_j = T` at the trivial background: `Λ₁` is the coarse
torus, where the average of the gauge is `1`, and `Λ₀ = ∅`. -/
theorem exists_isAveragedGaugeConstraint_centredPhase : ∃ δ > 0, ∀ (L N : ℕ) [NeZero L]
    [NeZero N], Odd L → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (μ : ι) (X : Matrix n n ℂ), ‖X‖ * L < δ →
        IsAveragedGaugeConstraint (K := 1) F (fun _ ↦ univ) (1 : LevelField ι n L N 1)
          (centredPhaseGauge L (towerSize L N 0) μ X) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_gaugeTransformAverage_centredPhase_eq_one (ι := ι) (A := Matrix n n ℂ)
  refine ⟨δ, hδ, fun L N _ _ hL F hF μ X hX i hi y hy ↦ ?_⟩
  interval_cases i
  · have hb : finestBackground L N (1 : LevelField ι n L N 1) 1 = 1 := by
      funext l
      simp only [finestBackground, finestAverage_one_apply, Pi.one_apply, map_one]
    have h1 := finestGaugeTransformAverage_succ (F := F) (K := 1)
      (finestBackground L N (1 : LevelField ι n L N 1)) (i := 0) (by norm_num)
      (centredPhaseGauge L (towerSize L N 0) μ X)
    erw [finestGaugeTransformAverage_self, hb] at h1
    rw [h1]
    exact congrFun (h L (towerSize L N 0) hL F hF μ X hX) y
  · exfalso
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hy
    have hl := (Finset.mem_filter.1 hx).2
    rw [Multiscale.layer, Nat.findGreatest_eq (Finset.mem_univ x)] at hl
    omega

/-- **The returned field is in the relative axial gauge of the trivial background** (CMP 99a
(1.19) at depth one; Codex rs34 §7.2): if `U'` is, in the units, the gauge transform of the
constant fluctuation `exp X` on the links along `μ` by the centred phase gauge, then `U'` is in the
relative averaged axial gauge of `1` on all domains, for every `r > 0`: its relative contour
variables are `1` (`pathHolonomy_gaugeTransform_centredPhase`). -/
theorem isDomainRelativeAxial_one_of_centredPhase {L N : ℕ} [NeZero L] [NeZero N] {r : ℝ}
    (hr : 0 < r) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))) (μ : ι) (X : Matrix n n ℂ)
    (U' : LevelField ι n L N 1)
    (hU' : ∀ l, Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U' l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (centredPhaseGauge L (towerSize L N 0) μ X)
        (fun l ↦ if l.dir = μ then expUnit X else 1) l) :
    IsDomainRelativeAxial r Ω (1 : LevelField ι n L N 1) U' := by
  intro m hm x _ _
  obtain rfl : m = 0 := by omega
  have hU : finestAverage L N (0 + 1) U' = U' := finestAverage_self U'
  have h1 : finestAverage L N (0 + 1) (1 : LevelField ι n L N 1) = 1 := finestAverage_one _
  have h1' : toUnitaryField (1 : LevelField ι n L N 1) = 1 := by
    funext l
    exact map_one _
  refine ⟨fun _ ↦ 0, fun _ ↦ by simpa using hr, fun Γ ↦ ?_, by simp⟩
  have hp : pathHolonomy (Pi.single · 1) (toUnitaryField U')
      (torusBlockCenter L (towerSize L N 0) (torusBlockIndex L (towerSize L N 0) x)) Γ = 1 := by
    refine Unitary.toUnits_injective ?_
    rw [map_pathHolonomy, map_one, show (Unitary.toUnits ∘ toUnitaryField U') = _ from funext hU']
    exact pathHolonomy_gaugeTransform_centredPhase μ X _ (torusBlockOffset_mem_blockOffsets x) Γ.2
  simp only [hU, h1, relativeContourVariable, h1', pathHolonomy_one, hp, inv_one, mul_one,
    NormedSpace.exp_zero, OneMemClass.coe_one]

/-- **CMP 99a (1.145) is false** (T. Bałaban, CMP 99 (1985), 75, §G, Proposition 7; Divergences
CMP99a-1.145; Codex rs34 §7). The printed sentence: for `α₀, α₂` small, if `U₀ ∈ 𝔘_k(Ω, α₀)`
(1.139), `A` satisfies (1.140) and the gauge `u` with the constraints (1.29) brings `e^{iηA} U₀` to
the relative axial gauge (1.19) of `U₀`, then `|Ū^j((e^{iηA}U₀)^u) - Ū₀^j| = |e^{iQ_j(U₀,ηA)} - 1|`
on `Ω_j^{(j)}`, `η = L^{-k}`. Read here with `Y = ηA`: (1.139) on the whole torus for both link
observables (the current and `D⋆∂U`), (1.140) strictly on every link in the forms of
`twistField_mem_domainRegularSet`, the bonds of `Ω_j^{(j)}` with both ends in `Ω_j`, every domain
sequence, every barycenter radius `r > 0` of (1.19) and every contour choice `F`: hypotheses at
least as strong as printed, so the negation refutes the printed sentence. For every odd `L ≥ 3`,
`SU(n)` with `n ≥ 2`, every projection and domain parameters `M, ϱ`, no thresholds work. Witness:
`K = N = 1`, `Ω_j = T`, `U₀ = 1`, `Y = θ t₀` on the links along `μ`, `u` the centred phase gauge
(`exists_isAveragedGaugeConstraint_centredPhase`, `isDomainRelativeAxial_one_of_centredPhase`):
the returned field is `1` on the link from a block centre along `μ`, while `Q₀ = θ t₀ ≠ 0`. The
corrected identity keeps the endpoint gauges (`levelFieldN_gaugeTransform_twistField_mul_inv`). -/
theorem not_forall_axialReturn_comparison {i₀ j₀ : n} (hij : i₀ ≠ j₀) (μ : ι)
    (proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (hF : IsContourChoice F) {L : ℕ} [NeZero L]
    (hL : Odd L) (hL3 : 3 ≤ L) (M : ℕ) (ϱ : ℝ) :
    ¬ ∃ ᾱ > 0, ∀ α₀ α₂ : ℝ, 0 < α₀ → α₀ < ᾱ → 0 < α₂ → α₂ < ᾱ →
      ∀ (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K M ϱ Ω →
      ∀ (U₀ U' : LevelField ι n L N K) (Y : FineField ι (Matrix n n ℂ) L N K)
        (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ),
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1)
          (current (Pi.single · 1) proj 1) L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω K Set.univ →
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω K Set.univ →
        (∀ j ≤ K, ∀ l, ‖(Y l : Matrix n n ℂ)‖ < α₂ * ((L : ℝ) ^ j)⁻¹) →
        (∀ j ≤ K, ∀ ν l, ((L : ℝ) ^ K)⁻¹ * ‖covariantGrad (Pi.single · 1) ((L : ℝ) ^ K)⁻¹
          (toUnitaryLevelField U₀) (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖ <
            α₂ * ((L : ℝ) ^ j)⁻¹ ^ 2) →
        (∀ j ≤ K, ∀ l, ‖proj (covariantCurlCurl (Pi.single · 1) ((L : ℝ) ^ K)⁻¹
          (toUnitaryLevelField U₀) Y l)‖ < α₂ * ((L : ℝ) ^ j * ((L : ℝ) ^ K)⁻¹)⁻¹ ^ 3) →
        toUnitaryLevelField U' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u)
            (twistField (toUnitaryLevelField U₀) Y) →
        IsAveragedGaugeConstraint F Ω U₀
          (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x))) →
        IsDomainRelativeAxial r Ω U₀ U' →
        ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι,
          b.site ∈ domainCoarseSites Ω (K - j) →
          b.target (Pi.single · 1) ∈ domainCoarseSites Ω (K - j) →
          ‖(finestAverage L N (K - j) U' b : Matrix n n ℂ) - finestAverage L N (K - j) U₀ b‖ =
            ‖(selfAdjoint.expUnitary (towerNewCoord F (toUnitaryLevelField U₀) (K - j) Y b) :
              Matrix n n ℂ) - 1‖ := by
  rintro ⟨ᾱ, hᾱ, h⟩
  obtain ⟨δ, hδ, hcon⟩ := exists_isAveragedGaugeConstraint_centredPhase (ι := ι) (n := n)
  obtain ⟨t₀, htr, ht₀, φ, hφ, hφθ⟩ :=
    Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one hij
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hα0 : 0 < ᾱ / 2 := by positivity
  obtain ⟨θ, hθ0, hθδ, hθα, hθ1⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * L < δ ∧ θ * L < ᾱ / 2 ∧ θ ≤ 1 := by
    refine ⟨min (ᾱ / 4) (min (δ / 2) 1) / L, by positivity, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    · exact (div_le_self (by positivity) hL1).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the exponentials `exp (i s t₀)` in `SU(n)`
  have hsu (s : ℝ) : ((selfAdjoint.expUnitary (s • t₀) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [selfAdjoint.expUnitary_coe]
    refine Matrix.exp_I_smul_mem_specialUnitaryGroup (s • t₀).2 ?_
    rw [selfAdjoint.val_smul, Matrix.trace_smul, htr, smul_zero]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Matrix.specialUnitaryGroup n ℂ, ∀ s,
      Matrix.specialUnitaryGroup.toUnitary (g s) = selfAdjoint.expUnitary (s • t₀) :=
    ⟨fun s ↦ ⟨_, hsu s⟩, fun _ ↦ rfl⟩
  have hg0 : g 0 = 1 := Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (by
    rw [hg, zero_smul, selfAdjoint.expUnitary_zero, map_one])
  have hnorm : ‖((θ • t₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ θ := by
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0]
    exact mul_le_of_le_one_right hθ0.le ht₀
  -- the witness
  let X : Matrix n n ℂ := Complex.I • ((θ • t₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)
  let c : ι → selfAdjoint (Matrix n n ℂ) := fun ν ↦ if ν = μ then θ • t₀ else 0
  let Y : FineField ι (Matrix n n ℂ) L 1 1 := fun l ↦ c l.dir
  let u : (ι → ZMod (towerSize L 1 1)) → Matrix.specialUnitaryGroup n ℂ :=
    fun x ↦ g ((torusBlockOffset L (towerSize L 1 0) x μ : ℝ) * θ)
  let w : LevelField ι n L 1 1 := fun l ↦ if l.dir = μ then g θ else 1
  let U' : LevelField ι n L 1 1 :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u w
  have hu (x : ι → ZMod (towerSize L 1 1)) : Unitary.toUnits
      (Matrix.specialUnitaryGroup.toUnitary (u x)) =
        expUnit (((torusBlockOffset L (towerSize L 1 0) x μ : ℤ) : ℂ) • X) := by
    refine Units.ext ?_
    simp only [X]
    rw [Unitary.val_toUnits_apply, hg, selfAdjoint.expUnitary_coe, coe_expUnit,
      selfAdjoint.val_smul, selfAdjoint.val_smul, mul_smul, Int.cast_smul_eq_zsmul ℝ,
      Int.cast_smul_eq_zsmul ℂ]
    congr 1
    exact smul_comm _ _ _
  have hw (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) :
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (w l)) =
        if l.dir = μ then expUnit X else 1 := by
    simp only [w]
    split_ifs
    · refine Units.ext ?_
      rw [Unitary.val_toUnits_apply, hg, selfAdjoint.expUnitary_coe, coe_expUnit]
    · rw [map_one, map_one]
  have hU'u (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) :
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U' l)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (centredPhaseGauge L (towerSize L 1 0) μ X)
          (fun l ↦ if l.dir = μ then expUnit X else 1) l := by
    simp only [U', gaugeTransform_apply, map_mul, map_inv, hu, hw]
    rfl
  have hYn (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) : ‖(Y l : Matrix n n ℂ)‖ ≤ θ := by
    simp only [Y, c]
    split_ifs
    · exact hnorm
    · simpa using hθ0.le
  have hXL : ‖X‖ * L < δ := by
    have : ‖X‖ ≤ θ := by
      simp only [X, norm_smul, Complex.norm_I, one_mul]
      exact hnorm
    nlinarith
  -- the hypotheses of the printed sentence
  have hΩ : IsDomainSequence L 1 1 M ϱ fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 1))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have h139a : toUnitaryLevelField (1 : LevelField ι n L 1 1) ∈ domainRegularSet (Pi.single · 1)
      (current (Pi.single · 1) proj 1) L (fun _ ↦ ᾱ / 2) (fun _ ↦ ᾱ / 2)
        (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 1)))) 1 Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (fun l ↦ current_one proj 1 l) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hα0) (fun _ _ ↦ hα0)
  have h139b : toUnitaryLevelField (1 : LevelField ι n L 1 1) ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ ᾱ / 2) (fun _ ↦ ᾱ / 2)
        (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 1)))) 1 Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hα0) (fun _ _ ↦ hα0)
  have hY (j : ℕ) (hj : j ≤ 1) (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) :
      ‖(Y l : Matrix n n ℂ)‖ < ᾱ / 2 * ((L : ℝ) ^ j)⁻¹ := by
    have hLj : (L : ℝ) ^ j ≤ L := by
      interval_cases j <;> simp [hL1]
    calc ‖(Y l : Matrix n n ℂ)‖ ≤ θ := hYn l
      _ < ᾱ / 2 * (L : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
        exact hθα
      _ ≤ ᾱ / 2 * ((L : ℝ) ^ j)⁻¹ := by gcongr
  have hgrad (j : ℕ) (_ : j ≤ 1) (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) :
      ((L : ℝ) ^ 1)⁻¹ * ‖covariantGrad (Pi.single · 1) ((L : ℝ) ^ 1)⁻¹
        (toUnitaryLevelField (1 : LevelField ι n L 1 1)) (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖ <
          ᾱ / 2 * ((L : ℝ) ^ j)⁻¹ ^ 2 := by
    rw [toUnitaryLevelField_one, show covariantGrad (Pi.single · 1) ((L : ℝ) ^ 1)⁻¹
      (1 : LatticeLink (ι → ZMod (towerSize L 1 1)) ι → unitary (Matrix n n ℂ))
      (fun l ↦ (Y l : Matrix n n ℂ)) ν l = 0 from
        covariantGrad_one_dir _ _ (fun ν ↦ (c ν : Matrix n n ℂ)) ν l, norm_zero, mul_zero]
    positivity
  have hcurl (j : ℕ) (_ : j ≤ 1) (l : LatticeLink (ι → ZMod (towerSize L 1 1)) ι) :
      ‖proj (covariantCurlCurl (Pi.single · 1) ((L : ℝ) ^ 1)⁻¹
        (toUnitaryLevelField (1 : LevelField ι n L 1 1)) Y l)‖ <
          ᾱ / 2 * ((L : ℝ) ^ j * ((L : ℝ) ^ 1)⁻¹)⁻¹ ^ 3 := by
    rw [toUnitaryLevelField_one, show covariantCurlCurl (Pi.single · 1) ((L : ℝ) ^ 1)⁻¹
      (1 : LatticeLink (ι → ZMod (towerSize L 1 1)) ι → unitary (Matrix n n ℂ)) Y l = 0 from
        covariantCurlCurl_one_dir _ _ c l, map_zero, norm_zero]
    positivity
  have hU'Y : toUnitaryLevelField U' = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u)
        (twistField (toUnitaryLevelField (1 : LevelField ι n L 1 1)) Y) := by
    rw [toUnitaryLevelField_gaugeTransform, toUnitaryLevelField_one]
    congr 1
    funext l
    simp only [toUnitaryLevelField, twistField, Pi.one_apply, mul_one, w, Y, c]
    split_ifs
    · exact hg θ
    · simp
  have hcon' : IsAveragedGaugeConstraint F (fun _ ↦ univ) (1 : LevelField ι n L 1 1)
      (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x))) := by
    rw [show (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x))) =
      centredPhaseGauge L (towerSize L 1 0) μ X from funext hu]
    exact hcon L 1 hL F hF μ X hXL
  have hax := isDomainRelativeAxial_one_of_centredPhase hr
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 1)))) μ X U' hU'u
  have key := h (ᾱ / 2) (ᾱ / 2) hα0 (by linarith) hα0 (by linarith) 1 1 _ hΩ 1 U' Y u h139a
    h139b hY hgrad hcurl hU'Y hcon' hax 0 (Nat.zero_le 1)
  rw [Nat.sub_zero] at key
  simp only [finestAverage_self_apply] at key
  rw [toUnitaryLevelField_one] at key
  -- the failure on the link from the centre of the block `0` along `μ`
  set z := torusBlockCenter L (towerSize L 1 0) 0 with hz
  have hb : ∀ x : ι → ZMod (towerSize L 1 1), x ∈ domainCoarseSites
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 1 1)))) 1 :=
    fun x ↦ Finset.mem_image.2 ⟨x, Finset.mem_univ _, towerIndex_self x⟩
  have key' := key ⟨z, μ⟩ (hb _) (hb _)
  have hsingle : (Pi.single μ 1 : ι → ZMod (L * towerSize L 1 0)) =
      fun ν ↦ (((Pi.single μ 1 : ι → ℤ) ν : ℤ) : ZMod (L * towerSize L 1 0)) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
    · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, Int.cast_zero]
  have hoff (x : ι → ZMod (L * towerSize L 1 0)) (hx : x = z + Pi.single μ 1) :
      torusBlockOffset L (towerSize L 1 0) x μ = 1 := by
    rw [hx, hsingle, (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (N := towerSize L 1 0) 0 (m := (Pi.single μ 1 : ι → ℤ)) fun ν ↦ ?_).2, Pi.single_eq_same]
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hν]
      omega
  have hUb : U' ⟨z, μ⟩ = 1 := by
    have h1 : u z = 1 := by
      simp only [u, z, torusBlockOffset_torusBlockCenter, Pi.zero_apply, Int.cast_zero, zero_mul,
        hg0]
    have h3 : u (LatticeLink.target (Pi.single · 1)
        (⟨z, μ⟩ : LatticeLink (ι → ZMod (towerSize L 1 1)) ι)) = g θ := by
      have ho := hoff (LatticeLink.target (Pi.single · 1)
        (⟨z, μ⟩ : LatticeLink (ι → ZMod (towerSize L 1 1)) ι)) rfl
      exact congrArg g ((congrArg (fun q : ℤ ↦ (q : ℝ) * θ) ho).trans
        (by rw [Int.cast_one, one_mul]))
    calc U' ⟨z, μ⟩ = u z * w ⟨z, μ⟩ * (u (LatticeLink.target (Pi.single · 1)
        (⟨z, μ⟩ : LatticeLink (ι → ZMod (towerSize L 1 1)) ι)))⁻¹ := rfl
      _ = 1 := by
        rw [h1, h3, one_mul, show w ⟨z, μ⟩ = g θ by simp only [w, ↓reduceIte], mul_inv_cancel]
  have e1 : towerNewAverage F (1 : LatticeLink (ι → ZMod (towerSize L 1 1)) ι →
      unitary (Matrix n n ℂ)) (twistField 1 Y) 1 = twistField 1 Y :=
    (towerNewAverage_of_le F 1 _ le_rfl).trans (levelFieldN_self _)
  have e2 : levelFieldN (Matrix n n ℂ) L 1 1 (1 : LatticeLink (ι → ZMod (towerSize L 1 1)) ι →
      unitary (Matrix n n ℂ)) 1 = 1 := levelFieldN_self _
  have hYb : Y ⟨z, μ⟩ = θ • t₀ := by simp [Y, c]
  have hbr : ‖((selfAdjoint.expUnitary (Y ⟨z, μ⟩) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      1‖ < 2 := (Unitary.norm_expUnitary_sub_one_le _).trans_lt ((hYn _).trans_lt (by linarith))
  simp only [towerNewCoord, e1, e2, twistField, Pi.one_apply, mul_one, inv_one] at key'
  rw [expUnitary_argSelfAdjoint hbr, hUb, hYb] at key'
  simp only [OneMemClass.coe_one, sub_self, norm_zero] at key'
  have hle : |φ ((selfAdjoint.expUnitary (θ • t₀) : Matrix n n ℂ) - 1)| ≤ 0 := by
    rw [← Real.norm_eq_abs, key']
    exact (φ.le_opNorm _).trans (by nlinarith [norm_nonneg ((selfAdjoint.expUnitary (θ • t₀) :
      Matrix n n ℂ) - 1)])
  rw [hφθ] at hle
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_gt_three])
  linarith [le_abs_self (Real.sin θ)]

end LargeField

end LatticeGauge
