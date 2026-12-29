/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepNormalisation
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Tilted
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage

/-!
# The source's vacuum constant of the never-large small-field integral

Research note rs20 (R8.22)–(R8.24), from [CA] I Def `4.36:def-step-normalisation`
((4.36:eq-step-normalisation-1)–(-2), I:159059–159120) at the never-large label, which takes the
one-step numbers of T. Bałaban, CMP 119 (1988) 243, (3.15) p. 267 and (3.33) p. 273, as printed.
The source integral of the never-large label after `k` steps has the density
`χ_k exp (-x_k A(𝓜_k) + 𝐄_k + c_k^src)` with respect to the product Haar measure, where

`c_k^src = ∑_{j<k} [d q_j (D_G log g_j + log σ_n + ν_𝔤) + e_j^vac]` (`sourceConstant`).

**The objects.**
* `q_j = (L^d - 1) V_{j+1}` (`stepVertexCount`): `V_i = |𝕋^{(i)}| = (n / L^i)^d` is the number of
  sites of the block lattice of level `i` of the fine torus `(ℤ/n)^d` in the **source step
  indexing** (`i = 0` the finest), which is that of `EffectiveActionData` (its term of level `j`
  lives on the cubes of side `M L^j`, `g_j = D.coupling j`). On the carrier's tower the level `i`
  is the torus of level `K - i` (`towerSize L N (K - i)`), and `q_j = V_j - V_{j+1}`, the free
  gauge vertices of the step `j` (`stepVertexCount_towerSize`). The starred bonds number
  `|𝕋^{(j)*}| = d q_j`.
* `e_j^vac = 𝐄^{(j+1)}(𝕋, g_j, 1)` (`EffectiveActionData.vacuumValue`): the value at the unit
  configuration of the terms of level `j + 1`, the one `EffectiveActionData.action` subtracts
  (`EffectiveActionData.action_eq_vacuumValue`). [CA]'s `𝐑^{(j+1)}(𝕋, 1)` is the value of the
  `𝐑`-made terms ([CA] (4.20:eq-representation-4)–(-5), CMP 119 (2.23): "arises as the effect of
  the `R`-operations"), a family separate from the boundary terms `𝐁`; on the never-large label
  the operation `𝐑` never acts, there are no `𝐑`-made terms, and the boundary terms vanish
  (`boundaryAction_univ`).
* `σ_n = haarExpDensity μ ν` and `ν_𝔤 = log ∫ e^{-tr X² / 2} dν(X)` (`gaussianLogNormalizer`) in
  the coordinates of a measure `ν` on the traceless Hermitian matrices, `tr = n⁻¹ Tr` the
  normalised trace ([CA] Lemma `4.36:lem-one-link-partition` (iii); `ν_𝔤 = (D_G / 2) log 2π` at
  `Matrix.tracelessVolume`); `D_G = |n|² - 1`.

**The statement** (`HasSourceConstant`): at the never-large domains (`Ω_j = 𝕋`), the additive
constant of the small-field step on domains is `c_k^src`: the clause of
`SmallFieldStepOnDomains` at `Ω = 𝕋` with `c = c_k^src` in place of `∃ c` (rs20 (R7.26) ⇔
(R8.24)). It is owed (rs20 F2, the integration identity (R8.27)); nothing here assumes it.

**The scalar test** (rs20 (R8.26)–(R8.27)): if the clause holds with some constant `c` (the
`∃ c` form of `SmallFieldStepOnDomains` at `Ω = 𝕋`), the absolutely continuous part of the
small-field measure is `mixedHaar.withDensity (e^{Re A_k(U(Φ)) + c})` for every selection `U(Φ)`
of minimal configurations (`withDensity_rnDeriv_eq_of_forall_minimal`), and `c = c_k^src` iff one
measurable set `B` with `0 < I_B = ∫⁻_B e^{Re A_k(U(Φ))} < ∞` has the mass `e^{c_k^src} I_B`
(`hasSourceConstant_iff_withDensity_rnDeriv_apply_eq`, a reduction: the test identity is the owed
integration theorem, not proved here).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The free gauge vertices of a step -/

section Count

variable (ι : Type*) [Fintype ι]

/-- **The free gauge vertices of the step `j`** (rs20 (R8.22), [CA] Def
`4.36:def-step-normalisation`): `q_j = (L^d - 1) V_{j+1}`, `V_i = (n / L^i)^d` the sites of the
block lattice of level `i` of the fine torus `(ℤ/n)^d`, in the source step indexing. -/
def stepVertexCount (n L j : ℕ) : ℕ :=
  (L ^ Fintype.card ι - 1) * (n / L ^ (j + 1)) ^ Fintype.card ι

variable {ι}

/-- **The step indexing on the tower**: on the fine torus `(ℤ/L^K N)^d` the sites of level `i`
of the source are those of the torus of level `K - i`, and `q_j = V_j - V_{j+1}` for `j < K`. -/
theorem stepVertexCount_towerSize [DecidableEq ι] {L N K j : ℕ} [NeZero L] [NeZero N]
    (hj : j < K) :
    stepVertexCount ι (towerSize L N K) L j =
      Fintype.card (ι → ZMod (towerSize L N (K - j))) -
        Fintype.card (ι → ZMod (towerSize L N (K - (j + 1)))) := by
  classical
  have hdiv : towerSize L N K / L ^ (j + 1) = towerSize L N (K - (j + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + (j + 1) := ⟨K - (j + 1), by omega⟩
    rw [hm, Nat.add_sub_cancel, towerSize_eq, towerSize_eq, pow_add, mul_comm (L ^ m),
      mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)]
  have hsucc : towerSize L N (K - j) = L * towerSize L N (K - (j + 1)) := by
    rw [← towerSize_succ, show K - (j + 1) + 1 = K - j by omega]
  rw [stepVertexCount, hdiv, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, hsucc,
    mul_pow, Nat.sub_one_mul]

end Count

end LatticeGauge.LargeField

/-! ### The vacuum value of the terms of a step -/

namespace LatticeGauge.EffectiveActionData

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ}
  [NeZero n] (D : EffectiveActionData ι A n M L) (proj : A →L[ℂ] A)

/-- **The vacuum value of the terms of level `j + 1`** `e_j^vac = 𝐄^{(j+1)}(𝕋, g_j, 1)` (rs20
(R8.22) at the never-large label): the sum of the terms of level `j + 1` at the unit configuration
and the coupling `g_j`. -/
noncomputable def vacuumValue (j : ℕ) : ℂ :=
  D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) 1)

/-- **The effective action subtracts the vacuum values** (CMP 109 (1.6)):
`A_k(U) = -g_k⁻² A(U) + ∑_{j < k} {-β_{j+1}(g_j) A(U) + E^{(j+1)}(g_j, U) - e_j^vac}`. -/
theorem action_eq_vacuumValue (f : unitary A → ℝ) (k : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    D.action proj f k U = (-((D.coupling k ^ 2)⁻¹ * plaquetteAction f U) : ℝ) + ∑ j ∈ range k,
      ((-(D.beta (j + 1) (D.coupling j) * plaquetteAction f U) : ℝ) +
        (D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) U) - D.vacuumValue proj j)) :=
  rfl

end LatticeGauge.EffectiveActionData

/-! ### The source constant -/

namespace LatticeGauge.LargeField

section Constant

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable [Nonempty n] [MeasurableSpace (Matrix.specialUnitaryGroup n ℂ)]
  [BorelSpace (Matrix.specialUnitaryGroup n ℂ)]

/-- **The source's vacuum constant** `c_k^src` of the never-large small-field integral after `k`
steps (rs20 (R8.24); [CA] (4.36:eq-step-normalisation-1)–(-2) at `Ω = Λ = 𝕋`, without the gauge
normalisations `z_j`, which the unnormalised gauge-fixing factors of `domainStepFactor` keep):
`∑_{j<k} [d q_j (D_G log g_j + log σ_n + ν_𝔤) + e_j^vac]`, `g_j = D.coupling j`,
`σ_n = haarExpDensity μ ν`. -/
noncomputable def sourceConstant {t M L : ℕ} [NeZero t]
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ)) (ν : Measure (Matrix.tracelessSelfAdjoint n))
    (D : EffectiveActionData ι (Matrix n n ℂ) t M L) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (((Fintype.card ι * stepVertexCount ι t L j : ℕ) : ℝ) *
      (((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) * Real.log (D.coupling j) +
        Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal +
        gaussianLogNormalizer ν) +
    (D.vacuumValue (Matrix.tracelessPartCLM n) j).re)

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (ι n) in
/-- **The never-large constant is the source's** (rs20 (R7.26) ⇔ (R8.24); [CA]
I:159098–159120 at the never-large label): at the domains `Ω_j = 𝕋` of the label in which no
region is ever large, after `k` steps, at almost every field `Φ` and every minimal configuration
`U` with data `Φ`, the small-field action is `Re A_k(U) + c_k^src` — the clause of
`SmallFieldStepOnDomains` at `Ω = 𝕋` with no `𝐑`-made terms (where `domainAction` is `D.action`
and the boundary terms vanish, `domainAction_univ`, `boundaryAction_univ`, and the printed
constant is `c_k^src`, `domainConstant_univ`), here for any measures `μ`, `ν` and any
gauge-fixing cutoff `εc` of the couplings (the statement reads `ε_j = g_j p₀(g_j)`,
`smallFieldThreshold`). The block average is [CA]'s `𝓜` at the tolerances `r`, `ε` and the
threshold `ω` (`torusSpecialUnitaryExtendedBlockAverageMap`, [CA] I:L808–842): the mixed data of
the minimal configurations and the small-field measure read it. Owed (rs20 F2: the integration
identity (R8.27)). -/
def HasSourceConstant (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) (r ε ω ε₀ : ℝ) (εc : ℝ → ℝ) (ε₁ : ℝ)
    (g : ℕ → ℝ)
    {M : ℕ}
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (k : ℕ) : Prop :=
  ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)),
    ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
        (fun U i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) k) U i b
          fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
        (((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
            (truncatedDomains (fun _ ↦ univ) k) k Set.univ).preimage toUnitaryLevelField))
          Φ U →
      domainSmallFieldAction ε₀ εc ε₁ g (fun _ ↦ univ) k Φ
          (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
        (((D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) k
            (toUnitaryLevelField U)).re + sourceConstant μ ν D k : ℝ) : EReal)

omit [BorelSpace (Matrix.specialUnitaryGroup n ℂ)] in
/-- **The source constant is the sum of the one-step energies of the torus** ([CA] Theorem
`4.36:thm-never-large-exponent`, Step 1, at `Ω = Λ = 𝕋`; rs20 (R8.22)–(R8.24)): for a pointing
`E` of the terms of `D` and no `𝐑`-made terms, `c_k^src = ∑_{j<k} [E^{(j)}(𝕋, 𝕋) +
(L^d - 1) |𝕋|_{j+1} log z_j]`, the one-step energies with the normalisations `z_j` of the
gauge-fixing factors restored (`domainStepFactor` keeps them unnormalised), for any degree
function and any cell parameter `R`. -/
theorem sourceConstant_eq_sum_stepEnergy (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) (A₀ : ℝ) (p : ℕ) {M : ℕ}
    {D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L}
    {E : PointedTerms ι (Matrix n n ℂ) L N K M} {G : Subgroup (unitary (Matrix n n ℂ))}
    {hG : IsClosed (G : Set (unitary (Matrix n n ℂ)))} {proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ))} {κ E₀ γ : ℝ}
    (hE : IsPointing G hG proj 𝒰 κ E₀ γ E D) (R : ℕ → ℕ) {k : ℕ}
    (hk : k ≤ K) :
    sourceConstant μ ν D k = ∑ j ∈ range k,
      (stepEnergy μ ν A₀ p D E 0 R j Set.univ Set.univ +
        ((L ^ Fintype.card ι - 1 : ℕ) : ℝ) * Real.log (oneLinkPartition n A₀ p (D.coupling j)) *
          Fintype.card (ι → ZMod (towerSize L N (K - (j + 1))))) := by
  refine sum_congr rfl fun j hj ↦ ?_
  have hjK : j < K := (mem_range.1 hj).trans_le hk
  have hq : stepVertexCount ι (towerSize L N K) L j =
      (L ^ Fintype.card ι - 1) * Fintype.card (ι → ZMod (towerSize L N (K - (j + 1)))) := by
    rw [stepVertexCount_towerSize hjK, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
      show K - j = K - (j + 1) + 1 by omega]
    change (L * towerSize L N (K - (j + 1))) ^ _ - _ = _
    rw [mul_pow, Nat.sub_one_mul]
  rw [stepEnergy, stepNormalisation_univ μ ν A₀ p _ hjK, pointedVacuum_univ hE R hjK,
    remainderVacuum_zero, Complex.zero_re, add_zero, hq, EffectiveActionData.vacuumValue]
  push_cast
  ring

omit [BorelSpace (Matrix.specialUnitaryGroup n ℂ)] in
/-- **The source constant is the sum of the step constants of the torus** (rs20 (R8.24); [CA]
Theorem `4.36:thm-never-large-exponent`, Step 1): for a pointing `E` of the terms of `D`, no
`𝐑`-made terms and every `ν`, `c_k^src = ∑_{j<k} stepConstant (𝕋, 𝕋)`, the constant of
`SmallFieldStepOnDomains` at the never-large label with no `𝐑`-made terms. -/
theorem sourceConstant_eq_sum_stepConstant (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) {M : ℕ}
    {D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L}
    {E : PointedTerms ι (Matrix n n ℂ) L N K M} {G : Subgroup (unitary (Matrix n n ℂ))}
    {hG : IsClosed (G : Set (unitary (Matrix n n ℂ)))} {proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ))} {κ E₀ γ : ℝ}
    (hE : IsPointing G hG proj 𝒰 κ E₀ γ E D) (R : ℕ → ℕ) {k : ℕ}
    (hk : k ≤ K) :
    sourceConstant μ ν D k = ∑ j ∈ range k, stepConstant μ ν D E 0 R j Set.univ Set.univ := by
  refine sum_congr rfl fun j hj ↦ ?_
  have hjK : j < K := (mem_range.1 hj).trans_le hk
  rw [stepConstant_univ μ ν hE R hjK, stepVertexCount_towerSize hjK,
    show K - j = K - (j + 1) + 1 by omega, EffectiveActionData.vacuumValue]
  simp only [Fintype.card_fun, ZMod.card]
  change ((Fintype.card ι * ((L * towerSize L N (K - (j + 1))) ^ _ -
    towerSize L N (K - (j + 1)) ^ _) : ℕ) : ℝ) * _ + _ = _
  rw [mul_pow, ← Nat.sub_one_mul, mul_assoc]

end Constant

/-! ### The printed constant at the never-large label -/

section Printed

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The printed constant at the never-large label is the source's** (rs20 (R8.24)): at
`Ω_j = 𝕋` with no `𝐑`-made terms, for a pointing of the terms, the constant `domainConstant` of
`SmallFieldStepOnDomains` is `c_k^src` with the Haar probability of `SU(n)` and [CA]'s `dX`
(`Matrix.tracelessVolume`) on its Lie algebra, for every width `w` and `k ≤ K`. -/
theorem domainConstant_univ [LinearOrder ι] {M : ℕ}
    {D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L}
    {E : PointedTerms ι (Matrix n n ℂ) L N K M} {G : Subgroup (unitary (Matrix n n ℂ))}
    {hG : IsClosed (G : Set (unitary (Matrix n n ℂ)))} {proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ))} {κ E₀ γ : ℝ}
    (hE : IsPointing G hG proj 𝒰 κ E₀ γ E D) (w : ℕ) {k : ℕ}
    (hk : k ≤ K) :
    domainConstant D E 0 w (fun _ ↦ univ) k =
      sourceConstant (specialUnitaryHaar n) (Matrix.tracelessVolume n) D k := by
  rw [sourceConstant_eq_sum_stepConstant _ _ hE (fun _ ↦ 1) hk, domainConstant]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [interiorRegion_univ, coe_univ]

end Printed

/-! ### The scalar test of the source constant -/

section SourceTest

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The density of the never-large small-field measure with a constant** (rs20 (R8.26), the
argument of `SmallFieldStepOnDomains.smallFieldDensity`): if at almost every field the small-field
action is `Re A_k(U) + c` at every minimal configuration `U`, then for every selection `U(Φ)` of
minimal configurations the absolutely continuous part of the small-field measure is
`mixedHaar.withDensity (e^{Re A_k(U(Φ)) + c})`, for any one-step averaging maps `A`. -/
theorem withDensity_rnDeriv_eq_of_forall_minimal {ε₀ ε₁ : ℝ} {εc : ℝ → ℝ} {g : ℕ → ℝ}
    {M : ℕ} {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L}
    {k : ℕ} {c : ℝ}
    (hc : ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)),
      ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
          (fun U i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) k) U i b A)
          (((domainRegularSet (Pi.single · 1)
              (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
              ε₀) (truncatedDomains (fun _ ↦ univ) k) k Set.univ).preimage toUnitaryLevelField))
            Φ U →
        domainSmallFieldAction ε₀ εc ε₁ g (fun _ ↦ univ) k Φ A =
          (((D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) k
              (toUnitaryLevelField U)).re + c : ℝ) : EReal))
    (U : MixedField ι n L N K (truncatedDomains (fun _ ↦ univ) k) → LevelField ι n L N K)
    (hU : ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)),
      IsMinimalConfiguration levelWilsonAction
        (fun U i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) k) U i b A)
        (((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
            (truncatedDomains (fun _ ↦ univ) k) k Set.univ).preimage toUnitaryLevelField))
          Φ (U Φ)) :
    (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)).withDensity
        ((domainSmallFieldMeasure ε₀ εc ε₁ g (fun _ ↦ univ) k A).rnDeriv
          (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k))) =
      (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)).withDensity fun Φ ↦
        ENNReal.ofReal (Real.exp ((D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
          k (toUnitaryLevelField (U Φ))).re + c)) := by
  refine withDensity_congr_ae ?_
  filter_upwards [hc, hU] with Φ hΦ hUΦ
  have h := hΦ (U Φ) hUΦ
  unfold domainSmallFieldAction at h
  rw [← ENNReal.exp_log ((domainSmallFieldMeasure ε₀ εc ε₁ g (fun _ ↦ univ) k A).rnDeriv
    (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)) Φ), h, EReal.exp_coe]

variable (ι n) in
/-- **Reduction of `HasSourceConstant` to one test integral** (rs20 (R8.26)–(R8.27), the scalar
test of F2): suppose that at the never-large domains, after `k` steps, the small-field action is
`Re A_k(U) + c` at every minimal configuration `U`, at almost every field, for some constant `c`
(the clause of `SmallFieldStepOnDomains` at `Ω = 𝕋`, with `∃ c`). Let `U(Φ)` be a selection of
minimal configurations and `B` a measurable set of fields with `0 < I_B < ∞`,
`I_B = ∫⁻_B e^{Re A_k(U(Φ))}` (`exists_measurableSet_setLIntegral_ofReal_exp_ne` for a measurable
selection); `SU(n)` carries its Borel structure, that of `mixedHaar`. Then the constant is the
source's `c_k^src` iff the absolutely continuous part of the
small-field measure gives `B` the mass `e^{c_k^src} I_B` ((R8.27)). The test identity is owed
(rs20 F2: the integration identity), not proved here. -/
theorem hasSourceConstant_iff_withDensity_rnDeriv_apply_eq [Nonempty n]
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ)) (ν : Measure (Matrix.tracelessSelfAdjoint n))
    {r ε ω ε₀ ε₁ : ℝ} {εc : ℝ → ℝ} {g : ℕ → ℝ} {M : ℕ}
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    {k : ℕ} {c : ℝ}
    (hc : ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)),
      ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
          (fun U i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) k) U i b
            fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
          (((domainRegularSet (Pi.single · 1)
              (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
              ε₀) (truncatedDomains (fun _ ↦ univ) k) k Set.univ).preimage toUnitaryLevelField))
            Φ U →
        domainSmallFieldAction ε₀ εc ε₁ g (fun _ ↦ univ) k Φ
            (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
          (((D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) k
              (toUnitaryLevelField U)).re + c : ℝ) : EReal))
    (U : MixedField ι n L N K (truncatedDomains (fun _ ↦ univ) k) → LevelField ι n L N K)
    (hU : ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)),
      IsMinimalConfiguration levelWilsonAction
        (fun U i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) k) U i b
          fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
        (((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
            (truncatedDomains (fun _ ↦ univ) k) k Set.univ).preimage toUnitaryLevelField))
          Φ (U Φ))
    {B : Set (MixedField ι n L N K (truncatedDomains (fun _ ↦ univ) k))} (hB : MeasurableSet B)
    (h0 : ∫⁻ Φ in B, ENNReal.ofReal (Real.exp (D.action (Matrix.tracelessPartCLM n)
      (normalizedWilsonEnergy n) k (toUnitaryLevelField (U Φ))).re)
        ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)) ≠ 0)
    (htop : ∫⁻ Φ in B, ENNReal.ofReal (Real.exp (D.action (Matrix.tracelessPartCLM n)
      (normalizedWilsonEnergy n) k (toUnitaryLevelField (U Φ))).re)
        ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)) ≠ ∞) :
    HasSourceConstant ι n μ ν r ε ω ε₀ εc ε₁ g D k ↔
      (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)).withDensity
          ((domainSmallFieldMeasure ε₀ εc ε₁ g (fun _ ↦ univ) k
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)).rnDeriv
            (mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k))) B =
        ENNReal.ofReal (Real.exp (sourceConstant μ ν D k)) *
          ∫⁻ Φ in B, ENNReal.ofReal (Real.exp (D.action (Matrix.tracelessPartCLM n)
            (normalizedWilsonEnergy n) k (toUnitaryLevelField (U Φ))).re)
              ∂(mixedHaar ι n L N K (truncatedDomains (fun _ ↦ univ) k)) := by
  constructor
  · intro h
    rw [withDensity_rnDeriv_eq_of_forall_minimal h U hU, withDensity_ofReal_exp_add,
      Measure.smul_apply, smul_eq_mul]
    exact congrArg _ (withDensity_apply _ hB)
  · intro htest
    rw [withDensity_rnDeriv_eq_of_forall_minimal hc U hU] at htest
    have hcc := eq_of_withDensity_ofReal_exp_add_apply_eq hB h0 htop htest
    unfold HasSourceConstant
    rw [← hcc]
    exact hc

end SourceTest

end LatticeGauge.LargeField
