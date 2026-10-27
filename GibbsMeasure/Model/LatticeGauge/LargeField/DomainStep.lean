/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# The small-field step on domains: the statement the large-field step consumes

The large-field step of T. Bałaban, CMP 119 (1988) 243, §3, (3.25)–(3.47) (review E8; the paper
is not on disk) and CMP 122 (1989) 175, (1.2)–(1.8), applies the small-field analysis of CMP 109
§3 ("repeat Sect. 3 [I]", CMP 119 p. 270) on the small-field domains of a term, not on the whole
torus. This file states, as a `Prop`, the form of CMP 109 Theorem 3 on a domain sequence
(`SmallFieldStepOnDomains`), at the generality of `SmallFieldStepTheorem`
(`GibbsMeasure.Model.LatticeGauge.SmallFieldStep`) plus a domain sequence `Ω`
(`IsDomainSequence`, CMP 99 (1985) 75, (1.3)–(1.4)). It is the statement HT-D owes HT-E; nothing
here assumes it.

**Objects.**
* `truncatedDomains Ω k`: the domains after `k` steps, `Ω_j` for `j ≤ k` and `∅` beyond; a
  domain sequence stays one (`isDomainSequence_truncatedDomains`).
* `MixedField Ω`: the fields on the retained bonds of all the levels (`retainedBonds`, CMP 99
  (1.12)–(1.13)); `mixedData Ω U` the averages of a finest field on them (`finestAverage`, the
  `K - i`-fold block average `levelAverage`), `mixedHaar Ω` the product Haar measure.
* The step creating level `m` on its domain `Ω_{K-m}`: the gauge-fixing factors
  `χ(|V(y, x) - 1| < ε₀) e^{-(1 - Re tr V(y, x))/g²}` of CMP 109 (0.19) at the non-centre sites
  of the blocks in the domain (`domainCoarseSites`), and the window (2.9) on the links of these
  blocks around the critical configurations of the mixed data (`domainStepWindow`,
  `domainStepFactor`), with `IsDomainStepCritical` the form of `IsStepCritical` for mixed data:
  minimal configurations with the mixed data fixed (CMP 99 (1.13), Bałaban's `U(Ω, V)`) in the
  axial gauge on the blocks of the domain.
* `domainSmallFieldMeasure`: the measure after `k` steps on the mixed fields, the image under
  `mixedData` of `e^{-g₀⁻² A(U)} ∏_m (factor of step m) dU`; `domainSmallFieldAction` its
  log-density with respect to `mixedHaar`. On the whole torus (`Ω_j = univ`) the mixed field is
  the field of level `K - k` (`retainedBonds_univ`) and this is the single-push-forward form of
  `IsSmallFieldSequence`, which agrees with the iterated form wherever every intermediate step
  measure is absolutely continuous (`blockTransform_eq_withDensity_density`).
* `domainSmallFieldSet`: the small-field set (1.2) at the spacing `L^{-j(x)}` of the layer of
  each site (`Multiscale.layer`).
* The **action on domains** (CMP 119 (2.25)–(2.42) in the form of CMP 109 (1.6)):
  `domainAction D` has on a plaquette of layer `j` the coefficient
  `g_j⁻² + ∑_{i < j} β_{i+1}(g_i)` (`layerCoupling`, `layerWilsonAction`) and the terms
  `E^{(j+1)}(X)` of the localisation domains `X` lying with `w` layers of cubes inside `Ω_{j+1}`
  (`IsDomainInterior`, `interiorTermSum`); `boundaryAction B` sums boundary terms `𝐁^{(j+1)}(X)`
  over the domains meeting `Ω_{j+1}` and the large-field region `Z_{j+1}` (CMP 119 (2.41),
  `boundaryActionOn`), here the cubes outside the `w`-layer interior of `Ω_{j+1}`
  (`largeFieldCubes`): the other domains meeting `Ω_{j+1}` (`boundaryAction_eq_sum`). On the whole
  torus `domainAction D` is
  `D.action` and there are no boundary terms (`domainAction_univ`, `boundaryAction_univ`).
* **Locality** (register row W118-2): the current reads the staples through a link
  (`stapleLinks`, `current_congr`), so a term of data local at level `j` reads the field only
  on the links meeting its sites and the staples through them (`term_realPair_congr`).

**The statement** (`SmallFieldStepOnDomains 𝒰`). The constants and the data `D` of
`SmallFieldStepTheorem`, now chosen before the domains: for every domain sequence and critical
configurations of the mixed data there are boundary data `B` (local, analytic, smooth, bounded
by `B₀ e^{-κ d_j(X)}`, gauge invariant: `boundaryClass`) such that after every number `k` of
steps, at almost every mixed field `Φ` and every minimal configuration `U` with data `Φ`, the
action on domains is the real part of `domainAction D + boundaryAction B` up to a constant (real
values are not a further clause: the Schwarz completion supplies them,
`GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzStep`, RS12 (5.5)–(5.6)).
This is the plan form (a)–(d) of HT-E: (a) the fluctuation integrals run over the retained bonds;
(b) the terms inside the domains are those of `D`, which does not depend on `Ω` ([CA] Cor 4.4,
localised independence), the rest are boundary terms; (c) the constants do not depend on `Ω`,
`k`, `N`, `K`; (d) the β-functions are those of `D` for every `Ω`.

**What is not Bałaban's statement here.** The windows (1.7)–(1.8) of CMP 122 are around local
critical configurations `V^{(j)}_□` on cubes; here they are around the critical configurations
of the mixed data (the domain form of CMP 109 (2.9)). The block-average domain of the carrier's
`blockTransform` is not imposed: for `SU(2)` its complement is Haar-null
(`pi_haarMeasure_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero`, gap G-T).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Fields

variable {L N K : ℕ}

/-! ### Truncated domain sequences -/

/-- **The domains after `k` steps**: `Ω_j` for `j ≤ k`, empty beyond. -/
def truncatedDomains (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) :
    ℕ → Finset (ι → ZMod (towerSize L N K)) :=
  fun j ↦ if j ≤ k then Ω j else ∅

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **A truncated domain sequence is a domain sequence.** -/
theorem isDomainSequence_truncatedDomains [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω) (k : ℕ) :
    IsDomainSequence L N K M ϱ (truncatedDomains Ω k) where
  antitone j hj := by
    simp only [LargeField.truncatedDomains]
    split_ifs with h1 h2
    · exact hΩ.antitone j hj
    · omega
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _
  cubes j hj x y hxy hx := by
    simp only [LargeField.truncatedDomains] at hx ⊢
    split_ifs at hx ⊢ with h
    · exact hΩ.cubes j hj x y hxy hx
    · exact absurd hx (Finset.notMem_empty x)
  separated j hj x hx y hy := by
    simp only [LargeField.truncatedDomains] at hx hy
    split_ifs at hx hy with h1 h2
    · exact hΩ.separated j hj x hx y hy
    · exact absurd hy (Finset.notMem_empty y)
    · omega
    · exact absurd hy (Finset.notMem_empty y)

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **On the whole torus every site has the layer `k` after `k ≤ K` steps.** -/
theorem layer_truncatedDomains_univ [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer K (truncatedDomains (fun _ ↦ univ) k) x = k := by
  unfold Multiscale.layer
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
  · simp only [LargeField.truncatedDomains, ite_eq_left (le_refl k)]
    exact Finset.mem_univ x
  · simp only [LargeField.truncatedDomains, ite_eq_right (by omega : ¬ j ≤ k)]
    exact Finset.notMem_empty x

/-! ### Mixed fields -/

variable [NeZero L] [NeZero N]

variable (ι n L N) in
/-- **The mixed fields** of a domain sequence (CMP 99 (1985) 75, (1.12)–(1.13)): `SU(n)`-valued
fields on the retained bonds of every level `i ≤ K` (`retainedBonds`). -/
abbrev MixedField (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) : Type _ :=
  (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix.specialUnitaryGroup n ℂ

variable (L N) in
/-- **The average on level `i`** of a field of the finest level `K`: the `K - i`-fold block
average `M^{K-i}` (`levelAverage`); the constant field `1` above the finest level. -/
noncomputable def finestAverage (i : ℕ) (U : LevelField ι n L N K) : LevelField ι n L N i :=
  if h : i ≤ K then
    levelAverage L N i (K - i) (cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' h).symm) U)
  else 1

/-- **The mixed data of a finest field**: its averages on the retained bonds of every level. -/
noncomputable def mixedData (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LevelField ι n L N K) : MixedField ι n L N K Ω :=
  fun i b ↦ finestAverage L N i U b.1

variable (ι n L N) in
/-- The product Haar measure on the mixed fields. -/
noncomputable def mixedHaar (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    Measure (MixedField ι n L N K Ω) :=
  Measure.pi fun i ↦ Measure.pi fun _ : ↥(retainedBonds L N K Ω i) ↦ specialUnitaryHaar n

/-! ### The step on a domain -/

/-- **The sites of level `m` whose blocks lie in the domain `Ω_{K-m}`** of the step creating
level `m` (a block meeting a domain lies in it: `IsDomainSequence.mem_of_blockCorner_eq`). -/
noncomputable def domainCoarseSites (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) :
    Finset (ι → ZMod (towerSize L N m)) :=
  (Ω (K - m)).image (towerIndex L N K m)

/-- **The small-field set on domains** (CMP 109 (1.2) at the spacing of each layer): after `k`
steps, `|U(∂p) - 1| < ε₀ η_p²` and `|J(U)| < ε₀` with `η = L^{-j}` at a site of layer `j`. -/
def domainSmallFieldSet (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) :
    Set (LevelField ι n L N K) :=
  {U | (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ <
        ε₀ * levelSpacing L (Multiscale.layer k Ω p.site) ^ 2) ∧
    ∀ l, ‖current (Pi.single · 1) (Matrix.tracelessPartCLM n)
      (levelSpacing L (Multiscale.layer k Ω l.site)) (toUnitaryLevelField U) l‖ < ε₀}

/-- **Critical configurations of the mixed data** for the step creating level `m` (the domain
form of `IsStepCritical`, CMP 109 (2.2)–(2.3) with CMP 99 (1.13)): whenever the mixed data `Φ`
after the step have a minimal configuration, `crit Φ` is its average on level `m + 1` for one
of them whose averaged contour variables are `1` at the non-centre sites of the blocks in the
domain (axial gauge). -/
def IsDomainStepCritical (r ε ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    (crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1)) :
    Prop :=
  ∀ Φ, (∃ U, IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω (K - m)))
      (domainSmallFieldSet ε₀ (truncatedDomains Ω (K - m)) (K - m)) Φ U) →
    ∃ U, IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω (K - m)))
      (domainSmallFieldSet ε₀ (truncatedDomains Ω (K - m)) (K - m)) Φ U ∧
      finestAverage L N (m + 1) U = crit Φ ∧
      ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N r ε m (crit Φ) x = 1

/-- **The window of the step on a domain** (CMP 109 (2.9) on the blocks of the domain): the
finest fields whose average `V` on level `m + 1` has `|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the
links `b ≠ b₀(c)` of the blocks in the domain, `V^{(k)}` the critical configuration of the mixed
data after the step. -/
def domainStepWindow (ε₁ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    (crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1)) :
    Set (LevelField ι n L N K) :=
  {U | ∀ b, torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m →
    b ∉ Set.range (constrainedLink L N m) →
    ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b) *
      star (Matrix.specialUnitaryGroup.toUnitary
        (crit (mixedData (truncatedDomains Ω (K - m)) U) b)))‖ < ε₁}

/-- **The factor of the step creating level `m` on its domain** (CMP 109 (0.19), (2.1); CMP 122
(1.5)–(1.6)): on the window, the product over the non-centre sites `x` of the blocks in the domain
of `χ(|V(y, x) - 1| < ε₀) e^{-(1 - Re tr V(y, x))/g²}`, `V` the average on level `m + 1`. -/
noncomputable def domainStepFactor (r ε g ε₀ ε₁ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (m : ℕ)
    (crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1))
    (U : LevelField ι n L N K) : ℝ≥0∞ :=
  (domainStepWindow ε₁ Ω m crit).indicator (fun U ↦ ENNReal.ofReal
    (∏ x ∈ (univ.image (torusBlockCenter L (towerSize L N m)))ᶜ.filter
        (fun x ↦ torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m),
      gaugeFixing (g ^ 2) ε₀ ((levelContourVariable L N r ε m (finestAverage L N (m + 1) U) x :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ))) U

/-- **The small-field measure on domains after `k` steps**: the image under the mixed data of
`e^{-g₀⁻² A(U)} ∏_{K - k ≤ m < K} (factor of the step creating level m) dU`, the step creating
level `m` having coupling `g_{K-(m+1)}`. -/
noncomputable def domainSmallFieldMeasure (r ε ε₀ ε₁ : ℝ) (g : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (crit : (m : ℕ) → MixedField ι n L N K (truncatedDomains Ω (K - m)) →
      LevelField ι n L N (m + 1)) (k : ℕ) :
    Measure (MixedField ι n L N K (truncatedDomains Ω k)) :=
  (((Measure.pi fun _ ↦ specialUnitaryHaar n).withDensity fun U : LevelField ι n L N K ↦
    ENNReal.ofReal (Real.exp (-((g 0 ^ 2)⁻¹ * levelWilsonAction U))) *
      ∏ m ∈ Finset.Ico (K - k) K,
        domainStepFactor r ε (g (K - (m + 1))) ε₀ ε₁ Ω m (crit m) U)).map
    (mixedData (truncatedDomains Ω k))

/-- **The small-field action on domains after `k` steps**: the log-density of the small-field
measure on domains with respect to the product Haar measure of the mixed fields. -/
noncomputable def domainSmallFieldAction (r ε ε₀ ε₁ : ℝ) (g : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (crit : (m : ℕ) → MixedField ι n L N K (truncatedDomains Ω (K - m)) →
      LevelField ι n L N (m + 1)) (k : ℕ) (Φ : MixedField ι n L N K (truncatedDomains Ω k)) :
    EReal :=
  ENNReal.log ((domainSmallFieldMeasure r ε ε₀ ε₁ g Ω crit k).rnDeriv
    (mixedHaar ι n L N K (truncatedDomains Ω k)) Φ)

end Fields

/-! ### The action on domains -/

section Action

variable {A : Type*} [CStarAlgebra A] {t M L : ℕ} [NeZero t]

/-- **A localisation domain inside a domain**: the sites of the cubes within `w` layers of `X`
(cubes of side `M L^j`) lie in `Ω_j`. -/
def IsDomainInterior (w j : ℕ) (Ω : ℕ → Finset (ι → ZMod t))
    (Xc : Finset (ι → ZMod (cubeCount t M L j))) : Prop :=
  cubeSites (n := t) (M * L ^ j) (cubeCount t M L j)
    (cubeNbhd w (Xc : Set (ι → ZMod (cubeCount t M L j)))) ⊆ (Ω j : Set (ι → ZMod t))

omit [LinearOrder ι] in
theorem isDomainInterior_univ (w j : ℕ) (Xc : Finset (ι → ZMod (cubeCount t M L j))) :
    IsDomainInterior w j (fun _ ↦ (univ : Finset (ι → ZMod t))) Xc := by
  intro x _
  exact Finset.mem_coe.2 (Finset.mem_univ x)

/-- **The coefficient of the Wilson action at layer `j`** (CMP 109 (1.6) after `j` steps):
`g_j⁻² + ∑_{i < j} β_{i+1}(g_i)`. -/
noncomputable def layerCoupling (D : EffectiveActionData ι A t M L) (j : ℕ) : ℝ :=
  (D.coupling j ^ 2)⁻¹ + ∑ i ∈ range j, D.beta (i + 1) (D.coupling i)

variable (proj : A →L[ℂ] A) (f : unitary A → ℝ)

/-- **The Wilson action with the coupling of the layers** (CMP 119 (2.25), `A(g_k⁻²(·), U)`): the
plaquette energies weighted by `layerCoupling` at the layer of the plaquette after `k` steps. -/
noncomputable def layerWilsonAction (D : EffectiveActionData ι A t M L)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℝ :=
  ∑ p : LatticePlaquette (ι → ZMod t) ι,
    layerCoupling D (Multiscale.layer k Ω p.site) * f (plaquetteHolonomy (Pi.single · 1) U p)

/-- **The terms of level `j` inside the domain** `Ω_j`: `∑ E^{(j)}(X)` over the localisation
domains lying with `w` layers of cubes inside `Ω_j`. -/
noncomputable def interiorTermSum (D : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (j : ℕ) (g : ℝ) (P : ConfigPair (ι → ZMod t) ι A) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L j))) (_ : IsLocalizationDomain _ Xc)
    (_ : IsDomainInterior w j Ω Xc), D.term j Xc g P

/-- **The action on domains** after `k` steps (CMP 119 (2.25)–(2.41) in the form CMP 109 (1.6)):
`-A(g⁻²(·), U) + ∑_{j < k} [E^{(j+1)}_Ω(g_j, U) - E^{(j+1)}_Ω(g_j, 1)]`, the sums over the
localisation domains inside `Ω_{j+1}`. -/
noncomputable def domainAction (D : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  (-layerWilsonAction f D Ω k U : ℝ) + ∑ j ∈ range k,
    (interiorTermSum D w Ω (j + 1) (D.coupling j) (realPair t L proj (j + 1) U) -
      interiorTermSum D w Ω (j + 1) (D.coupling j) (realPair t L proj (j + 1) 1))

/-- **The large-field cubes of level `j` beside the interior terms**: the cubes within `w` layers of
a cube meeting `Ω_jᶜ`, i.e. outside the `w`-layer interior `Λ_j` of `Ω_j` on which `domainAction`
keeps the terms. This is the large-field region `Z_j = Λ_jᶜ` of CMP 119 (1988) 243, (2.3). -/
def largeFieldCubes (w j : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) :
    Set (ι → ZMod (cubeCount t M L j)) :=
  {c | ¬ IsDomainInterior w j Ω {c}}

/-- **The boundary terms of given large-field regions** after `k` steps (CMP 119 (1988) 243,
(2.40)–(2.41), p. 261): `∑_{j ≤ k} ∑ 𝐁^{(j)}(X)` over the localization domains `X ∈ 𝒟_j` with
`X ∩ Ω_j ≠ ∅` and `X ∩ Z_j ≠ ∅`, for large-field regions `Z_j` given as sets of cubes of
level `j`. -/
noncomputable def boundaryActionOn (B : EffectiveActionData ι A t M L)
    (Ω : ℕ → Finset (ι → ZMod t)) (Z : (j : ℕ) → Set (ι → ZMod (cubeCount t M L j))) (k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  ∑ j ∈ range k, ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1))))
    (_ : IsLocalizationDomain _ Xc)
    (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty)
    (_ : ((Xc : Set (ι → ZMod (cubeCount t M L (j + 1)))) ∩ Z (j + 1)).Nonempty),
    B.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U)

/-- **The boundary terms** after `k` steps (CMP 119 (1988) 243, (2.40)–(2.41)): the boundary terms
of `boundaryActionOn` with the large-field regions `Z_j = largeFieldCubes w j Ω`, the cubes
outside the `w`-layer interior of `Ω_j`. These are the localization domains meeting `Ω_j`
without lying `w` layers inside it (`boundaryAction_eq_sum`), the complement in the domains
meeting `Ω_j` of those of `interiorTermSum`. -/
noncomputable def boundaryAction (B : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  boundaryActionOn proj B Ω (fun j ↦ largeFieldCubes w j Ω) k U

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] [NeZero t] [CStarAlgebra A] in
/-- **A domain lies `w` layers inside `Ω_j` iff it meets no large-field cube.** -/
theorem not_isDomainInterior_iff {w j : ℕ} {Ω : ℕ → Finset (ι → ZMod t)}
    {Xc : Finset (ι → ZMod (cubeCount t M L j))} :
    ¬ IsDomainInterior w j Ω Xc ↔
      ((Xc : Set (ι → ZMod (cubeCount t M L j))) ∩ largeFieldCubes w j Ω).Nonempty := by
  constructor
  · intro h
    simp only [IsDomainInterior, Set.not_subset] at h
    obtain ⟨x, ⟨u, hu, hxu⟩, hxΩ⟩ := h
    refine ⟨_, hxu, fun hc ↦ hxΩ (hc ⟨u, hu, ?_⟩)⟩
    simp
  · rintro ⟨c, hcX, hc⟩ hX
    refine hc (le_trans ?_ hX)
    exact cubeSites_mono _ _ (cubeNbhd_mono _ (by simpa using hcX))

omit [LinearOrder ι] [NeZero t] in
/-- **The boundary terms are those of the domains meeting `Ω_j` but not lying `w` layers inside
it.** -/
theorem boundaryAction_eq_sum (B : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    boundaryAction proj B w Ω k U =
      ∑ j ∈ range k, ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1))))
        (_ : IsLocalizationDomain _ Xc) (_ : ¬ IsDomainInterior w (j + 1) Ω Xc)
        (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty),
        B.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U) := by
  classical
  rw [boundaryAction, boundaryActionOn]
  refine sum_congr rfl fun j _ ↦ finsum_congr fun Xc ↦ finsum_congr fun _ ↦ ?_
  simp only [finsum_eq_if, not_isDomainInterior_iff]
  by_cases h₁ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty <;>
    by_cases h₂ : ((Xc : Set (ι → ZMod (cubeCount t M L (j + 1)))) ∩
      largeFieldCubes w (j + 1) Ω).Nonempty <;> simp [h₁, h₂]

omit [LinearOrder ι] in
theorem layer_univ (k : ℕ) (x : ι → ZMod t) :
    Multiscale.layer k (fun _ ↦ (univ : Finset (ι → ZMod t))) x = k :=
  Nat.findGreatest_eq (Finset.mem_univ x)

/-- **On the whole torus the action on domains is the effective action** (CMP 109 (1.6)). -/
theorem domainAction_univ (D : EffectiveActionData ι A t M L) (w k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    domainAction proj f D w (fun _ ↦ univ) k U = D.action proj f k U := by
  have hW : layerWilsonAction f D (fun _ ↦ univ) k U =
      layerCoupling D k * EffectiveActionData.plaquetteAction f U := by
    simp only [layerWilsonAction, layer_univ, EffectiveActionData.plaquetteAction, mul_sum]
  classical
  have hT : ∀ j g P, interiorTermSum D w (fun _ ↦ univ) j g P = D.termSum j g P := by
    intro j g P
    refine finsum_congr fun Xc ↦ finsum_congr fun _ ↦ ?_
    rw [finsum_eq_if, ite_eq_left (isDomainInterior_univ w j Xc)]
  simp only [domainAction, EffectiveActionData.action, hW, hT, layerCoupling,
    sum_add_distrib]
  push_cast
  rw [sum_neg_distrib, ← sum_mul]
  ring

omit [LinearOrder ι] in
/-- **On the whole torus there are no boundary terms.** -/
theorem boundaryAction_univ (B : EffectiveActionData ι A t M L) (w k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    boundaryAction proj B w (fun _ ↦ univ) k U = 0 := by
  classical
  rw [boundaryAction_eq_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  refine finsum_eq_zero_of_forall_eq_zero fun Xc ↦ ?_
  rw [finsum_eq_if]
  refine ite_eq_right_iff.2 fun _ ↦ ?_
  rw [finsum_eq_if, ite_eq_right (not_not.2 (isDomainInterior_univ w (j + 1) Xc))]


/-! #### Locality of the terms -/

/-- **The links of the staples through a link** `l`: the links of the four-step loops
`stapleWord l.dir ν b` from `l.site`, read by the current `J(U)` at `l` (CMP 109 (1.8)). -/
def stapleLinks (l : LatticeLink (ι → ZMod t) ι) : Set (LatticeLink (ι → ZMod t) ι) :=
  {m | ∃ ν b, m ∈ pathLinks (Pi.single · 1) l.site (stapleWord l.dir ν b)}

omit [LinearOrder ι] [NeZero t] in
/-- **The current reads the staples**: `J(U)` at `l` depends only on `U` on `stapleLinks l`. -/
theorem current_congr (ξ : ℝ) {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    {l : LatticeLink (ι → ZMod t) ι} (h : ∀ m ∈ stapleLinks l, U m = U' m) :
    current (Pi.single · 1) proj ξ U l = current (Pi.single · 1) proj ξ U' l := by
  simp only [current]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pathHolonomy_congr fun m hm ↦ h m ⟨ν, b, hm⟩]

omit [LinearOrder ι] [NeZero t] in
/-- **A local term reads the field near its domain** (CMP 109 (1.7), (1.9)): if `D` is local at
level `j`, the term of `X` at the real pair of `U` depends only on `U` on the links meeting the
sites of `X` and on the staples through them. This is the locality of the interaction terms
`V(Y)` of the bracket (register row W118-2) for the terms of `domainAction` and
`boundaryAction`. -/
theorem term_realPair_congr {D : EffectiveActionData ι A t M L} {j : ℕ} (hD : D.IsLocalAt j)
    (Xc : Finset (ι → ZMod (cubeCount t M L j))) (g : ℝ)
    {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    (h : ∀ l, l.Meets (Pi.single · 1) (domainSites t M L j Xc) →
      U l = U' l ∧ ∀ m ∈ stapleLinks l, U m = U' m) :
    D.term j Xc g (realPair t L proj j U) = D.term j Xc g (realPair t L proj j U') :=
  hD Xc g _ _ fun l hl ↦ ⟨by simp [realPair, (h l hl).1],
    current_congr proj (levelSpacing L j) (h l hl).2⟩

end Action

/-! ### The boundary class -/

section Class

variable {A : Type*} [CStarAlgebra A] {t M L : ℕ} [NeZero t]

/-- **The class of the boundary terms** (CMP 119 (2.41)–(2.42)) at step `k`: at every level
`1 ≤ j ≤ k` the terms are local, analytic on the domains `𝒰_j(X)`, `C^∞` in the coupling, bounded by
`B₀ exp (-κ d_j(X))` and gauge invariant; unlike the terms of `inductiveClass` they are not
lattice symmetric. -/
def boundaryClass (Gc : Subgroup Aˣ) (𝔤c : Submodule ℂ A)
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount t M L j)) → Set (ConfigPair (ι → ZMod t) ι A))
    (κ B₀ γ : ℝ) (k : ℕ) : Set (EffectiveActionData ι A t M L) :=
  {B | ∀ j, 1 ≤ j → j ≤ k → B.IsLocalAt j ∧ B.IsAnalyticAt 𝔤c 𝒰 γ j ∧ B.IsSmoothAt 𝒰 γ j ∧
    B.IsBoundedAt 𝒰 κ B₀ γ j ∧ B.IsGaugeInvariantAt Gc 𝒰 γ j}

end Class

/-! ### The statement -/

section Statement

variable (ι n) in
/-- **CMP 109 Theorem 3 on domains** (the statement the large-field step consumes; `G = SU(n)`,
`d = #ι`, domains `𝒰` of the local terms as a parameter as in `SmallFieldStepTheorem`). There are
the constants of `SmallFieldStepTheorem`, a separation `ϱ(M)` of the domain sequences, a width
`w` and a boundary constant `B₀(κ, M)` such that for `κ ≥ κ₀`, `M ≥ M(κ)`, every tower over
`(ℤ/N)^ι` with finest level `K` and couplings `0 < g_k ≤ γ`: some data `D` of the inductive class
with the couplings `g_k`, satisfying (0.20), have the following property for every domain
sequence `Ω` (`IsDomainSequence` with separation `ϱ(M)`) and every choice of critical
configurations of the mixed data: there are boundary data `B` in `boundaryClass`, with the
couplings `g_k`, such that after `k ≤ K` steps, at almost every mixed field `Φ`, the small-field
action on domains is `domainAction D + boundaryAction B` at every minimal configuration `U` with
data `Φ`, up to an additive constant. The values may be taken real: the Schwarz completions of
`D` and `B` represent the same action with vanishing imaginary part
(`SmallFieldStepOnDomains.exists_im_eq_zero`). -/
def SmallFieldStepOnDomains (L : ℕ) [NeZero L] (𝒰 : ClassDomains ι n L) : Prop :=
  ∃ (κ₀ : ℝ) (Mκ : ℝ → ℕ) (ε₀ ε₁ α₀ α₁ ϱ : ℕ → ℝ) (γ E₀ B₀ : ℝ → ℕ → ℝ) (r ε : ℝ) (w : ℕ),
    0 < κ₀ ∧ 0 < r ∧ 0 < ε ∧
    (∀ M, 0 < ε₀ M ∧ 0 < ε₁ M ∧ 0 < α₀ M ∧ 0 < α₁ M ∧ 0 ≤ ϱ M) ∧ (∀ κ M, 0 < γ κ M) ∧
    ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ),
      (∀ k ≤ K, 0 < g k ∧ g k ≤ γ κ M) →
      ∃ D ∈ inductiveClass (specialLinearUnits n) (tracelessSubmodule n)
          (Matrix.tracelessPartCLM n) (𝒰 N K M (α₀ M) (α₁ M)) κ (E₀ κ M) (γ κ M) K,
        (∀ k ≤ K, D.coupling k = g k) ∧
        (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
        ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
        ∀ crit : (m : ℕ) → MixedField ι n L N K (truncatedDomains Ω (K - m)) →
            LevelField ι n L N (m + 1),
          (∀ m < K, IsDomainStepCritical r ε (ε₀ M) Ω m (crit m)) →
        ∃ B ∈ boundaryClass (specialLinearUnits n) (tracelessSubmodule n)
            (𝒰 N K M (α₀ M) (α₁ M)) κ (B₀ κ M) (γ κ M) K,
          (∀ k ≤ K, B.coupling k = g k) ∧
          ∀ k ≤ K, ∃ c : ℝ, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
            ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                (mixedData (truncatedDomains Ω k))
                (domainSmallFieldSet (ε₀ M) (truncatedDomains Ω k) k) Φ U →
              domainSmallFieldAction r ε (ε₀ M) (ε₁ M) g Ω crit k Φ =
                (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) D w Ω k
                    (toUnitaryLevelField U) +
                  boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                    (toUnitaryLevelField U)).re + c : ℝ) : EReal)

end Statement

end LatticeGauge.LargeField
