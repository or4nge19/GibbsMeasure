/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanSetOf

/-!
# Bałaban's representation with the analyticity domains read at the maps of its steps

`IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom T` (`BalabanRepresentation`) takes the steps, the
critical configurations, the windows, the minimal configurations and the kernels at the one-step
maps `T`, but its three analyticity clauses at `analyticityDomains`, Bałaban's spaces
`𝒰^c_j(X, α₀, α₁)` whose tower condition (iv) (CMP 109 p. 262) is read through the double-contour
average (0.4) (`LargeField.balabanDomains`, `LargeField.TowerCondition`): at `T ≠ (0.4)`, e.g.
[CA]'s `𝓜`, it is a hybrid (lgt `.axiomatic/work/lanes/bal-avg/note.md` §1, §6 (d); coordinator
ruling of 2026-11-15, item 3). The objects here read (iv) at the maps `T` themselves
(`LargeField.balabanSetOf`, `LargeField.TowerConditionOf`), `T` an explicit last argument; at
(0.4) each is the old object, by `rfl`.

* `BalabanParameters.analyticityDomainsOf`: Bałaban's spaces at the constants of `𝔭` with (iv) at
  `T`; `BalabanParameters.analyticityDomainsOf_eq_balabanDomainsOf` (the tower over `(ℤ/2)⁴` of
  `LargeField.balabanDomainsOf`), `BalabanParameters.analyticityDomainsOf_subset_regularDomains`.
* `BalabanParameters.RegularPairsInDomainsOf`: CMP 109 p. 262 for these spaces.
* `IsBalabanRepresentationOf`: `IsBalabanRepresentation` with its three analyticity clauses on
  `analyticityDomainsOf … T`: the domains are those of the maps of the steps.
* the bridges `BalabanParameters.analyticityDomainsOf_torusSpecialUnitaryBlockAverageMap`,
  `BalabanParameters.regularPairsInDomainsOf_torusSpecialUnitaryBlockAverageMap`,
  `isBalabanRepresentationOf_torusSpecialUnitaryBlockAverageMap`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace BalabanParameters

/-- **Bałaban's analyticity domains at the constants of `𝔭`, for the one-step maps `T`** (CMP 109
(1.10)–(1.16), Theorem 3) on the torus `(ℤ/2L^p)⁴` with cubes of side `M = L^{m'}`:
`analyticityDomains` with the tower condition (iv) read through the maps `T` of the tower over
`(ℤ/2)⁴` (`LargeField.balabanSetOf`, `LargeField.TowerConditionOf`), the other constants verbatim
(the branch `N = 2` of `LargeField.balabanDomains`). At the double-contour average (0.4) it is
`analyticityDomains` (`analyticityDomainsOf_torusSpecialUnitaryBlockAverageMap`). -/
def analyticityDomainsOf (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)) :=
  fun j Xc ↦ LargeField.balabanSetOf L 2 p 𝔭.ε₀ ((L : ℝ) ^ 𝔭.r₁')
    (𝔭.cubeGauge * L * ((L ^ 𝔭.m' : ℕ) : ℝ) * 𝔭.α₀) (L ^ 𝔭.m₁')
    (fun i ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ i) (L ^ 𝔭.m') 𝔭.α₀ 𝔭.α₁ j Xc T

/-- `analyticityDomainsOf` at the double-contour average (0.4) is `analyticityDomains`. -/
theorem analyticityDomainsOf_torusSpecialUnitaryBlockAverageMap (𝔭 : BalabanParameters)
    (N L p : ℕ) [NeZero L] :
    𝔭.analyticityDomainsOf N L p (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) = 𝔭.analyticityDomains N L p :=
  rfl

/-- **`analyticityDomainsOf` is the tower over `(ℤ/2)⁴` of `LargeField.balabanDomainsOf`**, for
every family of one-step maps on the towers with the maps `T` over `(ℤ/2)⁴`. -/
theorem analyticityDomainsOf_eq_balabanDomainsOf (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (A : (b : ℕ) → (j : ℕ) → LevelField (Fin 4) (Fin N) L b (j + 1) →
      LevelField (Fin 4) (Fin N) L b j) :
    𝔭.analyticityDomainsOf N L p (A 2) =
      LargeField.balabanDomainsOf (Fin 4) (Fin N) L 𝔭.ε₀ ((L : ℝ) ^ 𝔭.r₁') (L ^ 𝔭.m₁')
        𝔭.cubeSide 𝔭.cubeGauge A 2 p (L ^ 𝔭.m') 𝔭.α₀ 𝔭.α₁ :=
  rfl

/-- **Bałaban's domains for the maps `T` lie in the regularity domains** of the conditions
(i)–(iii), for every `T`. -/
theorem analyticityDomainsOf_subset_regularDomains (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (j : ℕ) (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    𝔭.analyticityDomainsOf N L p T j Xc ⊆
      regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) 𝔭.α₀ 𝔭.α₁
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * 𝔭.α₀) j Xc := by
  unfold analyticityDomainsOf
  rw [Nat.cast_pow]
  exact LargeField.balabanSetOf_subset_regularDomains _ _ _ _ _ _ _ _ _ _ _

/-- **CMP 109 p. 262 for Bałaban's domains of the maps `T`** on the torus `(ℤ/2L^p)⁴`:
`RegularPairsInDomains` with `analyticityDomainsOf … T` in place of `analyticityDomains`: there are
radii `α₀′, α₁′ > 0` such that the pairs of the conditions (i)–(iii) at `α₀′, α₁′` lie in the
spaces `𝒰^c_j(X, α₀, α₁)` whose tower condition (iv) is read through `T`, at every level `j ≤ p`
and localisation domain `X`. At the double-contour average (0.4) it is `RegularPairsInDomains`
(`regularPairsInDomainsOf_torusSpecialUnitaryBlockAverageMap`). For two-block-local `T` it is
reduced to the continuation half of (iv) for `T` by
`regularPairsInDomainsOf_of_forall_isAxialContinuationOf` (`LargeField.TowerRealMinimiserOf`). -/
def RegularPairsInDomainsOf (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  ∃ α₀' α₁' : ℝ, 0 < α₀' ∧ 0 < α₁' ∧ ∀ j ≤ p, ∀ Xc,
    regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀' α₁'
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') j Xc ⊆
      𝔭.analyticityDomainsOf N L p T j Xc

/-- `RegularPairsInDomainsOf` at the double-contour average (0.4) is `RegularPairsInDomains`. -/
theorem regularPairsInDomainsOf_torusSpecialUnitaryBlockAverageMap (𝔭 : BalabanParameters)
    (N L p : ℕ) [NeZero L] :
    𝔭.RegularPairsInDomainsOf N L p (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) =
      𝔭.RegularPairsInDomains N L p :=
  rfl

end BalabanParameters

/-- **Bałaban's representation of the Wilson torus with the analyticity domains of its steps**:
`IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom T` with its three analyticity clauses (analyticity,
`SL(N, ℂ)` gauge invariance, lattice symmetry of the terms of the levels `1, …, k`) on
`𝔭.analyticityDomainsOf N L p T`, Bałaban's spaces whose tower condition (iv) is read through the
same one-step maps `T` as the steps, the critical configurations, the windows, the minimal
configurations and the kernels; every other clause verbatim (see `IsBalabanRepresentation`, whose
strength relative to CMP 109 Theorem 3 it shares). The domains `Dom` and the maps `T` are explicit,
with no default. At the double-contour average (0.4) it is `IsBalabanRepresentation` at the same
`Dom` (`isBalabanRepresentationOf_torusSpecialUnitaryBlockAverageMap`); at another `T` it is not
`IsBalabanRepresentation … Dom T`, whose analyticity domains read (iv) at (0.4). -/
def IsBalabanRepresentationOf (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ)
    (x : ℕ → ℝ)
    (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  x 0 = (g₀ ^ 2)⁻¹ ∧
  (∀ k, (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) → ∀ p, (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ p) →
    (∀ m < p, LargeField.IsDomainStepCritical 𝔭.ε₀
      (fun _ ↦ (Finset.univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
      (fun Φ ↦ LargeField.domainStepCritical L 2 (n := Fin N) 𝔭.ε₀
        (fun _ ↦ Finset.univ) m Φ T) T) ∧
    (∀ j ≤ k, 0 < x j ∧ (D p).coupling j = (√(x j))⁻¹) ∧
    (∀ j < k, ((D p).coupling j ^ 2)⁻¹ =
      ((D p).coupling (j + 1) ^ 2)⁻¹ + (D p).beta (j + 1) ((D p).coupling j)) ∧
    (∀ j, 1 ≤ j → j ≤ k →
      (D p).IsAnalyticAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomainsOf N L p T) γ j ∧
      (D p).IsGaugeInvariantAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomainsOf N L p T) γ j ∧
      (D p).IsSymmetricAt (Matrix.tracelessPartCLM (Fin N)) (𝔭.analyticityDomainsOf N L p T) γ j) ∧
    ∃ (c δ : ℝ) (Ã : LevelField (Fin 4) (Fin N) L 2 (p - k) → ℝ), 0 < δ ∧
      ContinuousOn Ã {V | levelWilsonAction V < δ} ∧
      (∀ᵐ V ∂(Measure.pi fun _ : LatticeLink (Fin 4 → ZMod (towerSize L 2 (p - k))) (Fin 4) ↦
          specialUnitaryHaar (Fin N)),
        (levelWilsonAction V < δ ∨ ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T) (((smallFieldSet (Pi.single · 1)
              (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p - (p - k)))).preimage
              toUnitaryLevelField))
          V U) →
        runEffectiveAction N L 𝔭 x p (p - k) Dom T V = (Ã V : EReal)) ∧
      ∀ V (U : LevelField (Fin 4) (Fin N) L 2 (p - k + (p - (p - k)))),
        IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p
              - (p - k)))).preimage toUnitaryLevelField)) V U →
        Ã V = ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).re + c ∧
          ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).im = 0) ∧
  ∀ k, (∀ i ≤ k, (γ ^ 2)⁻¹ ≤ x i) → ∃ P : (Fin 4 → ℤ) → ℝ,
    (∀ u, Tendsto (fun p ↦ couplingKernelOnTorus 𝔭.ε₀ (D p) (k + 1) u T) atTop (𝓝 (P u))) ∧
    HasSum (fun u ↦ P u * (u 0 : ℝ) * (u 1 : ℝ)) (x k - x (k + 1))

/-- `IsBalabanRepresentationOf` at the double-contour average (0.4) is `IsBalabanRepresentation`
at the same domains `Dom`. -/
theorem isBalabanRepresentationOf_torusSpecialUnitaryBlockAverageMap (N L : ℕ) [NeZero L]
    (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
    (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))) :
    IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) =
      IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom :=
  rfl

end LatticeGauge
