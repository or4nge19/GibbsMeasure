/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationCollarLeaf
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanSetOfLiteral

/-!
# The continuation leaf of (iv) at its own instances: the empty domain and the regular backgrounds

The continuation leaf of the tower condition (iv) (lgt
`towerBounds_of_isRegularDecomposition_of_isAxialContinuation`; its twin at the maps of the
steps) reads, at the parameters of the order of choice, the axial continuations
`IsAxialContinuation(Of) 𝔭.ε₀ ξ_j Ω U (twistTube … 𝔭.α₁ X) F` on the maximal subsequences
`Ω = maximalDomainsUpTo L 2 p (L^{m'₁}) (L^{r'₁}) X m` of `X = domainSites (towerSize L 2 p)
(L^{m'}) L j Xc`, at every regular decomposition `U A' P` of radii `α₀′, α₁′`. Statements about
the Lean objects (class constant `𝔭.ε₀`); nothing is claimed here about Bałaban's print:

* `domainSites_empty`; `EventuallyChosen.exists_isAxialContinuationOf_domainSites_of_eq_empty`,
  `…_isAxialContinuation_…`: on the empty domain an axial continuation EXISTS (the constant
  family `1`, `isAxialContinuationOf_one_of_empty`), at every background, map family and depth;
  `towerBounds_cubeSites_cubeInterior_empty`: there the bounds of the leaf are on an empty set, so
  the leaf's clause holds outright (`EventuallyChosen.towerBounds_of_isAxialContinuation_empty`);
* `EventuallyChosen.towerBounds_of_isRegularDecomposition_of_isAxialContinuationOf_domainSites`
  and `…_isAxialContinuation_…`: at every fixed level `j`, far enough along the order of choice,
  for every `0 < α₁′ ≤ α₁` and every small `α₀′`, the continuation leaf's statement (and its
  twin's, at every family of one-step maps) holds at every torus `p ≥ j`, every union `X` of cubes
  that is neither empty nor the whole torus and EVERY regular decomposition `U A' P`, by vacuity:
  condition (i) bounds the plaquettes of `U` on `X` by `α₀′ ξ_j² < sin (L^{-j} α₁ / 2) - ε₀`, so no
  axial continuation exists (`not_exists_isAxialContinuationOf_domainSites`).
-/

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The union of no cubes has no site.** -/
theorem domainSites_empty {ι : Type*} (n M L j : ℕ) :
    domainSites (ι := ι) n M L j ∅ = ∅ := by
  simp [domainSites, cubeSites]

/-- **The bounds (1.16) on the `2`-interior of no cubes are void**: `TowerBounds` on
`cubeSites s N (cubeInterior 2 ∅) = ∅` holds for every configuration. -/
theorem towerBounds_cubeSites_cubeInterior_empty {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Type*} [CStarAlgebra A] {n : ℕ} (proj : A →L[ℂ] A) (ζ c₁ c₂ : ℝ) (s Nc : ℕ)
    (W : LatticeLink (ι → ZMod n) ι → Aˣ) :
    TowerBounds (Pi.single · 1) proj ζ c₁ c₂
      (cubeSites (n := n) s Nc (cubeInterior 2 (∅ : Set (ι → ZMod Nc)))) W := by
  have hY : cubeSites (n := n) s Nc (cubeInterior 2 (∅ : Set (ι → ZMod Nc))) = ∅ := by
    rw [Set.subset_empty_iff.1 (cubeInterior_subset 2 ∅)]
    rfl
  rw [hY]
  exact ⟨fun p hp ↦ by simp [LatticePlaquette.Meets] at hp,
    fun l hl ↦ by simp [LatticeLink.Meets] at hl⟩

namespace EventuallyChosen

/-- **An axial continuation exists on the empty domain** of the continuation leaf, for every family
`A` of one-step maps (`isAxialContinuationOf_one_of_empty`, the constant family `1`): far enough
along the order (`ε₀ > 0`), at every torus, level, background `U` and depth `m`. -/
theorem exists_isAxialContinuationOf_domainSites_of_eq_empty :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p j : ℕ)
      (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))),
      domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc = ∅ →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ)) (m : ℕ)
        (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
          LevelField (Fin 4) (Fin N) L 2 k),
        ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F A :=
  basic.mono fun L 𝔭 _ h ↦ by
    intro _ N p j Xc hX U m A
    rw [hX]
    exact ⟨_, (LargeField.isAxialContinuationOf_one_of_empty h.2.2.2.2.2.1
      (ϱ := (L : ℝ) ^ 𝔭.r₁') (by positivity) U _ A).1⟩

/-- **The same at the double-contour average (0.4)**: the axial continuations of the
continuation leaf itself (`isAxialContinuation_one_of_empty`). -/
theorem exists_isAxialContinuation_domainSites_of_eq_empty :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p j : ℕ)
      (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))),
      domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc = ∅ →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ)) (m : ℕ),
        ∃ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F :=
  exists_isAxialContinuationOf_domainSites_of_eq_empty.mono fun L 𝔭 _ h ↦ by
    intro _ N p j Xc hX U m
    exact h N p j Xc hX U m fun k (V : LevelField (Fin 4) (Fin N) L 2 (k + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k) V

/-- **The continuation leaf on the empty domain**: at `Xc = ∅` its hypothesis is met (an axial
continuation exists, `exists_isAxialContinuation_domainSites_of_eq_empty`) and its clause
`∀ m, 1 ≤ m → m ≤ j → ∀ F, IsAxialContinuation … → TowerBounds …` holds outright, the bounds
being on the empty set `cubeSites … (cubeInterior 2 ∅)`. -/
theorem towerBounds_of_isAxialContinuation_empty :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p j : ℕ)
      (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
        unitary (Matrix (Fin N) (Fin N) ℂ))
      (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      (∀ m : ℕ, ∃ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j ∅) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j ∅)) F) ∧
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j ∅) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j ∅)) F →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              ((∅ : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
                Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j ∅) A')) :=
  exists_isAxialContinuation_domainSites_of_eq_empty.mono fun L 𝔭 _ h ↦ by
    intro _ N p j U A'
    refine ⟨fun m ↦ h N p j ∅ (domainSites_empty _ _ _ _) U m, fun m _ _ F _ ↦ ?_⟩
    rw [Finset.coe_empty]
    exact towerBounds_cubeSites_cubeInterior_empty _ _ _ _ _ _ _

/-- **The continuation leaf holds at every regular background on the cube unions that are neither
empty nor the whole torus, by vacuity** (for every family `A` of one-step maps; at (0.4)
`towerBounds_of_isRegularDecomposition_of_isAxialContinuation_domainSites`): at every fixed level
`j`, far enough along the order of choice, for every `0 < α₁′ ≤ α₁`, for all small `α₀′`, on every
torus `(ℤ/2L^p)⁴` with `j ≤ p`, every union `X = domainSites (towerSize L 2 p) (L^{m'}) L j Xc`
that is neither empty nor the whole torus and every decomposition `U A' P` satisfying (i)–(iii)
with the constants `α₀′, α₁′` (`IsRegularDecomposition`), the clause of the continuation leaf
holds: condition (i) bounds the plaquettes of `U` on `X` by `α₀′ ξ_j² ≤ α₀′ < sin (L^{-j} α₁ / 2)
- ε₀`, so no axial continuation exists (`not_exists_isAxialContinuationOf_domainSites`). -/
theorem towerBounds_of_isRegularDecomposition_of_isAxialContinuationOf_domainSites (N : ℕ)
    (hN : 2 ≤ N) (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L], ∀ α₁' : ℝ, 0 < α₁' → α₁' ≤ 𝔭.α₁ →
      ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ p : ℕ, j ≤ p →
        ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
          (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ))
          (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))
          (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
            LevelField (Fin 4) (Fin N) L 2 k),
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
          domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
          IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
            (isClosed_specialUnitarySubgroup (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
            (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
          ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F A →
          TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
            (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
            (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
              (cubeInterior 2
                (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
            (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A')) :=
  ((not_exists_isAxialContinuationOf_domainSites j).and
      (basic.and (zero_lt_α₁_and_ε₀_lt_sin j))).mono fun L 𝔭 _ h ↦ by
    obtain ⟨hne, ⟨hL, -⟩, -, hsin⟩ := h
    intro _ α₁' _ _
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
      Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) - 𝔭.ε₀ by linarith)] with α₀' hα₀'
    intro p _ Xc U A' P A hX hXu hd m _ _ F hF
    have : NeZero N := ⟨by omega⟩
    refine absurd ⟨F, hF⟩ (hne N p hN Xc hX hXu U hd.1 (fun q hq ↦ ?_) m A)
    have hξ0 : 0 < levelSpacing L j := levelSpacing_pos (by omega) j
    have hξ1 : levelSpacing L j ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)))
    have hnear := hd.2.2.1.1 q hq
    have hconv : ((plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) q :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
        ((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
          Matrix (Fin N) (Fin N) ℂ) := by
      rw [Function.comp_def, LargeField.plaquetteHolonomy_toUnits, Unitary.val_toUnits_apply]
    rw [hconv] at hnear
    have hsq : levelSpacing L j ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1
    have hα : α₀' * levelSpacing L j ^ 2 ≤ α₀' := by nlinarith [hα₀'.1]
    linarith [hα₀'.2]

/-- **The continuation leaf itself (at (0.4)) holds at every regular background on the cube
unions that are neither empty nor the whole torus, by vacuity**: the statement of lgt
`towerBounds_of_isRegularDecomposition_of_isAxialContinuation`, verbatim, at each fixed level `j`
and for the domains `∅ ≠ X ≠ univ`
(`towerBounds_of_isRegularDecomposition_of_isAxialContinuationOf_domainSites` at the (0.4) maps,
the `rfl` bridge `isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
theorem towerBounds_of_isRegularDecomposition_of_isAxialContinuation_domainSites (N : ℕ)
    (hN : 2 ≤ N) (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L], ∀ α₁' : ℝ, 0 < α₁' → α₁' ≤ 𝔭.α₁ →
      ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ p : ℕ, j ≤ p →
        ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
          (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ))
          (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
          domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
          IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
            (isClosed_specialUnitarySubgroup (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
            (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
          ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F →
          TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
            (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
            (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
              (cubeInterior 2
                (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
            (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A')) :=
  (towerBounds_of_isRegularDecomposition_of_isAxialContinuationOf_domainSites N hN j).mono
    fun L 𝔭 _ h ↦ by
      intro _ α₁' h1 h2
      filter_upwards [h α₁' h1 h2] with α₀' h p hp Xc U A' P hX hXu hd
      exact h p hp Xc U A' P (fun k (V : LevelField (Fin 4) (Fin N) L 2 (k + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k) V) hX hXu hd

end EventuallyChosen

end LatticeGauge
