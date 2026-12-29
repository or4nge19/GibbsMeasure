/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanPolarization
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOf

/-!
# The polarisation-kernel route at the analyticity domains of the steps

The polarisation-kernel route of `BalabanPolarization` and `BalabanKernel` (CMP 109 (1.20)–(1.21),
(5.7)–(5.9) at one averaging step) for `IsBalabanRepresentationOf … Dom T`, Bałaban's
representation whose analyticity domains read the tower condition (iv) through the maps `T` of its
steps (coordinator ruling of 2026-11-15 on BAL-AVG, item 3), with CMP 109 p. 262 read as
`RegularPairsInDomainsOf … T`. The old proofs read the domains only through that statement: the
flat pair, the pairs `tracelessExpPair` near the flat field and the selected backgrounds lie in the
regularity domains at the smaller radii, hence in the domains (`hsub`). So the proofs are the old
ones verbatim with `analyticityDomainsOf … T` for `analyticityDomains`, and need NO property of
`T` beyond the hypotheses on `T` itself that the old theorems take (the minimum hypotheses, the
covariances of the constraint). Where the old proof of `couplingKernelOnTorus_one_eq` put the flat
pair into the (0.4) domains through `flatPair_mem_analyticityDomains` (DATA-X at (0.4), with
`α₀, α₁ > 0`, `L ≤ R₁`, `M₁ ≤ M`), the twin uses `hsub`; those hypotheses are dropped.

* `IsBalabanRepresentationOf.exists_isPolarizationKernel_one`,
  `IsBalabanRepresentationOf.exists_isPolarizationKernel_one_extendedBlockAverageMap` (the
  instance at [CA]'s extended block average, the maps of the steps of lgt's leaf);
* `IsBalabanRepresentationOf.couplingKernelOnTorus_one_eq`,
  `IsBalabanRepresentationOf.couplingKernelOnTorus_one_eq_extendedBlockAverageMap`.

Each is a REDUCTION on the twin of the owed representation leaf (`hR`) and on the twin of CMP 109
p. 262 (`hpairs`, reduced to the continuation half of (iv) by
`BalabanParameters.regularPairsInDomainsOf_of_forall_isAxialContinuationOf`). At `T` = (0.4) the
hypotheses `hR`, `hpairs` are those of the old theorems (`rfl` bridges
`isBalabanRepresentationOf_torusSpecialUnitaryBlockAverageMap`, for every `Dom`, and
`BalabanParameters.regularPairsInDomainsOf_torusSpecialUnitaryBlockAverageMap`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Polarization

variable {N : ℕ}

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient of the first level of a representation whose analyticity
domains are read at its steps `T` is a polarisation kernel** (CMP 109 (1.20)–(1.21), (5.7)–(5.9)
at one averaging step, `SU(N)`, `N ≥ 2`, odd `L`):
`IsBalabanRepresentation.exists_isPolarizationKernel_one` for `IsBalabanRepresentationOf … Dom T`
and `RegularPairsInDomainsOf … T`, with the same hypotheses
on `T` and on the coarse constraint `G`. REDUCTION on `hR` and `hpairs`. -/
theorem IsBalabanRepresentationOf.exists_isPolarizationKernel_one [NeZero N] (hN : 2 ≤ N) {L : ℕ}
    [NeZero L] (hLodd : Odd L) {o : List (Fin 4)} {𝔭 : BalabanParameters} {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hR : IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀) (hcG : 0 < 𝔭.cubeGauge) (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomainsOf N L (m + 1) T)
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        𝔭.ε₀ * levelSpacing L 1 ^ 2})
    (hGω : ∀ᶠ p : ((Fin 4 → ZMod (towerSize L 2 m)) → Matrix (Fin N) (Fin N) ℂ) ×
        (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        in 𝓝 0,
      G (gaugeChart L (towerSize L 2 m) p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    (hGc : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hGsh : ∀ s : Fin 4 → ZMod (towerSize L 2 m),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
        G (fieldShift (fineShift L (towerSize L 2 m) s) Z) = fieldShift s (G Z))
    (hGr : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * towerSize L 2 m)) (Matrix (Fin N) (Fin N) ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) =
        latticeIsometryCLM (ZMod (towerSize L 2 m)) (Matrix (Fin N) (Fin N) ℂ)
          (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1)) (G Z)) :
    ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) ∧
      IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
      ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u T =
        (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  obtain ⟨-, hcoup, -, hcl, -⟩ := hR.2.1 k hreg (m + 1) hp
  obtain ⟨hDa, hDg, hDs⟩ := hcl 1 le_rfl hk
  obtain ⟨α₀', α₁', h0', h1', hsub⟩ := hpairs
  have h1m : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb' : 0 < 𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀' :=
    mul_pos (mul_pos (mul_pos hcG hL) (pow_pos hL _)) h0'
  have hg : (D (m + 1)).coupling 0 ∈ Set.Icc 0 γ := by
    rw [(hcoup 0 (Nat.zero_le k)).2]
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    have h1 : γ⁻¹ ≤ √(x 0) := by
      have h := Real.sqrt_le_sqrt (hreg 0 hk)
      rwa [Real.sqrt_inv, Real.sqrt_sq hγ.le] at h
    simpa using inv_anti₀ (inv_pos.2 hγ) h1
  have : NeZero (cubeCount (towerSize L 2 (m + 1)) (L ^ 𝔭.m') L 1) := by
    have hm : 𝔭.m' + 1 ≤ m + 1 := by
      have := hp 1 hk
      unfold BalabanParameters.volumeFloor at this
      omega
    refine ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ (Nat.pos_of_ne_zero (by simp [NeZero.ne L])))⟩
    rw [towerSize_eq, pow_one, ← pow_succ]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hm).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have h1 : ∀ Xc, IsLocalizationDomain _ Xc →
      flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L (m + 1) T 1 Xc :=
    fun Xc _ ↦ hsub 1 h1m Xc (flatPair_mem_regularDomains h0' h1' hb' 1 Xc)
  have hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ), ∀ Xc, IsLocalizationDomain _ Xc →
        tracelessExpPair (L * towerSize L 2 m) L 1 Z ∈ 𝔭.analyticityDomainsOf N L (m + 1) T 1 Xc :=
    (eventually_tracelessExpPair_mem_regularDomains (M := L ^ 𝔭.m') h0' h1' hb' 1).mono
      fun Z h Xc _ ↦ hsub 1 h1m Xc (h Xc)
  have hsel := (eventually_isAdmissibleAt_selectedBackground_regularDomains (o := o) ho ho' m 1
    (M := L ^ 𝔭.m') (side := fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) h0' h1' hb'
    hG).mono fun X h Xc hX ↦ hsub 1 h1m Xc (h Xc hX)
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hκ : 0 < 𝔭.ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have hφ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := Fin N)
    (L := L) (N := towerSize L 2 m) ho ho' hG
  obtain ⟨π, hπ, hker⟩ := hφ.exists_isPolarizationKernel ho ho'
    (by rw [Fintype.card_fin]; omega) hG hGs hGt hGM hMG ha hc hκ hMc hGω hGc hGsh hGr
    ((D (m + 1)).analyticAt_termSumAtExp hDa hg h1)
    ((D (m + 1)).eventually_termSumAtExp_fieldConj (K := towerSize L 2 m) hDg hg hU)
    (fun s ↦ (D (m + 1)).eventually_termSumAtExp_fieldShift (K := towerSize L 2 m) hDs hg hU s)
    ((D (m + 1)).eventually_termSumAtExp_gaugeChart (K := towerSize L 2 m) hDg hg hU)
    ((D (m + 1)).eventually_termSumAtExp_reflection (K := towerSize L 2 m) hLodd hDs hg hU)
    ((D (m + 1)).eventually_termSumAtExp_gaugeTransform (K := towerSize L 2 m) hDg hg hU)
  exact ⟨π, hπ, hker, fun u ↦ couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg h1
    (T := T) hG hGs hGt hGM hMG ha hc hMc hsel hg hπ u⟩

open scoped ComplexOrder in
/-- **At [CA]'s extended block average** (all small tolerances `r`, `ε`, then every threshold `ω`
and level `m`): `IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap`
for the representations whose analyticity domains are read at the same maps
(`IsBalabanRepresentationOf … Dom 𝓜`, `RegularPairsInDomainsOf … 𝓜`), the instance of
`IsBalabanRepresentationOf.exists_isPolarizationKernel_one`. REDUCTION on the representation and
on `RegularPairsInDomainsOf`. One averaging step: NOT the source statement. -/
theorem IsBalabanRepresentationOf.exists_isPolarizationKernel_one_extendedBlockAverageMap
    [NeZero N] (hN : 2 ≤ N) {L : ℕ} [NeZero L] (hLodd : Odd L) {o : List (Fin 4)}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))),
      IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) <
        1 / 2 →
      0 < 𝔭.cubeGauge → 0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) →
      𝔭.RegularPairsInDomainsOf N L (m + 1)
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
        (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
          (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
          polarization (specialUnitaryChartComp
              (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r))
              ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
            π (x - x') μ ν * (a * b).trace) ∧
        IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
        ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
            ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
              (Matrix.tracelessPart (Fin N) (colourDirection N) :
                Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := Fin 4) (n := Fin N)
      (L := L),
    eventually_barycentricCoarseLogC_gaugeChart_uniform (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L),
    eventually_barycentricCoarseLogC_unitary_fieldConj (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L),
    eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L) (SemidirectProduct.inl fun _ ↦ -1) (Or.inl hLodd)]
    with r hr hGω hGc hGr
  filter_upwards [hr] with ε hε ω m 𝔭 γ g₀ x D Dom hR hε₀ hκω hκε hκL hcG hγ k hk hreg hp
    hpairs
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L 2 m) _ (by positivity) hκω hκε
    hκL
  exact hR.exists_isPolarizationKernel_one hN hLodd ho ho' hε₀ hcG hγ hk hreg hp hpairs hG hGs
    hGt hGM hMG ha hc hMc (hGω (towerSize L 2 m))
    (fun u ↦ (hGc (towerSize L 2 m) u).mono fun _ h _ ↦ h)
    (fun s ↦ Eventually.of_forall fun Z _ ↦ barycentricCoarseLogC_fieldShift r Z s)
    ((hGr (towerSize L 2 m)).mono fun _ h _ ↦ h)

end Polarization

section Kernel

variable {N L : ℕ} [NeZero L]

open Matrix.specialUnitaryGroup

variable [NeZero N] {o : List (Fin 4)}

/-- **The coupling kernel of the first level of a representation whose analyticity domains are
read at its steps `T`** (CMP 109 (1.20)–(1.21) at one averaging step):
`IsBalabanRepresentation.couplingKernelOnTorus_one_eq` for `IsBalabanRepresentationOf … Dom T` and
`RegularPairsInDomainsOf … T`; the flat pair enters the domains through `hpairs`, so of the
constants only `ε₀, c_G > 0` are assumed. REDUCTION on `hR` and `hpairs`. -/
theorem IsBalabanRepresentationOf.couplingKernelOnTorus_one_eq {𝔭 : BalabanParameters}
    {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hR : IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀) (hcG : 0 < 𝔭.cubeGauge) (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomainsOf N L (m + 1) T)
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        𝔭.ε₀ * levelSpacing L 1 ^ 2})
    {π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
          ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ℤ) :
    couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u T =
      (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
        ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  obtain ⟨-, hcoup, -, hcl, -⟩ := hR.2.1 k hreg (m + 1) hp
  obtain ⟨hDa, hDg, -⟩ := hcl 1 le_rfl hk
  obtain ⟨α₀', α₁', h0', h1', hsub⟩ := hpairs
  have h1m : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb' : 0 < 𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀' :=
    mul_pos (mul_pos (mul_pos hcG hL) (pow_pos hL _)) h0'
  have hg : (D (m + 1)).coupling 0 ∈ Set.Icc 0 γ := by
    rw [(hcoup 0 (Nat.zero_le k)).2]
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    have h1 : γ⁻¹ ≤ √(x 0) := by
      have h := Real.sqrt_le_sqrt (hreg 0 hk)
      rwa [Real.sqrt_inv, Real.sqrt_sq hγ.le] at h
    simpa using inv_anti₀ (inv_pos.2 hγ) h1
  have : NeZero (cubeCount (towerSize L 2 (m + 1)) (L ^ 𝔭.m') L 1) := by
    have hm : 𝔭.m' + 1 ≤ m + 1 := by
      have := hp 1 hk
      unfold BalabanParameters.volumeFloor at this
      omega
    refine ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ (Nat.pos_of_ne_zero (by simp [NeZero.ne L])))⟩
    rw [towerSize_eq, pow_one, ← pow_succ]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hm).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  exact couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg
    (fun Xc _ ↦ hsub 1 h1m Xc (flatPair_mem_regularDomains h0' h1' hb' 1 Xc))
    hG hGs hGt hGM hMG ha hc hMc
    ((eventually_isAdmissibleAt_selectedBackground_regularDomains (o := o) ho ho' m 1
      (M := L ^ 𝔭.m') (side := fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) h0' h1' hb' hG).mono
        fun X h Xc hX ↦ hsub 1 h1m Xc (h Xc hX)) hg hπ u

open scoped ComplexOrder in
/-- **At [CA]'s extended block average** (all small tolerances `r`, `ε`, then every threshold `ω`
and level `m`): `IsBalabanRepresentation.couplingKernelOnTorus_one_eq_extendedBlockAverageMap` for
the representations whose analyticity domains are read at the same maps, the instance of
`IsBalabanRepresentationOf.couplingKernelOnTorus_one_eq`. REDUCTION on the representation and on
`RegularPairsInDomainsOf`. One averaging step: NOT the source statement. -/
theorem IsBalabanRepresentationOf.couplingKernelOnTorus_one_eq_extendedBlockAverageMap
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))),
      IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) <
        1 / 2 →
      0 < 𝔭.cubeGauge →
      0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) →
      𝔭.RegularPairsInDomainsOf N L (m + 1)
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      ∀ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
              (barycentricCoarseLogC L (towerSize L 2 m) r))
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) →
      ∀ u : Fin 4 → ℤ,
        couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := Fin 4) (n := Fin N)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω m 𝔭 γ g₀ x D Dom hR hε₀ hκω hκε hκL hcG hγ k hk hreg hp
    hpairs π hπ u
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L 2 m) _ (by positivity) hκω hκε
    hκL
  exact hR.couplingKernelOnTorus_one_eq ho ho' hε₀ hcG hγ hk hreg hp hpairs hG hGs hGt hGM
    hMG ha hc hMc hπ u

end Kernel

end LatticeGauge
