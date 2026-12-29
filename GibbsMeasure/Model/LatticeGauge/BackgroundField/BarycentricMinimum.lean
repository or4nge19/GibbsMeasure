/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricConstraint

/-!
# The minimum property at the block average (0.12) and at [CA]'s extended block average

T. Bałaban, CMP 102 (1985), Theorem 1 (the regular critical orbit is a minimum) at the block
average with averaged contour variables, CMP 109 (1987) (0.10)–(0.12), and at the extended block
average `𝓜` of `theorem_0_complete_account_raw_I.tex` (5d883a6) I:L828–842, whose minimal
configuration is [CA]'s background configuration (I:L1008–1010). One averaging step on the torus
`(ℤ/LN)^ι`, `G = SU(n)`; the tolerances `r`, `ε` of the inner mean (0.10) are uniform in the
volume (the `_uniform` hypotheses below), the neighbourhoods of the coarse data are not: NOT the
source statement (CMP 102's constants are uniform in the volume).

The minimum theorem is one theorem over the constraint `G` and the averaging map `M`
(`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_map`,
`…eventually_isMinOn_gaugeTransform_map`); at the double-contour average (0.4) its hypotheses are
`exists_coarseLogC_eq_of_torusSpecialUnitaryBlockAverageMap_eq`,
`exists_norm_torusBlockAverageMap_sub_torusSpecialUnitaryBlockAverageMap_le` and
`torusSpecialUnitaryBlockAverageMap_gaugeTransform_of_eq_one`. Proved here, for all small
tolerances `r`, `ε` of the inner mean (0.10), the hypotheses at the map (0.12)
(`torusSpecialUnitaryBarycentricBlockAverageMap r ε`) with the constraint
`G = barycentricCoarseLogC r`:
* (a) **the comparison with (0.4)**
  (`eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le`): on plaquettes
  within `δ` of `1`, `(d L)² δ < ε`, the two averages of a unitary field are within
  `π (((d + 1) L)² + 4 (d L)²) δ`: both are `exp (i Y) U(c)`, the generator of (0.4) is at most
  `π / 2 ((d + 1) L)² δ` (`norm_blockAverageGenerator_le`), and every averaged contour variable is
  within `4 (d L)² δ` of the transports along its contours
  (`eventually_norm_pathHolonomy_sub_contourBarycenter_le`,
  `NormedSpace.IsExpBarycenter.norm_coe_sub_le`), so every loop of (0.12) is within
  `8 (d L)² δ + ((d + 1) L)² δ` of `1` (`norm_baryLoop_sub_one_le`) and the generator of (0.12) is
  at most `π / 2` times that (`norm_barycentricBlockAverageGenerator_le_of_loop`); in `SU(n)`
  (`eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le`);
* (b) **continuity** on the fields with every plaquette within `κ` of `1`
  (`eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le`), so the
  competitors are compact;
* (c) **covariance** under the gauge transformations equal to `1` at the block centres
  (`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_of_eq_one`);
* (d) **the `SU(n)` average determines the `U(n)` one** on small plaquettes
  (`eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq`, the (0.12) analogue of
  `exists_torusBlockAverageMap_toUnitaryField_eq`), hence the constraint is read from the average
  (`eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq`).

**Theorems.** `eventually_isMinOn_barycentric`, `eventually_isMinOn_gaugeTransform_barycentric`:
for every chart `ψ` of the constraint (0.12), every competitor tolerance `κ > 0` with
`(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`, and Hermitian traceless coarse data `b` near `0`,
`exp (i Z b)` is the unique minimiser of the Wilson action among the competitors of (0.12) (block
axial gauge, plaquettes within `κ`, average `exp (i b)`), and every minimiser without the gauge
condition is its gauge transform by a transformation equal to `1` at the block centres. At [CA]'s
map: a field with every plaquette within `κ < ω` of `1` lies in every small-field set `S_c` at the
threshold `ω` (`mem_doubleBlockSmallSet_of_norm_le`), where `𝓜` is (0.12)
(`torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le`), so the competitors of `𝓜` are those
of (0.12) (`specialUnitaryAxialCompetitors_extendedBlockAverageMap`) and
`eventually_isMinOn_extendedBlockAverageMap`,
`eventually_isMinOn_gaugeTransform_extendedBlockAverageMap` follow.

**The hypotheses at both maps.** `minimumHypotheses_torusSpecialUnitaryBlockAverageMap` (at (0.4))
and `eventually_minimumHypotheses_extendedBlockAverageMap` (at `𝓜`, constraint (0.12), for one
tolerance pair `(r, ε)` for every threshold and on every torus: `∀ᶠ r ∀ᶠ ε, ∀ ω N`) collect the
hypotheses of the minimum theorem over `(G, M)`, read by the selected background
(`LargeField.eventually_selectedBackground_isMin`; at `𝓜`
`eventually_selectedBackground_isMin_extendedBlockAverageMap`) and the minimal configurations of a
level (`LargeField.eventually_isMinimalConfiguration_levelAverage_one_iff`). In [CA]'s order (the
threshold first, `𝓜 ω` a map of the threshold alone, the contour tolerance `κ_L ω` set by it):
`exists_selectedBackground_isMin_extendedBlockAverageMap`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The comparison of the two block averages -/

section Comparison

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The averaged contour variables are within four diameters of the contours**: for all small
`r` (`r ≤ 1 / 4`) and `ε`, if the transports along the contours with offset `n` from `y` are
within `D < ε` of each other, each is within `4 D` of the averaged contour variable
(`NormedSpace.IsExpBarycenter.norm_coe_sub_le`). The thresholds are the same on every lattice `X`.
-/
theorem eventually_norm_pathHolonomy_sub_contourBarycenter_le_uniform (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (X : Type*) [AddCommGroup X]
      (e : ι → X) (U : LatticeLink X ι → unitary A) (y : X) (D : ℝ),
        (∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
          ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ ≤ D) → D < ε →
        ∀ Γ ∈ contourFamily n,
          ‖((pathHolonomy e U y Γ : unitary A) : A) - contourBarycenter r ε e U y n‖ ≤ 4 * D := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [NormedSpace.eventually_unitaryExpBarycenter (A := A) (ι := contourFamily n),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr hr4
  filter_upwards [hr] with ε hε X _ e U y D hD hDε Γ hΓ
  exact NormedSpace.IsExpBarycenter.norm_coe_sub_le hr4.2
    (hε (fun Γ : contourFamily n ↦ pathHolonomy e U y Γ)
      (pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList n))
      fun j k ↦ (hD j j.2 k k.2).trans_lt hDε).1 (fun j k ↦ hD j j.2 k k.2) ⟨Γ, hΓ⟩

/-- **The averaged contour variables are within four diameters of the contours**: for all small
`r` (`r ≤ 1 / 4`) and `ε`, if the transports along the contours with offset `n` from `y` are
within `D < ε` of each other, each is within `4 D` of the averaged contour variable
(`NormedSpace.IsExpBarycenter.norm_coe_sub_le`). -/
theorem eventually_norm_pathHolonomy_sub_contourBarycenter_le {X : Type*} [AddCommGroup X]
    (e : ι → X) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s,
      ∀ (U : LatticeLink X ι → unitary A) (y : X) (D : ℝ),
        (∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
          ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ ≤ D) → D < ε →
        ∀ Γ ∈ contourFamily n,
          ‖((pathHolonomy e U y Γ : unitary A) : A) - contourBarycenter r ε e U y n‖ ≤ 4 * D :=
  (eventually_norm_pathHolonomy_sub_contourBarycenter_le_uniform (A := A) s).mono fun _ h ↦
    h.mono fun _ h n hn ↦ h n hn X e

/-- **The generator of (0.12) is small on small loops**: at most `π / 2 η` if every loop of the
average is within `η` of `1` (the (0.12) analogue of `norm_blockAverageGenerator_le_of_loop`). -/
theorem norm_barycentricBlockAverageGenerator_le_of_loop {X : Type*} [AddCommGroup X]
    {e : ι → X} {r ε : ℝ} {U : LatticeLink X ι → unitary A} {L : ℕ} (hL : 0 < L) (y : X)
    (μ : ι) {η : ℝ}
    (hloop : ∀ n ∈ blockOffsets L,
      ‖((barycentricBlockLoop r ε e L U y μ n : unitary A) : A) - 1‖ ≤ η) :
    ‖barycentricBlockAverageGenerator r ε e L U y μ‖ ≤ π / 2 * η := by
  have hw0 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  rw [barycentricBlockAverageGenerator]
  simp only [neg_I_smul_cfc_log_coe_unitary]
  calc ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        (Unitary.argSelfAdjoint (barycentricBlockLoop r ε e L U y μ n) : A)‖
      ≤ ∑ _n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * (π / 2 * η) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
        refine mul_le_mul_of_nonneg_left ?_ hw0
        exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
          (mul_le_mul_of_nonneg_left (hloop n hn) (by positivity))
    _ = π / 2 * η := by
        rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
        have hLd : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
        push_cast
        field_simp

/-- **(a) The two block averages agree to first order in the plaquettes**: for all small `r` and
`ε`, on the torus, if every plaquette holonomy of a unitary field is within `δ` of `1` and
`(d L)² δ < ε`, the double-contour average (0.4) and the block average (0.12) of every coarse link
are within `π (((d + 1) L)² + 4 (d L)²) δ`: both are `exp (i Y) U(c)`, with `‖Y‖` at most
`π / 2 ((d + 1) L)² δ` for (0.4) (`norm_blockAverageGenerator_le`) and
`π / 2 (8 (d L)² δ + ((d + 1) L)² δ)` for (0.12) (`norm_baryLoop_sub_one_le` with the barycenter
bound `eventually_norm_pathHolonomy_sub_contourBarycenter_le_uniform`). Uniformly in the volume: the
thresholds of `r` and `ε` are the same on every torus. -/
theorem eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le_uniform
    {L : ℕ} [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N U c : unitary A) : A) -
            torusBarycentricBlockAverageMap r ε L N U c‖ ≤
            π * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
              4 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2) * δ := by
  filter_upwards [eventually_norm_pathHolonomy_sub_contourBarycenter_le_uniform (A := A)
    (ι := ι) (blockOffsets L)] with r hr
  filter_upwards [hr] with ε hbary N _ δ hδ hδε U hU c
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set K₀ := ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 with hK₀
  set K₁ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hK₁
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- the loops of (0.12), at every small enlargement `t` of the plaquette bound
  have hloop : ∀ t > 0, K₀ * (δ + t) < ε → ∀ n ∈ blockOffsets L,
      ‖((barycentricBlockLoop r ε (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir n :
        unitary A) : A) - 1‖ ≤ 2 * (4 * (K₀ * δ) + t) + K₁ * (δ + t) := by
    intro t ht htε n hn
    have hU' : U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) (δ + t) :=
      fun p ↦ (hU p).trans_lt (by linarith)
    refine norm_baryLoop_sub_one_le (by linarith) hU' htε (fun m hm y' _ Γ hΓ ↦ ?_) c.site c.dir
      hn
    exact (hbary m hm (ι → ZMod (L * N)) (Pi.single · (1 : ZMod (L * N))) U y' (K₀ * δ)
      (fun Γ₁ h₁ Γ₂ h₂ ↦
      norm_pathHolonomy_sub_le_of_mem_contourFamily hU hδ hm h₁ h₂ y') hδε Γ hΓ).trans_lt
      (by linarith)
  have hY' : ‖barycentricBlockAverageGenerator r ε (Pi.single · 1) L U
      (torusBlockCenter L N c.site) c.dir‖ ≤ π / 2 * (8 * (K₀ * δ) + K₁ * δ) := by
    have hpos : 0 < (ε - K₀ * δ) / (K₀ + 1) := div_pos (by linarith) (by linarith)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖barycentricBlockAverageGenerator r ε (Pi.single · 1) L U
        (torusBlockCenter L N c.site) c.dir‖ ≤
          π / 2 * (2 * (4 * (K₀ * δ) + t) + K₁ * (δ + t)) := by
      filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
      have htε : K₀ * (δ + t) < ε := by
        have h1 := ht.2
        rw [lt_div_iff₀ (by linarith)] at h1
        nlinarith [ht.1]
      exact norm_barycentricBlockAverageGenerator_le_of_loop hL _ _ (hloop t ht.1 htε)
    have hcont : Continuous fun t : ℝ ↦ π / 2 * (2 * (4 * (K₀ * δ) + t) + K₁ * (δ + t)) := by
      fun_prop
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine ge_of_tendsto ?_ hev
    convert hlim using 2
    ring
  have hY := norm_blockAverageGenerator_le hδ hU hL (torusBlockCenter L N c.site) c.dir
  set S := pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
    (List.replicate L (c.dir, true))
  set E := selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L U
    (torusBlockCenter L N c.site) c.dir⟩
  set E' := selfAdjoint.expUnitary ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε
    (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir⟩
  have h₁ : torusBlockAverageMap L N U c = E * S := rfl
  have h₂ : torusBarycentricBlockAverageMap r ε L N U c = E' * S := rfl
  rw [h₁, h₂, Submonoid.coe_mul, Submonoid.coe_mul, ← sub_mul, CStarRing.norm_mul_coe_unitary]
  have hE : ‖((E : unitary A) : A) - 1‖ ≤ π / 2 * (K₁ * δ) :=
    (Unitary.norm_expUnitary_sub_one_le _).trans hY
  have hE' : ‖((E' : unitary A) : A) - 1‖ ≤ π / 2 * (8 * (K₀ * δ) + K₁ * δ) :=
    (Unitary.norm_expUnitary_sub_one_le _).trans hY'
  calc ‖((E : unitary A) : A) - E'‖ ≤ ‖((E : unitary A) : A) - 1‖ + ‖(1 : A) - E'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ π / 2 * (K₁ * δ) + π / 2 * (8 * (K₀ * δ) + K₁ * δ) :=
        add_le_add hE (by rw [norm_sub_rev]; exact hE')
    _ = π * (K₁ + 4 * K₀) * δ := by ring

/-- **(a) The two block averages agree to first order in the plaquettes**: for all small `r` and
`ε`, on the torus, if every plaquette holonomy of a unitary field is within `δ` of `1` and
`(d L)² δ < ε`, the double-contour average (0.4) and the block average (0.12) of every coarse link
are within `π (((d + 1) L)² + 4 (d L)²) δ`: both are `exp (i Y) U(c)`, with `‖Y‖` at most
`π / 2 ((d + 1) L)² δ` for (0.4) (`norm_blockAverageGenerator_le`) and
`π / 2 (8 (d L)² δ + ((d + 1) L)² δ)` for (0.12) (`norm_baryLoop_sub_one_le` with the barycenter
bound `eventually_norm_pathHolonomy_sub_contourBarycenter_le`). -/
theorem eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le {L N : ℕ}
    [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N U c : unitary A) : A) -
            torusBarycentricBlockAverageMap r ε L N U c‖ ≤
            π * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
              4 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2) * δ :=
  (eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le_uniform (A := A)
    (ι := ι) (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

end Comparison

/-! ### The hypotheses of the minimum theorem at the `SU(n)` average (0.12) -/

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **(a) in `SU(n)`**: for all small `r` and `ε` there are `C ≥ 0` and `s > 0` such that on
special unitary fields with every plaquette within `δ < s` of `1` the `U(n)` double-contour
average (0.4) is within `C δ` of the special unitary average (0.12)
(`eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le_uniform`, and on small
plaquettes the special unitary average is the unitary one,
`eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_uniform`). Uniformly in the
volume: the thresholds of `r` and `ε` and the constants are the same on every torus. -/
theorem eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ (N : ℕ) [NeZero N],
      ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) -
              (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c : Matrix n n ℂ)‖ ≤
            C * δ := by
  filter_upwards [
    eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le_uniform
      (A := Matrix n n ℂ) (ι := ι) (L := L),
    eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_uniform (ι := ι) (n := n)
      (L := L)] with r ha hd
  filter_upwards [ha, hd, self_mem_nhdsWithin] with ε ha hd hε
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨s₀, hs₀, hs₀0⟩ := (hd.and self_mem_nhdsWithin).exists
  have hs₀0' : (0 : ℝ) < s₀ := hs₀0
  set K₀ := ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨π * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 4 * K₀), by positivity,
    min s₀ (ε / (K₀ + 1)), lt_min hs₀0' (div_pos hε' (by linarith)),
    ?_⟩
  intro N _ δ hδ hδs U hU c
  have hδε : K₀ * δ < ε := by
    have h1 : δ < ε / (K₀ + 1) := hδs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  have hUs : toUnitaryField U ∈
      smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) s₀ := fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact (hU p).trans_lt (hδs.trans_le (min_le_left _ _))
  have h := ha N δ hδ hδε (toUnitaryField U) (fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]; exact hU p) c
  rw [← hs₀ N U hUs c] at h
  exact h

/-- **(a) in `SU(n)`**: for all small `r` and `ε` there are `C ≥ 0` and `s > 0` such that on
special unitary fields with every plaquette within `δ < s` of `1` the `U(n)` double-contour
average (0.4) is within `C δ` of the special unitary average (0.12)
(`eventually_norm_torusBlockAverageMap_sub_torusBarycentricBlockAverageMap_le`, and on small
plaquettes the special unitary average is the unitary one,
`eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap`). -/
theorem eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) -
              (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c : Matrix n n ℂ)‖ ≤
            C * δ :=
  (eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le_uniform (n := n)
    (ι := ι) (L := L)).mono fun _ h ↦ h.mono fun _ ⟨C, hC, s, hs, h⟩ ↦ ⟨C, hC, s, hs, h N⟩

/-- **(b) The special unitary average (0.12) is continuous on the competitors' plaquette
condition**: for all small `r` and `ε`, the fields with every plaquette within `κ` of `1`,
`(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`, lie in its domain
(`eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform`), where it is
continuous
(`eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform`). Uniformly in the
volume: the thresholds of `r` and `ε` are the same on every torus. -/
theorem eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
        ContinuousOn (torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N)
          {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ κ} := by
  filter_upwards [
    eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform (ι := ι)
      (n := n) (L := L),
    eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform
      (A := Matrix n n ℂ) (ι := ι) L] with r hc hd
  filter_upwards [hc, hd] with ε hc hd N _ κ hκ hκε hκL
  exact (hc N).mono fun U hU ↦ hd (2 * κ) (by positivity) hκε hκL N fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact (hU p).trans_lt (by linarith)

/-- **(b) The special unitary average (0.12) is continuous on the competitors' plaquette
condition**: for all small `r` and `ε`, the fields with every plaquette within `κ` of `1`,
`(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`, lie in its domain
(`eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain`), where it is continuous
(`eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap`). -/
theorem eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ κ : ℝ, 0 < κ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
        ContinuousOn (torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N)
          {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ κ} :=
  (eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le_uniform (n := n)
    (ι := ι) (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

/-- **(c) The special unitary average (0.12) is invariant under the gauge transformations equal
to `1` at the block centres**, for all small `r` and `ε`
(`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform`). -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_of_eq_one :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U := by
  filter_upwards [eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform
    (ι := ι) (n := n) (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε h u hu U
  rw [h u U]
  funext c
  simp [gaugeTransform_apply, hu]

/-- **(d) On small plaquettes the special unitary average (0.12) determines the unitary one**:
for all small `r` and `ε` there is `s > 0` such that a special unitary field with plaquettes
within `s` of `1` and special unitary average `exp (i b)` has unitary average `exp (i b)` (the
(0.12) analogue of `exists_torusBlockAverageMap_toUnitaryField_eq`;
`eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_uniform`). Uniformly in the
volume: the thresholds of `r` and `ε` and the constants are the same on every torus. -/
theorem eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s > 0, ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _),
          torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U = specialUnitaryField b hb hbtr →
            torusBarycentricBlockAverageMap r ε L N (toUnitaryField U) = unitaryField b hb := by
  filter_upwards [eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε
  obtain ⟨s, hs, hs0⟩ := (hε.and self_mem_nhdsWithin).exists
  refine ⟨s, hs0, ?_⟩
  intro N _ U hU b hb hbtr hUb
  funext c
  have hUs : toUnitaryField U ∈
      smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) s := fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact hU p
  rw [← hs N U hUs c, hUb]
  exact toUnitary_specialUnitaryField b hb hbtr c

/-- **(d) On small plaquettes the special unitary average (0.12) determines the unitary one**:
for all small `r` and `ε` there is `s > 0` such that a special unitary field with plaquettes
within `s` of `1` and special unitary average `exp (i b)` has unitary average `exp (i b)` (the
(0.12) analogue of `exists_torusBlockAverageMap_toUnitaryField_eq`;
`eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap`). -/
theorem eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s > 0,
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _),
          torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U = specialUnitaryField b hb hbtr →
            torusBarycentricBlockAverageMap r ε L N (toUnitaryField U) = unitaryField b hb :=
  (eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq_uniform (ι := ι) (n := n)
    (L := L)).mono fun _ h ↦ h.mono fun _ ⟨s, hs, h⟩ ↦ ⟨s, hs, h N⟩

/-- **The constraint (0.12) is read from the special unitary average**: for all small `r` and
`ε` there is `s > 0` such that near the flat field a traceless Hermitian `Z` whose special unitary
field has plaquettes within `s` of `1` and special unitary average (0.12) `exp (i b)`, `‖b‖ < s`,
has `barycentricCoarseLogC r Z = b` (`eventually_barycentricCoarseLogC_eq_arg_uniform`,
`eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq_uniform`). Uniformly in the
volume: the thresholds of `r` and `ε` and the constants are the same on every torus. -/
theorem eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s > 0, ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
            (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            torusSpecialUnitaryBarycentricBlockAverageMap r ε L N (specialUnitaryField Z hZ htr) =
              specialUnitaryField b hb hbtr → barycentricCoarseLogC L N r Z = b := by
  filter_upwards [eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq_uniform
      (ι := ι) (n := n) (L := L),
    eventually_barycentricCoarseLogC_eq_arg_uniform (A := Matrix n n ℂ) (ι := ι) (L := L)]
    with r hd ha
  filter_upwards [hd, ha] with ε hd ha
  obtain ⟨s₁, hs₁0, hs₁⟩ := hd
  refine ⟨min s₁ π, lt_min hs₁0 Real.pi_pos, ?_⟩
  intro N _
  filter_upwards [ha N] with Z hZa hZ htr hp b hb hbtr hbs hM
  have hU := hs₁ N _ (fun p ↦ (hp p).trans_le (min_le_left _ _)) b hb hbtr hM
  rw [toUnitaryField_specialUnitaryField] at hU
  funext c
  obtain ⟨h1, -⟩ := hZa hZ c
  rw [h1, hU]
  have hbn : ‖(⟨b c, congrFun hb c⟩ : selfAdjoint (Matrix n n ℂ))‖ < π :=
    (norm_le_pi_norm b c).trans_lt (hbs.trans_le (min_le_right _ _))
  exact congrArg Subtype.val (argSelfAdjoint_expUnitary hbn)

/-- **The constraint (0.12) is read from the special unitary average**: for all small `r` and
`ε` there is `s > 0` such that near the flat field a traceless Hermitian `Z` whose special unitary
field has plaquettes within `s` of `1` and special unitary average (0.12) `exp (i b)`, `‖b‖ < s`,
has `barycentricCoarseLogC r Z = b` (`eventually_barycentricCoarseLogC_eq_arg`,
`eventually_exists_torusBarycentricBlockAverageMap_toUnitaryField_eq`). -/
theorem eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s > 0,
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
            (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            torusSpecialUnitaryBarycentricBlockAverageMap r ε L N (specialUnitaryField Z hZ htr) =
              specialUnitaryField b hb hbtr → barycentricCoarseLogC L N r Z = b :=
  (eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq_uniform (ι := ι) (n := n)
    (L := L)).mono fun _ h ↦ h.mono fun _ ⟨s, hs, h⟩ ↦ ⟨s, hs, h N⟩

/-! ### The minimum theorem at (0.12) -/

variable {o : List ι}

/-- **The background field of the constraint (0.12) is the minimiser of the Wilson action among
the competitors of the block average (0.12)** (the instance at
`torusSpecialUnitaryBarycentricBlockAverageMap r ε` of
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_map`; CMP 102 Theorem 1 at the average of
CMP 109 (0.12), one averaging step on the torus, volume-dependent neighbourhoods: NOT the source
statement). For all small tolerances `r`, `ε`, every chart `ψ` of the constraint
`barycentricCoarseLogC r`, every `κ > 0` with `(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`, and
Hermitian traceless coarse data `b` near `0`: `exp (i Z b)` lies among the competitors (block axial
gauge, every plaquette within `κ` of `1`, average (0.12) `exp (i b)`) and is their unique
minimiser. -/
theorem eventually_isMinOn_barycentric (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) → tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      IsSpecialUnitaryBackgroundFieldChart n L N o ψ (barycentricCoarseLogC L N r) →
      ∀ κ : ℝ, 0 < κ → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
        (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1) ∈
              specialUnitaryAxialCompetitors n L N o
                (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N) κ
                (specialUnitaryField _ hb b.2) ∧
          ∀ U ∈ specialUnitaryAxialCompetitors n L N o
              (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N) κ
              (specialUnitaryField _ hb b.2),
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) ∧
            (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
              U = specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1)) := by
  filter_upwards [eventually_barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L)
      (N := N), eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField
      (n := n) (ι := ι) (L := L) (N := N),
    eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq (n := n) (ι := ι) (L := L)
      (N := N),
    eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le (n := n)
      (ι := ι) (L := L) (N := N),
    eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le (n := n)
      (ι := ι) (L := L) (N := N)] with r hG hGs hGt hGM hMG ha hMc
  filter_upwards [hGM, hMG, ha, hMc] with ε hGM hMG ha hMc ψ hψ κ hκ hκε hκL
  exact hψ.eventually_isMinOn_map hG hGs hGt hGM hMG ha ho ho' hκ (hMc κ hκ hκε hκL)

open scoped ComplexOrder in
/-- **The background field of the constraint (0.12) is the minimiser up to gauge** (the instance
at `torusSpecialUnitaryBarycentricBlockAverageMap r ε` of
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`; NOT the source
statement, as `eventually_isMinOn_barycentric`): among all special unitary fields with every
plaquette within `κ` of `1` and average (0.12) `exp (i b)`, `exp (i Z b)` minimises the Wilson
action, and every minimiser is its gauge transform by an `SU(n)`-valued transformation equal to
`1` at the block centres. -/
theorem eventually_isMinOn_gaugeTransform_barycentric (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) → tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      IsSpecialUnitaryBackgroundFieldChart n L N o ψ (barycentricCoarseLogC L N r) →
      ∀ κ : ℝ, 0 < κ → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
        (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
            (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ κ) →
            torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U =
              specialUnitaryField _ hb b.2 →
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) ∧
            (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
              ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
                (∀ z, u (torusBlockCenter L N z) = 1) ∧
                U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) := by
  filter_upwards [eventually_barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N), eventually_barycentricCoarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L)
      (N := N), eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField
      (n := n) (ι := ι) (L := L) (N := N),
    eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq (n := n) (ι := ι) (L := L)
      (N := N),
    eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le (n := n)
      (ι := ι) (L := L) (N := N),
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_of_eq_one (n := n)
      (ι := ι) (L := L) (N := N),
    eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le (n := n)
      (ι := ι) (L := L) (N := N)] with r hG hGs hGt hGM hMG ha hc hMc
  filter_upwards [hGM, hMG, ha, hc, hMc] with ε hGM hMG ha hc hMc ψ hψ κ hκ hκε hκL
  exact hψ.eventually_isMinOn_gaugeTransform_map hG hGs hGt hGM hMG ha hc ho ho' hκ
    (hMc κ hκ hκε hκL)

/-! ### The minimum theorem at [CA]'s extended block average -/

omit [NeZero L] [NeZero N] in
/-- **Fields with small plaquettes lie in every small-field set**: if every plaquette holonomy is
within `κ < ω` of `1` in the operator norm, the field lies in `S_c` at the threshold `ω` for every
coarse bond `c` (`doubleBlockSmallSet`): the normalised Hilbert–Schmidt norm is at most the
operator norm (`Matrix.re_trace_conjTranspose_mul_self_le`). -/
theorem mem_doubleBlockSmallSet_of_norm_le {ω κ : ℝ} (hκω : κ < ω)
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ κ) (c : LatticeLink (ι → ZMod N) ι) :
    U ∈ doubleBlockSmallSet n L N ω c := by
  intro p _
  set g := ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
    Matrix n n ℂ)
  have hT : ((star (g - 1) * (g - 1)).trace).re ≤ Fintype.card n * ‖g - 1‖ ^ 2 :=
    Matrix.re_trace_conjTranspose_mul_self_le (g - 1)
  have hre : (((Fintype.card n : ℂ)⁻¹ * (star (g - 1) * (g - 1)).trace).re) =
      (Fintype.card n : ℝ)⁻¹ * ((star (g - 1) * (g - 1)).trace).re := by
    rw [show ((Fintype.card n : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hle : (Fintype.card n : ℝ)⁻¹ * ((star (g - 1) * (g - 1)).trace).re ≤ ‖g - 1‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
    · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
      positivity
    · have hn0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast hpos
      calc (Fintype.card n : ℝ)⁻¹ * ((star (g - 1) * (g - 1)).trace).re
          ≤ (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * ‖g - 1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ = ‖g - 1‖ ^ 2 := by field_simp
  rw [hre]
  calc Real.sqrt ((Fintype.card n : ℝ)⁻¹ * ((star (g - 1) * (g - 1)).trace).re)
      ≤ Real.sqrt (‖g - 1‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖g - 1‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ κ := hU p
    _ < ω := hκω

omit [NeZero L] [NeZero N] in
/-- **On small plaquettes [CA]'s extended block average is the block average (0.12)**: with every
plaquette within `κ < ω` of `1` every bond takes branch (a)
(`torusSpecialUnitaryExtendedBlockAverageMap_of_mem`, `mem_doubleBlockSmallSet_of_norm_le`). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le {r ε ω κ : ℝ} (hκω : κ < ω)
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ κ) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U =
      torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U :=
  funext fun c ↦
    torusSpecialUnitaryExtendedBlockAverageMap_of_mem (mem_doubleBlockSmallSet_of_norm_le hκω hU c)

omit [NeZero L] [NeZero N] in
/-- **The competitors of [CA]'s extended block average are those of (0.12)** when the competitors'
plaquette bound `κ` is below the threshold `ω`. -/
theorem specialUnitaryAxialCompetitors_extendedBlockAverageMap {r ε ω κ : ℝ} (hκω : κ < ω)
    (o : List ι) (V : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :
    specialUnitaryAxialCompetitors n L N o (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N)
        κ V =
      specialUnitaryAxialCompetitors n L N o
        (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N) κ V := by
  ext U
  simp only [specialUnitaryAxialCompetitors, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
  rw [torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le hκω hU]

/-- **The background field of the constraint (0.12) is the minimiser among the competitors of
[CA]'s extended block average** `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω`
([CA] I:L828–842; its minimal configuration is [CA]'s background configuration, I:L1008–1010).
For every threshold `ω`, all small tolerances `r`, `ε`, every chart `ψ` of the constraint
`barycentricCoarseLogC r`, every `κ` with `0 < κ < ω`, `(d L)² 2 κ < ε` and
`((d + 1) L)² 2 κ < 1 / 2`, and Hermitian traceless coarse data `b` near `0`: `exp (i Z b)` lies
among the competitors of `𝓜` (block axial gauge, every plaquette within `κ` of `1`,
`𝓜 U = exp (i b)`) and is their unique minimiser. On these competitors `𝓜` is (0.12)
(`specialUnitaryAxialCompetitors_extendedBlockAverageMap`), so this is
`eventually_isMinOn_barycentric`. One averaging step on the torus, volume-dependent
neighbourhoods: NOT the source statement. -/
theorem eventually_isMinOn_extendedBlockAverageMap (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ω : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) → tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      IsSpecialUnitaryBackgroundFieldChart n L N o ψ (barycentricCoarseLogC L N r) →
      ∀ κ : ℝ, 0 < κ → κ < ω → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
        (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1) ∈
              specialUnitaryAxialCompetitors n L N o
                (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N) κ
                (specialUnitaryField _ hb b.2) ∧
          ∀ U ∈ specialUnitaryAxialCompetitors n L N o
              (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N) κ
              (specialUnitaryField _ hb b.2),
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) ∧
            (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
              U = specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1)) := by
  filter_upwards [eventually_isMinOn_barycentric (n := n) (L := L) (N := N) ho ho'] with r hr
  filter_upwards [hr] with ε hε ψ hψ κ hκ hκω hκε hκL
  simp only [specialUnitaryAxialCompetitors_extendedBlockAverageMap hκω]
  exact hε ψ hψ κ hκ hκε hκL

open scoped ComplexOrder in
/-- **The background field of the constraint (0.12) is the minimiser up to gauge at [CA]'s
extended block average** (NOT the source statement, as
`eventually_isMinOn_extendedBlockAverageMap`): among all special unitary fields with every
plaquette within `κ < ω` of `1` and `𝓜 U = exp (i b)`, `exp (i Z b)` minimises the Wilson action,
and every minimiser is its gauge transform by an `SU(n)`-valued transformation equal to `1` at
the block centres (`eventually_isMinOn_gaugeTransform_barycentric`,
`torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le`). -/
theorem eventually_isMinOn_gaugeTransform_extendedBlockAverageMap (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (ω : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) → tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      IsSpecialUnitaryBackgroundFieldChart n L N o ψ (barycentricCoarseLogC L N r) →
      ∀ κ : ℝ, 0 < κ → κ < ω → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
        (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
            (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ κ) →
            torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U =
              specialUnitaryField _ hb b.2 →
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) ∧
            (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
              ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
                (∀ z, u (torusBlockCenter L N z) = 1) ∧
                U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                  (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) := by
  filter_upwards [eventually_isMinOn_gaugeTransform_barycentric (n := n) (L := L) (N := N) ho ho']
    with r hr
  filter_upwards [hr] with ε hε ψ hψ κ hκ hκω hκε hκL
  filter_upwards [hε ψ hψ κ hκ hκε hκL] with b hb' hb
  obtain ⟨hZ, h⟩ := hb' hb
  exact ⟨hZ, fun U hUp hUM ↦ h U hUp
    ((torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le hκω hUp).symm.trans hUM)⟩

/-! ### The hypotheses of the minimum theorem at [CA]'s extended block average -/

/-- **The hypotheses of the minimum theorem over `(G, M)` hold at the double-contour average
(0.4)** `torusSpecialUnitaryBlockAverageMap` with the constraint `coarseLogC`, for every
competitor tolerance `κ > 0` with `((d + 1) L)² 2 κ < 1`
(`exists_coarseLogC_eq_of_torusSpecialUnitaryBlockAverageMap_eq`,
`exists_norm_torusBlockAverageMap_sub_torusSpecialUnitaryBlockAverageMap_le`,
`torusSpecialUnitaryBlockAverageMap_gaugeTransform_of_eq_one`,
`continuousOn_torusSpecialUnitaryBlockAverageMap_of_le`); at [CA]'s extended map
`eventually_minimumHypotheses_extendedBlockAverageMap`. -/
theorem minimumHypotheses_torusSpecialUnitaryBlockAverageMap {κ : ℝ} (hκ : 0 < κ)
    (hκL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1) :
      (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N 0 = 0 ∧
        AnalyticAt ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0 ∧
        ∀ h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ,
          HasDerivAt (fun t : ℝ ↦ coarseLogC L N (t • h))
            (linearAverageC L N h) 0) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        coarseLogC L N (fun l ↦ star (Z l)) =
          fun c ↦ star (coarseLogC L N Z c)) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          coarseLogC L N Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
            coarseLogC L N Z = b →
              torusSpecialUnitaryBlockAverageMap L N
                (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr) ∧
      (∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
            (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            torusSpecialUnitaryBlockAverageMap L N (specialUnitaryField Z hZ htr) =
              specialUnitaryField b hb hbtr → coarseLogC L N Z = b) ∧
      (∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
            ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) -
                (torusSpecialUnitaryBlockAverageMap L N U c : Matrix n n ℂ)‖ ≤
              C * δ) ∧
      (∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
          ∀ U, torusSpecialUnitaryBlockAverageMap L N
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            torusSpecialUnitaryBlockAverageMap L N U) ∧
      ContinuousOn (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N)
        {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ κ} :=
  ⟨⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩,
    eventually_coarseLogC_star, eventually_coarseLogC_mem_tracelessFields,
    eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField,
    exists_coarseLogC_eq_of_torusSpecialUnitaryBlockAverageMap_eq,
    exists_norm_torusBlockAverageMap_sub_torusSpecialUnitaryBlockAverageMap_le,
    fun _ hu U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform_of_eq_one hu U,
    continuousOn_torusSpecialUnitaryBlockAverageMap_of_le hκ hκL⟩

/-- **The hypotheses of the minimum theorem over `(G, M)` hold at [CA]'s extended block average**
`𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω` with the constraint
`G = barycentricCoarseLogC r` ([CA] I:L828–842): for all small tolerances `r`, `ε` of the inner
mean (0.10), the same for every threshold `ω` and on every torus `(ℤ/LN)^ι` (the thresholds of
the (0.12) lemmas depend on `d`, `L`, `n` only), and every competitor tolerance `κ` with
`0 < κ < ω`,
`(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`, the hypotheses `hG`, `hGs`, `hGt` of the
constraint (0.12) (`eventually_barycentricCoarseLogC_uniform`,
`eventually_barycentricCoarseLogC_star_uniform`,
`eventually_barycentricCoarseLogC_mem_tracelessFields_uniform`) and the hypotheses `hGM`, `hMG`,
`ha`,
`hc`, `hMc` of `IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map` at
`𝓜`: on the fields with every plaquette within `κ' < ω` of `1` (near the flat field
`eventually_specialUnitaryField_mem_doubleBlockSmallSet`) `𝓜` is (0.12)
(`torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le`), and `𝓜` is gauge covariant
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform`). -/
theorem eventually_minimumHypotheses_extendedBlockAverageMap :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ →
      κ < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      (barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r 0 = 0 ∧
        AnalyticAt ℂ (barycentricCoarseLogC (A := Matrix n n ℂ) (ι := ι) L N r) 0 ∧
        ∀ h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ,
          HasDerivAt (fun t : ℝ ↦ barycentricCoarseLogC L N r (t • h))
            (linearAverageC L N h) 0) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        barycentricCoarseLogC L N r (fun l ↦ star (Z l)) =
          fun c ↦ star (barycentricCoarseLogC L N r Z c)) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          barycentricCoarseLogC L N r Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)) ∧
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
            barycentricCoarseLogC L N r Z = b →
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
                (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr) ∧
      (∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
            (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N (specialUnitaryField Z hZ htr) =
              specialUnitaryField b hb hbtr → barycentricCoarseLogC L N r Z = b) ∧
      (∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
            ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) -
                (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c : Matrix n n ℂ)‖ ≤
              C * δ) ∧
      (∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
          ∀ U, torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U) ∧
      ContinuousOn (torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L N)
        {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ κ} := by
  filter_upwards [eventually_barycentricCoarseLogC_uniform (A := Matrix n n ℂ) (ι := ι) (L := L),
    eventually_barycentricCoarseLogC_star_uniform (A := Matrix n n ℂ) (ι := ι) (L := L),
    eventually_barycentricCoarseLogC_mem_tracelessFields_uniform (n := n) (ι := ι) (L := L),
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform
      (n := n) (ι := ι) (L := L),
    eventually_exists_barycentricCoarseLogC_eq_of_averageMap_eq_uniform (n := n) (ι := ι)
      (L := L),
    eventually_exists_norm_sub_torusSpecialUnitaryBarycentricBlockAverageMap_le_uniform (n := n)
      (ι := ι) (L := L),
    eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform (ι := ι)
      (n := n) (L := L),
    eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_of_le_uniform (n := n)
      (ι := ι) (L := L)] with r hG hGs hGt hGM hMG ha hc hMc
  filter_upwards [hGM, hMG, ha, hc, hMc] with ε hGM hMG ha hc hMc ω N _ κ hκ hκω hκε hκL
  have hω : 0 < ω := hκ.trans hκω
  refine ⟨hG N, hGs N, hGt N, ?_, ?_, ?_, fun u hu U ↦ ?_, ?_⟩
  · filter_upwards [hGM N, eventually_specialUnitaryField_mem_doubleBlockSmallSet (n := n)
      (ι := ι) (L := L) (N := N) hω] with Z hZM hZS hZ htr b hb hbtr hZb
    rw [← hZM hZ htr b hb hbtr hZb]
    exact funext fun c ↦ torusSpecialUnitaryExtendedBlockAverageMap_of_mem (hZS hZ htr c)
  · obtain ⟨s, hs, hsZ⟩ := hMG
    refine ⟨min s (ω / 2), lt_min hs (half_pos hω), ?_⟩
    filter_upwards [hsZ N] with Z hZ hZs htr hp b hb hbtr hbs hM
    have hp' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZs htr) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ω / 2 :=
      fun p ↦ ((hp p).trans_le (min_le_right _ _)).le
    rw [torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le (half_lt_self hω) hp'] at hM
    exact hZ hZs htr (fun p ↦ (hp p).trans_le (min_le_left _ _)) b hb hbtr
      (hbs.trans_le (min_le_left _ _)) hM
  · obtain ⟨C, hC, s, hs, hδ⟩ := ha
    refine ⟨C, hC, min s ω, lt_min hs hω, fun δ hδ0 hδs U hU c ↦ ?_⟩
    rw [torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le
      (hδs.trans_le (min_le_right _ _)) hU]
    exact hδ N δ hδ0 (hδs.trans_le (min_le_left _ _)) U hU c
  · rw [hc ω N u U]
    funext c
    simp [gaugeTransform_apply, hu]
  · exact (hMc N κ hκ hκε hκL).congr fun U hU ↦
      torusSpecialUnitaryExtendedBlockAverageMap_eq_of_norm_le hκω hU

/-- **The selected background of the constraint (0.12) is the minimiser up to gauge at [CA]'s
extended block average** `𝓜` (the instance at `𝓜` and `G = barycentricCoarseLogC r` of
`LargeField.eventually_selectedBackground_isMin`,
`eventually_minimumHypotheses_extendedBlockAverageMap`; CMP 102 Theorem 1 at [CA]'s average,
one averaging step on the torus, tolerances uniform in the volume, volume-dependent neighbourhoods:
NOT the source statement). For all small tolerances `r`, `ε`, every threshold `ω`, every torus
`(ℤ/LN)^ι` and every competitor tolerance `κ` with `0 < κ < ω`, `(d L)² 2 κ < ε` and
`((d + 1) L)² 2 κ < 1 / 2`: for `X` near `0`,
`𝓜` of the selected background is `exp (i X)`, and among the special unitary fields with every
plaquette within `κ` of `1` and `𝓜 U = exp (i X)` it minimises the Wilson action, every minimiser
being its gauge transform by a transformation equal to `1` at the block centres. -/
theorem eventually_selectedBackground_isMin_extendedBlockAverageMap (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ →
      κ < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
      ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
            (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X) =
          (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) ∧
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ κ) →
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U =
            (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) →
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) =
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) →
            ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
              (∀ z, u (torusBlockCenter L N z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := ι) (n := n)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω N _ κ hκ hκω hκε hκL
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω N κ hκ hκω hκε hκL
  exact LargeField.eventually_selectedBackground_isMin ho ho' hG hGs hGt hGM hMG ha hc hκ hMc

/-- **The minimum property at [CA]'s tolerance-free averaging map, in [CA]'s order of choice**
([CA] I:L808–842: the threshold `ω_M(L)` is fixed once and `𝓜` is one map of it). There is a
map `𝓜` of the threshold alone (`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`) such
that for all small chart radii `r` and then all small thresholds `ω`, on every torus `(ℤ/LN)^ι`
and for every competitor tolerance `κ` with `0 < κ < ω`, `(d L)² 2 κ < κ_L ω` and
`((d + 1) L)² 2 κ < 1 / 2`, where `κ_L ω = ((2 d L)² √n + 1) ω` is the contour tolerance set by
the threshold (`eventually_isBarycentricThreshold_mul`): for `X` near `0`, `𝓜 ω` of the selected
background of the constraint (0.12) `barycentricCoarseLogC r` is `exp (i X)`, and among the
special unitary fields with every plaquette within `κ` of `1` and `𝓜 ω U = exp (i X)` it
minimises the Wilson action, every minimiser being its gauge transform by a transformation equal
to `1` at the block centres (`eventually_selectedBackground_isMin_extendedBlockAverageMap` at the
pair `(r, κ_L ω)`, uniform in `ω`). The chart radius `r` is formalization data absent from the
source; one averaging step, volume-dependent neighbourhoods: NOT the source statement. -/
theorem exists_selectedBackground_isMin_extendedBlockAverageMap (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ 𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ →
        κ < ω → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) <
          (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω →
        (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * κ) < 1 / 2 →
        ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
          𝓜 ω N (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X) =
            (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) ∧
          ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
            (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ κ) →
            𝓜 ω N U = (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) →
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) ≤
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) ∧
            (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField U) =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
                Finset.univ (toUnitaryField
                  (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) →
              ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
                (∀ z, u (torusBlockCenter L N z) = 1) ∧
                U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                  (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) := by
  obtain ⟨𝓜, G, hG, -, hGeq⟩ := exists_eq_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)
  refine ⟨𝓜, ?_⟩
  have hκ : 0 < ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1 := by positivity
  have hmap : Tendsto
      (fun ω : ℝ ↦ (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω)
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_const_mul
        (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1)).tendsto
          (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with ω hω using mul_pos hκ hω⟩
  filter_upwards [Filter.mem_curry_iff.1 hG,
    eventually_selectedBackground_isMin_extendedBlockAverageMap (ι := ι) (n := n) (L := L) ho ho',
    eventually_isBarycentricThreshold_mul (ι := ι) (n := n) (L := L)] with r hrG hrmin hrth
  filter_upwards [hmap.eventually (hrG.and hrmin), hrth] with ω hω hωth N _ κ hκ0 hκω hκε hκL
  have e : torusSpecialUnitaryExtendedBlockAverageMap r
      ((((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω) ω L N = 𝓜 ω N :=
    hGeq _ hω.1 ω hωth N
  rw [← e]
  exact hω.2 ω N κ hκ0 hκω hκε hκL

end SpecialUnitary

end LatticeGauge
