/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Potential.GibbsTransformation
public import GibbsMeasure.Specification.DobrushinDerivatives

/-!
# The infinite-volume Wilson Gibbs measure at strong coupling

On the links of a lattice `X` with unit steps `e : ι → X` — the infinite lattice `ℤᵈ`,
`e = Pi.single · 1`, being the case of interest — let `γ` be the Gibbsian specification of the
plaquette potential of a plaquette energy `f` oscillating by at most `D`, over a single-link
probability prior `μ`, at coupling `β` with `c = 3 (d − 1) D |β| < 1`, `d = |ι|`; for Wilson's
energy `n − re tr ρ` this is `c = 6 n (d − 1) |β| < 1`. Then `γ` satisfies Dobrushin's condition
(`isDobrushin_plaquettePotential`), and Georgii's Chapter 8 gives:

* **Uniqueness and existence** (Georgii, Theorem (8.7)): `γ` has at most one Gibbs measure
  (`subsingleton_GP_plaquettePotential`), and exactly one when `G` is standard Borel
  (`existsUnique_mem_GP_plaquettePotential`, `existsUnique_mem_GP_wilsonPotential`), with no
  compactness of `G` and no invariance of `μ`.
* **Invariance** (Georgii (5.10), (5.11)): every transformation of the gauge fields that is a
  symmetry of the potential and preserves `μ` link by link preserves the Gibbs measure
  (`measurePreserving_of_mem_GP_plaquettePotential`). By `LatticeGauge.WilsonSymmetry` the Wilson
  Gibbs measure is therefore invariant under the lattice translations for every prior
  (`measurePreserving_translation_of_mem_GP_wilsonPotential`), under every cubical bijection of
  the lattice — on `ℤⁱ` the hypercubic group with the translations,
  `measurePreserving_signedPerm_of_mem_GP_wilsonPotential` — for a prior invariant under inversion
  (`measurePreserving_cubicalTransformation_of_mem_GP_wilsonPotential`), and under the gauge
  transformations for a left and right invariant prior
  (`measurePreserving_gaugeTransformation_of_mem_GP_wilsonPotential`); the Haar probability of a
  compact group is both.
* **Exponential clustering** (Georgii, Proposition (8.34), with the decay of the Neumann series
  in the plaquette-graph distance, `Dobrushin.ofReal_abs_covariance_le_tsum_pow_of_le_edist`):
  for observables `F₁`, `F₂` measurable, depending only on the finite sets of links `A`, `B` and
  oscillating by at most `D₁`, `D₂`,
  `|⟨F₁ F₂⟩ − ⟨F₁⟩⟨F₂⟩| ≤ D₁ D₂ / (4 (1 − c)) · ∑_{x ∈ A, y ∈ B} c ^ k(x, y)` for every distance
  `k` below the distance of the plaquette graph of the links
  (`abs_covariance_le_of_mem_GP_plaquettePotential`): the graph distance itself
  (`abs_covariance_le_of_mem_GP_wilsonPotential`) and, on `ℤⁱ`, the coordinate distance
  `max_κ |x_κ − y_κ|` of the base sites (`abs_covariance_le_pow_sup_of_mem_GP_wilsonPotential`).

This is clustering of the *lattice* theory at fixed strong coupling: the decay rate `−log c` is
measured in lattice units, and the bound says nothing about a continuum limit. It is not a mass
gap of a continuum Yang–Mills theory.
-/

@[expose] public section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix
open scoped ENNReal

noncomputable section

namespace LatticeGauge

variable {X ι G : Type*} [LinearOrder ι] [Fintype ι] [Group G] [MeasurableSpace G] (e : ι → X)
  (μ : Measure G) [IsProbabilityMeasure μ]

/-! ### Uniqueness, existence and invariance -/

section Uniqueness

variable [AddGroup X] [DecidableEq X] [Countable X] {f : G → ℝ}
  [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)] {D : ℝ}
  (hD : ∀ g h, |f g - f h| ≤ D) {β : ℝ} (hβ : 3 * (Fintype.card ι - 1 : ℕ) * D * |β| < 1)

include hD hβ

/-- **Georgii, Theorem (8.7), uniqueness, for the plaquette potential**: at strong coupling,
`3 (|ι| − 1) D |β| < 1`, the plaquette specification has at most one Gibbs measure. -/
theorem subsingleton_GP_plaquettePotential :
    (GP (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β)).Subsingleton :=
  Dobrushin.subsingleton_GP_of_isDobrushin
    (isQuasilocal_gibbsSpecificationOfAbsolutelySummable μ β)
    (isDobrushin_plaquettePotential e μ hD hβ)

/-- **Georgii, Theorem (8.7), for the plaquette potential**: at strong coupling,
`3 (|ι| − 1) D |β| < 1`, over a standard Borel gauge group the plaquette specification has exactly
one Gibbs measure. -/
theorem existsUnique_mem_GP_plaquettePotential [StandardBorelSpace G] :
    ∃! ν : ProbabilityMeasure (LatticeLink X ι → G),
      ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) :=
  Dobrushin.existsUnique_mem_GP_gibbsSpecification μ β (isDobrushin_plaquettePotential e μ hD hβ)

/-- **Georgii (5.10), (5.11) for the plaquette potential**: at strong coupling a transformation
of the gauge fields that is a symmetry of the plaquette potential and preserves the prior on every
link preserves the Gibbs measure. -/
theorem measurePreserving_of_mem_GP_plaquettePotential
    {τ : Transformation (LatticeLink X ι) G} (hτμ : ∀ l, MeasurePreserving (τ.spin l) μ μ)
    (hτ : Potential.map τ (plaquettePotential e f) = plaquettePotential e f)
    {ν : ProbabilityMeasure (LatticeLink X ι → G)}
    (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β)) :
    MeasurePreserving τ.toFun ν ν := by
  have h := (isInvariant_gibbsSpecification τ _ μ β hτμ hτ).map_mem_GP hν
  exact ⟨τ.measurable_toFun, congrArg ProbabilityMeasure.toMeasure
    (subsingleton_GP_plaquettePotential e μ hD hβ h hν)⟩

end Uniqueness

/-! ### Exponential clustering -/

section Clustering

variable [AddGroup X] [DecidableEq X] [Countable X] {f : G → ℝ}
  [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)] {D : ℝ}
  {β : ℝ}

/-- **Exponential clustering of the plaquette Gibbs measure at strong coupling** (Georgii,
Proposition (8.34)). Let `c = 3 (|ι| − 1) D |β| < 1` for a plaquette energy oscillating by at most
`D`, and let `k` be any distance of links below the (extended) distance of the plaquette graph. If
`F₁`, `F₂` are measurable, depend only on the links in `A`, `B` and oscillate by at most `D₁`,
`D₂`, then under the Gibbs measure

`|⟨F₁ F₂⟩ − ⟨F₁⟩⟨F₂⟩| ≤ D₁ D₂ / (4 (1 − c)) · ∑_{x ∈ A} ∑_{y ∈ B} c ^ k(x, y)`.

For `k` the plaquette-graph distance this is `abs_covariance_le_of_mem_GP_wilsonPotential`; for
the coordinate distance of the base sites on `ℤⁱ`,
`abs_covariance_le_pow_sup_of_mem_GP_wilsonPotential`. This is lattice clustering at fixed
coupling, not a continuum mass gap. -/
theorem abs_covariance_le_of_mem_GP_plaquettePotential (hD : ∀ g h, |f g - f h| ≤ D)
    (hβ : 3 * (Fintype.card ι - 1 : ℕ) * D * |β| < 1) {ν : ProbabilityMeasure (LatticeLink X ι → G)}
    (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β))
    {k : LatticeLink X ι → LatticeLink X ι → ℕ}
    (hk : ∀ x y, (k x y : ℕ∞) ≤ (plaquetteGraph e).edist x y)
    {F₁ F₂ : (LatticeLink X ι → G) → ℝ} {A B : Finset (LatticeLink X ι)} {D₁ D₂ : ℝ}
    (hF₁ : Measurable F₁) (hF₁A : DependsOn F₁ (A : Set (LatticeLink X ι)))
    (hD₁ : ∀ U V, |F₁ U - F₁ V| ≤ D₁) (hF₂ : Measurable F₂)
    (hF₂B : DependsOn F₂ (B : Set (LatticeLink X ι))) (hD₂ : ∀ U V, |F₂ U - F₂ V| ≤ D₂) :
    |∫ U, F₁ U * F₂ U ∂(ν : Measure (LatticeLink X ι → G))
        - (∫ U, F₁ U ∂(ν : Measure (LatticeLink X ι → G)))
          * ∫ U, F₂ U ∂(ν : Measure (LatticeLink X ι → G))|
      ≤ D₁ * D₂ / (4 * (1 - 3 * (Fintype.card ι - 1 : ℕ) * D * |β|)) *
          ∑ x ∈ A, ∑ y ∈ B,
            (3 * (Fintype.card ι - 1 : ℕ) * D * |β|) ^ k x y := by
  classical
  set c : ℝ := 3 * (Fintype.card ι - 1 : ℕ) * D * |β| with hc
  set γ := gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β
  have hc0 : 0 ≤ c := by
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1 1)
    positivity
  have hD₁0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 1 1)
  have hD₂0 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 1 1)
  have hcβ := tsum_interdep_plaquettePotential_le e μ hD β
  have hdob := isDobrushin_plaquettePotential e μ hD hβ
  clear_value c
  have hbind : ∀ i, (ν : Measure (LatticeLink X ι → G)).bind (γ {i}) = ν := fun i ↦
    (Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob (γ := γ)
      (μ := (ν : Measure (LatticeLink X ι → G)))).1 hν {i}
  -- the observables as bounded local functions
  have hbdd : ∀ {F : (LatticeLink X ι → G) → ℝ} {D' : ℝ}, (∀ U V, |F U - F V| ≤ D') →
      Memℓp F ⊤ := fun {F D'} hD' ↦ memℓp_infty ⟨D' + |F 1|, by
    rintro _ ⟨U, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F U) (F 1), hD' U 1]⟩
  have hql : ∀ {F : (LatticeLink X ι → G) → ℝ} {Λ : Finset (LatticeLink X ι)}
      (_ : Measurable F) (_ : DependsOn F (Λ : Set (LatticeLink X ι))) (hm : Memℓp F ⊤),
      (⟨F, hm⟩ : lp (fun _ : LatticeLink X ι → G ↦ ℝ) ⊤) ∈ quasilocalFunctions _ _ :=
    fun {_ Λ} hF hFΛ _ ↦ localFunctions_le_quasilocalFunctions
      (mem_localFunctions.2 ⟨Λ, mem_localFunctionsOn.2 (hF.cylinderEvents_of_dependsOn hFΛ)⟩)
  have key := Dobrushin.ofReal_abs_covariance_le_tsum_pow_of_le_edist
    (μ := (ν : Measure (LatticeLink X ι → G)))
    (isQuasilocal_gibbsSpecificationOfAbsolutelySummable μ β)
    hdob hbind (fun _ _ ↦ le_rfl) (by simpa only [← hc] using hcβ) (plaquetteGraph e)
    (fun _ _ hij hadj ↦ interdep_plaquettePotential_eq_zero_of_not_adj e μ β hij hadj) hk
    (hql hF₁ hF₁A (hbdd hD₁)) (hql hF₂ hF₂B (hbdd hD₂))
  -- the single-link oscillations live on `A` and `B`
  have hosc : ∀ {F : (LatticeLink X ι → G) → ℝ} {D' : ℝ} {Λ : Finset (LatticeLink X ι)},
      DependsOn F (Λ : Set (LatticeLink X ι)) → (∀ U V, |F U - F V| ≤ D') → ∀ i,
        Dobrushin.oscAt F i ≤ if i ∈ Λ then ENNReal.ofReal D' else 0 := by
    intro F D' Λ hΛ hD' i
    split_ifs with hi
    · exact Dobrushin.oscAt_le_osc.trans
        (Dobrushin.osc_le fun U V ↦ ENNReal.ofReal_le_ofReal (hD' U V))
    · exact (Dobrushin.oscAt_eq_zero_of_dependsOn hΛ (by simpa using hi)).le
  have hterm : ∀ i j, Dobrushin.oscAt F₁ i
        * ENNReal.ofReal c ^ k i j * Dobrushin.oscAt F₂ j
      ≤ if i ∈ A then (if j ∈ B then
          ENNReal.ofReal (D₁ * c ^ k i j * D₂) else 0) else 0 := by
    intro i j
    have h1 := hosc hF₁A hD₁ i
    have h2 := hosc hF₂B hD₂ j
    split_ifs at h1 h2 ⊢ with hi hj hj
    · rw [ENNReal.ofReal_mul (mul_nonneg hD₁0 (pow_nonneg hc0 _)), ENNReal.ofReal_mul hD₁0,
        ENNReal.ofReal_pow hc0]
      exact mul_le_mul' (mul_le_mul' h1 le_rfl) h2
    · rw [nonpos_iff_eq_zero.1 h2, mul_zero]
    · rw [nonpos_iff_eq_zero.1 h1, zero_mul, zero_mul]
    · rw [nonpos_iff_eq_zero.1 h1, zero_mul, zero_mul]
  have hnum : ∑' i, ∑' j, Dobrushin.oscAt F₁ i
        * ENNReal.ofReal c ^ k i j * Dobrushin.oscAt F₂ j
      ≤ ENNReal.ofReal (∑ x ∈ A, ∑ y ∈ B, D₁ * c ^ k x y * D₂) := by
    calc _ ≤ ∑' i, ∑' j, (if i ∈ A then (if j ∈ B then
              ENNReal.ofReal (D₁ * c ^ k i j * D₂) else 0) else 0) :=
          ENNReal.tsum_le_tsum fun i ↦ ENNReal.tsum_le_tsum fun j ↦ hterm i j
      _ = ∑ x ∈ A, ∑ y ∈ B, ENNReal.ofReal (D₁ * c ^ k x y * D₂) := by
          rw [tsum_eq_sum (s := A) fun i hi ↦ by simp [hi]]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [tsum_eq_sum (s := B) fun j hj ↦ by simp [hi, hj]]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [hi, hj]
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
          exact Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            by positivity).symm
  have hden : 4 * (1 - ENNReal.ofReal c) = ENNReal.ofReal (4 * (1 - c)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_sub _ hc0,
      ENNReal.ofReal_one]
  have hpos : 0 < 4 * (1 - c) := by linarith
  have hR : ENNReal.ofReal |∫ U, F₁ U * F₂ U ∂(ν : Measure (LatticeLink X ι → G))
        - (∫ U, F₁ U ∂(ν : Measure (LatticeLink X ι → G)))
          * ∫ U, F₂ U ∂(ν : Measure (LatticeLink X ι → G))|
      ≤ ENNReal.ofReal ((∑ x ∈ A, ∑ y ∈ B, D₁ * c ^ k x y * D₂)
          / (4 * (1 - c))) := by
    refine key.trans ?_
    rw [hden, ENNReal.ofReal_div_of_pos hpos]
    gcongr
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hR).trans_eq ?_
  simp only [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Clustering

/-! ### Wilson's action -/

section Wilson

variable [AddGroup X] [DecidableEq X] [Countable X] {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
  [DecidableEq n] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ρ : G →ₜ* unitaryGroup n 𝕜) {β : ℝ}

/-- **The infinite-volume Wilson Gibbs measure at strong coupling exists and is unique**: in
`d = |ι|` dimensions, for `6 n (d − 1) |β| < 1`, a standard Borel gauge group `G`, a continuous
unitary representation `ρ` of dimension `n` and any probability prior `μ`, the Wilson
specification on the links of `X` (on `ℤᵈ`: the infinite lattice) has exactly one Gibbs
measure. -/
theorem existsUnique_mem_GP_wilsonPotential [StandardBorelSpace G]
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1) :
    ∃! ν : ProbabilityMeasure (LatticeLink X ι → G),
      ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β) :=
  existsUnique_mem_GP_plaquettePotential e μ (abs_wilsonEnergy_sub_le ρ) (by linarith)

/-- At strong coupling the Wilson specification has at most one Gibbs measure, over any gauge
group. -/
theorem subsingleton_GP_wilsonPotential
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1) :
    (GP (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β)).Subsingleton :=
  subsingleton_GP_plaquettePotential e μ (abs_wilsonEnergy_sub_le ρ) (by linarith)

/-- **Exponential clustering of the infinite-volume Wilson measure at strong coupling.** With
`c = 6 n (d − 1) |β| < 1`, for observables `F₁`, `F₂` measurable, depending only on the links in
`A`, `B` and oscillating by at most `D₁`, `D₂`,

`|⟨F₁ F₂⟩ − ⟨F₁⟩⟨F₂⟩| ≤ D₁ D₂ / (4 (1 − c)) · ∑_{x ∈ A} ∑_{y ∈ B} c ^ d(x, y)`,

`d` the plaquette-graph distance of the links. This is the infinite-volume form of the
finite-volume strong-coupling estimate; it is clustering of the lattice theory at fixed coupling
in lattice units, not a continuum mass gap. -/
theorem abs_covariance_le_of_mem_GP_wilsonPotential
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1)
    {ν : ProbabilityMeasure (LatticeLink X ι → G)}
    (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β))
    {F₁ F₂ : (LatticeLink X ι → G) → ℝ} {A B : Finset (LatticeLink X ι)} {D₁ D₂ : ℝ}
    (hF₁ : Measurable F₁) (hF₁A : DependsOn F₁ (A : Set (LatticeLink X ι)))
    (hD₁ : ∀ U V, |F₁ U - F₁ V| ≤ D₁) (hF₂ : Measurable F₂)
    (hF₂B : DependsOn F₂ (B : Set (LatticeLink X ι))) (hD₂ : ∀ U V, |F₂ U - F₂ V| ≤ D₂) :
    |∫ U, F₁ U * F₂ U ∂(ν : Measure (LatticeLink X ι → G))
        - (∫ U, F₁ U ∂(ν : Measure (LatticeLink X ι → G)))
          * ∫ U, F₂ U ∂(ν : Measure (LatticeLink X ι → G))|
      ≤ D₁ * D₂ / (4 * (1 - 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β|)) *
          ∑ x ∈ A, ∑ y ∈ B,
            (6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β|) ^
              (plaquetteGraph e).dist x y := by
  have hc : 3 * (Fintype.card ι - 1 : ℕ) * (2 * Fintype.card n) * |β|
      = 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| := by ring
  have h := abs_covariance_le_of_mem_GP_plaquettePotential e μ (abs_wilsonEnergy_sub_le ρ)
    (by linarith) hν (fun _ _ ↦ SimpleGraph.natCast_dist_le_edist) hF₁ hF₁A hD₁ hF₂ hF₂B hD₂
  rwa [hc] at h

end Wilson

/-- **Exponential clustering in space of the infinite-volume Wilson measure on `ℤⁱ` at strong
coupling.** With `c = 6 n (d − 1) |β| < 1`, `d = |ι|`, for observables `F₁`, `F₂` measurable,
depending only on the links in `A`, `B` and oscillating by at most `D₁`, `D₂`,

`|⟨F₁ F₂⟩ − ⟨F₁⟩⟨F₂⟩| ≤ D₁ D₂ / (4 (1 − c)) · ∑_{x ∈ A} ∑_{y ∈ B} c ^ ‖x − y‖_∞`,

`‖x − y‖_∞ = max_κ |x_κ − y_κ|` the distance of the base sites of the links: the plaquette graph
moves a base site by at most one in each coordinate (`sup_natAbs_site_sub_le_edist`). The rate
`−log c` is in lattice units at fixed strong coupling: this is clustering of the lattice theory,
not a continuum mass gap. -/
theorem abs_covariance_le_pow_sup_of_mem_GP_wilsonPotential {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (ρ : G →ₜ* unitaryGroup n 𝕜) {β : ℝ}
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1)
    {ν : ProbabilityMeasure (LatticeLink (ι → ℤ) ι → G)}
    (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : ι ↦ Pi.single i (1 : ℤ)) ρ) μ β))
    {F₁ F₂ : (LatticeLink (ι → ℤ) ι → G) → ℝ} {A B : Finset (LatticeLink (ι → ℤ) ι)}
    {D₁ D₂ : ℝ} (hF₁ : Measurable F₁) (hF₁A : DependsOn F₁ (A : Set (LatticeLink (ι → ℤ) ι)))
    (hD₁ : ∀ U V, |F₁ U - F₁ V| ≤ D₁) (hF₂ : Measurable F₂)
    (hF₂B : DependsOn F₂ (B : Set (LatticeLink (ι → ℤ) ι))) (hD₂ : ∀ U V, |F₂ U - F₂ V| ≤ D₂) :
    |∫ U, F₁ U * F₂ U ∂(ν : Measure (LatticeLink (ι → ℤ) ι → G))
        - (∫ U, F₁ U ∂(ν : Measure (LatticeLink (ι → ℤ) ι → G)))
          * ∫ U, F₂ U ∂(ν : Measure (LatticeLink (ι → ℤ) ι → G))|
      ≤ D₁ * D₂ / (4 * (1 - 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β|)) *
          ∑ x ∈ A, ∑ y ∈ B, (6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β|) ^
            (Finset.univ.sup fun κ ↦ (x.site κ - y.site κ).natAbs) := by
  have hc : 3 * (Fintype.card ι - 1 : ℕ) * (2 * Fintype.card n) * |β|
      = 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| := by ring
  have h := abs_covariance_le_of_mem_GP_plaquettePotential (fun i : ι ↦ Pi.single i (1 : ℤ)) μ
    (abs_wilsonEnergy_sub_le ρ) (by linarith) hν sup_natAbs_site_sub_le_edist hF₁ hF₁A hD₁ hF₂
    hF₂B hD₂
  rwa [hc] at h

/-! ### Invariance under the lattice symmetries and the gauge transformations -/

section Invariance

variable [AddCommGroup X] [DecidableEq X] [Countable X] {f : G → ℝ}
  [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)] {D : ℝ}
  (hD : ∀ g h, |f g - f h| ≤ D) {β : ℝ} (hβ : 3 * (Fintype.card ι - 1 : ℕ) * D * |β| < 1)
  {ν : ProbabilityMeasure (LatticeLink X ι → G)}
  (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β))

include hD hβ hν

/-- **Translation invariance**: at strong coupling every lattice translation preserves the Gibbs
measure of the plaquette potential, for every plaquette energy and every prior. -/
theorem measurePreserving_translation_of_mem_GP_plaquettePotential [MeasurableInv G] (a : X) :
    MeasurePreserving (cubicalTransformation (G := G) e (Equiv.addRight a) 1 1).toFun ν ν :=
  measurePreserving_of_mem_GP_plaquettePotential e μ hD hβ
    (measurePreserving_translation_spin e a μ) (map_translation_plaquettePotential e f a) hν

/-- **Invariance under the lattice isometries**: at strong coupling every cubical bijection of
the lattice (on `ℤⁱ`: every `x ↦ r x + a`, `r` a signed permutation of the axes) preserves the Gibbs
measure, for a plaquette energy which is a class function invariant under inversion and a prior
invariant under inversion. -/
theorem measurePreserving_cubicalTransformation_of_mem_GP_plaquettePotential [MeasurableInv G]
    [μ.IsInvInvariant] {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i))
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g) :
    MeasurePreserving (cubicalTransformation (G := G) e φ σ s).toFun ν ν :=
  measurePreserving_of_mem_GP_plaquettePotential e μ hD hβ
    (measurePreserving_cubicalTransformation_spin e φ σ s μ)
    (map_cubicalTransformation_plaquettePotential hφ hconj hinv) hν

/-- **Gauge invariance**: at strong coupling every gauge transformation preserves the Gibbs
measure, for a plaquette energy which is a class function and a prior which is left and right
invariant, such as the Haar probability of a compact group. -/
theorem measurePreserving_gaugeTransformation_of_mem_GP_plaquettePotential [MeasurableMul G]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hconj : ∀ c g, f (c * g * c⁻¹) = f g)
    (g : X → G) :
    MeasurePreserving (gaugeTransformation LatticeLink.site (LatticeLink.target e) g).toFun ν ν :=
  measurePreserving_of_mem_GP_plaquettePotential e μ hD hβ
    (measurePreserving_gaugeTransformation_spin LatticeLink.site (LatticeLink.target e) μ g)
    (map_gaugeTransformation_plaquettePotential e hconj g) hν

end Invariance

section WilsonInvariance

variable [AddCommGroup X] [DecidableEq X] [Countable X] {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
  [DecidableEq n] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] (ρ : G →ₜ* unitaryGroup n 𝕜) {β : ℝ}
  (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1)
  {ν : ProbabilityMeasure (LatticeLink X ι → G)}
  (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β))

include hβ hν

/-- **The infinite-volume Wilson measure at strong coupling is translation invariant**, for every
prior. -/
theorem measurePreserving_translation_of_mem_GP_wilsonPotential (a : X) :
    MeasurePreserving (cubicalTransformation (G := G) e (Equiv.addRight a) 1 1).toFun ν ν :=
  measurePreserving_translation_of_mem_GP_plaquettePotential e μ (abs_wilsonEnergy_sub_le ρ)
    (by linarith) hν a

/-- **The infinite-volume Wilson measure at strong coupling is invariant under the lattice
isometries** (on `ℤⁱ`, the hypercubic group with the translations), for a prior invariant under
inversion. -/
theorem measurePreserving_cubicalTransformation_of_mem_GP_wilsonPotential [μ.IsInvInvariant]
    {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) :
    MeasurePreserving (cubicalTransformation (G := G) e φ σ s).toFun ν ν :=
  measurePreserving_cubicalTransformation_of_mem_GP_plaquettePotential e μ
    (abs_wilsonEnergy_sub_le ρ) (by linarith) hν hφ (wilsonEnergy_mul_mul_inv ρ)
    (wilsonEnergy_inv ρ)

/-- **The infinite-volume Wilson measure at strong coupling is gauge invariant**, for a prior
which is left and right invariant (the Haar probability of a compact group:
`MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace`). -/
theorem measurePreserving_gaugeTransformation_of_mem_GP_wilsonPotential [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (g : X → G) :
    MeasurePreserving (gaugeTransformation LatticeLink.site (LatticeLink.target e) g).toFun ν ν :=
  measurePreserving_gaugeTransformation_of_mem_GP_plaquettePotential e μ
    (abs_wilsonEnergy_sub_le ρ) (by linarith) hν (wilsonEnergy_mul_mul_inv ρ) g

end WilsonInvariance

/-- **Hypercubic invariance on `ℤⁱ`**: at strong coupling the infinite-volume Wilson measure on the
links of `ℤⁱ` is preserved by every lattice isometry `x ↦ r x + a`, `r` a signed permutation of
the axes, for a prior invariant under inversion. -/
theorem measurePreserving_signedPerm_of_mem_GP_wilsonPotential {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] [μ.IsInvInvariant] (ρ : G →ₜ* unitaryGroup n 𝕜) {β : ℝ}
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1)
    {ν : ProbabilityMeasure (LatticeLink (ι → ℤ) ι → G)}
    (hν : ν ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : ι ↦ Pi.single i (1 : ℤ)) ρ) μ β))
    (σ : Equiv.Perm ι) (s : ι → ℤˣ) (a : ι → ℤ) :
    MeasurePreserving (cubicalTransformation (G := G) (fun i : ι ↦ Pi.single i (1 : ℤ))
      ((CubicalCochain.signedPerm σ s).toEquiv.trans (Equiv.addRight a)) σ s).toFun ν ν :=
  measurePreserving_cubicalTransformation_of_mem_GP_wilsonPotential _ μ ρ hβ hν fun x i ↦ by
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      Equiv.coe_addRight, _root_.map_add, CubicalCochain.signedPerm_single]
    abel

end LatticeGauge
