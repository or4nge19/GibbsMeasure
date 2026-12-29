/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPolynomialNormalForm
public import GibbsMeasure.Model.AbelianGauge.DiagonalTiltedDomination
public import GibbsMeasure.Model.AbelianGauge.DiagonalAmplificationWitness

/-!
# The comparison states of the diagonal tori

QED3.tex 31a47c5 §subsec:diag-comparison-states (:4025–4057): "A comparison state for the chosen
cell structure and `O` is a law `ν₀` obtained by the ordered limits `μ_{i_m}^{t_k} → ν_{t_k}`
(`m → ∞`) for each `k`, `ν_{t_k} → ν₀` (`k → ∞`), `t_k > 0`, `t_k → 0`. … Wall invariance and
wall reflection positivity also pass through both limits. … In particular `ν₀` is invariant and
reflection positive at `(x₁ - x₂, c₀)`."

The laws `μ_i^t` are the periodic extensions to `ℤ³` of the tilted curvature laws of the diagonal
tori `D_i = D(nᵢ/2, nᵢ, nᵢ)`, tilted by `t` times the whole-torus array of a real trigonometric
polynomial `O` in the base cell of the cells with lower walls `ℓ₋ = 0`, `ℓ₊ = 0`, `x₂ = -½`
(`A ≡ (0, 0, -1) mod 2h`). The comparison family is any family `μ i k` equal, eventually in the
volume and for every strength, to `μ_i^{t_k}`; a comparison state is an iterated limit of it
(`RandomField.IsIteratedLimit`, volume first, then strength).

* `AbelianGauge.isIteratedLimit_tilted_diagTorus_isReflectionPositive`: every comparison state is
  reflection positive at the lattice mirror `x₀ - x₁ = 0` on the positive half-space and invariant
  under it, for arbitrary strengths (`IsIteratedLimit.isReflectionPositive` and
  `IsIteratedLimit.measurePreserving` with the finite-volume positivity and invariance of the
  extended tilted laws, `isReflectionPositiveOn_map_periodicExtension_tilted_diagTorus`,
  `measurePreserving_map_periodicExtension_tilted_diagTorus`, on the cells eventually in the upper
  half, `eventually_image_subset_diagonalUpperCells`);
* `AbelianGauge.exists_tilted_diagTorus_family`: the comparison families exist at every datum;
* `AbelianGauge.exists_isIteratedLimit_tilted_diagTorus` (eq:diag-comparison-state, :4037–4047):
  comparison states exist subordinate to every volume filter (uniform tightness for `0 ≤ t ≤ 1`);
* `AbelianGauge.isIteratedLimit_tilted_diagTorus_isGaussianDominated`: they are Gaussian dominated
  with constant `½` (eq:diag-limit-domination passed to the strength limit);
* `AbelianGauge.exists_comparisonState_diagTorus`: at `t_k = 1/(k + 1)`, a comparison state in
  `RandomField.reflectionPositiveLaws (1/2) θ P` (`θ` the mirror `x₀ - x₁ = 0`) exists subordinate
  to every volume filter;
* `AbelianGauge.exists_even_tiltTranslate_mem_frameCell`: the even placement of a polynomial in a
  box of radius `r_O`, `8 r_O + 8 < h`, into the base cell (the placement step of :4126–4143);
* `AbelianGauge.integral_conj_diagRefl_tilted_chamberLaw_diagTorus`: the bosonic form of the wall
  reflection covariance `μ_i^t(Θ_Π G) = conj μ_i^t(G)` (:2777–2779);
* `AbelianGauge.measurePreserving_translateField_of_coordinateField`: invariance under the
  coordinate link reflections gives the even translations (the last step of
  eq:diag-even-translation, :4110–4115);
* `AbelianGauge.exists_mem_reflectionPositiveLaws_integral_le_of_fold`: the REDUCTION of
  eq:diag-dominating-state (:4119–4164, the hypothesis `hdom` of lgt's leaf) to the finite fold
  inequality at `D_i` and to the coordinate link reflection invariance of the comparison states;
* `AbelianGauge.comparisonStateWitness`: the hypotheses are satisfiable with a nonzero tilt.

Not here (owed, Divergences row C10-DIAG-CONSUMERS): the comparison eq:diag-comparison-order
(:4058–4072, the finite fold inequality `prop:slab-finite-fold` at `D_i`) and the coordinate link
reflection invariance eq:diag-character-reflection (:4074–4110).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

open scoped BoundedContinuousFunction

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### Reflection covariance of the tilted law at the wall -/

section WallCovariance

/-- **An invariant law is reflection covariant on scalar observables**: if `θ` preserves `μ`,
`∫ conj (G (θ F)) dμ = conj (∫ G dμ)` (`Θ G = conj (G ∘ θ)` on bosonic integrands). -/
theorem integral_conj_comp_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ) {G : Ω → ℂ} (hG : AEStronglyMeasurable G μ) :
    ∫ F, starRingEnd ℂ (G (θ F)) ∂μ = starRingEnd ℂ (∫ F, G F ∂μ) := by
  rw [integral_conj, ← integral_map hθ.measurable.aemeasurable (by rwa [hθ.map_eq]), hθ.map_eq]

open Classical in
/-- **[QED3, :2777–2779] on bosonic integrands, at the wall `ℓ₋ = 0` of `D(a, b, 2m)`**
(QED3.tex 31a47c5:2777–2779, "Wall reflection also gives `μ_i^t(Θ_Π G) = conj μ_i^t(G)`"): for the
tilted curvature law (the cells `A ≡ (0, 0, -1) mod 2h`) and every a.e. strongly measurable
complex observable `G` of the plaquette fields, `∫ conj (G (θ* F)) dμ^t = conj (∫ G dμ^t)`,
`θ` the reflection `x ↦ (x₁, x₀, x₂)` (`measurePreserving_tilted_chamberLaw_diagTorus`). The
Grassmann form for even integrands is not stated here (not used downstream; Divergences row
C10-DIAG-CONSUMERS). -/
theorem integral_conj_diagRefl_tilted_chamberLaw_diagTorus {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ}
    {A : Fin 3 → ℤ}
    [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
    (hW : 2 * (h : ℤ) ≠ 0)
    (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
      2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) [NeZero a] [NeZero b]
    [NeZero m] [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (M : ℝ) {r : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) → ℂ}
    (hG : AEStronglyMeasurable G
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F)) :
    ∫ F, starRingEnd ℂ (G (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2 F))
        ∂(((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
            fun F ↦ t * torusFold A (2 * h) 2 O F) =
      starRingEnd ℂ (∫ F, G F ∂(((chamberLaw (QuotientAddGroup.mk' (diagTorus a b
        ((2 * m : ℕ) : ℤ))) σ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) r).map
          (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F)) :=
  integral_conj_comp_of_measurePreserving
    (measurePreserving_tilted_chamberLaw_diagTorus hW hp cO hσ hσσ M hr hk hA hO t) hG

end WallCovariance

/-! ### Wall positivity and wall invariance of the comparison states -/

section ComparisonState

open Classical in
/-- **The extended tilted laws of `D_i` are eventually invariant and reflection positive at
`x₀ - x₁ = 0`** on every finite set of plaquettes with torus image in the upper cells, for every
strength (the finite-volume input of the comparison states; `D_i = D(nᵢ/2, nᵢ, nᵢ)`, cells of
width `h` with `2h ∣ nᵢ`, coarse ratio `1`). -/
theorem eventually_tilted_diagTorus_wall {n : ℕ → ℕ} {h : ℕ} (hh : 0 < h)
    (h2 : ∀ᶠ i in Filter.atTop, 2 * h ∣ n i) (hn2 : ∀ᶠ i in Filter.atTop, 2 * h ≤ n i)
    {A : Fin 3 → ℤ} (hA : ∀ j, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) j - A j)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (t : ℕ → ℝ)
    {μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) σ w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) :
    ∀ᶠ i in Filter.atTop, ∀ k,
      MeasurePreserving
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
          (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) (μ i k) ∧
      ∀ Λ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
        RandomField.torusCell (QuotientAddGroup.mk (s := diagTorus ((n i / 2 : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2 '' Λ ⊆
          diagonalUpperCells 0 1 0 (dvd_sub_of_mem_diagTorus (n i / 2) (2 * (n i / 2))
            (2 * (n i / 2))) 2 →
        RandomField.IsReflectionPositiveOn (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
          (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
            0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2) Λ := by
  filter_upwards [hμ, h2, hn2] with i hμi h2i hgei
  obtain ⟨_, _, hμi⟩ := hμi
  obtain ⟨q, hq⟩ : h ∣ n i / 2 := Nat.dvd_div_of_mul_dvd h2i
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hq
    omega
  have : NeZero (n i / 2) := ⟨by rw [hq]; positivity⟩
  have : NeZero (2 * (n i / 2)) := ⟨by rw [hq]; positivity⟩
  have : ∀ j, NeZero ((![q, 2 * q, q] : Fin 3 → ℕ) j) := fun j ↦
    ⟨by fin_cases j <;> simp <;> omega⟩
  have hW : 2 * (h : ℤ) ≠ 0 := by positivity
  have hp : ∀ j, (![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
      ((2 * (n i / 2) : ℕ) : ℤ)] : Fin 3 → ℤ) j =
        2 * (h : ℤ) * ((1 * (![q, 2 * q, q] : Fin 3 → ℕ) j : ℕ) : ℤ) := fun j ↦ by
    fin_cases j <;> simp [hq] <;> ring
  intro k
  rw [hμi k]
  refine ⟨measurePreserving_map_periodicExtension_tilted_diagTorus hW hp cO hσ hσσ M hr one_pos hA
    hO (t k), fun Λ hΛ ↦ isReflectionPositiveOn_map_periodicExtension_tilted_diagTorus hW hp cO hσ
    hσσ hw hρ M hr one_pos (H := h) (one_mul h).symm ?_ ?_ ?_ hA hsupp hO (t k) Λ hΛ⟩
  · change n i / 2 = q * h
    rw [hq, mul_comm]
  · change 2 * (n i / 2) = 2 * q * h
    rw [hq]
    ring
  · change n i / 2 = q * h
    rw [hq, mul_comm]

open Classical in
/-- **[QED3, subsec:diag-comparison-states] Wall positivity and wall invariance of the comparison
states** (QED3.tex 31a47c5:4048–4057: "Wall invariance and wall reflection positivity also pass
through both limits. For each local positive-side test, its support is contained in the positive
half-period slab once `i_m` is large, so eq:diag-tilted-positive-form applies. The continuity and
`L²` extension described in §subsec:diag-wall-law give positivity for local tests that are bounded
and Borel. In particular `ν₀` is invariant and reflection positive at `(x₁ - x₂, c₀)`", at
`c₀ = 0`; the source's `x₁ - x₂` is `x₀ - x₁` here): let `nᵢ → ∞` with `2h ∣ nᵢ` eventually,
`A ≡ (0, 0, -1) mod 2h`, a real `O` with exponents in the base cell, and laws `μ i k` on the
plaquette fields of `ℤ³` that are, eventually in the volume and for every `k`, the periodic
extensions of the tilted curvature laws of `D_i = D(nᵢ/2, nᵢ, nᵢ)` at strength `t k` (any
Hermitian Clifford family `σ`, the antiperiodic background). Then every iterated limit `ν₀` of
`μ` is reflection positive at the lattice mirror `x₀ - x₁ = 0` for the bounded Borel observables
of the positive half-space and invariant under it. The strengths are arbitrary
(`IsIteratedLimit.isReflectionPositive`, `IsIteratedLimit.measurePreserving`,
`eventually_tilted_diagTorus_wall`, `eventually_image_subset_diagonalUpperCells`). -/
theorem isIteratedLimit_tilted_diagTorus_isReflectionPositive {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {h : ℕ} (hh : 0 < h)
    (h2 : ∀ᶠ i in Filter.atTop, 2 * h ∣ n i) {A : Fin 3 → ℤ}
    (hA : ∀ j, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) j - A j)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (t : ℕ → ℝ)
    {μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) σ w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    {L : Filter ℕ} {ν₀ : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν₀ : IsIteratedLimit L μ ν₀) :
    RandomField.IsReflectionPositive (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
      (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
        (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
      (halfSpaceCells (diagonalNormal 0 1) 0 2) ∧
    MeasurePreserving
      (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
        (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
      (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν₀ := by
  have hθ := (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).continuous_pullback 2
  have hm : Filter.Tendsto (fun i ↦ n i / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b ↦ (hn.eventually_ge_atTop (2 * b)).mono fun i hi ↦ by omega
  have key := eventually_tilted_diagTorus_wall hh h2 (hn.eventually_ge_atTop (2 * h)) hA cO hsupp
    hO hσ hσσ hw hρ M hr t hμ
  have hinv : ∀ᶠ i in Filter.atTop, ∀ k,
      MeasurePreserving
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
          (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) (μ i k) :=
    key.mono fun i hi k ↦ (hi k).1
  refine ⟨hν₀.isReflectionPositive hθ hinv fun Λ hΛ ↦ ?_, hν₀.measurePreserving hθ hinv⟩
  filter_upwards [key, eventually_image_subset_diagonalUpperCells hm
    (fun i ↦ dvd_sub_of_mem_diagTorus (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)))
    (by decide : (0 : Fin 3) ≠ 1) 0 Λ (by rwa [mul_zero])] with i hi hΛi k
  exact (hi k).2 Λ hΛi

open Classical in
/-- **The comparison families exist** (witness of the hypothesis `hμ` of
`isIteratedLimit_tilted_diagTorus_isReflectionPositive`): for sides `nᵢ → ∞` with `2h ∣ nᵢ`
eventually, `h > 0`, even `A 0`, `A 1`, a real `O`, a Clifford family `σ`, `r > 0`, `w > 0`,
`|ρ| < 1`, `M` and strengths `t k`, there are laws `μ i k` equal to the periodic extensions of the
tilted laws of `D_i` whenever `nᵢ ≥ 2h` and `2h ∣ nᵢ` (`finite_quotient_of_cubicTorus_le`,
`finite_torusWallGroup_diagTorus`, `isProbabilityMeasure_tilted_map_fieldStrength`). -/
theorem exists_tilted_diagTorus_family {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {h : ℕ} (hh : 0 < h)
    (h2 : ∀ᶠ i in Filter.atTop, 2 * h ∣ n i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (t : ℕ → ℝ) :
    ∃ μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) σ w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)) := by
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have key : ∀ i, ∃ ν : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      2 * h ≤ n i → 2 * h ∣ n i →
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (ν k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) σ w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)) := by
    intro i
    by_cases hg : 2 * h ≤ n i ∧ 2 * h ∣ n i
    swap
    · exact ⟨fun _ ↦ ⟨Measure.dirac 0, inferInstance⟩, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hg⟩
    obtain ⟨hle, hdvd⟩ := hg
    obtain ⟨q, hq⟩ : h ∣ n i / 2 := Nat.dvd_div_of_mul_dvd hdvd
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq
      omega
    have : NeZero (n i / 2) := ⟨by rw [hq]; positivity⟩
    let iQ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ)) :=
      @Fintype.ofFinite _ (finite_quotient_of_cubicTorus_le
        (cubicTorus_le_diagTorus (n i / 2) (2 * (n i / 2)) (2 * (n i / 2))))
    let iW : Fintype (torusWallGroup diagFrame A (2 * h)
        ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) :=
      @Fintype.ofFinite _ (finite_torusWallGroup_diagTorus (even_iff_two_dvd.1 hA0)
        (even_iff_two_dvd.1 hA1) (w := (h : ℤ)) (by exact_mod_cast hh)
        (c := ![q, 2 * q, q]) (fun j ↦ by fin_cases j <;> simp <;> omega)
        (fun j ↦ by fin_cases j <;> simp [hq] <;> ring))
    refine ⟨fun k ↦ ⟨_, ?_⟩, fun _ _ ↦ ⟨iQ, iW, fun k ↦ rfl⟩⟩
    have := isProbabilityMeasure_tilted_map_fieldStrength
      (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ))) σ w ρ M
      (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) hr hσσ
      (fun j ↦ (hw j).ne') hρ2 (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ),
        2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO)
      (lift_arrayTilt_eq_torusFold 2 cO hO) (t k)
    exact inferInstance
  choose μ hμ using key
  exact ⟨μ, by filter_upwards [hn.eventually_ge_atTop (2 * h), h2] with i h1 h2 using hμ i h1 h2⟩

end ComparisonState

/-! ### Existence of the comparison states -/

section ComparisonStateExists

/-- **The antiperiodic background of `D(a, b, 2m)` is presented by its covering trivialization at
`v = 0`** (`pullbackLinkField_translate_diagTorusBackground_linkEquiv` at the trivial
translation): the background of the comparison laws is one of the covering presentations with the
characters `-1` of `diag_tilted_tail`. -/
theorem diagTorusBackground_linkEquiv (a b m : ℕ) [NeZero a] [NeZero b] [NeZero m]
    (y : Fin 3 → ℤ) (ν : Fin 3) :
    diagTorusBackground a b (2 * m) 1 1 1
        (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) y, ν)) =
      (diagTorusTrivialization a b m 0 y)⁻¹ *
        diagTorusTrivialization a b m 0 (y + Pi.single ν 1) := by
  rw [← pullbackLinkField_translate_diagTorusBackground_linkEquiv a b m 0 y ν,
    pullbackLinkField_linkEquiv]
  simp [LatticeIsometry.translate]

open Classical in
/-- **[QED3, eq:diag-comparison-state] The comparison states exist** (QED3.tex 31a47c5:4037–4047:
"Given a prescribed subsequence of volumes, a further subsequence produces such a state. … The
limiting laws `ν_{t_k}` are themselves uniformly tight: applying eq:diag-limit-domination to
`β = ±1_σ` and using `t_k ≤ 1` bounds their exponential coordinate moments by a common constant.
… This proves existence of eq:diag-comparison-state subordinate to any prescribed volume
subsequence"): with the standing data of `diag_tilted_tight` (sides `nᵢ` with `8 ∣ nᵢ` eventually
and `𝒟` infinite, an even width `h` with `4h ∈ 𝒟`, offsets `A` with `A 0`, `A 1` even and `A 2`
odd, a real `O` in the base cell and in a cube of radius `r_O` with `8 r_O + 8 < h`), strengths
`0 ≤ t k ≤ 1`, and laws `μ i k` that are, eventually in the volume and for every `k`, the periodic
extensions of the tilted laws of `D_i` at strength `t k` (`σ = pauli`, the antiperiodic
background), every nontrivial filter `L ≤ atTop` of volumes carries an iterated limit of `μ`.
The tail of `diag_tilted_tail` at `s = 1` and the widths at radius `1` are uniform in
`0 ≤ t ≤ 1` (`e^{2t|O|₁k³ + Δᵢ} ≤ e^{2|O|₁k³ + 1}` for large `i`), so the laws `μ i k`,
`i ≥ i₀`, form one tight set (`RandomField.isTightMeasureSet_of_forall_measure_lt_abs_le`), and
`RandomField.exists_isIteratedLimit` (Prokhorov, one ultrafilter for all strengths) applies; the
background is presented by `diagTorusBackground_linkEquiv`. -/
theorem exists_isIteratedLimit_tilted_diagTorus {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {A : Fin 3 → ℤ}
    (hA0 : Even (A 0)) (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k) (ht1 : ∀ k, t k ≤ 1)
    {μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    {L : Filter ℕ} [L.NeBot] (hL : L ≤ Filter.atTop) :
    ∃ ν₀, IsIteratedLimit L μ ν₀ := by
  obtain ⟨h'', kc, hdiv, hL', h16, hdvd, h4'', h2k, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 1
  have hΔ := (diag_amplification hn h8 h𝒟 hh heven h4 1).1 r w ρ M hr hw hρ
  have hΔ1 : ∀ᶠ i in Filter.atTop, (h : ℝ) ^ 3 / 2 * (kc : ℝ) ^ 3 *
      (cubicPressure Matrix.pauli w ρ M r ![n i / 2, 2 * n i, n i] -
        cubicPressure Matrix.pauli w ρ M r ![n i, n i, n i]) < 1 :=
    (tendsto_const_nhds.mul hΔ).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  have hb : Filter.Tendsto (fun R' : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-(1 * R') + 1 ^ 2 / 2) *
      Real.exp (2 * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3 + 1))) Filter.atTop
      (nhds 0) := by
    have h0 : Filter.Tendsto (fun R' : ℝ ↦ -(1 * R') + 1 ^ 2 / 2) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop one_pos))
    have h1 := ((Real.tendsto_exp_atBot.comp h0).const_mul 2).mul_const
      (Real.exp (2 * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3 + 1))
    rw [mul_zero, zero_mul] at h1
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hX : 0 ≤ AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3 :=
    mul_nonneg (AddMonoidAlgebra.l1Norm_nonneg cO) (by positivity)
  have htail : ∀ᶠ i in Filter.atTop, ∀ k σ₀ R',
      (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) {F | R' < |F σ₀|} ≤
        ENNReal.ofReal (2 * Real.exp (-(1 * R') + 1 ^ 2 / 2) *
          Real.exp (2 * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3 + 1)) := by
    filter_upwards [diag_tilted_tail hn h8 h𝒟 hh heven h4 1 h'' kc hdiv hL' h16 hdvd h4'' h2k,
      hμ, h8, hΔ1, hn.eventually_ge_atTop 2] with i hi hμi h8i hΔi hge
    obtain ⟨_, _, hμi⟩ := hμi
    intro k σ₀ R'
    have hk' : n i = 2 * (n i / 2) :=
      (Nat.mul_div_cancel' (dvd_trans ⟨4, rfl⟩ h8i)).symm
    have : NeZero (n i / 2) := ⟨by omega⟩
    have : NeZero (2 * (n i / 2)) := ⟨by omega⟩
    let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
      @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
        (@Encodable.encode_injective _ (Encodable.ofCountable _))
    let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
      @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
        (@Encodable.encode_injective _ (Encodable.ofCountable _))
    have h1 := hi (n i / 2) hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M
      (fun j ↦ (σ₀.site j : ℝ)) σ₀ (cellSet_subset_cube_site σ₀) (t k) (ht0 k)
      (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1)
      (diagTorusTrivialization (n i / 2) (2 * (n i / 2)) (n i / 2) 0)
      (diagTorusBackground_linkEquiv (n i / 2) (2 * (n i / 2)) (n i / 2))
      (fun y ↦ ⟨diagTorusTrivialization_add_diag _ _ _ 0 y,
        diagTorusTrivialization_add_antidiag _ _ _ 0 y,
        diagTorusTrivialization_add_axis _ _ _ 0 y⟩) 1 zero_le_one R'
    have hmeas : MeasurableSet {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ | R' < |F σ₀|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply σ₀))
    have hsub : RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
        ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2 ⁻¹'
          {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ | R' < |F σ₀|} ⊆
        {F | R' ≤ |F ⟨QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) σ₀.site, σ₀.dirs⟩|} :=
      fun u hu ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 (Set.mem_preimage.1 hu)))
    rw [hμi k, Measure.map_apply (RandomField.measurable_periodicExtension _ 2) hmeas]
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (by positivity)))
    linarith [mul_nonneg (sub_nonneg.2 (ht1 k)) hX, hΔi]
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 htail
  exact exists_isIteratedLimit hL (s := {i | i₀ ≤ i}) (hL (Filter.mem_atTop i₀))
    (isTightMeasureSet_of_forall_measure_lt_abs_le hb fun _ ⟨i, hi, k, hx⟩ σ₀ R' ↦
      hx ▸ hi₀ i hi k σ₀ R')

open Classical in
/-- **eq:diag-limit-domination for the comparison laws** (`diag_limit_domination` for the laws of
the antiperiodic background `diagTorusBackground`, presented by `diagTorusBackground_linkEquiv`):
at a strength `t ≥ 0`, every weak limit `ν` of the extended tilted laws of `D_i` along a filter
`L ≤ atTop` satisfies `∫ e^{⟨β, F⟩} dν ≤ e^{‖β‖²/2 + 2t|O|₁k³}` for `β` on the plaquettes of a cube
`z + [-R, R]³`, `k` the coarse ratio of eq:diag-coarse-widths at `R`. -/
theorem tilted_diagTorus_lintegral_exp_le {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {R : ℝ} {h'' k : ℕ}
    (hdiv : h ∣ h'') (hL : 2 * R + 6 * h ≤ h'') (h16 : 16 * h'' ≤ k * h) (hdvd : h'' ∣ k * h)
    (h4'' : ∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) (h2k : ∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i)
    {A : Fin 3 → ℤ} (hA0 : Even (A 0)) (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (μ : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        (μ i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    (ν : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) (L : Filter ℕ) [L.NeBot]
    (hLle : L ≤ Filter.atTop) (hlim : Filter.Tendsto μ L (nhds ν)) (z : Fin 3 → ℝ)
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))) (hP : ∀ σ ∈ P, cellSet σ ⊆ cube z R)
    (β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (∑ σ ∈ P, β σ * F σ))
        ∂(ν : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
      ENNReal.ofReal (Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2 +
        2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3)) := by
  refine diag_limit_domination hn h8 h𝒟 hh heven h4 R h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2
    cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M t ht μ ?_ ν L hLle hlim z P hP β
  filter_upwards [hμ, hn.eventually_ge_atTop 2] with i hμi hge
  obtain ⟨iQ, iW, hμi⟩ := hμi
  have : NeZero (n i / 2) := ⟨by omega⟩
  have : NeZero (2 * (n i / 2)) := ⟨by omega⟩
  exact ⟨iQ, iW, _, _, diagTorusBackground_linkEquiv (n i / 2) (2 * (n i / 2)) (n i / 2),
    fun y ↦ ⟨diagTorusTrivialization_add_diag _ _ _ 0 y,
      diagTorusTrivialization_add_antidiag _ _ _ 0 y,
      diagTorusTrivialization_add_axis _ _ _ 0 y⟩, hμi⟩

open Classical in
/-- **The comparison states are Gaussian dominated with constant `½`** (eq:diag-limit-domination,
QED3.tex 31a47c5:3409–3414, at each strength, passed to the strength limit as at :2803–2806, "The
Gaussian domination bound also passes to weak limits"): with the standing data of
`diag_tilted_tight`, strengths `t k ≥ 0` with `t k → 0`, and a comparison family `μ i k`
(`σ = pauli`), every iterated limit `ν₀` satisfies `∫ e^{⟨β, F⟩} dν₀ ≤ e^{‖β‖²/2}` for every
finitely supported real `β`. The volume limits `ν_k` obey
`∫ e^{⟨β, F⟩} dν_k ≤ e^{‖β‖²/2 + 2 t_k |O|₁ k³}` (`tilted_diagTorus_lintegral_exp_le` at the
radius `R` of a cube containing the support of `β`), and
`RandomField.lintegral_le_of_tendsto` passes this to `ν₀` as `t_k → 0`. The source states the
domination for the `ν_t` (:3409–3414); for `ν₀` it is the class of laws of the separation step
(`RandomField.reflectionPositiveLaws`). -/
theorem isIteratedLimit_tilted_diagTorus_isGaussianDominated {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {A : Fin 3 → ℤ}
    (hA0 : Even (A 0)) (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    {μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    {L : Filter ℕ} {ν₀ : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν₀ : IsIteratedLimit L μ ν₀) :
    IsGaussianDominated (1 / 2) (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
  obtain ⟨𝒰, 𝒱, ν, h𝒰, h𝒱, -, h𝒰t, h𝒱t, hμν, hν⟩ := hν₀
  intro β
  set R : ℝ := ∑ σ ∈ β.support, ∑ j, |(σ.site j : ℝ)| + 1 with hR
  have hP : ∀ σ ∈ β.support, cellSet σ ⊆ cube 0 R := fun σ hσ x hx j ↦ by
    have h1 := cellSet_subset_cube_site σ hx j
    have h2 : |(σ.site j : ℝ)| ≤ ∑ σ ∈ β.support, ∑ j, |(σ.site j : ℝ)| :=
      (Finset.single_le_sum (f := fun j ↦ |(σ.site j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun σ ↦ ∑ j, |(σ.site j : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hσ)
    rw [Pi.zero_apply, sub_zero]
    calc |x j| = |(x j - σ.site j) + σ.site j| := by rw [sub_add_cancel]
      _ ≤ |x j - σ.site j| + |(σ.site j : ℝ)| := abs_add_le _ _
      _ ≤ R := by rw [hR]; linarith
  obtain ⟨h'', kc, hdiv, hL', h16, hdvd, h4'', h2k, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 R
  have hk : ∀ k, ∫⁻ F, ENNReal.ofReal (Real.exp (∑ σ ∈ β.support, β σ * F σ))
      ∂(ν k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
      ENNReal.ofReal (Real.exp ((∑ σ ∈ β.support, β σ ^ 2) / 2 +
        2 * t k * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3)) := fun k ↦
    tilted_diagTorus_lintegral_exp_le hn h8 h𝒟 hh heven h4 hdiv hL' h16 hdvd h4'' h2k hA0 hA1 hA2
      cO hO hsupp hOsupp hrOh hw hρ M hr (ht0 k) (fun i ↦ μ i k)
      (hμ.mono fun i ⟨iQ, iW, hi⟩ ↦ ⟨iQ, iW, hi k⟩) (ν k) 𝒰 h𝒰t (hμν k) 0 β.support hP β
  have hcont : Continuous fun F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      Real.exp (∑ σ ∈ β.support, β σ * F σ) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_apply σ))
  have hb : Filter.Tendsto (fun k ↦ ENNReal.ofReal (Real.exp ((∑ σ ∈ β.support, β σ ^ 2) / 2 +
      2 * t k * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3))) 𝒱
      (nhds (ENNReal.ofReal (Real.exp ((∑ σ ∈ β.support, β σ ^ 2) / 2 +
        2 * 0 * AddMonoidAlgebra.l1Norm cO * (kc : ℝ) ^ 3)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.add ((((ht.mono_left h𝒱t).const_mul 2).mul_const _).mul_const _)))
  have key := RandomField.lintegral_le_of_tendsto hν hcont (fun _ ↦ (Real.exp_pos _).le) hb
    (Filter.Eventually.of_forall hk)
  rw [mul_zero, zero_mul, zero_mul, add_zero] at key
  have e2 : (((1 / 2 : NNReal) : ℝ)) * normSq β = (∑ σ ∈ β.support, β σ ^ 2) / 2 := by
    rw [show normSq β = ∑ σ ∈ β.support, β σ ^ 2 from rfl]
    push_cast
    ring
  rw [e2]
  exact key

open Classical in
/-- **[QED3, subsec:diag-comparison-states] at the wall `c₀ = 0`** (QED3.tex 31a47c5:4027–4057,
eq:diag-comparison-state with `t_k = 1/(k + 1)`): with the standing data of `diag_tilted_tight` and
offsets `A ≡ (0, 0, -1) mod 2h` (the cells with lower walls `ℓ₋ = 0`, `ℓ₊ = 0`, `x₂ = -½`), for
every nontrivial filter `L ≤ atTop` of volumes (a prescribed volume subsequence) there are laws
`μ i k`, eventually the periodic extensions of the tilted laws `μ_{D_i}^{t_k}` of `D_i`
(`σ = pauli`, the antiperiodic background, `t_k = 1/(k + 1)`), and an iterated limit `ν₀` of them
subordinate to `L`, and `ν₀` is invariant and reflection positive at the lattice mirror
`x₀ - x₁ = 0` (the source's `(x₁ - x₂, c₀)`) for the bounded Borel observables of the positive
half-space, and Gaussian dominated with constant `½`: `ν₀ ∈ reflectionPositiveLaws (1/2) θ P`
(`exists_tilted_diagTorus_family`, `exists_isIteratedLimit_tilted_diagTorus`,
`isIteratedLimit_tilted_diagTorus_isReflectionPositive`,
`isIteratedLimit_tilted_diagTorus_isGaussianDominated`). All strengths are positive, as in
the source (`t_k > 0`), so the finite fold inequality applies at every `k`. -/
theorem exists_comparisonState_diagTorus {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {A : Fin 3 → ℤ}
    (hA : ∀ j, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) j - A j)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) {L : Filter ℕ} [L.NeBot] (hL : L ≤ Filter.atTop) :
    ∃ (μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
      (ν₀ : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted
                    fun F ↦ 1 / ((k : ℝ) + 1) * torusFold A (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) ∧
      IsIteratedLimit L μ ν₀ ∧
      ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2) := by
  have h2A : ∀ j, (2 : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) j - A j := fun j ↦
    (dvd_mul_right 2 (h : ℤ)).trans (hA j)
  have hA0 : Even (A 0) := even_iff_two_dvd.2 (by simpa using h2A 0)
  have hA1 : Even (A 1) := even_iff_two_dvd.2 (by simpa using h2A 1)
  have hA2 : Odd (A 2) := by
    have := h2A 2
    simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    exact Int.odd_iff.2 (by omega)
  have h2 : ∀ᶠ i in Filter.atTop, 2 * h ∣ n i :=
    h4.mono fun i hi ↦ (Dvd.intro 2 (by ring)).trans hi
  obtain ⟨μ, hμ⟩ := exists_tilted_diagTorus_family hn hh h2 hA0 hA1 cO hO
    Matrix.pauli_mul_add_pauli_mul hw hρ M hr fun k ↦ 1 / ((k : ℝ) + 1)
  obtain ⟨ν₀, hν₀⟩ := exists_isIteratedLimit_tilted_diagTorus hn h8 h𝒟 hh heven h4 hA0 hA1 hA2 cO
    hO hsupp hOsupp hrOh hw hρ M hr (t := fun k ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
    (fun k ↦ div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (by positivity)) hμ hL
  obtain ⟨hRP, hinv⟩ := isIteratedLimit_tilted_diagTorus_isReflectionPositive hn hh h2 hA cO
    hsupp hO Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul hw hρ M hr _ hμ hν₀
  exact ⟨μ, ν₀, hμ, hν₀, isIteratedLimit_tilted_diagTorus_isGaussianDominated hn h8 h𝒟 hh heven
    h4 hA0 hA1 hA2 cO hO hsupp hOsupp hrOh hw hρ M hr (t := fun k ↦ 1 / ((k : ℝ) + 1))
    (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat hμ hν₀, hinv, hRP⟩

end ComparisonStateExists

/-! ### The even placement -/

section EvenPlacement

/-- An open real interval of length greater than `c > 0` contains an integer multiple of `c`. -/
theorem exists_int_mul_mem_Ioo {c lo hi : ℝ} (hc : 0 < c) (h : lo + c < hi) :
    ∃ p : ℤ, lo < c * p ∧ c * p < hi := by
  refine ⟨⌊lo / c⌋ + 1, ?_, ?_⟩
  · have h1 := Int.lt_floor_add_one (lo / c)
    push_cast
    rw [div_lt_iff₀ hc] at h1
    linarith
  · have h1 := Int.floor_le (lo / c)
    push_cast
    rw [le_div_iff₀ hc] at h1
    linarith

/-- **A cube inside the base cell of the frame `(0, 0, -1)`**: `y + [-ρ, ρ]³` lies in the open
cell `0 < ℓ₋ < h`, `0 < ℓ₊ < h`, `-½ < x₂ < h - ½` when its centre keeps the distance `2ρ` (`ρ`
for `x₂`) from the walls. -/
theorem cube_subset_realCell_diagFrame_base {h : ℕ} {y : Fin 3 → ℝ} {ρ : ℝ}
    (h0 : 2 * ρ < y 0 - y 1) (h0' : y 0 - y 1 + 2 * ρ < h) (h1 : 2 * ρ < y 0 + y 1)
    (h1' : y 0 + y 1 + 2 * ρ < h) (h2 : ρ - 1 / 2 < y 2) (h2' : y 2 + ρ < h - 1 / 2) :
    cube y ρ ⊆ realCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 := by
  intro x hx a
  have e0 := abs_le.1 (hx 0)
  have e1 := abs_le.1 (hx 1)
  have e2 := abs_le.1 (hx 2)
  fin_cases a <;>
    simp [realDot, diagFrame, diagonalNormal, antidiagonalNormal, Fin.sum_univ_three,
      Pi.single_apply] <;> constructor <;> linarith

/-- **The even placement** (the placement step of QED3.tex 31a47c5:4126–4143, in the frame class
`A = (0, 0, -1)` of the carrier's cell structures): if the exponents of a trigonometric polynomial
live on the cells of a cube of radius `r_O` about `y_O` and `8 r_O + 8 < h`, an EVEN translation
`v ∈ 2ℤ³` moves them into the base cell `0 < ℓ₋ < h`, `0 < ℓ₊ < h`, `-½ < x₂ < h - ½` (and into
the cube about `y_O + v`). The windows for `ℓ₋(v)`, `ℓ₊(v)` have length `h - 4r_O > 4` and that for
`v₂` has length `h - 2r_O > 2`; `ℓ₋(v) = 4p`, `ℓ₊(v) = 4q`, `v₂ = 2e` give
`v = (2(p + q), 2(q - p), 2e)`. The source instead translates by `a e₁` (`a` even) and chooses the
offsets `c₊ ∈ ℤ`, `c₃ ∈ ℤ + ½` with the box (:4134–4139); the carrier's tilted wall law at
`ℓ₋ = 0` is proved for the cells `A ≡ (0, 0, -1)`
(`isReflectionPositive_tilted_chamberLaw_diagTorus`), so here the cells stay fixed and the box
moves by an even translation, which eq:diag-even-translation (`v ∈ 2ℤ³`) also covers. -/
theorem exists_even_tiltTranslate_mem_frameCell {h : ℕ} {rO : ℝ} (hrOh : 8 * rO + 8 < h)
    {yO : Fin 3 → ℝ} {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) :
    ∃ v : Fin 3 → ℤ, (∀ j, Even (v j)) ∧
      (∀ β ∈ (tiltTranslate v 2 cO).coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) ∧
      ∀ β ∈ (tiltTranslate v 2 cO).coeff.support, ∀ c ∈ β.support,
        cellSet c ⊆ cube (yO + intVec v) rO := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨p, hp1, hp2⟩ := exists_int_mul_mem_Ioo (c := 4)
    (lo := 2 * rO - (yO 0 - yO 1)) (hi := h - 2 * rO - (yO 0 - yO 1)) (by norm_num)
    (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_int_mul_mem_Ioo (c := 4)
    (lo := 2 * rO - (yO 0 + yO 1)) (hi := h - 2 * rO - (yO 0 + yO 1)) (by norm_num)
    (by linarith)
  obtain ⟨e, he1, he2⟩ := exists_int_mul_mem_Ioo (c := 2)
    (lo := rO - 1 / 2 - yO 2) (hi := h - 1 / 2 - rO - yO 2) (by norm_num) (by linarith)
  have hcube : ∀ β ∈ (tiltTranslate ![2 * (p + q), 2 * (q - p), 2 * e] 2 cO).coeff.support,
      ∀ c ∈ β.support, cellSet c ⊆ cube (yO + intVec ![2 * (p + q), 2 * (q - p), 2 * e]) rO := by
    intro β hβ c hc
    obtain ⟨β₀, hβ₀, rfl⟩ := mem_support_tiltTranslate hβ
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_equivMapDomain_cellEquiv hc
    refine (cellSet_cellEquiv_subset_smul _ c₀).trans ((Set.smul_set_mono (hOsupp β₀ hβ₀ c₀
      hc₀)).trans ((smul_cube_subset _ yO rO).trans ?_))
    rw [translation_smul_real]
  refine ⟨![2 * (p + q), 2 * (q - p), 2 * e], fun j ↦ ?_, fun β hβ c hc ↦ ?_, hcube⟩
  · fin_cases j <;> simp
  · refine cellsIn_realCell_subset_boxCells diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2
      ((hcube β hβ c hc).trans (cube_subset_realCell_diagFrame_base ?_ ?_ ?_ ?_ ?_ ?_)) <;>
      simp [intVec] <;> linarith

end EvenPlacement

/-! ### Even translations from coordinate link reflections -/

section EvenTranslation

/-- **Reduction of [QED3, eq:diag-even-translation] to the invariance under coordinate
reflections** (QED3.tex 31a47c5:4110–4115: "The product of reflections at `c` and `c+1` is
translation by `2e_μ`, so `(τ_v^*)_* ν₀ = ν₀`, `v ∈ 2ℤ³`"): a law on the `k`-cochains of `ℤᵈ`
invariant under the reflections in the two parallel coordinate planes `x_μ = a_μ/2` and
`x_μ = a_μ/2 + 1` of every direction `μ` is invariant under the translation by every `v ∈ 2ℤᵈ`
(`CubicalCochain.translateField_mem_closure`, `RandomField.measurePreserving_of_mem_closure`). For
the comparison states the invariance under the coordinate link reflections (`a_μ` odd) is
eq:diag-character-reflection (:4074–4097), owed (Divergences row C10-DIAG-CONSUMERS). -/
theorem measurePreserving_translateField_of_coordinateField {d k : ℕ}
    {ν : Measure (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ)} (a : Fin d → ℤ)
    (h₀ : ∀ μ, MeasurePreserving (coordinateField μ (a μ) k) ν ν)
    (h₁ : ∀ μ, MeasurePreserving (coordinateField μ (a μ + 2) k) ν ν)
    {v : Fin d → ℤ} (hv : ∀ μ, Even (v μ)) :
    MeasurePreserving (translateField v k) ν ν := by
  set Θs : Set (Function.End (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ)) :=
    {g | ∃ μ, g = coordinateField μ (a μ) k ∨ g = coordinateField μ (a μ + 2) k} with hΘs
  have hmp : ∀ g ∈ Θs, MeasurePreserving g ν ν := by
    rintro g ⟨μ, rfl | rfl⟩
    · exact h₀ μ
    · exact h₁ μ
  choose m hm using hv
  have hmem : ∀ S : Finset (Fin d),
      translateField (∑ μ ∈ S, (2 * m μ) • (Pi.single μ 1 : Fin d → ℤ)) k ∈
        Submonoid.closure Θs := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, translateField_zero]
      exact (Submonoid.closure Θs).one_mem
    | insert μ S hμ ih =>
      rw [Finset.sum_insert hμ, ← translateField_mul]
      refine (Submonoid.closure Θs).mul_mem ?_ ih
      refine Submonoid.closure_mono ?_ (translateField_mem_closure μ (a μ) (m μ) k)
      intro g hg
      rcases hg with rfl | hg
      · exact ⟨μ, Or.inl rfl⟩
      · exact ⟨μ, Or.inr (Set.mem_singleton_iff.1 hg)⟩
  have hv' : v = ∑ μ, (2 * m μ) • (Pi.single μ 1 : Fin d → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, hm j, two_mul]
  rw [hv']
  exact measurePreserving_of_mem_closure hmp (hmem Finset.univ)

end EvenTranslation

/-! ### The data of a real trigonometric polynomial -/

section TrigData

/-- **A real trigonometric polynomial is a finite character expression**: every `O` in the real
span of `cos ⟨β, ·⟩` and `sin ⟨β, ·⟩` (`RandomField.realTrigPolynomial`) is the reading of a
character expansion `cO`, `O = ∑ a_β e^{i⟨β, ·⟩}` (`cos = (φ_β + φ_{-β})/2`,
`sin = i (φ_{-β} - φ_β)/2`): the form of the polynomials `O` of the comparison step. -/
theorem exists_lift_eq_of_mem_realTrigPolynomial {S : Type*} {O : (S → ℝ) →ᵇ ℝ}
    (hO : O ∈ realTrigPolynomial S) :
    ∃ cO : AddMonoidAlgebra ℂ (S →₀ ℝ),
      ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F := by
  induction hO using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨β, rfl⟩ | ⟨β, rfl⟩
    · refine ⟨(1 / 2 : ℂ) • (AddMonoidAlgebra.single β 1 + AddMonoidAlgebra.single (-β) 1),
        fun F ↦ ?_⟩
      simp only [map_smul, map_add, AddMonoidAlgebra.lift_single, one_smul,
        BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, cosChar_apply, Complex.ofReal_cos, Complex.cos]
      simp only [charMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, char_apply,
        pairing_neg_left, Complex.ofReal_neg, neg_mul]
      ring
    · refine ⟨(Complex.I / 2) • (AddMonoidAlgebra.single (-β) 1 - AddMonoidAlgebra.single β 1),
        fun F ↦ ?_⟩
      simp only [map_smul, map_sub, AddMonoidAlgebra.lift_single, one_smul,
        BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinChar_apply, Complex.ofReal_sin, Complex.sin]
      simp only [charMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, char_apply,
        pairing_neg_left, Complex.ofReal_neg, neg_mul]
      ring
  | zero => exact ⟨0, fun F ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, hcx⟩ := hx
    obtain ⟨cy, hcy⟩ := hy
    exact ⟨cx + cy, fun F ↦ by simp [hcx, hcy]⟩
  | smul a x _ hx =>
    obtain ⟨cx, hcx⟩ := hx
    refine ⟨(a : ℂ) • cx, fun F ↦ ?_⟩
    rw [map_smul, BoundedContinuousFunction.coe_smul]
    change (a : ℂ) • (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cx F) = _
    rw [hcx F, smul_eq_mul, BoundedContinuousFunction.coe_smul]
    change _ = ((a * x F : ℝ) : ℂ)
    rw [Complex.ofReal_mul]

/-- **The exponents of a character expression live in a cube**: the finitely many cells of the
exponents of `cO` lie in `[-R, R]³` (`R` one more than the sum of the coordinates of their sites;
`cellSet_subset_cube_site`). -/
theorem exists_cellSet_subset_cube {k : ℕ}
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) k →₀ ℝ)) :
    ∃ rO : ℝ, 0 ≤ rO ∧ ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube 0 rO := by
  refine ⟨∑ β ∈ cO.coeff.support, ∑ c ∈ β.support, ∑ j, |(c.site j : ℝ)| + 1,
    by positivity, fun β hβ c hc x hx j ↦ ?_⟩
  have h1 := cellSet_subset_cube_site c hx j
  have h2 : |(c.site j : ℝ)| ≤ ∑ β ∈ cO.coeff.support, ∑ c ∈ β.support, ∑ j, |(c.site j : ℝ)| :=
    (Finset.single_le_sum (f := fun j ↦ |(c.site j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum
        (f := fun c ↦ ∑ j, |(c.site j : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hc).trans
          (Finset.single_le_sum (f := fun β : CubicalCell (Fin 3 → ℤ) (Fin 3) k →₀ ℝ ↦
            ∑ c ∈ β.support, ∑ j, |(c.site j : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ))
  rw [Pi.zero_apply, sub_zero]
  calc |x j| = |(x j - c.site j) + c.site j| := by rw [sub_add_cancel]
    _ ≤ |x j - c.site j| + |(c.site j : ℝ)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **An admissible width exists for every radius** (QED3.tex 31a47c5:2722–2725, "Such widths can
be chosen because `𝒟` contains arbitrarily large multiples of eight"): if `8 ∣ nᵢ` eventually and
`𝒟 = {m | ∀ᶠ i, m ∣ nᵢ}` is infinite, then for every `r_O` there is an even `h > 8 r_O + 8` with
`4h ∈ 𝒟` (`h = lcm(8, d)/4` for a large `d ∈ 𝒟`). -/
theorem exists_even_width {n : ℕ → ℕ} (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) (rO : ℝ) :
    ∃ h : ℕ, 0 < h ∧ Even h ∧ (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) ∧ 8 * rO + 8 < h := by
  obtain ⟨d, hd, hdlt⟩ := h𝒟.exists_gt ⌈4 * (8 * rO + 8)⌉₊
  have hd : ∀ᶠ i in Filter.atTop, d ∣ n i := hd
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hdlt
  obtain ⟨q, hq⟩ : 8 ∣ Nat.lcm 8 d := Nat.dvd_lcm_left _ _
  have hL0 : 0 < Nat.lcm 8 d := Nat.lcm_pos (by norm_num) hd0
  have hdL : d ≤ Nat.lcm 8 d := Nat.le_of_dvd hL0 (Nat.dvd_lcm_right _ _)
  refine ⟨2 * q, by omega, even_two_mul q, ?_, ?_⟩
  · filter_upwards [h8, hd] with i h1 h2
    have := Nat.lcm_dvd h1 h2
    rw [hq] at this
    exact (Dvd.intro 1 (by ring)).trans this
  · have h1 : (⌈4 * (8 * rO + 8)⌉₊ : ℝ) < d := by exact_mod_cast hdlt
    have h2 : 4 * (8 * rO + 8) ≤ (⌈4 * (8 * rO + 8)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (d : ℝ) ≤ 8 * q := by exact_mod_cast hq ▸ hdL
    push_cast
    linarith

end TrigData

/-! ### The dominating state -/

section DominatingState

/-- **The translation of `ℤ³` moves cells by `v`**: `τ_v (x + [0, 1]^I) = x + v + [0, 1]^I`. -/
theorem cellEquiv_translation_apply (v : Fin 3 → ℤ) {k : ℕ}
    (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellEquiv (translation v) k c = ⟨c.site + v, c.dirs⟩ := by
  rw [cellEquiv_apply]
  refine CubicalCell.ext ?_ ?_
  · simp [cornerShift, signs_translation, translation_smul_int]
  · apply SetLike.coe_injective
    rw [Set.powersetCard.coe_map, dirs_translation]
    simp

/-- **The field pullback by a translation is the translated field**: `τ_v* F = F(· + v)`. -/
theorem fieldPull_translation_eq_translateField (v : Fin 3 → ℤ) {k : ℕ}
    (F : CubicalCell (Fin 3 → ℤ) (Fin 3) k → ℝ) :
    fieldPull (translation v) k F = translateField v k F := by
  funext c
  rw [fieldPull_translation_apply, cellEquiv_translation_apply]
  rfl

end DominatingState

open Classical in
/-- **Reduction of [QED3, eq:diag-dominating-state] to the finite fold inequality at `D_i` and
to the coordinate link reflection invariance of the comparison states** (QED3.tex
31a47c5:4119–4164 at `c₀ = 0`; a reduction, NOT the source statement: two owed source steps are
hypotheses). Let `μC i → ν` along the divisible sides (`nᵢ → ∞`, `8 ∣ nᵢ` eventually, `𝒟`
infinite), `ν` invariant under the lattice translations. Assume
* `hfold`: [QED3, prop:slab-finite-fold] at `D_i` (:2632–2638; the comparison
  eq:diag-comparison-order of :4058–4072 before the limits): for every real polynomial `O` in the
  base cell of an admissible width there is `ε → 0` with `μC_i(O) ≤ μ_i^t(O) + ε_i / t` eventually,
  for every `t > 0` (the source's `ε = |Q| Δ`);
* `hrefl`: every comparison state with strengths `t_k > 0`, `t_k → 0`, is invariant under the
  coordinate link reflections (:4098–4111, the consequence of eq:diag-character-reflection).
Then every real trigonometric polynomial `O` has a law `ν₀ ∈ reflectionPositiveLaws (1/2) θ P`
(`θ` the mirror `x₀ - x₁ = 0`) with `ν(O) ≤ ν₀(O)`, the hypothesis `hdom` of lgt's
`isReflectionPositive_diagonal_of_forall_exists_le`. Proof as printed (:4126–4157) with the even
placement: `ν(O) = ν(O ∘ τ_v) ≤ ν₀(O ∘ τ_v) = ν₀(O)` (`exists_lift_eq_of_mem_realTrigPolynomial`,
`exists_cellSet_subset_cube`, `exists_even_width`, `exists_even_tiltTranslate_mem_frameCell`,
`exists_comparisonState_diagTorus`, `IsIteratedLimit.integral_le`,
`measurePreserving_translateField_of_coordinateField`). -/
theorem exists_mem_reflectionPositiveLaws_integral_le_of_fold {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    {ν : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν : Filter.Tendsto μC Filter.atTop (nhds ν))
    (hνtr : ∀ v : Fin 3 → ℤ, MeasurePreserving (translateField v 2)
      (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν)
    (hfold : ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ t : ℝ, 0 < t →
        ∀ μD : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          (μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
        ∀ᶠ i in Filter.atTop, ∫ F, O F ∂(μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ∫ F, O F ∂(μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) + ε i / t)
    (hrefl : ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (nhds 0) →
      ∀ μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted
                    fun F ↦ t k * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      ∀ ν₀, IsIteratedLimit Filter.atTop μ ν₀ → ∀ (j : Fin 3) (a : ℤ), Odd a →
        MeasurePreserving (coordinateField j a 2)
          (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν₀) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
        ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
  intro O hOmem
  obtain ⟨cO, hcO⟩ := exists_lift_eq_of_mem_realTrigPolynomial hOmem
  obtain ⟨rO, -, hcube⟩ := exists_cellSet_subset_cube cO
  obtain ⟨h, hh, heven, h4, hrOh⟩ := exists_even_width h8 h𝒟 rO
  obtain ⟨v, hvev, hsupp', hcube'⟩ := exists_even_tiltTranslate_mem_frameCell hrOh hcube
  set O' : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) →ᵇ ℝ :=
    O.compContinuous ⟨translateField v 2, continuous_translateField v 2⟩ with hO'def
  have hO' : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (tiltTranslate v 2 cO) F = O' F :=
    fun F ↦ (lift_tiltTranslate v 2 cO F).trans ((hcO _).trans (by
      rw [fieldPull_translation_eq_translateField]
      rfl))
  obtain ⟨μ, ν₀, hμ, hν₀, hmem⟩ := exists_comparisonState_diagTorus hn h8 h𝒟 hh heven h4
    (A := ![0, 0, -1]) (fun j ↦ by simp) (tiltTranslate v 2 cO) hO' hsupp' hcube' hrOh hw hρ M hr
    (L := Filter.atTop) le_rfl
  refine ⟨ν₀, hmem, ?_⟩
  obtain ⟨ε, hε, hcmp⟩ := hfold h (tiltTranslate v 2 cO) O' rO _ hh heven h4 hO' hsupp' hcube'
    hrOh
  have hcomp : ∀ k, ∀ᶠ i in Filter.atTop,
      ∫ F, O' F ∂(μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
        ∫ F, O' F ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) +
          ε i / (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) k := fun k ↦
    hcmp _ (by positivity) (fun i ↦ μ i k) (hμ.mono fun i hi ↦ hi.elim fun iQ hi ↦
      hi.elim fun iW hi ↦ ⟨iQ, iW, hi k⟩)
  have hle := hν₀.integral_le hν O' hε hcomp
  have hinv₀ : MeasurePreserving (translateField v 2)
      (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν₀ :=
    measurePreserving_translateField_of_coordinateField (fun _ ↦ -1)
      (fun j ↦ hrefl h _ O' rO _ hh heven h4 hO' hsupp' hcube' hrOh _ (fun k ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat μ hμ ν₀ hν₀ j (-1) (by decide))
      (fun j ↦ hrefl h _ O' rO _ hh heven h4 hO' hsupp' hcube' hrOh _ (fun k ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat μ hμ ν₀ hν₀ j (-1 + 2) (by decide)) hvev
  have e1 : ∫ F, O' F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
      ∫ F, O F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
    have e := integral_map (μ := (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)))
      (hνtr v).measurable.aemeasurable O.continuous.aestronglyMeasurable
    rw [(hνtr v).map_eq] at e
    exact e.symm
  have e2 : ∫ F, O' F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
      ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
    have e := integral_map (μ := (ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)))
      hinv₀.measurable.aemeasurable O.continuous.aestronglyMeasurable
    rw [hinv₀.map_eq] at e
    exact e.symm
  rw [← e1, ← e2]
  exact hle

/-! ### The witness -/

/-- **`p` lies in the base cell** of `(diagFrame, (0, 0, -1), 64)`. -/
theorem witnessPlaquette_mem_frameCell_base :
    witnessPlaquette ∈ frameCell diagFrame ![0, 0, -1] (2 * ((32 : ℕ) : ℤ)) 0 2 := by
  have h0 : (0 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∉ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  intro a
  fin_cases a <;> refine ⟨?_, ?_⟩ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cellMin_diagFrame_zero,
      cellMax_diagFrame_zero, cellMin_diagFrame_one, cellMax_diagFrame_one, cellMin_diagFrame_two,
      cellMax_diagFrame_two, h0, h1, h2, ite_true, ite_false] <;>
    simp [witnessPlaquette]

/-- **The hypotheses of `exists_comparisonState_diagTorus` are satisfiable with a nonzero tilt**
(and those of `exists_even_tiltTranslate_mem_frameCell`): the sides `nᵢ = 2^{i+6}`, the width
`h = 32`, the offsets `A = (0, 0, -1)`, `O = 2 cos F_p` (`witnessTilt`) at the plaquette `p` of
the `01`-plane at `(8, 0, 8)` in the base cell and in the cube `(17/2, 1/2, 8) + [-½, ½]³`
(`r_O = ½`, `8 r_O + 8 = 12 < 32`), `w = 1`, `ρ = ½`, `r = 2π`. -/
theorem comparisonStateWitness :
    Filter.Tendsto (fun i : ℕ ↦ 2 ^ (i + 6)) Filter.atTop Filter.atTop ∧
    (∀ᶠ i in Filter.atTop, 8 ∣ 2 ^ (i + 6)) ∧
    {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ 2 ^ (i + 6)}.Infinite ∧ 0 < 32 ∧ Even 32 ∧
    (∀ᶠ i in Filter.atTop, 4 * 32 ∣ 2 ^ (i + 6)) ∧
    (∀ j, 2 * ((32 : ℕ) : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) j - (![0, 0, -1] : Fin 3 → ℤ) j) ∧
    (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom witnessTilt F =
      ((2 * Real.cos (F witnessPlaquette) : ℝ) : ℂ)) ∧
    (∀ β ∈ witnessTilt.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((32 : ℕ) : ℤ)) 0 2) ∧
    (∀ β ∈ witnessTilt.coeff.support, ∀ c ∈ β.support,
      cellSet c ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2)) ∧
    8 * (1 / 2 : ℝ) + 8 < ((32 : ℕ) : ℝ) ∧ (∀ i : Fin 4, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) i) ∧
    |(1 / 2 : ℝ)| < 1 ∧ (0 : ℝ) < 2 * Real.pi := by
  obtain ⟨hn, h8, h𝒟, hh, heven, h4, -⟩ := polynomialAprioriWitness
  refine ⟨hn, h8, h𝒟, hh, heven, h4, fun j ↦ by simp, lift_witnessTilt, fun β hβ c hc ↦ ?_,
    fun β hβ c hc ↦ ?_, by norm_num, fun _ ↦ one_pos, by norm_num [abs_of_pos],
    by positivity⟩
  · rw [mem_support_witnessTilt hβ hc]
    exact witnessPlaquette_mem_frameCell_base
  · rw [mem_support_witnessTilt hβ hc]
    exact cellSet_witnessPlaquette_subset

end AbelianGauge
