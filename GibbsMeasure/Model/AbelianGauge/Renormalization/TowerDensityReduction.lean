/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReading

/-!
# A flow of block transformations is a scalar times the density of the tower: a reduction

QED3_supplement.tex l.4977–4983 (Proposition 6.3, proof, Step 1): along the flow the density
after `k` steps is `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` up to a scalar, because each step is the block
transformation of the step before it (QED3.tex eq:rg-step-block-transformation, l.10666–10682).
`towerDensity_eq_of_stepTransform` is that statement as a REDUCTION, NOT the source statement,
in the shape of the carrier's iteration of the integrated step
(`towerFineDensity_eq_of_integratedStep_depth`). The densities of the flow are an abstract
family `F d`, indexed by the depth `d` below the terminal level (`d = 0` the terminal level, the
step at depth `d` is at level `j - d`), on the tori `(ℤ/towerSize L N d)³`, in the source's
units. Its premises, named first:

* `hstep`: for `d < j` and `A'` in the domain `Dom d`, `F d A'` is the block transformation of
  level `j - d`, at the radius `r d`, the charge `q c_{j-d}`, the character `c_{j-d}⁻¹ α_χ` and
  the zero external connection, of the family `F (d + 1)` at the photon block fields
  `A_{j-d}(A', ζ)` (`chamberBlockField`): the shape of the left side of the carrier's step at a
  level `≥ 1` (`stepTransform_chamberInputDensity_eq_blockTransform`), with an abstract family;
* `hbase`: for `A'` in `Dom j`, `F j A'` is `s₀` times the left side of the carrier's level-zero
  step (the fine side spelled `L ^ 0 * (L N_j)`) at the radius `r j`, with an external family
  `𝔓` and the zero external connection;
* `hP`: the block fields of the step at depth `d < j` on its box lie in `Dom (d + 1)`.

Conclusion: `F 0 A = s₀ e^{∑_X 𝔓(X, 0)} 𝓕_{j+1}((L^{j+1})^{1/2} A)` for `A ∈ Dom 0`, the density
`towerDensity` of `j + 1` steps with the radii `r 0, …, r j` (top first). The scalar does not
depend on `A`, on the depth or on the radii. No integrability premise, no sign of the lattice
mass, every reference mass, every character (the antiperiodic ones are instances), every vacuum
energy: the identities hold pointwise on the boxes, and a scalar comes out of each block
transformation (`stepTransform_one_smul`). The identification of the carrier's flow densities
with such a family on the source domains is the instance, owed; it is not proved here.

* `AbelianGauge.stepTransform_congr_of_eqOn`: two families equal on the box have the same block
  transformation;
* `AbelianGauge.towerDensity_eq_of_stepTransform_depth`: the iteration at every depth, with the
  base in the tower's units;
* `AbelianGauge.towerDensity_eq_of_stepTransform`: the reduction at the terminal level, with the
  base as the carrier's level-zero left side;
* `AbelianGauge.quadraticReading_val_eq_towerReading_of_stepTransform`: for `s₀ ≠ 0` the reading
  of the flow density `F 0 A` at every vector is the reading number `towerReading` of the tower
  at `(L^{j+1})^{1/2} A`, at every real lattice mass.

The sides need no relabelling: the torus above `(ℤ/towerSize L N d)³` has the side
`L * towerSize L N d`, which is `towerSize L N (d + 1)` by definition; the radii are matched
pointwise (`∀ k, qb k = r (d + k)`), as in the carrier's iteration.

## References

* QED3_supplement.tex: Proposition 6.3, proof, Steps 1 and 2 (l.4968–4994).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section Congr

variable {s : Type*} [DecidableEq s] [Fintype s] {B : Type*} [Fintype B]
  [LinearOrder (B × s)] {B' : Type*} [DecidableEq B'] [Fintype B'] [LinearOrder (B' × s)]
  {Λ : Type*} [Fintype Λ]

/-- **Two families equal on the box have the same block transformation**: the block
transformation integrates the family over the box `[-p₀, p₀]^Λ` only. No integrability is
used. -/
theorem stepTransform_congr_of_eqOn (ck : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ)
    (L : ℕ) (ω : B' → ℂˣ) {F G : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (h : Set.EqOn F G (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)) :
    stepTransform ck p₀ π χ bL L ω F = stepTransform ck p₀ π χ bL L ω G := by
  simp only [stepTransform, WeightedEven.blockTransform]
  congr 1
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun ζ hζ ↦ by rw [h hζ]

end Congr

section Reduction

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **The iteration of the block transformations at every depth**: under the steps `hstep` at
every depth `d < j` (at the level `j - d`), the domain preservation `hP` and the base `hbase`
at depth `j` in the tower's units, the density at depth `d` is `s` times the density of the
`i + 1` steps below it, `d + i = j`, at the field `(L^{i+1})^{1/2} A`, for any radii `qb` equal
to `r (d + k)` at `k`. -/
theorem towerDensity_eq_of_stepTransform_depth (j N : ℕ) [NeZero N]
    (F : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (towerSize L N d)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2)) 1)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (s : ℂ)
    (hstep : ∀ d, d < j → ∀ A' ∈ Dom d,
      F d A' = stepTransform (s := Fin 2 ⊕ Fin 2) 1 (r d) (torusBlockIndex L (towerSize L N d))
        (chamberStepBlockPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) ((towerCurlScale L (Fin 3) (j - d))⁻¹ • αχ) A'
          0)
        (1 / L) L
        (chamberStepOutgoingPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) A')
        (fun ζ : (Fin 3 → ZMod (towerSize L N d)) × κb ⊕
            NoncentralFace (Fin 3) L (towerSize L N d) → ℝ ↦
          F (d + 1) (chamberBlockField L (towerSize L N d) (j - d) bE A' ζ)))
    (hbase : ∀ A' ∈ Dom j, F j A' = s • towerDensity L bE ρ q αχ μ εv m 0 (towerSize L N j)
      (fun _ ↦ r j) (towerCurlScale L (Fin 3) 1 • A'))
    (hP : ∀ d, d < j → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (j - d) bE A' ζ ∈ Dom (d + 1)) :
    ∀ i d, d + i = j → ∀ qb : Fin (i + 1) → ℝ, (∀ k, qb k = r (d + k)) → ∀ A ∈ Dom d,
      F d A = s • towerDensity L bE ρ q αχ μ εv m i (towerSize L N d) qb
        (towerCurlScale L (Fin 3) (i + 1) • A) := by
  intro i
  induction i with
  | zero =>
    intro d hd qb hqb A hA
    have hdj : d = j := by omega
    subst hdj
    have hq0 : qb 0 = r d := (hqb 0).trans (by simp)
    change F d A = s • towerDensity L bE ρ q αχ μ εv m 0 (towerSize L N d) qb
      (towerCurlScale L (Fin 3) 1 • A)
    rw [hbase A hA, towerDensity_zero, towerDensity_zero, hq0]
  | succ i ih =>
    intro d hd qb hqb A hA
    have hdj : d < j := by omega
    have hji : j - d = i + 1 := by omega
    have hs := hstep d hdj A hA
    rw [hji] at hs
    have hq0 : qb 0 = r d := (hqb 0).trans (by simp)
    rw [hs, towerDensity_succ_smul, hq0, ← stepTransform_one_smul]
    refine stepTransform_congr_of_eqOn _ _ _ _ _ _ _ fun ζ hζ ↦ ?_
    have hP' := hP d hdj A hA ζ hζ
    rw [hji] at hP'
    exact ih (d + 1) (by omega) (Fin.tail qb)
      (fun k ↦ (hqb k.succ).trans (congrArg r (by rw [Fin.val_succ]; omega))) _ hP'

/-- **REDUCTION of the flow's density to the density of the tower** (QED3_supplement.tex
l.4977–4983; QED3.tex l.10666–10682) — NOT the source statement: on the steps `hstep` at the
levels `j - d ≥ 1`, the level-zero base `hbase` (`s₀` times the left side of the carrier's
level-zero step at the radius `r j`, the fine side spelled `L ^ 0 * (L N_j)`, any external family
`𝔓`) and the domain preservation `hP`, for every `A ∈ Dom 0` the density of the flow at the
terminal level is `s₀ e^{∑_X 𝔓(X, 0)}` times `towerDensity` of `j + 1` steps with the radii
`r 0, …, r j` at `(L^{j+1})^{1/2} A`. No integrability and no sign of the lattice mass is
assumed. -/
theorem towerDensity_eq_of_stepTransform (j N : ℕ) [NeZero N]
    (F : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (towerSize L N d)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2)) 1)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (s₀ : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * towerSize L N j))) (Fin 3) → ℂ) →
      ℂ)
    (h₀ : L ^ 0 * (L * towerSize L N j) = L * towerSize L N j)
    (h₁ : L * towerSize L N j = L ^ 0 * (L * towerSize L N j))
    (hstep : ∀ d, d < j → ∀ A' ∈ Dom d,
      F d A' = stepTransform (s := Fin 2 ⊕ Fin 2) 1 (r d) (torusBlockIndex L (towerSize L N d))
        (chamberStepBlockPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) ((towerCurlScale L (Fin 3) (j - d))⁻¹ • αχ) A'
          0)
        (1 / L) L
        (chamberStepOutgoingPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) A')
        (fun ζ : (Fin 3 → ZMod (towerSize L N d)) × κb ⊕
            NoncentralFace (Fin 3) L (towerSize L N d) → ℝ ↦
          F (d + 1) (chamberBlockField L (towerSize L N d) (j - d) bE A' ζ)))
    (hbase : ∀ A' ∈ Dom j, F j A' = s₀ •
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (r j)
        (fun x : ChamberSite (L ^ 0 * (L * towerSize L N j)) ↦
          torusBlockIndex L (towerSize L N j) (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 (towerSize L N j) q αχ A' 0 (siteCast h₀ x.1))
        (1 / L) L (chamberStepOutgoingPhase L 0 (towerSize L N j) q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * towerSize L N j)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L (towerSize L N j) 0 bE A' z))
          (connectionScale L (L ^ 0) (towerSize L N j) (0, 0)).1))
    (hP : ∀ d, d < j → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (j - d) bE A' ζ ∈ Dom (d + 1)) :
    ∀ A ∈ Dom 0, F 0 A = (s₀ * Complex.exp (∑ X ∈ Pol, 𝔓 X 0)) •
      towerDensity L bE ρ q αχ μ εv m j N (fun k ↦ r k)
        (towerCurlScale L (Fin 3) (j + 1) • A) := by
  have hbase' : ∀ A' ∈ Dom j, F j A' = (s₀ * Complex.exp (∑ X ∈ Pol, 𝔓 X 0)) •
      towerDensity L bE ρ q αχ μ εv m 0 (towerSize L N j) (fun _ ↦ r j)
        (towerCurlScale L (Fin 3) 1 • A') := by
    intro A' hA'
    rw [hbase A' hA', ← smul_smul]
    exact congrArg (s₀ • ·) (stepTransform_chamberLevelZeroDensity_eq_smul_towerDensity_zero L
      bE ρ q αχ μ εv m (towerSize L N j) (r j) Pol 𝔓 A' h₀ h₁ h₁)
  intro A hA
  exact towerDensity_eq_of_stepTransform_depth L bE ρ q αχ μ εv m j N F Dom r _ hstep hbase' hP
    j 0 (zero_add j) (fun k ↦ r k) (fun k ↦ congrArg r (zero_add _).symm) A hA

/-- **The reading of the flow's density is the reading number of the tower, at every real
lattice mass** (QED3_supplement.tex l.4985–4994: `𝗓_k` is read from the flow's density): under
the premises of `towerDensity_eq_of_stepTransform` and `s₀ ≠ 0`, for every `A ∈ Dom 0` and every
vector `v`, the reading of `F 0 A` is `towerReading` of `j + 1` steps with the radii
`r 0, …, r j` at `(L^{j+1})^{1/2} A`, on the terminal torus spelled `towerSize L N 0` (which is
`N`). No sign of the lattice mass is assumed; where the scalar part vanishes both are `0`. -/
theorem quadraticReading_val_eq_towerReading_of_stepTransform (j N : ℕ) [NeZero N]
    (F : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (towerSize L N d)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2)) 1)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * towerSize L N j))) (Fin 3) → ℂ) →
      ℂ)
    (h₀ : L ^ 0 * (L * towerSize L N j) = L * towerSize L N j)
    (h₁ : L * towerSize L N j = L ^ 0 * (L * towerSize L N j))
    (hstep : ∀ d, d < j → ∀ A' ∈ Dom d,
      F d A' = stepTransform (s := Fin 2 ⊕ Fin 2) 1 (r d) (torusBlockIndex L (towerSize L N d))
        (chamberStepBlockPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) ((towerCurlScale L (Fin 3) (j - d))⁻¹ • αχ) A'
          0)
        (1 / L) L
        (chamberStepOutgoingPhase L (j - d) (towerSize L N d)
          (q * towerCurlScale L (Fin 3) (j - d)) A')
        (fun ζ : (Fin 3 → ZMod (towerSize L N d)) × κb ⊕
            NoncentralFace (Fin 3) L (towerSize L N d) → ℝ ↦
          F (d + 1) (chamberBlockField L (towerSize L N d) (j - d) bE A' ζ)))
    (hbase : ∀ A' ∈ Dom j, F j A' = s₀ •
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (r j)
        (fun x : ChamberSite (L ^ 0 * (L * towerSize L N j)) ↦
          torusBlockIndex L (towerSize L N j) (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 (towerSize L N j) q αχ A' 0 (siteCast h₀ x.1))
        (1 / L) L (chamberStepOutgoingPhase L 0 (towerSize L N j) q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * towerSize L N j)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L (towerSize L N j) 0 bE A' z))
          (connectionScale L (L ^ 0) (towerSize L N j) (0, 0)).1))
    (hP : ∀ d, d < j → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (j - d) bE A' ζ ∈ Dom (d + 1)) :
    ∀ A ∈ Dom 0, ∀ v : (Fin 3 → ZMod (towerSize L N 0)) × (Fin 2 ⊕ Fin 2) → ℂ,
      quadraticReading v (WeightedEven.val _ 1 (F 0 A)) =
        towerReading L bE ρ q αχ μ εv m j (towerSize L N 0) (fun k ↦ r k)
          (towerCurlScale L (Fin 3) (j + 1) • A) v := by
  intro A hA v
  have h : F 0 A = (s₀ * Complex.exp (∑ X ∈ Pol, 𝔓 X 0)) •
      towerDensity L bE ρ q αχ μ εv m j (towerSize L N 0) (fun k ↦ r k)
        (towerCurlScale L (Fin 3) (j + 1) • A) :=
    towerDensity_eq_of_stepTransform L bE ρ q αχ μ εv m j N F Dom r s₀ Pol 𝔓 h₀ h₁ hstep hbase
      hP A hA
  rw [towerReading, h, map_smul, quadraticReading_smul v
    (mul_ne_zero hs₀ (Complex.exp_ne_zero (∑ X ∈ Pol, 𝔓 X 0)))]

end Reduction

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.stepTransform_congr_of_eqOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stepTransform_congr_of_eqOn

/-- info:
'AbelianGauge.towerDensity_eq_of_stepTransform_depth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_of_stepTransform_depth

/-- info:
'AbelianGauge.towerDensity_eq_of_stepTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_of_stepTransform

/-- info:
'AbelianGauge.quadraticReading_val_eq_towerReading_of_stepTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_val_eq_towerReading_of_stepTransform
