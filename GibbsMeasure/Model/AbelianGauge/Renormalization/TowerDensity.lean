/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepDensity

/-!
# The density of several steps of the photon tower

`AbelianGauge.towerDensity` is the nested block transformation `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0`
(QED3_supplement.tex l.4981, Proposition 6.3, proof, Step 1): by recursion on the number of
steps, the block transformation of the top step applied to the densities of one step fewer on
the finer torus. The product form over the box of the tower (l.4545) is a theorem about it, not
its definition.

* `AbelianGauge.towerDensity`: the definition; `AbelianGauge.towerDensity_zero`,
  `AbelianGauge.towerDensity_succ`: its two equations, by `rfl`;
* `AbelianGauge.towerDensity_zero_eq`,
  `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerDensity_zero`: the density of
  one step at any spelling of the fine torus; the left side of the carrier's level-zero exact
  step, at the zero external connection, is `e^{∑ 𝔓}` times the density of one step;
* `AbelianGauge.towerDensity_succ_smul`: the top step in the source's units: at the terminal
  field `c_{j+2} A'` it is the block transformation with the step data at `A'` of the densities
  at `c_{j+1}` times the photon block fields of the source;
* `AbelianGauge.exists_ne_zero_towerDensity_eq_smul`: THE SCALAR LAW at every depth: for
  positive reference masses the density depends on the reference mass and the vacuum energy
  through a nonzero scalar that is constant in the radii and in the terminal field, at every
  real lattice mass.

No reading number is defined here.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Step 4 (l.4536–4547); Proposition 6.3, proof,
  Steps 1 and 2 (l.4968–4994).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-! ### The curvature scale as a real power -/

/-- **The curvature scale at `d = 3` as a real power**: `c_k = (L^k)^{1/2}`. -/
theorem towerCurlScale_fin_three_eq_rpow {L : ℕ} [NeZero L] (k : ℕ) :
    towerCurlScale L (Fin 3) k = ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h1 : (L : ℝ) ^ (4 * k) / (L : ℝ) ^ (Fintype.card (Fin 3) * k) = (L : ℝ) ^ k := by
    rw [Fintype.card_fin, show 4 * k = k + 3 * k by ring, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ hL0), mul_one]
  rw [towerCurlScale, h1, Real.sqrt_eq_rpow]

/-! ### The density of `j + 1` steps -/

section TowerDensity

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **The density of `j + 1` steps of the photon tower** `𝓕_{j+1} = 𝐓_j ⋯ 𝐓_0 𝓕_0`
(QED3_supplement.tex l.4981, with `𝓕_0` of l.4541 and `𝐓_k` of QED3.tex l.10666–10682), at a
terminal field `A` on `(ℤ/N)³` in the tower's units, by recursion on the number of steps:

* ONE step: the level-one density `towerStepDensity` of the one-step tower above `(ℤ/N)³`, the
  fine torus in the tower's own spelling `towerSize L N 1`;
* `j + 2` steps: the block transformation of the TOP step - level `j + 1`, with the source's
  data of that level: the charge `q c_{j+1}`, the character `c_{j+1}⁻¹ α_χ`, the field
  `c_{j+2}⁻¹ A`, `c_i = towerCurlScale L (Fin 3) i`, the zero external connection, `c_k = 1`,
  `b_L = 1 / L` - of the densities of `j + 1` steps above `(ℤ/L N)³` at the terminal fields
  `A^min(A) + Sq E z₀`, `z₀` the photon coordinates of the top step.

COUNT: the argument `j` gives `j + 1` steps; no density of zero steps has this type (the
level-zero density lives on the chamber sites). RADII: `qb 0` is the radius of the box of the
TOP step, the one next to the terminal field, and `Fin.tail qb` goes to the tower below it (the
convention of `towerBox`). DATA: `L`, the basis `bE` of the photon slice, `ρ`, the level-zero
charge `q` and character `α_χ`, the reference mass `μ`, the vacuum energy `ε^v`, the real added
mass `m` (the lattice mass is `μ + m`), `j`, `N`, the radii, the terminal field. FROZEN:
dimension three, the chamber spin matrices and the standard weights, the weight `1` of the even
algebra, the standard Gaussian of the photon coordinates, no external family and the zero
external connection (l.4537, l.4543), the print's `b = 1`. The orders of the generators are two
families of linear orders, on the unit sites and on the chamber sites of every torus.

TWO JUNK VALUES. (i) Where the reference determinant `det (D_0(A_χ) + μ)` vanishes the
level-zero density, hence this density, is `0`; `μ > 0` with `ρ ≥ 0` excludes it
(`isUnit_det_levelZero_chamberSeamField`). (ii) For `j ≥ 1` the box integral of a family of
densities that is not integrable is `0` (the Bochner integral); no hypothesis of this file
excludes it, and no statement of this file assumes or proves integrability of the families. -/
def towerDensity : (j N : ℕ) → [NeZero N] → (Fin (j + 1) → ℝ) →
    (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
    WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1
  | 0, N, _, qb, A => towerStepDensity L N rfl bE ρ (qb 0) q αχ μ εv m A
  | j + 1, N, _, qb, A =>
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 (qb 0) (torusBlockIndex L N)
      (chamberStepBlockPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
        ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • αχ)
        ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A) 0)
      (1 / L) L
      (chamberStepOutgoingPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
        ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A))
      (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
        towerDensity j (L * N) (Fin.tail qb)
          (blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ
            (sliceBasis N bE *ᵥ z₀)))

/-- **The density of one step** is the level-one density of the one-step tower at the radius
`qb 0`, the fine torus in the spelling `towerSize L N 1`. -/
theorem towerDensity_zero (N : ℕ) [NeZero N] (qb : Fin (0 + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m 0 N qb A =
      towerStepDensity L N rfl bE ρ (qb 0) q αχ μ εv m A :=
  rfl

/-- **The density of `j + 2` steps** is the block transformation of the top step, of level
`j + 1` and radius `qb 0`, of the densities of `j + 1` steps above `(ℤ/L N)³` with the radii
`Fin.tail qb`, at the terminal fields `A^min(A) + Sq E z₀`. -/
theorem towerDensity_succ (j N : ℕ) [NeZero N] (qb : Fin (j + 1 + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m (j + 1) N qb A =
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (qb 0) (torusBlockIndex L N)
        (chamberStepBlockPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
          ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • αχ)
          ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A) 0)
        (1 / L) L
        (chamberStepOutgoingPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
          ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A))
        (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          towerDensity L bE ρ q αχ μ εv m j (L * N) (Fin.tail qb)
            (blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ
              (sliceBasis N bE *ᵥ z₀))) :=
  rfl

/-- **The density of one step at any spelling of the fine torus**: for every side `T` with a
proof `hT : towerSize L N 1 = T`, it is the level-one density at `hT` (the order of the family
at `T`). -/
theorem towerDensity_zero_eq (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : towerSize L N 1 = T)
    (qb : Fin (0 + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m 0 N qb A =
      towerStepDensity L N hT bE ρ (qb 0) q αχ μ εv m A :=
  (towerStepDensity_eq_rfl L N bE hT ρ (qb 0) q αχ μ εv m A).symm

/-- **The left side of the carrier's level-zero exact step is the density of one step**
(QED3.tex l.10666–10682; the left side of
`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det` at the zero
external connection, the fine side in its spelling `L ^ 0 * (L * N)`): for every family of
polymers and external family `𝔓`, box radius `p₀` and level-one field `A'` of the source, the
block transformation of the level-zero densities at the photon block fields is
`exp(∑_X 𝔓(X, 0))` times the density of one step at the terminal field `c_1 A'`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_smul_towerDensity_zero (N : ℕ) [NeZero N]
    (p₀ : ℝ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (h₀ : L ^ 0 * (L * N) = L * N)
    (h₁ : L * N = L ^ 0 * (L * N)) (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' 0 (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 N q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L N 0 bE A' z))
          (connectionScale L (L ^ 0) N (0, 0)).1) =
      Complex.exp (∑ X ∈ Pol, 𝔓 X 0) •
        towerDensity L bE ρ q αχ μ εv m 0 N (fun _ ↦ p₀)
          (towerCurlScale L (Fin 3) 1 • A') :=
  (stepTransform_chamberLevelZeroDensity_eq_smul_towerStepDensity L N bE ρ p₀ q αχ μ εv m Pol 𝔓
    A' h₀ h₁ h₂).trans (congrArg (fun x ↦ Complex.exp (∑ X ∈ Pol, 𝔓 X 0) • x)
      (towerStepDensity_eq_rfl L N bE h₂ ρ p₀ q αχ μ εv m (towerCurlScale L (Fin 3) 1 • A')))

/-- **The top step in the source's units** (the shape of the left side of the carrier's step at
a level `k ≥ 1`, `stepTransform_chamberInputDensity_eq_blockTransform`, at the zero external
connection): at the terminal field `c_{j+2} A'` the density of `j + 2` steps is the block
transformation, with the step data of level `j + 1` at the field `A'` of the source, the charge
`q c_{j+1}` and the character `c_{j+1}⁻¹ α_χ`, of the densities of `j + 1` steps at `c_{j+1}`
times the photon block fields `A_{j+1}(z₀)` of the source (`chamberBlockField`). -/
theorem towerDensity_succ_smul (j N : ℕ) [NeZero N] (qb : Fin (j + 1 + 1) → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m (j + 1) N qb (towerCurlScale L (Fin 3) (j + 1 + 1) • A') =
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (qb 0) (torusBlockIndex L N)
        (chamberStepBlockPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
          ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • αχ) A' 0)
        (1 / L) L
        (chamberStepOutgoingPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1)) A')
        (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          towerDensity L bE ρ q αχ μ εv m j (L * N) (Fin.tail qb)
            (towerCurlScale L (Fin 3) (j + 1) • chamberBlockField L N (j + 1) bE A' z₀)) := by
  have hc : towerCurlScale L (Fin 3) (j + 1 + 1) ≠ 0 := (towerCurlScale_pos (j + 1 + 1)).ne'
  have hfield : ∀ z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      blockMinimizer L N (j + 1) (towerCurlScale L (Fin 3) (j + 1 + 1) • A') +
          sliceSqrt (Fin 3) L N (j + 1) *ᵥ (sliceBasis N bE *ᵥ z₀) =
        towerCurlScale L (Fin 3) (j + 1) • chamberBlockField L N (j + 1) bE A' z₀ := fun z₀ ↦ by
    rw [towerCurlScale_fin_three_eq_rpow, towerCurlScale_fin_three_eq_rpow]
    exact (rpow_smul_chamberBlockField L N (j + 1) bE A' z₀).symm
  rw [towerDensity_succ, inv_smul_smul₀ hc]
  simp only [hfield]

/-- **The scalar law at every depth** (QED3_supplement.tex l.4969–4973 with l.4981–4983, "each
map `𝐓_j` is linear", "up to a positive factor"): for `ρ ≥ 0`, positive reference masses `μ`,
`μ'` and real added masses with one lattice mass `μ + m = μ' + m'`, of any sign, there is
`c ≠ 0`, chosen before the radii and the terminal field, with
`𝓕_{j+1}(μ, ε^v, m) = c 𝓕_{j+1}(μ', ε^v', m')` at all radii and terminal fields. No
integrability is used: a scalar of the family comes out of each block transformation. -/
theorem exists_ne_zero_towerDensity_eq_smul (hρ : 0 ≤ ρ) (hμ : 0 < μ) {μ' : ℝ}
    (hμ' : 0 < μ') {m' : ℝ} (h : μ + m = μ' + m') (εv' : ℂ) (j N : ℕ) [NeZero N] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      towerDensity L bE ρ q αχ μ εv m j N qb A =
        c • towerDensity L bE ρ q αχ μ' εv' m' j N qb A := by
  induction j generalizing N with
  | zero =>
    obtain ⟨c, hc, hX⟩ :=
      exists_ne_zero_towerStepDensity_eq_smul L N rfl bE hρ q αχ hμ hμ' h εv εv'
    exact ⟨c, hc, fun qb A ↦ hX (qb 0) A⟩
  | succ j ih =>
    obtain ⟨c, hc, hX⟩ := ih (L * N)
    refine ⟨c, hc, fun qb A ↦ ?_⟩
    rw [towerDensity_succ, towerDensity_succ]
    simp only [hX]
    exact stepTransform_one_smul c _ _ _ _ _ _ _

end TowerDensity

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerCurlScale_fin_three_eq_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCurlScale_fin_three_eq_rpow

/-- info:
'AbelianGauge.towerDensity_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_zero

/-- info:
'AbelianGauge.towerDensity_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_succ

/-- info:
'AbelianGauge.towerDensity_zero_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_zero_eq

/-- info:
'AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerDensity_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerDensity_zero

/-- info:
'AbelianGauge.towerDensity_succ_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_succ_smul

/-- info:
'AbelianGauge.exists_ne_zero_towerDensity_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_ne_zero_towerDensity_eq_smul
