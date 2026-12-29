/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepDensityBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerMixtureStep

/-!
# The mixture of the density of several steps of the photon tower

At a positive lattice mass the density of `j + 1` steps is a constant times the integral over
the box of the tower of `j + 1` levels of `det B exp(-⟨Ψ̄', 𝒟 Ψ'⟩)`, `B` and `𝒟` the blocked and
the coarse operator of the tower: the product form of QED3_supplement.tex l.4545 with the weight
`𝗐 = C_N det B` of l.4557, here with the constant in closed form,
`C = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ / (b_{j+1}^{n} L^{(j+1) d})` (`T` the side of the fine torus,
`n` the number of modes of `(ℤ/N)³`, `d` the number of chamber modes of the fine torus). The
proof is an induction on the number of steps: the base in the coordinates of the tower and the
step of the mixture, the constants multiplied by field identities.

* `AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox`: the mixture, with the constant;
* `AbelianGauge.towerDensity_constant_ne_zero`: the constant is not zero for `μ > 0`;
* `AbelianGauge.div_mul_div_pow_succ`, `AbelianGauge.mul_inv_pow_eq_div_one_pow`,
  `AbelianGauge.mixtureConstant_succ_aux`: the identities of the constants;
* two compiled examples at two steps with two radii `p₀` (the top step) and `p₁`: the
  definition, by `rfl`, and the mixture.

Not here: a lattice mass `μ + m ≤ 0`; the cross-check of the constant through the block
marginals; a reading number of several steps.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466) and its proof, Steps 4 and 5 (l.4536–4557);
  Proposition 6.3, proof, Step 1 (l.4968–4983).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-! ### The constant of the mixture -/

/-- A field identity: the constant of `a` steps times the constant of the weight identity is the
constant of `a + 1` steps. -/
theorem div_mul_div_pow_succ {X b b' l : ℂ} (hb : b ≠ 0) (n n' a D : ℕ) :
    X / (b ^ n' * l ^ (a * D)) * (b ^ n' / (b' ^ n * l ^ D)) =
      X / (b' ^ n * l ^ ((a + 1) * D)) := by
  have hbn : b ^ n' ≠ 0 := pow_ne_zero _ hb
  rw [div_mul_div_comm, show X * b ^ n' = b ^ n' * X by ring,
    show b ^ n' * l ^ (a * D) * (b' ^ n * l ^ D) = b ^ n' * (b' ^ n * l ^ ((a + 1) * D)) by
      ring,
    mul_div_mul_left _ _ hbn]

/-- A field identity: the constant of one step, at the penalty `1`. -/
theorem mul_inv_pow_eq_div_one_pow (X l : ℂ) (n D : ℕ) :
    X * (l ^ D)⁻¹ = X / ((1 : ℂ) ^ n * l ^ ((0 + 1) * D)) := by
  rw [one_pow, one_mul, zero_add, one_mul, div_eq_mul_inv]

/-- **The constant of `a + 1` steps from the constant of `a` steps on the finer torus and the
constant of the weight identity**, with the two spellings `T = T'` of the fine torus. -/
theorem mixtureConstant_succ_aux (L : ℕ) {T T' : ℕ} [NeZero T] [NeZero T'] (h : T = T')
    (ρ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) {b : ℂ} (hb : b ≠ 0)
    (b' : ℂ) (n n' a : ℕ) :
    Complex.exp (-(εv * (T : ℂ) ^ 3)) *
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (b ^ n' * (L : ℂ) ^ (a * Fintype.card
          (((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)))) *
        (b ^ n' / (b' ^ n * (L : ℂ) ^ Fintype.card
          (((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)))) =
      Complex.exp (-(εv * (T' : ℂ) ^ 3)) *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T') chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q (chamberSeamField T' αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (b' ^ n * (L : ℂ) ^ ((a + 1) * Fintype.card
          (((Fin 3 → ZMod T') × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)))) := by
  subst h
  exact div_mul_div_pow_succ hb n n' a _

/-- **The constant of the mixture is not zero** at a positive reference mass: for `ρ ≥ 0`,
`L > 1` and `μ > 0`, at every depth, charge, character and vacuum energy. -/
theorem towerDensity_constant_ne_zero (L : ℕ) [NeZero L] (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) (j N : ℕ)
    [NeZero N] :
    (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
       (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
         ![6, 6 * √2, 6 * √2, 6] ρ
         (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
      (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
          Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
        (L : ℂ) ^ ((j + 1) * Fintype.card
          (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2))))) ≠ 0 := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hd := (isUnit_det_levelZero_chamberSeamField hγ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ L (towerSize L N j) hμ q αχ).1
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hd.ne_zero))
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (lt_of_lt_of_le
      (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))))

/-! ### The mixture -/

section Mixture

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **The density of `j + 1` steps is a constant times the integral over the box of the tower
of the Gaussians of its coarse operator, with the weight `det B`** (QED3_supplement.tex
l.4544–4557, `𝓕_k = ∫ ∏_j 1_{Box_j} dμ_I 𝗐 exp(-⟨Ψ̄, 𝒟 Ψ⟩)`, `𝗐 = C_N det B`; Theorem 5.16,
l.4458–4465, unnormalised): for `ρ ≥ 0`, `L > 1` and a positive lattice mass `μ + m`, at every
reference mass, depth, radii and terminal field,
`𝓕_{j+1}(A) = C ∫_{Box} det B(A, z) exp(-⟨Ψ̄', 𝒟(A, z) Ψ'⟩) dμ_I(z)`, the box `towerBox` of the
tower of `j + 1` levels above `(ℤ/N)³` in its basis coordinates, `B` and `𝒟` the blocked and
the coarse operator of that tower at the lattice mass `μ + m` and the link fluctuations `E z`,
with the constant
`C = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ / (b_{j+1}^{n} L^{(j+1) d})`: `T = L^{j+1} N` the side of the
fine torus, `n` the number of modes of `(ℤ/N)³`, `d` the number of chamber modes of the fine
torus, `b_{j+1}` the penalty of the tower. `C` does not depend on the terminal field or on the
radii; it is not zero for `μ > 0` (`towerDensity_constant_ne_zero`). No hypothesis on the
reference mass: where its determinant vanishes both sides are `0`. No positivity of the radii
is assumed. -/
theorem towerDensity_eq_smul_setIntegral_towerBox (hL : 1 < L) (hρ : 0 ≤ ρ) (hm : 0 < μ + m)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m j N qb A =
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  induction j generalizing N with
  | zero =>
    have hb1 : ((blockPenaltyCoeff (L : ℝ) (0 + 1) : ℝ) : ℂ) = 1 := by
      rw [zero_add, blockPenaltyCoeff_one hL1.ne', Complex.ofReal_one]
    rw [towerDensity_zero,
      towerStepDensity_eq_smul_setIntegral_towerBox L N rfl bE hL hρ q αχ μ εv hm qb A]
    congr 1
    rw [hb1]
    exact mul_inv_pow_eq_div_one_pow _ _ _ _
  | succ j ih =>
    have hb : ((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
        (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).ne'
    rw [towerDensity_succ]
    simp only [ih]
    rw [stepTransform_one_smul,
      stepTransform_setIntegral_towerBox_det_smul_exp L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        bE hγ (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL
        (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q αχ hm qb A, smul_smul]
    congr 1
    exact mixtureConstant_succ_aux L (towerSize_succ' (j + 1)).symm ρ q αχ μ εv hb _ _ _
      (j + 1)

/-- The definition at depth two with two radii: the top step, of level one, has the box radius
`p₀` and the step below it the radius `p₁`. -/
example (N : ℕ) [NeZero N] (p₀ p₁ : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m (0 + 1) N ![p₀, p₁] A =
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L N)
        (chamberStepBlockPhase L (0 + 1) N (q * towerCurlScale L (Fin 3) (0 + 1))
          ((towerCurlScale L (Fin 3) (0 + 1))⁻¹ • αχ)
          ((towerCurlScale L (Fin 3) (0 + 1 + 1))⁻¹ • A) 0)
        (1 / L) L
        (chamberStepOutgoingPhase L (0 + 1) N (q * towerCurlScale L (Fin 3) (0 + 1))
          ((towerCurlScale L (Fin 3) (0 + 1 + 1))⁻¹ • A))
        (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          towerStepDensity L (L * N) rfl bE ρ p₁ q αχ μ εv m
            (blockMinimizer L N (0 + 1) A + sliceSqrt (Fin 3) L N (0 + 1) *ᵥ
              (sliceBasis N bE *ᵥ z₀))) :=
  rfl

/-- The mixture of two steps at two radii `p₀` (the top step) and `p₁`: the box of the tower of
two levels with the radii `![p₀, p₁]`. -/
example (hL : 1 < L) (hρ : 0 ≤ ρ) (hm : 0 < μ + m) (N : ℕ) [NeZero N] (p₀ p₁ : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerDensity L bE ρ q αχ μ εv m (0 + 1) N ![p₀, p₁] A =
      (Complex.exp (-(εv * ((towerSize L N (0 + 1 + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (0 + 1 + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (0 + 1 + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (0 + 1 + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((0 + 1 + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (0 + 1 + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (0 + 1 + 1) N ![p₀, p₁],
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (0 + 1 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1 + 1) N z ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (0 + 1 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1 + 1) N z ⟨i, l⟩)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  towerDensity_eq_smul_setIntegral_towerBox L bE ρ q αχ μ εv m hL hρ hm (0 + 1) N ![p₀, p₁] A

end Mixture

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.div_mul_div_pow_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_mul_div_pow_succ

/-- info:
'AbelianGauge.mul_inv_pow_eq_div_one_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_inv_pow_eq_div_one_pow

/-- info:
'AbelianGauge.mixtureConstant_succ_aux'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mixtureConstant_succ_aux

/-- info:
'AbelianGauge.towerDensity_constant_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_constant_ne_zero

/-- info:
'AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox
