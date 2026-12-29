/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Symmetry
public import GibbsMeasure.Model.ChamberDirac.Determinant
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# The finite-volume law of the photon and the chamber fermion

On a finite quotient `X` of `ℤ^{n+1}` (through `p`, with the unit steps `p eᵢ`; [Q]'s torus is
`X = ℤ³ ⧸ Γ`), the configurations `Configuration _ r 1` of `AbelianGauge.Configuration` are the
real link potentials `A` and closed integer plaquette fluxes `z` modulo the integer shifts
(`r = 2π/q`). This file owns the finite-volume law of the photon coupled to the chamber fermion of
`Model/ChamberDirac`: its weight, its normalization at every real mass, its expectations, and its
symmetries.

## The formulas transcribed

From *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions* ([Q] §§2.1,
2.3–2.4) and its manuscript ([M] Definitions 2.6–2.11, Lemma 2.12, Theorem 3.4).

* (2.3) `F = dA + (2π/q) z`, `u_b = exp(i q A(b))`: both independent of the representative.
* (2.16)–(2.17) `∫_𝕋 e^{-S_𝕋(A)} = det 𝒟_A^𝕋`, and
  `Z_𝕋[G] = ∫_{Conf(Γ)} e^{-‖F‖²/2} ∫_𝕋 e^{-S_𝕋(A)} G(A, z) d(A, z)`; for a scalar `G` the inner
  integral is `G(A, z) det 𝒟_A^𝕋`.
* Proposition 2.2, (2.18): `det 𝒟_A^𝕋 = |det 𝒟̄_A^𝕋|² ≥ 0`,
  `‖𝒟_A^𝕋‖ ≤ |M| + ((1 + ρ)/2) ∑ᵢ wᵢ`; the determinant is not identically zero, for every real `M`.
* Proposition 2.3, (2.22): `r_q^{3V} e^{-6 r_q² V} C_*^V ≤ Z_𝕋[1] ≤
  (r_q C_q)^{3V} (|M| + ((1 + ρ)/2) ∑ᵢ wᵢ)^{192V}`; so `E_𝕋[G] = Z_𝕋[G] / Z_𝕋[1]` is a probability
  law on scalar observables, with density `e^{-‖F‖²/2} det 𝒟_A^𝕋 / Z_𝕋[1]`.
* §2.4: gauge covariance `U_{A - dλ}(x, x') = e^{iqλ(π x)} U_A(x, x') e^{-iqλ(π x')}`; all
  translations preserve `𝕋`, and `μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋`; charge conjugation
  `C (𝒟_A^𝕋)ᵀ C⁻¹ = 𝒟_{-A}^𝕋`, and `(A, z) ↦ (-A, -z)` preserves the configuration measure and
  sends `F` to `-F`.
* [M] Lemma 2.12: the functional converges absolutely for bounded insertions; [M] Theorem 3.4:
  `Z_𝕋 > 0` for every real mass.

## Lean objects

* `linkField c = toCircle ∘ phase c`: `u_b = exp(2πi A(b) / r)`, the `U(1)` link field of
  `chamberDirac`. It is a function of the configuration, so the integer shifts act trivially by
  construction (`linkField_mk_add_integerShift`).
* The boundary character `χ` of [Q]'s `𝕋 = (Γ, χ)` enters as a fixed background link field `τ`:
  the chamber Dirac matrix is taken in `τ * linkField c` (`τ = 1` for periodic fermions). For a
  mirror of a split torus the background `τ₀ · seam` of a chamber mirror carries the adapted
  character `χ(g₀) = -1`: a gauge transformation moves the seam onto the bonds crossing the upper
  mirror (`AffineSignedPerm.ChamberMirror`, `Model/ChamberDirac/Mirror`). On the rectangular
  cubic tori and on `D(a, b, c)` the backgrounds of the boundary characters are the seam
  backgrounds `cubicBackground`, `diagTorusBackground`, whose holonomies around the period loops
  are the character values (`prod_cubicBackground_line`, `Model/AbelianGauge/DiagonalCharacter`).
* `photonFermionWeight p σ w ρ M τ c = e^{-‖F‖²/2} |det 𝒟̄|²`, `𝒟̄` the chamber Dirac matrix with
  spin matrices `σ` (the Pauli matrices in three dimensions): nonnegative with no hypothesis, and
  `e^{-‖F‖²/2} det 𝒟` for `γ_μ = diag(σ_μ, -σ_μ)` (`ofReal_photonFermionWeight`).
* `chamberLaw p σ w ρ M τ r`: the configuration measure with density `weight / Z`,
  `Z = ∫ weight = Z_𝕋[1]`.

## Main results

* `integrable_photonFermionWeight` (`Z < ∞`; the determinant is bounded on the compact torus of
  link fields), `lintegral_photonFermionWeight_le`, `lintegral_photonFermionWeight_pauli_le`
  (the upper bound of (2.22), `(r C)^{3V} (…)^{192V}` in three dimensions).
* `integral_photonFermionWeight_pos` (`Z > 0` for every real mass parameter, `ρ² ≠ 1`, `wᵢ ≠ 0`):
  `det 𝒟̄ ≠ 0` at some link field (`exists_det_chamberDirac_ne_zero`), and the weight of the
  trivial flux sector is continuous in the potential.
* `isProbabilityMeasure_chamberLaw`, `integral_chamberLaw` (`E[G] = Z⁻¹ ∫ weight • G`).
* Symmetries: `measurePreserving_add_mk_coboundary_chamberLaw` (real gauge `A ↦ A + dχ`),
  `map_translate_chamberLaw`, `measurePreserving_translate_chamberLaw` (translations, covariant
  in the background), `map_neg_chamberLaw`, `measurePreserving_neg_chamberLaw`,
  `measurePreserving_neg_chamberLaw_pauli` (charge conjugation `F ↦ -F`).

Lattice isometry covariance (`μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋`, between two tori, for every lattice
isometry, with the spin intertwiners of [Q] (2.12)) is `map_pullbackConfig_chamberLaw`
(`Model/AbelianGauge/ChamberLawIsometry`).

Reflection positivity of the law at the mirrors of split tori ([Q] Theorem 2.5, [M] Theorem
4.10, scalar observables) is `AffineSignedPerm.ChamberMirror.integral_conj_mul_chamberLaw_nonneg`
and, for the field strength, `isReflectionPositiveOn_map_fieldStrength_chamberLaw`
(`Model/AbelianGauge/ChamberReflectionPositivity`); at the coordinate, diagonal and antidiagonal
mirrors of the tori, `Model/AbelianGauge/ChamberMirrorReflectionPositivity`,
`Model/AbelianGauge/CubicMirror` (cubic tori of every side) and
`Model/AbelianGauge/DiagonalMirror` (split lattices, `D(a, b, c)`). Gauge and reflection
covariance of the law is `Model/AbelianGauge/ChamberLawReflection`; reflection invariance at the
mirrors `Model/AbelianGauge/ChamberMirrorInvariance`; the backgrounds of the boundary characters
of the cubic tori and of `D(a, b, c)` are in `Model/AbelianGauge/CubicBackground`,
`Model/AbelianGauge/CubicCharacter` and `Model/AbelianGauge/DiagonalMirror`, and the lattice
symmetries of the laws of the cubic tori in `Model/AbelianGauge/CubicSymmetry`.

## Owed

* The explicit lower bound `r_q^{3V} e^{-6 r_q² V} C_*^V ≤ Z_𝕋[1]` of (2.22): it needs the extreme
  Laurent coefficient (2.21) and `|P̂(λ)| ≤ ∫ P` on the phase torus; `Z > 0` itself is proved.
* The curvature law on `C²(ℤ³)` (the periodic extension `F̃`) is
  `AbelianGauge.chamberExtensionLaw` (`Model/AbelianGauge/ChamberExtension`, the cubic tori), and
  the Grassmann functional `Z_𝕋[G]` for non-scalar `G` is `AbelianGauge.chamberFunctional`
  (`Model/AbelianGauge/ChamberFunctional`).

## Not a Gibbs specification

`Specification.FiniteSites` identifies the unique Gibbs measure of a specification on a product
`S → E` of finitely many single-site spaces with a probability a priori measure: the
Boltzmann–Gibbs law `e^{-βH_S} / Z · λ^S`. The law here is not of that form and is not stated as
one: its configuration space is a quotient of `ℝ^{links} × Z²(ℤ)`, whose closedness constraint
`dz = 0` couples the plaquettes, so it is not a product of single-site spaces; its a priori
measure (Lebesgue on a box times counting measure on the closed fluxes) is not a product of
probability measures; and the fermion determinant is non-local in `A` and may vanish, so the
density is not `e^{-βH}` for a real local `H`. As the design note says, no specification is
claimed beyond finite volume; the DLR property and quasilocality of the infinite-volume law are
not given.

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §§2.1–2.4.
* [M] its manuscript, Definitions 2.6–2.11, Lemma 2.12, Theorem 3.4.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm Set Real
open scoped ENNReal

namespace AbelianGauge

/-! ### The link field of a configuration -/

section LinkField

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ}

/-- **The `U(1)` link field** of a configuration, `u_b = exp (2πi A(b) / r)`: for `r = 2π/q` this
is `exp (i q A(b))`, [Q] (2.3). It is a function of the phases (`phase`), so of the configuration
and not of the representative `(A, z)`. -/
noncomputable def linkField (c : Configuration e r 1) : CubicalCell X ι 1 → Circle :=
  fun b ↦ (phase e r 1 c b).toCircle

@[simp]
theorem linkField_mk (A : CubicalCell X ι 1 → ℝ) (z : cocycles ℤ e (1 + 1)) :
    linkField ((A, z) : Configuration e r 1) = fun b ↦ Circle.exp (2 * π / r * A b) :=
  rfl

/-- **Integer shifts act trivially**: `exp (2πi (A + r n) / r) = exp (2πi A / r)`, by
construction (`linkField` is defined on the configurations). -/
theorem linkField_mk_add_integerShift (q : (CubicalCell X ι 1 → ℝ) × cocycles ℤ e (1 + 1))
    (m : CubicalCell X ι 1 → ℤ) :
    linkField ((q + integerShift e r 1 m : (CubicalCell X ι 1 → ℝ) × cocycles ℤ e (1 + 1)) :
      Configuration e r 1) = linkField (q : Configuration e r 1) := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨m, rfl⟩), add_zero]

theorem linkField_add (c c' : Configuration e r 1) :
    linkField (c + c') = linkField c * linkField c' := by
  funext b
  simp [linkField, AddCircle.toCircle_add]

theorem linkField_neg (c : Configuration e r 1) : linkField (-c) = (linkField c)⁻¹ := by
  funext b
  simp [linkField, AddCircle.toCircle_neg]

theorem linkField_translate (a : X) (c : Configuration e r 1) :
    linkField (translate e r 1 a c) = fun b ↦ linkField c ⟨b.site + a, b.dirs⟩ := by
  funext b
  simp [linkField, phase_translate]

end LinkField

/-! ### The photon–fermion weight -/

section Weight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The photon–fermion weight** of a configuration, `e^{-‖F‖²/2} |det 𝒟̄|²`: the Gaussian
weight of the field strength times the squared modulus of the determinant of the chamber Dirac
matrix `𝒟̄` with spin matrices `σ`, in the link field of the configuration times a fixed
background `τ` (the boundary character of the fermions). For `γ_μ = diag(σ_μ, -σ_μ)` it is
`e^{-‖F‖²/2} det 𝒟_A`, the integrand of [Q] (2.17) at `G = 1`
(`ofReal_photonFermionWeight`). -/
noncomputable def photonFermionWeight (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : ℝ :=
  exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) *
    Complex.normSq (det (chamberDirac p σ w ρ M (τ * linkField c)))

theorem photonFermionWeight_nonneg (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    0 ≤ photonFermionWeight p σ w ρ M τ c :=
  mul_nonneg (exp_pos _).le (Complex.normSq_nonneg _)

/-- **The weight is `e^{-‖F‖²/2} det 𝒟_A`** ([Q] (2.17)–(2.18), Proposition 2.2): with
`γ_μ = diag(σ_μ, -σ_μ)` and Hermitian `σ`, `det 𝒟 = |det 𝒟̄|²`. -/
theorem ofReal_photonFermionWeight (hσ : ∀ μ, (σ μ).IsHermitian)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (photonFermionWeight p σ w ρ M τ c : ℂ) =
      (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℂ) *
        det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M (τ * linkField c)) := by
  rw [photonFermionWeight, det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M _ hσ]
  push_cast
  ring

/-- The chamber determinant is continuous in the potential. -/
theorem continuous_normSq_det_chamberDirac_exp (a : ℝ) :
    Continuous fun A : CubicalCell X (Fin (n + 1)) 1 → ℝ ↦
      Complex.normSq (det (chamberDirac p σ w ρ M (τ * fun b ↦ Circle.exp (a * A b)))) :=
  Complex.continuous_normSq.comp ((continuous_chamberDirac p σ w ρ M).comp
    (continuous_const.mul (continuous_pi fun b ↦
      Circle.exp.continuous.comp (continuous_const.mul (continuous_apply b))))).matrix_det

theorem measurable_normSq_det_chamberDirac_linkField :
    Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Complex.normSq (det (chamberDirac p σ w ρ M (τ * linkField c))) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun q : (CubicalCell X (Fin (n + 1)) 1 → ℝ) ×
      cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1) ↦
    Complex.normSq (det (chamberDirac p σ w ρ M (τ * fun b ↦ Circle.exp (2 * π / r * q.1 b))))
  exact (continuous_normSq_det_chamberDirac_exp p σ w ρ M τ _).measurable.comp measurable_fst

theorem measurable_photonFermionWeight :
    Measurable (photonFermionWeight p σ w ρ M τ (r := r)) :=
  (measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
    ((measurable_pi_apply b).comp measurable_fieldStrength).pow_const 2).neg.div_const 2)).mul
      (measurable_normSq_det_chamberDirac_linkField p σ w ρ M τ)

/-- The chamber determinant is bounded on the compact torus of link fields. -/
theorem exists_normSq_det_chamberDirac_le :
    ∃ K, ∀ u : CubicalCell X (Fin (n + 1)) 1 → Circle,
      Complex.normSq (det (chamberDirac p σ w ρ M u)) ≤ K := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Complex.continuous_normSq.comp (continuous_chamberDirac p σ w ρ M).matrix_det).continuousOn
  exact ⟨_, fun u ↦ hu₀ (mem_univ u)⟩

/-- **The weight is integrable** ([Q] Proposition 2.3, `Z_𝕋[1] < ∞`): it is bounded by a
constant times the Gaussian weight of the field strength, which is integrable by [Q] (2.6). -/
theorem integrable_photonFermionWeight (hr : 0 < r) :
    Integrable (photonFermionWeight p σ w ρ M τ (r := r)) := by
  obtain ⟨K, hK⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  refine ((integrable_exp_neg_sum_sq_fieldStrength hr).mul_const K).mono'
    (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_of_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c)]
  exact mul_le_mul_of_nonneg_left (hK _) (exp_pos _).le

/-- **[Q] (2.22), the upper bound**: for a Hermitian Clifford family `σ`,
`∫ e^{-‖F‖²/2} |det 𝒟̄|² ≤ r^{#links} C^{#plaquettes} (|M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|)^{2N}`,
`C = sup_y ∑_{j ∈ ℤ} e^{-(y + r j)²/2}` and `N` the dimension of `𝒟̄`: [Q] (2.6) times
`|det 𝒟̄| ≤ ‖𝒟̄‖^N` (`norm_det_chamberDirac_le`). -/
theorem lintegral_photonFermionWeight_le (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) :
    ∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c) ≤
      ENNReal.ofReal r ^ Fintype.card (CubicalCell X (Fin (n + 1)) 1) *
        (⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2))) ^
          Fintype.card (CubicalCell X (Fin (n + 1)) (1 + 1)) *
        ENNReal.ofReal (|M| + (1 + |ρ|) / 2 * ∑ i, |w i|) ^
          (2 * Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)) := by
  set K := |M| + (1 + |ρ|) / 2 * ∑ i, |w i|
  have hK : 0 ≤ K := by positivity
  set N := Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)
  have hb : ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c) ≤
        ENNReal.ofReal (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) *
          ENNReal.ofReal K ^ (2 * N) := fun c ↦ by
    rw [← ENNReal.ofReal_pow hK, ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rw [Complex.normSq_eq_norm_sq, pow_mul']
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_chamberDirac_le p w ρ M _ hσ hσσ) 2
  calc _ ≤ ∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ENNReal.ofReal (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) *
          ENNReal.ofReal K ^ (2 * N) := lintegral_mono hb
    _ = (∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ENNReal.ofReal (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2))) *
          ENNReal.ofReal K ^ (2 * N) :=
        lintegral_mul_const _ measurable_exp_neg_sum_sq_fieldStrength
    _ ≤ _ := by
        gcongr
        exact lintegral_exp_neg_sum_sq_fieldStrength_le

/-- **[Q] Proposition 2.3, the positivity `Z_𝕋[1] > 0`**, for every real mass parameter: for a
Clifford family `σ`, `ρ² ≠ 1` and non-zero weights, `0 < ∫ e^{-‖F‖²/2} |det 𝒟̄|²`. The
determinant is non-zero at some link field (`exists_det_chamberDirac_ne_zero`), which is the link
field of a potential in the box `[0, r)^{links}`; the weight of the trivial flux sector is
continuous in the potential, so positive on an open set meeting the open box. -/
theorem integral_photonFermionWeight_pos (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    0 < ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c := by
  obtain ⟨t, ht⟩ := exists_det_chamberDirac_ne_zero p hσσ hw hρ M 0
  set u₀ : CubicalCell X (Fin (n + 1)) 1 → Circle :=
    fun b ↦ if (linkEquiv.symm b).2 = 0 then t else 1
  have : Fact (0 < r) := ⟨hr⟩
  set A₀ : CubicalCell X (Fin (n + 1)) 1 → ℝ := fun b ↦
    (AddCircle.equivIco r 0 ((AddCircle.homeomorphCircle hr.ne').symm ((τ⁻¹ * u₀) b)) : ℝ)
  have hA₀ : ∀ b, A₀ b ∈ Ico 0 r := fun b ↦ by
    have h := (AddCircle.equivIco r 0 ((AddCircle.homeomorphCircle hr.ne').symm
      ((τ⁻¹ * u₀) b))).2
    exact ⟨h.1, h.2.trans_eq (zero_add r)⟩
  have hu : τ * (fun b ↦ Circle.exp (2 * π / r * A₀ b)) = u₀ := by
    funext b
    rw [Pi.mul_apply, ← AddCircle.toCircle_apply_mk, AddCircle.coe_equivIco,
      ← AddCircle.homeomorphCircle_apply hr.ne', Homeomorph.apply_symm_apply, Pi.mul_apply,
      Pi.inv_apply, mul_inv_cancel_left]
  set f : (CubicalCell X (Fin (n + 1)) 1 → ℝ) → ℝ := fun A ↦
    photonFermionWeight p σ w ρ M τ ((A, (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
  have hF : Continuous fun A : CubicalCell X (Fin (n + 1)) 1 → ℝ ↦
      fieldStrength _ r 1 ((A, (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
        Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) := by
    simp only [fieldStrength_mk]
    exact (coboundaryₗ ℝ (R := ℝ) _ 1).continuous_of_finiteDimensional.add continuous_const
  have hf : Continuous f :=
    (continuous_exp.comp ((continuous_finsetSum _ fun b _ ↦
      ((continuous_apply b).comp hF).pow 2).neg.div_const 2)).mul
      (continuous_normSq_det_chamberDirac_exp p σ w ρ M τ (2 * π / r))
  have hf₀ : 0 < f A₀ := by
    simp only [f, photonFermionWeight, linkField_mk, hu]
    exact mul_pos (exp_pos _) (Complex.normSq_pos.2 ht)
  rw [← ENNReal.ofReal_pos, ofReal_integral_eq_lintegral_ofReal
    (integrable_photonFermionWeight p σ w ρ M τ hr)
    (ae_of_all _ (photonFermionWeight_nonneg p σ w ρ M τ)),
    lintegral_eq_tsum (measurable_photonFermionWeight p σ w ρ M τ).ennreal_ofReal]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  change 0 < ∫⁻ A in univ.pi fun _ ↦ Ico 0 r, ENNReal.ofReal (f A)
  rw [lintegral_pos_iff_support hf.measurable.ennreal_ofReal,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)]
  have hU : IsOpen {A | 0 < f A} := isOpen_lt continuous_const hf
  have hcl : A₀ ∈ closure (univ.pi fun _ : CubicalCell X (Fin (n + 1)) 1 ↦ Ioo 0 r) := by
    rw [closure_pi_set]
    exact fun b _ ↦ by rw [closure_Ioo hr.ne]; exact Ico_subset_Icc_self (hA₀ b)
  obtain ⟨A₁, hA₁⟩ := mem_closure_iff.1 hcl _ hU hf₀
  refine ((hU.inter (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)).measure_pos volume
    ⟨A₁, hA₁⟩).trans_le (measure_mono fun A hA ↦ ⟨?_, fun b _ ↦ Ioo_subset_Ico_self (hA.2 b ⟨⟩)⟩)
  exact (ENNReal.ofReal_pos.2 hA.1).ne'

/-- **Real gauge invariance of the weight**: `A ↦ A + d χ` changes neither `F` nor `det 𝒟`
(`det_chamberDirac_of_bondPhase_eq`, `bondPhase_exp_add_coboundary`). -/
theorem photonFermionWeight_add_mk_coboundary
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    photonFermionWeight p σ w ρ M τ (c + ((coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ,
        (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
          Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)) =
      photonFermionWeight p σ w ρ M τ c := by
  rw [photonFermionWeight, photonFermionWeight, fieldStrength_add_mk_coboundary]
  congr 2
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [← QuotientAddGroup.mk_add, linkField_mk, linkField_mk, Prod.fst_add]
    refine det_chamberDirac_of_bondPhase_eq p σ w ρ M
      (fun k ↦ Circle.exp (2 * π / r * χ (vertexEquiv k))) fun x i ↦ ?_
    rw [bondPhase_mul, bondPhase_mul, bondPhase_exp_add_coboundary]
    ac_rfl

/-- **Translation covariance of the weight**: translating the configuration by `a` is translating
the background by `-a` (`fieldStrength_translate`, `det_chamberDirac_translate`). -/
theorem photonFermionWeight_translate (a : X)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M τ (translate _ r 1 a c) =
      photonFermionWeight p σ w ρ M (fun b ↦ τ ⟨b.site + -a, b.dirs⟩) c := by
  rw [photonFermionWeight, photonFermionWeight, fieldStrength_translate, linkField_translate]
  congr 1
  · congr 3
    exact Fintype.sum_equiv
      ⟨fun b ↦ ⟨b.site + a, b.dirs⟩, fun b ↦ ⟨b.site + -a, b.dirs⟩, fun b ↦ by simp,
        fun b ↦ by simp⟩ _ _ fun b ↦ rfl
  · rw [← det_chamberDirac_translate p σ w ρ M
      ((fun b : CubicalCell X (Fin (n + 1)) 1 ↦ τ ⟨b.site + -a, b.dirs⟩) * linkField c) a]
    congr 3
    funext b
    simp

/-- **Charge conjugation of the weight** ([Q] §2.4): `(A, z) ↦ (-A, -z)` sends `F` to `-F` and
the link field to its inverse, which inverts the background (`det_chamberDirac_inv`). -/
theorem photonFermionWeight_neg (hσ : ∀ μ, (σ μ).IsHermitian) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hC : ∀ μ, V * (σ μ).map star * V' = -σ μ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M τ (-c) = photonFermionWeight p σ w ρ M τ⁻¹ c := by
  rw [photonFermionWeight, photonFermionWeight, map_neg, linkField_neg,
    show τ * (linkField c)⁻¹ = (τ⁻¹ * linkField c)⁻¹ by rw [mul_inv, inv_inv],
    det_chamberDirac_inv p w ρ M hσ hV hC]
  simp only [Pi.neg_apply, neg_sq]

end Weight

/-! ### The law -/

section Law

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

variable (r) in
/-- **The finite-volume law of the photon and the chamber fermion** ([Q] (2.17),
Proposition 2.3): the configuration measure with density `e^{-‖F‖²/2} |det 𝒟̄|² / Z`,
`Z = ∫ e^{-‖F‖²/2} |det 𝒟̄|²` the partition function `Z_𝕋[1]`. It is a probability measure
(`isProbabilityMeasure_chamberLaw`), and its expectations are `Z_𝕋[G] / Z_𝕋[1]`
(`integral_chamberLaw`). -/
noncomputable def chamberLaw : Measure (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :=
  volume.withDensity fun c ↦ ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c /
    ∫ c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c')

/-- **The law is a probability measure** ([Q] Proposition 2.3), for every real mass parameter:
`0 < Z < ∞` (`integral_photonFermionWeight_pos`, `integrable_photonFermionWeight`). -/
theorem isProbabilityMeasure_chamberLaw (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) : IsProbabilityMeasure (chamberLaw p σ w ρ M τ r) := by
  have hZ := integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ
  refine ⟨?_⟩
  rw [chamberLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_photonFermionWeight p σ w ρ M τ hr).div_const _)
      (ae_of_all _ fun c ↦ div_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- **The expectations of the law** are `Z_𝕋[G] / Z_𝕋[1]`: `∫ G dν = Z⁻¹ ∫ e^{-‖F‖²/2} |det 𝒟̄|² G`
([Q] Proposition 2.3, `E_𝕋[G] = Z_𝕋[G] / Z_𝕋[1]` for scalar `G`). -/
theorem integral_chamberLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → E) :
    ∫ c, G c ∂chamberLaw p σ w ρ M τ r =
      (∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c)⁻¹ •
        ∫ c, photonFermionWeight p σ w ρ M τ c • G c := by
  have hZ : 0 ≤ ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      photonFermionWeight p σ w ρ M τ c :=
    integral_nonneg (photonFermionWeight_nonneg p σ w ρ M τ)
  rw [chamberLaw, integral_withDensity_eq_integral_toReal_smul
    ((measurable_photonFermionWeight p σ w ρ M τ).div_const _).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  congr 1
  funext c
  rw [ENNReal.toReal_ofReal (div_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c) hZ),
    div_eq_inv_mul, mul_smul]

/-- **Transport of the law**: a measure-preserving map of the configurations carrying the weight
of the background `τ` back to that of `τ'` carries the law of `τ'` to the law of `τ`. -/
theorem map_chamberLaw_of_measurePreserving
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    (hf : MeasurePreserving f volume volume) {τ' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hW : ∀ c, photonFermionWeight p σ w ρ M τ (f c) = photonFermionWeight p σ w ρ M τ' c) :
    (chamberLaw p σ w ρ M τ' r).map f = chamberLaw p σ w ρ M τ r := by
  have hZ : ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      photonFermionWeight p σ w ρ M τ' c =
        ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c := by
    simp_rw [← hW]
    rw [← integral_map hf.measurable.aemeasurable
      (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable, hf.map_eq]
  have h := map_withDensity_comp volume hf.measurable
    (((measurable_photonFermionWeight p σ w ρ M τ).div_const
      (∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p σ w ρ M τ c)).ennreal_ofReal)
  rw [hf.map_eq] at h
  rw [chamberLaw, chamberLaw, hZ, ← h]
  simp only [hW]

/-- **Real gauge invariance of the law**: `A ↦ A + d χ` preserves it. -/
theorem measurePreserving_add_mk_coboundary_chamberLaw (hr : 0 < r)
    (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    MeasurePreserving (· + ((coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ,
        (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
          Configuration (fun μ ↦ p (Pi.single μ 1)) r 1))
      (chamberLaw p σ w ρ M τ r) (chamberLaw p σ w ρ M τ r) :=
  ⟨(measurePreserving_add_right hr _).measurable,
    map_chamberLaw_of_measurePreserving p σ w ρ M τ (measurePreserving_add_right hr _)
      fun c ↦ photonFermionWeight_add_mk_coboundary p σ w ρ M τ c χ⟩

/-- **Translation covariance of the law** ([Q] §2.4, `μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋` for the
translations): the translate by `a` of the law with background `τ ∘ τ_{-a}` is the law with
background `τ`. -/
theorem map_translate_chamberLaw (hr : 0 < r) (a : X) :
    (chamberLaw p σ w ρ M (fun b ↦ τ ⟨b.site + -a, b.dirs⟩) r).map (translate _ r 1 a) =
      chamberLaw p σ w ρ M τ r :=
  map_chamberLaw_of_measurePreserving p σ w ρ M τ (measurePreserving_translate hr a)
    (photonFermionWeight_translate p σ w ρ M τ a)

/-- **Translation invariance of the law** for a translation-invariant background (`τ = 1`, the
periodic fermion). -/
theorem measurePreserving_translate_chamberLaw (hr : 0 < r) (a : X)
    (hτ : ∀ b, τ ⟨b.site + a, b.dirs⟩ = τ b) :
    MeasurePreserving (translate _ r 1 a) (chamberLaw p σ w ρ M τ r)
      (chamberLaw p σ w ρ M τ r) := by
  have h : (fun b : CubicalCell X (Fin (n + 1)) 1 ↦ τ ⟨b.site + -a, b.dirs⟩) = τ :=
    funext fun b ↦ by simpa using (hτ ⟨b.site + -a, b.dirs⟩).symm
  refine ⟨(measurePreserving_translate hr a).measurable, ?_⟩
  conv_lhs => rw [← h]
  exact map_translate_chamberLaw p σ w ρ M τ hr a

/-- **Charge conjugation of the law** ([Q] §2.4): `(A, z) ↦ (-A, -z)`, `F ↦ -F`, carries the law
with background `τ⁻¹` to the law with background `τ`. -/
theorem map_neg_chamberLaw (hr : 0 < r) (hσ : ∀ μ, (σ μ).IsHermitian) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hC : ∀ μ, V * (σ μ).map star * V' = -σ μ) :
    (chamberLaw p σ w ρ M τ⁻¹ r).map Neg.neg = chamberLaw p σ w ρ M τ r :=
  map_chamberLaw_of_measurePreserving p σ w ρ M τ (measurePreserving_neg hr)
    (photonFermionWeight_neg p σ w ρ M τ hσ hV hC)

/-- **Charge-conjugation invariance of the law** for a real background, `τ⁻¹ = τ` (e.g. the
`±1` twist of a boundary character): `F ↦ -F` preserves it. -/
theorem measurePreserving_neg_chamberLaw (hr : 0 < r) (hσ : ∀ μ, (σ μ).IsHermitian)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hC : ∀ μ, V * (σ μ).map star * V' = -σ μ)
    (hτ : τ⁻¹ = τ) :
    MeasurePreserving Neg.neg (chamberLaw p σ w ρ M τ r) (chamberLaw p σ w ρ M τ r) := by
  refine ⟨(measurePreserving_neg hr).measurable, ?_⟩
  conv_lhs => rw [← hτ]
  exact map_neg_chamberLaw p σ w ρ M τ hr hσ hV hC

/-- **[Q] (2.22), the upper bound, in three dimensions**: with the Pauli matrices, on a torus of
`V` photon sites (`3V` links and `3V` plaquettes, `192 V` spinor components of `𝒟`),
`Z ≤ (r C)^{3V} (|M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|)^{192 V}`, `C = sup_y ∑_{j ∈ ℤ} e^{-(y + r j)²/2}`. -/
theorem lintegral_photonFermionWeight_pauli_le {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin 3) 1 → Circle) {r : ℝ} :
    ∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ENNReal.ofReal (photonFermionWeight p pauli w ρ M τ c) ≤
      (ENNReal.ofReal r * ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2))) ^
          (3 * Fintype.card X) *
        ENNReal.ofReal (|M| + (1 + |ρ|) / 2 * ∑ i, |w i|) ^ (192 * Fintype.card X) := by
  have h1 : Fintype.card (CubicalCell X (Fin 3) 1) = 3 * Fintype.card X := by
    rw [card_eq_mul_choose, Fintype.card_fin, mul_comm]
    rfl
  have h2 : Fintype.card (CubicalCell X (Fin 3) (1 + 1)) = 3 * Fintype.card X := by
    rw [card_eq_mul_choose, Fintype.card_fin, mul_comm]
    rfl
  have h3 : 2 * Fintype.card ((X × SignedPerm (Fin 3)) × Fin 2) = 192 * Fintype.card X := by
    have h48 := SignedPerm.card (ι := Fin 3)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h48
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, h48]
    norm_num
    ring
  have h := lintegral_photonFermionWeight_le p pauli w ρ M τ isHermitian_pauli
    pauli_mul_add_pauli_mul (r := r)
  rwa [h1, h2, h3, ← mul_pow] at h

/-- **Charge-conjugation invariance in three dimensions**: with the Pauli matrices and a real
background (`τ⁻¹ = τ`), `F ↦ -F` preserves the law (`V = V' = σ₂`). -/
theorem measurePreserving_neg_chamberLaw_pauli {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin 3) 1 → Circle) {r : ℝ} (hr : 0 < r) (hτ : τ⁻¹ = τ) :
    MeasurePreserving Neg.neg (chamberLaw p pauli w ρ M τ r) (chamberLaw p pauli w ρ M τ r) :=
  measurePreserving_neg_chamberLaw p pauli w ρ M τ hr isHermitian_pauli pauli_one_mul_pauli_one
    pauli_one_mul_map_star_mul_pauli_one hτ

end Law

end AbelianGauge
