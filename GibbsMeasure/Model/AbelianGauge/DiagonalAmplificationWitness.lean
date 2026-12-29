/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTiltedDomination
public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayerPolynomial

/-!
# Witnesses for thm:diag-amplification

The hypotheses of `AbelianGauge.diag_amplification` (QED3.tex 31a47c5:3315–3328, standing data
:2707–2724, widths :3233–3245) and of its reading at the local operator insertions
`AbelianGauge.diag_amplification_weylInsertion` (:3569–3572) hold at concrete data, with the
presentation and every instance argument built here (RV40 F6, RV42 F2–F3):

* the sides `nᵢ = 2^{i+6}`, `D_i = D(2^{i+5}, 2^{i+6}, 2^{i+6})` (`witnessTorus`), the fine width
  `h = 32` and the widths `h'' = 256`, `k = 128` of eq:diag-coarse-widths at every radius
  `R ≤ 2` (`diagAmplificationWitness_widths`);
* the finite type of `ℤ³ ⧸ D_i` (`witnessTorusFintype`, `finite_quotient_of_cubicTorus_le`), an
  order of its generators (`witnessGenOrder`), the finite wall group of the array tilt
  (`witnessWallFintype`, `finite_torusWallGroup_diagTorus`) and the covering presentation
  `(τ_D, b)` with the characters `-1` (`witnessBackground`, `witnessTrivialization`,
  `witness_presentation`, the presentation of `exists_diagTorus_presentation` at `v = 0`);
* the offsets `A = (0, 0, 1)` (`c = (0, 0, ½)`) and `O = 2 cos F_p`, `p` the plaquette of the
  `01`-plane at `(8, 0, 8)` (`witnessPlaquette`, `witnessTilt`, `lift_witnessTilt`): its exponents
  `±1_p` lie in the base fine cell (`witnessPlaquette_mem_frameCell`) and in the box
  `(17/2, 1/2, 8) + [-½, ½]³`, `8 r_O + 8 = 12 < 32` (`cellSet_witnessPlaquette_subset`);
* the integrands: `G = 1` (`C = 1`, `diagAmplificationWitness`), the bosonic scalar `½`
  (`C = ½ < 1`, `half_mem_boxObsEven_coordinateBound`), and the insertion `G_X` of the electric
  heat operator `X = e^{-|E_S|²}` of the link from the crossing site `(0, 0)` to `(0, e₀)`
  (`witnessHeat`, `witnessInsertion`, `isWeylInsertion_witnessInsertion`), with the coordinate
  bound `‖X‖` in its cube `B♯`, of radius at most `2` (`insBoxSharpRadius_witnessSites_le`):
  `diagAmplificationWitness_weyl`. `X` is not a multiple of the identity
  (`witnessHeat_ne_smul_one`: its symbol `e^{-‖2πξ‖²}` is not constant). Its insertion is the
  bosonic scalar `G_X(Â) = (1/√3) e^{x²/3} · 1`, `x` the curvature of the plaquette of the
  directions `0, 1` at the origin (`witnessInsertion_eq`, by `coverLatticeInsKernel_smul_one`:
  the kernel of `X` is the scalar `gaussianKernel ((2 · ¼) I + I) 0 (A' - A) · 1`), which is
  unbounded (`not_bddAbove_witnessInsertion`): its coordinate bound `‖X‖` is not the sup-norm
  bound of `coordinateBound_algebraMap`. A Grassmann instance (RV42 F3): the insertion `G_X` of
  `X = e^{-|E_S|²} (1 - n₀)` (`witnessHeatVacancy`, `1 - n₀` the vacancy projection of the
  crossing mode `ζ₀ = (0, 0, inl 0)`; `witnessVacancyInsertion`, a Weyl insertion of norm `‖X‖`,
  `isWeylInsertion_witnessVacancyInsertion`) is `G_X(Â) = (1/√3) e^{x²/3} (1 - ¼ e^{i a₀} Θζ₀ ζ₀)`
  (`witnessVacancyInsertion_eq`), not a scalar at any `Â`
  (`witnessVacancyInsertion_ne_algebraMap`), and `diagAmplificationWitness_vacancy` is
  thm:diag-amplification at it: `|μ_i^t(G_X)| ≤ ‖X‖ γ_{t,i}(128)`.
* the a priori bound: `diagPolynomialAprioriWitness`, the reduction
  `diag_polynomial_apriori_of_normalForm` at the box `(17/2, 1/2, 8) + [-½, ½]³` of `p`, the
  integrand `P = e^{iF_p}`, its one-term normal form and the outer character `e^{iF_p}`; and
  `diagPolynomialAprioriWitness_sum`, the two-term normal form of `P = G_X + 1` in `B♯` by the
  linearity of `μ_i^t` (`chamberFunctional_smul_coverTwist_liftRead_sum`, `B♯` embeds in `D_i`,
  `embeds_witnessTorus`): `|μ_i^t(G_X + 1)| ≤ (‖X‖ + 1) γ_{t,i}(128)`.
* the exponential moments: `diagTiltedDominationWitness`, eq:diag-tilted-domination
  (`diag_tilted_domination`) at the box `(17/2, 1/2, 8) + [-½, ½]³` of `p` and `β = s 1_p`:
  `μ_i^t(e^{s F_p}) ≤ e^{s²/2} γ_{t,i}(128)`, the coordinate bound `e^{s²/2}` being that of
  Gaussian domination (`coordinateBound_exp_pairing`), not a sup-norm bound; and
  `diagTiltedTailWitness`, the coordinate tail (`diag_tilted_tail`) of `F_p`:
  `ν_i^t(|F_p| ≥ R') ≤ 2 e^{-sR' + s²/2} γ_{t,i}(128)`.
* the weak limits: `diagLimitDominationWitness`, the laws `μ_i` of `exists_diag_tilted_laws` (the
  sequence hypothesis of `diag_limit_domination`), a weakly convergent subsequence
  (`diag_tilted_weakLimit`, tightness on `Ω`), its limit `ν` carried by `Ω`, and
  `∫ e^{s F_p} dν ≤ e^{s²/2 + 2t|O|₁128³}` (`diag_limit_domination`).
* the near-Hermitian estimate: `diagNearHermitianWitness`, eq:diag-near-hermitian
  (`diag_near_hermitian`) at the placement of `diagAmplificationWitness_weyl` and the electric heat
  operator `X`: `|o_i^t(X^*) - \overline{o_i^t(X)}| ≤ 4√(γ² - 1)‖X‖`, `γ = γ_{t,i}(128)`.
* the two-layer finite error: `diagTwoLayerFiniteErrorWitness`, the reduction of
  eq:diag-two-layer-finite-error (`diag_two_layer_finite_error_weylInsertion`) at
  `X = e^{-|E_S|²}` and `Z = e^{-|E_S|²} (1 - n₀)`:
  `|μ_i^t(G_{X^*} + G'_{Z^*}) - \overline{μ_i^t(G_X + G'_Z)}| ≤ 4√(γ² - 1)‖X‖ + 2 · 2^{1/2} γ ‖Z‖`.
* the two-layer principle: `diagTwoLayerPrincipleWitness` (`diag_two_layer_principle_kernel` at
  `Y = G[k^0]`, `Υ = 1 - n₀`) and `diagTwoLayerMonomialWitness` (`diag_two_layer_principle_monomial`
  at the gauge invariant hopping monomial `Y = e^{i Â(b)} ψ̄(x) ψ(x')` across a crossing bond, `b`
  its temporal link): for every `η > 0` there is `t₁ > 0` with
  `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i` and `t ∈ [0, t₁)`; and
  `diagTwoLayerPolynomialWitness`, prop:diag-two-layer-principle itself (`diag_two_layer_principle`)
  at the spatial coordinate link plane `x₂ = ½` and the one-term polynomial
  `e^{i⟨1_b, Â⟩} ψ̄(x) ψ(x') ∈ 𝒫₁(x₂ = ½)` (`b = (0; e₂)`, the crossing label `(0 2)`). The
  intermediate witnesses are at the identity transport (`π = 1`, `U = 1`,
  `obsIsometry_inr_one_one`).
* the normal form and the assembled a priori bound: `polynomialNormalFormWitness` (the hypotheses
  of `diag_polynomial_normalForm`) and `polynomialAprioriWitness` (those of
  `diag_polynomial_apriori`, DiagonalPolynomialNormalForm) hold jointly at the witness data and
  the spatial witness monomial; the hypotheses of `twoLayer_coordinateBound` are those of
  `diag_two_layer_principle`, discharged jointly in `diagTwoLayerPolynomialWitness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField

namespace ExteriorAlgebra

section Plane

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- The Berezin integral of `1` vanishes when there is at least one generator. -/
theorem berezin_one [Nonempty I] (b : Module.Basis I R M) : berezin b 1 = 0 := by
  rw [← basis_empty b, berezin_basis_of_ne b Finset.univ_nonempty.ne_empty.symm]

/-- The Berezin integral kills the scalars when there is at least one generator. -/
theorem berezin_algebraMap [Nonempty I] (b : Module.Basis I R M) (c : R) :
    berezin b (algebraMap R (ExteriorAlgebra R M) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, berezin_one, smul_zero]

/-- **The Berezin integral of two generators of the plane**: `∫ ι(x) ι(y) = x₀ y₁ - y₀ x₁` for the
standard basis of `R²` (`berezin_ιMulti_comp`, `Matrix.det_fin_two`). -/
theorem berezin_piBasisFun_ι_mul_ι (x y : Fin 2 → R) :
    berezin (Pi.basisFun R (Fin 2)) (ι R x * ι R y) = x 0 * y 1 - y 0 * x 1 := by
  have h := berezin_ιMulti_comp (Pi.basisFun R (Fin 2)) (OrderIso.refl (Fin 2)) ![x, y]
  rw [ιMulti_apply, Module.Basis.det_apply, Matrix.det_fin_two] at h
  simpa [List.ofFn_succ, Module.Basis.toMatrix_apply] using h

/-- The exponential of a multiple of a product of two generators is `1 + c ι(x) ι(y)`
(`ι_mul_ι_mul_self`: the square vanishes). -/
theorem exp_smul_ι_mul_ι [Module ℚ (ExteriorAlgebra R M)] (c : R) (x y : M) :
    IsNilpotent.exp (c • (ι R x * ι R y)) = 1 + c • (ι R x * ι R y) := by
  have h : (c • (ι R x * ι R y)) ^ 2 = 0 := by
    rw [pow_two, smul_mul_smul_comm, ι_mul_ι_mul_self, smul_zero]
  rw [IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ]

end Plane

end ExteriorAlgebra

namespace AbelianGauge

/-! ### The volumes -/

/-- The sides `nᵢ = 2^{i+6}` tend to infinity. -/
theorem tendsto_two_pow_add_six :
    Filter.Tendsto (fun i : ℕ ↦ 2 ^ (i + 6)) Filter.atTop Filter.atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp (Filter.tendsto_add_atTop_nat 6)

/-- `2^j ∣ 2^{i+6}` for all large `i`. -/
theorem eventually_pow_dvd_two_pow_add_six (j : ℕ) : ∀ᶠ i in Filter.atTop, 2 ^ j ∣ 2 ^ (i + 6) :=
  Filter.eventually_atTop.2 ⟨j, fun _ hi ↦ pow_dvd_pow 2 (by omega)⟩

/-- **The divisor set `𝒟` of the sides `2^{i+6}` is infinite** (it contains every `2^j`). -/
theorem infinite_setOf_eventually_dvd_two_pow_add_six :
    {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ 2 ^ (i + 6)}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ 2 ^ j)
    (Nat.pow_right_injective le_rfl) eventually_pow_dvd_two_pow_add_six

/-- **The widths of eq:diag-coarse-widths at `h = 32` and every radius `R ≤ 2`**, for the sides
`2^{i+6}`: `h'' = 256`, `k = 128`. -/
theorem diagAmplificationWitness_widths {R : ℝ} (hR : R ≤ 2) :
    32 ∣ 256 ∧ 2 * R + 6 * (32 : ℕ) ≤ (256 : ℕ) ∧ 16 * 256 ≤ 128 * 32 ∧
      256 ∣ 128 * 32 ∧ (∀ᶠ i in Filter.atTop, 4 * 256 ∣ 2 ^ (i + 6)) ∧
      ∀ᶠ i in Filter.atTop, 2 * (128 * 32) ∣ 2 ^ (i + 6) := by
  refine ⟨by norm_num, by push_cast; linarith, by norm_num, by norm_num, ?_, ?_⟩
  · exact (eventually_pow_dvd_two_pow_add_six 10).mono fun _ h ↦ by norm_num at h ⊢; exact h
  · exact (eventually_pow_dvd_two_pow_add_six 13).mono fun _ h ↦ by norm_num at h ⊢; exact h

/-- **`D_i = D(nᵢ/2, nᵢ, nᵢ)` at the witness sides**, `nᵢ = 2^{i+6}`. -/
abbrev witnessTorus (i : ℕ) : AddSubgroup (Fin 3 → ℤ) :=
  diagTorus ((2 ^ (i + 5) : ℕ) : ℤ) ((2 * 2 ^ (i + 5) : ℕ) : ℤ) ((2 * 2 ^ (i + 5) : ℕ) : ℤ)

/-- **`D_i` is a finite torus**: it contains the cubic lattice `cubicTorus (2abc)`. -/
local instance witnessTorusFintype (i : ℕ) : Fintype ((Fin 3 → ℤ) ⧸ witnessTorus i) :=
  @Fintype.ofFinite _ (finite_quotient_of_cubicTorus_le (cubicTorus_le_diagTorus _ _ _))

/-- An order of the generators of `D_i` (`ψ`, `ψ̄` over the chamber sites and spins). -/
local instance witnessGenOrder (i : ℕ) :
    LinearOrder ((((Fin 3 → ℤ) ⧸ witnessTorus i) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- The order `witnessGenOrder` at the index type `Fin (2 + 1)` of the chamber functional. -/
local instance witnessGenOrder' (i : ℕ) :
    LinearOrder ((((Fin 3 → ℤ) ⧸ witnessTorus i) × SignedPerm (Fin (2 + 1))) × (Fin 2 ⊕ Fin 2)) :=
  witnessGenOrder i

/-- **The fine cells of `(diagFrame, (0, 0, 1), 64)` on `D_i` are finitely many**: the periods
`2^{i+6}`, `2^{i+7}`, `2^{i+6}` are multiples of `64`. -/
local instance witnessWallFintype (i : ℕ) :
    Fintype (torusWallGroup diagFrame ![0, 0, 1] (2 * ((32 : ℕ) : ℤ))
      ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
        ((2 * 2 ^ (i + 5) : ℕ) : ℤ)]) :=
  @Fintype.ofFinite _ (finite_torusWallGroup_diagTorus (by simp) (by simp) (by norm_num)
    (c := ![2 ^ i, 2 ^ (i + 1), 2 ^ i]) (fun j ↦ by fin_cases j <;> simp)
    (fun j ↦ by fin_cases j <;> simp [pow_succ] <;> ring))

/-- The antiperiodic background `τ_D` of `D_i`. -/
abbrev witnessBackground (i : ℕ) :
    CubicalCell ((Fin 3 → ℤ) ⧸ witnessTorus i) (Fin 3) 1 → Circle :=
  diagTorusBackground (2 ^ (i + 5)) (2 * 2 ^ (i + 5)) (2 * 2 ^ (i + 5)) 1 1 1

/-- The trivialization `b` of `τ_D` on the cover `ℤ³`. -/
abbrev witnessTrivialization (i : ℕ) : (Fin 3 → ℤ) → Circle :=
  diagTorusTrivialization (2 ^ (i + 5)) (2 * 2 ^ (i + 5)) (2 ^ (i + 5)) 0

/-- **`(τ_D, b)` is a covering presentation of `D_i` with the characters `-1`**
(`exists_diagTorus_presentation` at `v = 0`). -/
theorem witness_presentation (i : ℕ) :
    (∀ y ν, witnessBackground i (linkEquiv (QuotientAddGroup.mk' (witnessTorus i) y, ν)) =
      (witnessTrivialization i y)⁻¹ * witnessTrivialization i (y + Pi.single ν 1)) ∧
    ∀ y, witnessTrivialization i (y + ((2 ^ (i + 5) : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) =
        -witnessTrivialization i y ∧
      witnessTrivialization i (y + ((2 * 2 ^ (i + 5) : ℕ) : ℤ) •
        (Pi.single 0 1 + Pi.single 1 1)) = -witnessTrivialization i y ∧
      witnessTrivialization i (y + ((2 * 2 ^ (i + 5) : ℕ) : ℤ) • Pi.single 2 1) =
        -witnessTrivialization i y := by
  refine ⟨fun y ν ↦ ?_, fun y ↦ ⟨diagTorusTrivialization_add_diag _ _ _ 0 y,
    diagTorusTrivialization_add_antidiag _ _ _ 0 y, diagTorusTrivialization_add_axis _ _ _ 0 y⟩⟩
  have e := pullbackLinkField_translate_diagTorusBackground_linkEquiv (2 ^ (i + 5))
    (2 * 2 ^ (i + 5)) (2 ^ (i + 5)) 0 y ν
  rwa [neg_zero, map_zero, pullbackLinkField_translate_zero] at e

/-! ### The tilt -/

/-- The plaquette of the `01`-plane at `(8, 0, 8)`. -/
def witnessPlaquette : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 :=
  ⟨![8, 0, 8], Set.powersetCard.ofCard (s := {0, 1}) rfl⟩

/-- The exponents `±1_p` of `O = 2 cos F_p`. -/
def witnessTilt : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) :=
  AddMonoidAlgebra.single (Finsupp.single witnessPlaquette 1) 1 +
    AddMonoidAlgebra.single (-Finsupp.single witnessPlaquette 1) 1

/-- **`O = 2 cos F_p` is real**: the character expansion of `witnessTilt` is `2 cos F_p`. -/
theorem lift_witnessTilt (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom witnessTilt F =
      ((2 * Real.cos (F witnessPlaquette) : ℝ) : ℂ) := by
  simp only [witnessTilt, map_add, AddMonoidAlgebra.lift_single, one_smul,
    BoundedContinuousFunction.coe_add, Pi.add_apply]
  simp [charMonoidHom, pairing_single, pairing_neg_left, Complex.ofReal_cos, Complex.cos]
  ring_nf

/-- The exponents of `witnessTilt` live on the plaquette `p`. -/
theorem mem_support_witnessTilt {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : β ∈ witnessTilt.coeff.support) {c : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hc : c ∈ β.support) : c = witnessPlaquette := by
  have hβ' : β ∈ (AddMonoidAlgebra.single (Finsupp.single witnessPlaquette (1 : ℝ))
      (1 : ℂ)).coeff.support ∪ (AddMonoidAlgebra.single (-Finsupp.single witnessPlaquette (1 : ℝ))
        (1 : ℂ)).coeff.support :=
    Finsupp.support_add hβ
  rcases Finset.mem_union.1 hβ' with h | h <;>
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_single] at h
      rw [h.1] at hc
      simpa using hc

/-- **`p` lies in the base fine cell** of `(diagFrame, (0, 0, 1), 64)`. -/
theorem witnessPlaquette_mem_frameCell :
    witnessPlaquette ∈ frameCell diagFrame ![0, 0, 1] (2 * ((32 : ℕ) : ℤ)) 0 2 := by
  have h0 : (0 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∉ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  intro a
  fin_cases a <;> refine ⟨?_, ?_⟩ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cellMin_diagFrame_zero,
      cellMax_diagFrame_zero, cellMin_diagFrame_one, cellMax_diagFrame_one, cellMin_diagFrame_two,
      cellMax_diagFrame_two, h0, h1, h2, ite_true, ite_false] <;>
    simp [witnessPlaquette]

/-- **The support box of `O`**: `p ⊆ (17/2, 1/2, 8) + [-½, ½]³`. -/
theorem cellSet_witnessPlaquette_subset :
    cellSet witnessPlaquette ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2) := by
  intro x hx i
  have h0 : (0 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∈ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∉ (witnessPlaquette.dirs : Finset (Fin 3)) := by decide
  fin_cases i
  · obtain ⟨l, u⟩ := (hx 0).1 h0
    simp only [witnessPlaquette] at l u
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [abs_le]; push_cast at l u; constructor <;> linarith
  · obtain ⟨l, u⟩ := (hx 1).1 h1
    simp only [witnessPlaquette] at l u
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]; push_cast at l u; constructor <;> linarith
  · have e := (hx 2).2 h2
    simp only [witnessPlaquette] at e
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [e]; norm_num

/-- **The bosonic scalar `½`** is an even local integrand of every box with the coordinate bound
`½ < 1` (`coordinateBound_algebraMap`). -/
theorem half_mem_boxObsEven_coordinateBound
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (z : Fin 3 → ℝ) (R : ℝ) :
    (fun _ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (1 / 2)) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r z R ∧
      CoordinateBound r w ρ M (fun _ ↦ algebraMap ℂ _ (1 / 2)) z R (1 / 2) := by
  refine ⟨?_, coordinateBound_algebraMap hr w ρ M (fun _ ↦ 1 / 2) (by norm_num)
    (fun _ ↦ by norm_num) z R⟩
  have h := Submodule.smul_mem _ (1 / 2 : ℂ) (one_mem_boxObsEven (s := Fin 2 ⊕ Fin 2) r z R)
  convert h using 1
  funext Â
  simp [Algebra.algebraMap_eq_smul_one]


/-! ### A local operator insertion -/

/-- The crossing sites `(0, 0)` and `(0, e₀)` of the witness insertion (time `t₀ = 0`). -/
def witnessSites : Fin 2 → Fin 2 → ℤ :=
  ![0, Pi.single 0 1]

/-- An order of the crossing modes `(j, half, spin)` of the two sites. -/
local instance witnessModeOrder : LinearOrder (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- **The electric heat operator `X = e^{-|E_S|²}`** of the link `S = {(0, 0) → (0, e₀)}` on
`L²(ℝ^S; 𝓕_Λ)`. -/
abbrev witnessHeat :
    Lp (EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol (V := EuclideanSpace ℝ (Fin 1)) _ 1 zero_le_one)

/-- **The insertion `G_X` of the heat operator** (QED3.tex 31a47c5:3018–3021, heat parameter
`1/4`), from its Gaussian presentation `X = W(0) (1 · e^{-⟨E, E⟩})(E_S)`, at the charge `q = 1`,
the weights `w = 1` and `ρ = ½`. -/
def witnessInsertion : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
    ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :=
  coverLatticeInsKernel (fun j ↦ (Fin.cons (0 : ℤ) (witnessSites j), 1)) (fun _ ↦ Fin.last 3)
    hadamardUnitaryDouble
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
    (fun _ ↦ 1) (1 / 2) 1 0 (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) witnessSites
    (fun A B : Fin 1 → ℝ ↦ ∑ _j : Unit, (@Matrix.toEuclideanCLM ℂ
      (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.regularizedKernel (1 / 4) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 0 1
        (WithLp.toLp 2 A) (WithLp.toLp 2 B)))

/-- **The cube `B♯` of the witness insertion has radius at most `2`**: the smallest box of the
unit cubes at `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)` has half-widths `1, 1, ½`. -/
theorem insBoxSharpRadius_witnessSites_le : insBoxSharpRadius (0 : ℤ) witnessSites ≤ 2 := by
  have hμ : ∀ μ : Fin 3, (insBoxHi (0 : ℤ) witnessSites μ - insBoxLo 0 witnessSites μ) / 2 ≤ 1 := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · simp only [insBoxHi, insBoxLo, Fin.cons_zero]
      norm_num
    · simp only [insBoxHi, insBoxLo, Fin.cons_succ]
      have h1 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (witnessSites j a : ℝ)) ≤ 1 :=
        Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> fin_cases a <;> simp [witnessSites]
      have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (witnessSites j a : ℝ)) :=
        Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> fin_cases a <;> simp [witnessSites]
      linarith
  have h := Finset.sup'_le Finset.univ_nonempty _ fun μ _ ↦ hμ μ
  unfold insBoxSharpRadius
  linarith

/-- **`G_X` is a Weyl insertion of norm `‖X‖` with the cube `B♯`** (QED3.tex 31a47c5:3018–3021,
`isWeylInsertion_coverLatticeInsKernel`): `X ∈ 𝔚(S, Λ)`
(`fourierMultiplier_heatSymbol_mem_localWeylAlgebra`), the crossing sites `(0, 0; 1)`,
`(0, e₀; 1)` are distinct, and the link `S` joins them. -/
theorem isWeylInsertion_witnessInsertion :
    IsWeylInsertion (Fin 2) (Fin 1) 1 (fun _ ↦ 1) (1 / 2) (1 / 4) ‖witnessHeat‖
      (insBoxSharpCenter (0 : ℤ) witnessSites) (insBoxSharpRadius (0 : ℤ) witnessSites)
      witnessInsertion := by
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  refine isWeylInsertion_coverLatticeInsKernel (κ₀ := Unit) (fun _ ↦ 1) (1 / 2) 0 witnessSites
    (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (L := fun _ ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
    (fun a b _ ↦ Subsingleton.elim a b) (fun a b hab ↦ ?_) (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, ?_⟩⟩)
    (by norm_num)
    (fourierMultiplier_heatSymbol_mem_localWeylAlgebra _ _ _ zero_le_one)
    (δ₀ := fun _ ↦ 0) (Q₀ := fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (lam₀ := fun _ ↦ 0) (cc₀ := fun _ ↦ 1) (Υ₀ := fun _ ↦ 1)
    (u₀ := fun _ ↦ Lp.heatSymbol (V := EuclideanSpace ℝ (Fin 1)) _ 1 zero_le_one)
    (fun _ ↦ Matrix.PosSemidef.one.smul zero_le_one)
    (fun _ ξ ↦ Lp.heatSymbol_apply_eq_scaledGaussian zero_le_one ξ) ?_
  · have h0 := congrArg Prod.fst hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h0 hne
    · exact absurd h0.symm hne
    · rfl
  · simp [witnessSites]
  · simp [Lp.weyl_zero]

/-- **The witness operator is not a multiple of the identity** (RV42 F3): its Fourier symbol
`ξ ↦ e^{-‖2πξ‖²}` (`Lp.heatSymbol`) is `1` at `ξ = 0` and `e^{-4π²} ≠ 1` at `ξ = e₀`, and a
Fourier multiplier determines its symbol (`Lp.fourierMultiplier_injective`). -/
theorem witnessHeat_ne_smul_one (c : ℂ) : witnessHeat ≠ c • 1 := by
  intro h
  have hs : Lp.heatSymbol (V := EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) 1 zero_le_one = c • 1 :=
    Lp.fourierMultiplier_injective (by rw [map_smul, map_one]; exact h)
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      ((Real.exp (-1 * ‖(2 * Real.pi) • ξ‖ ^ 2) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
          EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) = c • 1 := fun ξ ↦ by
    rw [← Lp.heatSymbol_apply (1 : ℝ) zero_le_one ξ, hs]
    rfl
  set v := EuclideanSpace.single (∅ : Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) (1 : ℂ)
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0
    simp [v] at this
  have e := congrArg (fun T : EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) ↦ T v)
    ((hval 0).trans (hval (EuclideanSpace.single 0 1)).symm)
  simp only [_root_.smul_apply, one_apply_eq_self] at e
  have e' := Complex.ofReal_injective (smul_left_injective ℂ hv e)
  rw [smul_zero, norm_zero, Real.exp_eq_exp, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at e'
  nlinarith [Real.pi_pos]

/-- **The Gaussian ratio of the witness kernel**: `g₁(x)⁻¹ k(x) = (1/√3) e^{x²/3}` for the kernel
`k = gaussianKernel ((2 · ¼) I + I) 0` of `X = e^{-|E|²}` at the heat parameter `¼` on one link
(`Matrix.gaussianKernel_half_smul` at `Q_s = 3 I`). -/
theorem gaussianPDFReal_inv_mul_gaussianKernel_witness (x : ℝ) :
    (((ProbabilityTheory.gaussianPDFReal 0 1 x)⁻¹ : ℝ) : ℂ) *
      Matrix.gaussianKernel ((2 * (1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1) 0
        (fun _ ↦ x) = (((Real.sqrt 3)⁻¹ * Real.exp (x ^ 2 / 3) : ℝ) : ℂ) := by
  have hB : (2 * (1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1 =
      (1 / 2 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [smul_smul, ← add_smul]
    norm_num
  have hpd : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hdet : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 3 := by
    simp
  have hinv : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 3 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_one]
    norm_num
  have hexp : (1 / 2 : ℂ) * ((0 + Complex.I • (Complex.ofReal ∘ fun _ : Fin 1 ↦ x)) ⬝ᵥ
      ((1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal *ᵥ
        (0 + Complex.I • (Complex.ofReal ∘ fun _ : Fin 1 ↦ x))) =
      ((-(x ^ 2 / 6) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, mul_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have ha : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hB, Matrix.gaussianKernel_half_smul hpd, hdet, hinv, hexp, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Fintype.card_fin, pow_one]
  rw [mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg,
    show x ^ 2 / 3 = x ^ 2 / 2 + -(x ^ 2 / 6) by ring, Real.exp_add]
  field_simp

/-- **`G_X` is the bosonic scalar `(1/√3) e^{x²/3}`** (RV42 F3, r78): the kernel of `X` is the
scalar `gaussianKernel ((2 · ¼) I + I) 0 (A' - A) · 1` (the regularized kernel at `δ = 0`,
`λ = 0`, `c = 1`, `Υ₀ = 1`), so `coverLatticeInsKernel_smul_one` and
`gaussianPDFReal_inv_mul_gaussianKernel_witness` give `G_X(Â) = (1/√3) e^{x²/3} · 1`, `x` the
curvature `x = Â(e₀, e₁) - Â(0, e₁) - (Â(e₁, e₀) - Â(0, e₀))` of the plaquette of the
directions `0, 1` at the origin (`e₀ = (1, 0, 0)` the time, `e₁ = (0, 1, 0)`). -/
theorem witnessInsertion_eq (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    witnessInsertion Â = (((Real.sqrt 3)⁻¹ * Real.exp ((Â (linkEquiv
      (Fin.cons (α := fun _ ↦ ℤ) 1 (0 : Fin 2 → ℤ), 1)) -
        Â (linkEquiv (Fin.cons (α := fun _ ↦ ℤ) 0 (0 : Fin 2 → ℤ), 1)) -
        (Â (linkEquiv (Fin.cons (α := fun _ ↦ ℤ) 0 (Pi.single (0 : Fin 2) (1 : ℤ)), 0)) -
          Â (linkEquiv (Fin.cons (α := fun _ ↦ ℤ) 0 (0 : Fin 2 → ℤ), 0)))) ^ 2 / 3) : ℝ) :
            ℂ) • 1 := by
  have h1 := coverLatticeInsKernel_smul_one (n := 2) (s := Fin 2 ⊕ Fin 2) (J := Fin 2)
    (S := Fin 1) (fun j ↦ (Fin.cons (0 : ℤ) (witnessSites j), 1))
    (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
    (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) (ρ := 1 / 2) (by norm_num [abs_of_pos]) 1 0
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) witnessSites
    (fun A B ↦ Matrix.gaussianKernel ((2 * (1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (1 : ℝ) • 1) 0 (A - B)) Â
  refine Eq.trans ?_ (h1.trans ?_)
  · unfold witnessInsertion
    congr 2
    funext A B
    simp only [Lp.regularizedKernel, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, Complex.ofReal_one,
      WithLp.ofLp_zero, WithLp.ofLp_sub, Finset.univ_unique, Finset.sum_singleton, map_smul,
      map_one]
    congr 2
    · funext i
      simp
    · congr!
  · congr 1
    rw [Fin.prod_univ_one, ← gaussianPDFReal_inv_mul_gaussianKernel_witness]
    simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add, Fin.succ_zero_eq_one]
    congr 2
    funext σ
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- **`G_X` is unbounded** (RV42 F3, r78): its constant coefficient `(1/√3) e^{x²/3}`
(`witnessInsertion_eq`) is unbounded in the curvature `x`; here `x = t` is the potential of the
link `((1, 0, 0), e₁)`, all other potentials `0`. So the coordinate bound `‖X‖` of `G_X`
(`IsWeylInsertion.coordinateBound`) is not the sup-norm bound of `coordinateBound_algebraMap`. -/
theorem not_bddAbove_witnessInsertion
    [LinearOrder (((Fin (2 + 1) → ℤ) × SignedPerm (Fin (2 + 1))) × (Fin 2 ⊕ Fin 2))] :
    ¬ BddAbove (Set.range fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
      ‖coverCoeff ∅ (witnessInsertion Â)‖) := by
  rintro ⟨C, hC⟩
  have hval := hC ⟨fun l ↦ if linkEquiv.symm l =
    (Fin.cons (α := fun _ ↦ ℤ) 1 (0 : Fin 2 → ℤ), (1 : Fin 3)) then 3 * (|C| + 1) else 0, rfl⟩
  simp only [witnessInsertion_eq, map_smul, coverCoeff_one, Equiv.symm_apply_apply, Prod.mk.injEq,
    Fin.cons_inj, zero_ne_one, false_and, and_false, and_true, ↓reduceIte, sub_zero, smul_eq_mul,
    mul_one, Complex.norm_real, Real.norm_eq_abs] at hval
  rw [abs_of_pos (by positivity)] at hval
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have he := Real.add_one_le_exp ((3 * (|C| + 1)) ^ 2 / 3)
  have hkey : (3 * (|C| + 1)) ^ 2 / 3 / 2 ≤
      (Real.sqrt 3)⁻¹ * Real.exp ((3 * (|C| + 1)) ^ 2 / 3) := by
    rw [inv_mul_eq_div, le_div_iff₀ h3]
    have h1 : (3 * (|C| + 1)) ^ 2 / 3 / 2 * Real.sqrt 3 ≤ (3 * (|C| + 1)) ^ 2 / 3 / 2 * 2 :=
      mul_le_mul_of_nonneg_left hs3.le (by positivity)
    linarith
  have hC1 : C < (3 * (|C| + 1)) ^ 2 / 3 / 2 := by
    nlinarith [sq_nonneg |C|, abs_nonneg C, le_abs_self C]
  linarith

/-! ### A Grassmann local operator insertion -/

/-- The vacancy weight of the crossing mode `ζ₀ = (0, 0, inl 0)` (bond `0`, group `g = 0`, spin
`inl 0`): `0` at `ζ₀`, `1` at the other modes. -/
def witnessVacancyWeight (m : Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) : ℂ :=
  if m = (0, 0, Sum.inl 0) then 0 else 1

/-- **The vacancy projection `1 - n₀`** of the local Fock space, `n₀` the occupation of `ζ₀`: the
diagonal Fock operator `fockWeight witnessVacancyWeight` (`A ↦ ∏_{m ∈ A} v_m`, which is `0` on
the occupations containing `ζ₀` and `1` on the others). -/
abbrev witnessVacancy :
    EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) :=
  @Matrix.toEuclideanCLM ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
    (@Finset.decidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
      (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))
    (@ExteriorAlgebra.fockWeight ℂ (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
      (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance) _
      witnessVacancyWeight)

/-- **The electric heat operator with a vacancy** `X = e^{-|E_S|²} (1 - n₀)` of the link
`S = {(0, 0) → (0, e₀)}` on `L²(ℝ^S; 𝓕_Λ)`: one normal-form term (`δ = 0`, the heat symbol, the
Fock coefficient `1 - n₀`). -/
abbrev witnessHeatVacancy :
    Lp (EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol (V := EuclideanSpace ℝ (Fin 1)) _ 1 zero_le_one *
    BoundedContinuousFunction.const _ witnessVacancy)

/-- **`X = e^{-|E_S|²} (1 - n₀)` belongs to `𝔚(S, Λ)`**: the heat operator
(`fourierMultiplier_heatSymbol_mem_localWeylAlgebra`) times the constant Fock coefficient
`1 - n₀`, diagonal and so of gauge grade `0` (`fourierMultiplier_const_mem_localWeylAlgebra`,
`toEuclideanCLM_diagonal_mem_gaugeGrading`). -/
theorem witnessHeatVacancy_mem_localWeylAlgebra :
    witnessHeatVacancy ∈ localWeylAlgebra 0 1
      (fun m : Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (witnessSites m.1))
      ExteriorAlgebra.modeCharge fun _ : Fin 1 ↦ linkEquiv ((0 : Fin 2 → ℤ), (0 : Fin 2)) := by
  rw [witnessHeatVacancy, map_mul]
  exact mul_mem (fourierMultiplier_heatSymbol_mem_localWeylAlgebra _ _ _ zero_le_one)
    (fourierMultiplier_const_mem_localWeylAlgebra (toEuclideanCLM_diagonal_mem_gaugeGrading _))

/-- **The insertion `G_X` of `X = e^{-|E_S|²} (1 - n₀)`** (`weylInsertion`, QED3.tex
31a47c5:3011–3021, heat parameter `1/4`) at the placement of `witnessInsertion`: the charge
`q = 1`, the weights `w = 1`, `ρ = ½`, the crossing sites `(0, 0; 1)`, `(0, e₀; 1)` at time `0`
and the link `S` joining them. -/
abbrev witnessVacancyInsertion : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
    ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :=
  weylInsertion (fun _ ↦ 1) (1 / 2) 1 0 witnessSites (fun _ ↦ 1)
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) (1 / 4) witnessHeatVacancy

/-- **`G_X` is a Weyl insertion of norm `‖X‖` with the cube `B♯`**
(`isWeylInsertion_weylInsertion`, `witnessHeatVacancy_mem_localWeylAlgebra`). -/
theorem isWeylInsertion_witnessVacancyInsertion :
    IsWeylInsertion (Fin 2) (Fin 1) 1 (fun _ ↦ 1) (1 / 2) (1 / 4) ‖witnessHeatVacancy‖
      (insBoxSharpCenter (0 : ℤ) witnessSites) (insBoxSharpRadius (0 : ℤ) witnessSites)
      witnessVacancyInsertion := by
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  refine isWeylInsertion_weylInsertion (fun _ ↦ 1) (1 / 2) 0 witnessSites (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun a b _ ↦ Subsingleton.elim a b) (fun a b hab ↦ ?_)
    (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, ?_⟩⟩) (by norm_num) witnessHeatVacancy_mem_localWeylAlgebra
  · have h0 := congrArg Prod.fst hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h0 hne
    · exact absurd h0.symm hne
    · rfl
  · simp [witnessSites]

/-- **The regularized kernel of a witness term** at the heat parameter `1/4`
(`Lp.regularizedKernel` at `δ = 0`, `Q = I`, `λ = 0`, `c = 1`):
`k(A, B) = gaussianKernel ((2 · ¼) I + I) 0 (A - B) · Υ`. -/
theorem toEuclideanCLM_symm_regularizedKernel_witness
    (Υ : EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)))) (A B : Fin 1 → ℝ) :
    (@Matrix.toEuclideanCLM ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
      inferInstance (@Finset.decidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.regularizedKernel (1 / 4) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 0 Υ
        (WithLp.toLp 2 A) (WithLp.toLp 2 B)) =
      Matrix.gaussianKernel ((2 * (1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1) 0
        (A - B) •
        (@Matrix.toEuclideanCLM ℂ (Finset (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
          inferInstance (@Finset.decidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
              inferInstance))).symm Υ := by
  simp only [Lp.regularizedKernel, inner_zero_left, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, mul_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, Complex.ofReal_one,
    WithLp.ofLp_zero, WithLp.ofLp_sub, map_smul]
  congr 2
  funext i
  simp

/-- **`G_X` is the insertion of a diagonal Fock kernel**: the kernel of
`X = e^{-|E_S|²} (1 - n₀)` at the heat parameter `1/4` is
`gaussianKernel ((2 · ¼) I + I) 0 (A' - A) · ∏ v` (`Lp.weylKernel_eq_sum` at the one-term
presentation of `X`, `toEuclideanCLM_symm_regularizedKernel_witness`). -/
theorem witnessVacancyInsertion_eq_coverLatticeInsKernel :
    witnessVacancyInsertion = coverLatticeInsKernel
      (fun j ↦ (Fin.cons (0 : ℤ) (witnessSites j), 1)) (fun _ ↦ Fin.last 3)
      hadamardUnitaryDouble
      (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      (fun _ ↦ 1) (1 / 2) 1 0 (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) witnessSites
      (fun A B ↦ Matrix.gaussianKernel ((2 * (1 / 4) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 : ℝ) • 1) 0 (A - B) •
        @ExteriorAlgebra.fockWeight ℂ (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance) _
          witnessVacancyWeight) := by
  unfold witnessVacancyInsertion weylInsertion
  refine congrArg (coverLatticeInsKernel _ _ _ _ _ _ _ _ _ _) (funext fun A ↦ funext fun B ↦ ?_)
  rw [Lp.weylKernel_eq_sum (κ := Unit) (by norm_num)
    (Q := fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ ↦ Matrix.PosSemidef.one.smul zero_le_one) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ witnessVacancy) (fun _ ↦ Lp.heatSymbol (V := EuclideanSpace ℝ (Fin 1)) _ 1
      zero_le_one * BoundedContinuousFunction.const _ witnessVacancy) (fun _ ξ ↦ ?_) ?_]
  · rw [Finset.univ_unique, Finset.sum_singleton, toEuclideanCLM_symm_regularizedKernel_witness,
      StarAlgEquiv.symm_apply_apply]
  · simp [Lp.weyl_zero]
  · change Lp.heatSymbol _ 1 zero_le_one ξ * witnessVacancy = _
    rw [Lp.heatSymbol_apply_eq_scaledGaussian, smul_mul_assoc, one_mul, one_mul]

/-- **The reflected crossing mode `Θζ₀ = -ε₀ ψ̄(x₀) e₀`** of `ζ₀ = (0, 0, inl 0)` on the cover
(`loMode`): `x₀` the chamber site `(0, 0, 0; 1)` of the crossing site `(0, 0)`, `e₀` the column
`inl 0` of the Hadamard frame `H ⊕ H`, `ε₀ = 1`. -/
abbrev witnessLoMode : CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ :=
  ExteriorAlgebra.loMode (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
    (fun j α ↦ Finsupp.single (toLex ((((Fin.cons (0 : ℤ) (witnessSites j) : Fin (2 + 1) → ℤ),
      (1 : SignedPerm (Fin (2 + 1)))), α), 0)) 1)
    (fun j α ↦ Finsupp.single (toLex ((((Fin.cons (0 : ℤ) (witnessSites j) : Fin (2 + 1) → ℤ),
      (1 : SignedPerm (Fin (2 + 1)))), α), 1)) 1) (0, 0, Sum.inl 0)

/-- **The crossing mode `ζ₀ = e₀⋆ ψ(x'₀)`** on the cover (`upMode`): `x'₀` the neighbour of `x₀`
across the bond of type `3`. -/
abbrev witnessUpMode : CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ :=
  ExteriorAlgebra.upMode (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
      ((Fin.cons (0 : ℤ) (witnessSites j) : Fin (2 + 1) → ℤ), (1 : SignedPerm (Fin (2 + 1))))
      (Fin.last 3), α), 0)) 1)
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
      ((Fin.cons (0 : ℤ) (witnessSites j) : Fin (2 + 1) → ℤ), (1 : SignedPerm (Fin (2 + 1))))
      (Fin.last 3), α), 1)) 1) (0, 0, Sum.inl 0)

/-- **`G_X` has a degree-two Grassmann part** (RV42 F3): for `X = e^{-|E_S|²} (1 - n₀)`,
`G_X(Â) = G_{X₁}(Â) (1 - ¼ e^{i a₀} Θζ₀ ζ₀)`, `G_{X₁}(Â) = (1/√3) e^{x²/3} · 1` the insertion of
the heat operator (`witnessInsertion`, `witnessInsertion_eq`) and `a₀ = Â((0, 0, 0), e₀)` the
temporal potential at the crossing site `(0, 0)`. The kernel `g · ∏ v`
(`witnessVacancyInsertion_eq_coverLatticeInsKernel`) inserts to the insertion of `g · 1` times
`exp (∑ᵢ ωᵢ φᵢ (vᵢ - 1) Θζᵢ ζᵢ)` (`coverLatticeInsKernel_smul_fockWeight`); the only nonzero term
is `ζ₀`, with `ω₀ = (w/2)(1 - ρ) = ¼`, `φ₀ = e^{i a₀}`, `v₀ - 1 = -1`, and `(Θζ₀ ζ₀)² = 0`
(`ExteriorAlgebra.exp_smul_ι_mul_ι`). -/
theorem witnessVacancyInsertion_eq (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    witnessVacancyInsertion Â = witnessInsertion Â *
      (1 + (-(1 / 4 : ℂ) * Complex.exp (Complex.I *
        Â (linkEquiv (Fin.cons (α := fun _ ↦ ℤ) 0 (0 : Fin 2 → ℤ), 0)))) •
        (ExteriorAlgebra.ι ℂ witnessLoMode * ExteriorAlgebra.ι ℂ witnessUpMode)) := by
  rw [witnessVacancyInsertion_eq_coverLatticeInsKernel,
    coverLatticeInsKernel_smul_fockWeight (n := 2) (J := Fin 2) (s := Fin 2 ⊕ Fin 2)
      (S := Fin 1) _ _ _ _ (fun _ ↦ zero_le_one) (by norm_num [abs_of_pos])]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold witnessInsertion
    refine congrFun (congrArg (coverLatticeInsKernel (n := 2) (J := Fin 2) (s := Fin 2 ⊕ Fin 2)
      (S := Fin 1) _ _ _ _ _ _ _ _ _ _) (funext fun A ↦ funext fun B ↦ ?_)) Â
    rw [Finset.univ_unique, Finset.sum_singleton, toEuclideanCLM_symm_regularizedKernel_witness,
      map_one]
    congr!
  · rw [Fintype.sum_eq_single (0, 0, Sum.inl 0) (fun i hi ↦ by
      simp [witnessVacancyWeight, hi]), ExteriorAlgebra.exp_smul_ι_mul_ι]
    refine congrArg (fun c : ℂ ↦ (1 : ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) +
      c • (ExteriorAlgebra.ι ℂ witnessLoMode * ExteriorAlgebra.ι ℂ witnessUpMode)) ?_
    simp [witnessVacancyWeight, ExteriorAlgebra.modeWeight, ExteriorAlgebra.modePhase,
      ExteriorAlgebra.modeCharge, siteEval, witnessSites]
    norm_num

/-- **`G_X` is not a scalar** (RV42 F3): for every `Â` and every `c`, `G_X(Â) ≠ c · 1`; so `G_X`
is not a bosonic integrand `Â ↦ g(Â) · 1`. The functional `Φ(z) = ∫ map P z`, `P` the
coefficients of the generators `ψ̄_{(x₀, inl 0)}` and `ψ_{(x'₀, inl 0)}` and `∫` the Berezin
integral of `ℂ²`, kills the scalars (`ExteriorAlgebra.berezin_algebraMap`), while
`Φ(G_X(Â)) = (1/√3) e^{x²/3} · (-¼ e^{i a₀}) · (-ε₀ H₀₀ conj H₀₀) ≠ 0`
(`witnessVacancyInsertion_eq`, `ExteriorAlgebra.berezin_piBasisFun_ι_mul_ι`, `H₀₀ = 1/√2`). -/
theorem witnessVacancyInsertion_ne_algebraMap (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ)
    (c : ℂ) : witnessVacancyInsertion Â ≠
      algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) c := by
  intro h
  let P : (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi fun k ↦
    Finsupp.lapply (![(toLex ((((Fin.cons (0 : ℤ) (witnessSites 0) : Fin (2 + 1) → ℤ),
      (1 : SignedPerm (Fin (2 + 1)))), Sum.inl 0), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)),
      (toLex ((chamberNeighbor (AddMonoidHom.id _)
        ((Fin.cons (0 : ℤ) (witnessSites 0) : Fin (2 + 1) → ℤ), (1 : SignedPerm (Fin (2 + 1))))
        (Fin.last 3), Sum.inl 0), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2))] k)
  have e := congrArg (fun z ↦ ExteriorAlgebra.berezin (Pi.basisFun ℂ (Fin 2))
    (ExteriorAlgebra.map P z)) h
  simp only [AlgHom.commutes, ExteriorAlgebra.berezin_algebraMap] at e
  rw [witnessVacancyInsertion_eq, witnessInsertion_eq, smul_one_mul] at e
  simp only [map_smul, map_add, map_one, map_mul, ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.berezin_one, ExteriorAlgebra.berezin_piBasisFun_ι_mul_ι, zero_add] at e
  simp [P] at e
  simp [witnessLoMode, witnessUpMode, ExteriorAlgebra.loMode, ExteriorAlgebra.upMode,
    hadamardUnitaryDouble, unitaryDouble, hadamardUnitary, Matrix.pauliHadamard,
    Matrix.pauli] at e

/-! ### thm:diag-amplification at the witness data -/

open Classical in
/-- **thm:diag-amplification at the witness data, `G = 1`** (RV40 F6, RV42 F2;
`diag_amplification` instantiated, with every instance and the presentation built here):
`nᵢ = 2^{i+6}`, `h = 32`, `R = 2`, `h'' = 256`, `k = 128`, `A = (0, 0, 1)`, `O = 2 cos F_p`
with the support box `(17/2, 1/2, 8) + [-½, ½]³`, `r = 2π`, `w = 1`, `ρ = ½`, `M = 0`, `G = 1`,
`C = 1`, the presentation `(τ_D, b)`: for all large `i` and every `t ≥ 0`,
`|μ_i^t(1)| ≤ γ_{t,i}(128)`. -/
theorem diagAmplificationWitness :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) 1 c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1)‖ ≤
        1 * Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3 +
          ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ := diagAmplificationWitness_widths (R := 2) le_rfl
  have key := (diag_amplification (n := fun i ↦ 2 ^ (i + 6)) (h := 32) tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h) 2).2.2
    256 128 hdiv hL h16 hdvd h4'' h2k
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  exact hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 0 1 1 (one_mem_boxObsEven _ 0 2)
    (coordinateBound_one (by positivity) _ _ _ 0 2) t ht _ _ hτ hbD

open Classical in
/-- **thm:diag-amplification at a local operator insertion** (RV40 F6, RV42 F2–F3;
`diag_amplification_weylInsertion`, QED3.tex 31a47c5:3569–3572, instantiated, with the
presentation and every instance argument built here): at the data of
`diagAmplificationWitness`, with the charge `q = 1`, the insertion `G_X` of the electric heat
operator `X = e^{-|E_S|²}` (`witnessInsertion`, a Weyl insertion of norm `‖X‖` with the cube
`B♯`, `isWeylInsertion_witnessInsertion`; so an even local integrand of `B♯` with the coordinate
bound `‖X‖` there, `IsWeylInsertion.mem_boxObsEven`, `IsWeylInsertion.coordinateBound`): for all
large `i` and every `t ≥ 0`, `|μ_i^t(G_X)| ≤ ‖X‖ γ_{t,i}(128)`. -/
theorem diagAmplificationWitness_weyl :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) witnessInsertion c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1)‖ ≤
        ‖witnessHeat‖ * Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt *
          ((128 : ℕ) : ℝ) ^ 3 + ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have key := diag_amplification_weylInsertion (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩
    ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 _ witnessInsertion _ isWeylInsertion_witnessInsertion
    1 1 (by simp) (fun v ↦ by simp) t ht _ _
    hτ hbD

open Classical in
/-- **thm:diag-amplification at a Grassmann local operator insertion** (RV42 F3;
`diag_amplification_weylInsertion`, QED3.tex 31a47c5:3569–3572, instantiated, with the
presentation and every instance argument built here): at the data of
`diagAmplificationWitness_weyl`, with the insertion `G_X` of `X = e^{-|E_S|²} (1 - n₀)`
(`witnessVacancyInsertion`, a Weyl insertion of norm `‖X‖` with the cube `B♯`,
`isWeylInsertion_witnessVacancyInsertion`), for all large `i` and every `t ≥ 0`,
`|μ_i^t(G_X)| ≤ ‖X‖ γ_{t,i}(128)`. `G_X` is not a scalar at any `Â`
(`witnessVacancyInsertion_ne_algebraMap`), so it is not a bosonic integrand and this bound is
not the sup-norm bound of `coordinateBound_algebraMap`. -/
theorem diagAmplificationWitness_vacancy :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) witnessVacancyInsertion c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1)‖ ≤
        ‖witnessHeatVacancy‖ * Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt *
          ((128 : ℕ) : ℝ) ^ 3 + ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have key := diag_amplification_weylInsertion (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩
    ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 _ witnessVacancyInsertion _
    isWeylInsertion_witnessVacancyInsertion 1 1 (by simp) (fun v ↦ by simp) t ht _ _
    hτ hbD

/-! ### The a priori bound at the witness data -/

open Classical in
/-- **The reduction of eq:diag-polynomial-apriori at the witness data**
(`diag_polynomial_apriori_of_normalForm` instantiated, with the presentation and every instance
argument built here): at the data of `diagAmplificationWitness`, with the box
`B = (17/2, 1/2, 8) + [-½, ½]³` of the plaquette `p`, the integrand `P = e^{iF_p}` and its
one-term normal form `Z[Φ P] = 1 · Z[Φ φ_p 1]` (`Y = 1`, coordinate bound `1`), and the outer
character `φ_β = e^{iF_p}` (`B₀ = {p}`): for all large `i` and every `t ≥ 0`,
`|μ_i^t(φ_β P)| ≤ (∑_a |b_a| C_a) γ_{t,i}(128) = γ_{t,i}(128)`. -/
theorem diagPolynomialAprioriWitness :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (fun Â ↦ Complex.exp
                ((∑ σ ∈ ({witnessPlaquette} : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
                  (fun _ ↦ (1 : ℝ)) σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
                    Complex.I) • (fun Â' ↦ Complex.exp ((∑ σ ∈ ({witnessPlaquette} :
                      Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))), (fun _ ↦ (1 : ℝ)) σ *
                        coboundary (fun i ↦ Pi.single i 1) 1 Â' σ : ℝ) * Complex.I) •
                          (1 : ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))) Â) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1)‖ ≤
        (∑ _a ∈ (Finset.univ : Finset Unit), ‖(1 : ℂ)‖ * 1) *
          Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3 +
          ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ := diagAmplificationWitness_widths (R := 1 / 2)
    (by norm_num)
  have key := diag_polynomial_apriori_of_normalForm (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h) (1 / 2)
    256 128 hdiv hL h16 hdvd h4'' h2k
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hp : ∀ σ ∈ ({witnessPlaquette} : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
      cellSet σ ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2) := fun σ hσ ↦ by
    rw [Finset.mem_singleton.1 hσ]
    exact cellSet_witnessPlaquette_subset
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  exact hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 ![17 / 2, 1 / 2, 8] Finset.univ (fun _ ↦ 1)
    (fun _ ↦ {witnessPlaquette}) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ one_mem_boxObsEven _ _ _) (fun _ _ ↦ coordinateBound_one (by positivity) _ _ _ _ _)
    (fun _ _ ↦ hp) _ {witnessPlaquette} hp (fun _ ↦ 1) t ht _ _ hτ hbD
    (fun Φ _ _ ↦ by simp)

/-- **Boxes of radius at most `2` embed in `D_i`** (`D_i = adaptedTorus 2^{i+5}`,
`embeds_cube_adaptedTorus`: `2 · 2 + 2 < 2^{i+5}`). -/
theorem embeds_witnessTorus (i : ℕ) (z : Fin 3 → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2) :
    Embeds (QuotientAddGroup.mk' (witnessTorus i)).ker (cube z R) := by
  rw [QuotientAddGroup.ker_mk']
  have e : witnessTorus i = adaptedTorus ((2 ^ (i + 5) : ℕ) : ℤ) := by
    simp [witnessTorus, adaptedTorus]
  rw [e]
  refine embeds_cube_adaptedTorus hR0 ?_ z
  have h : (32 : ℝ) ≤ ((2 ^ (i + 5) : ℕ) : ℤ) := by
    have h1 : (32 : ℕ) ≤ 2 ^ (i + 5) := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (i + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  linarith

open Classical in
/-- **The a priori bound at a two-term normal form** (`diag_polynomial_apriori_of_normalForm`
with the normal form given by the linearity of `μ_i^t` on `𝒢^{ev}(B♯)`,
`chamberFunctional_smul_coverTwist_liftRead_sum`, `embeds_witnessTorus`): at the data of
`diagAmplificationWitness_weyl`, the integrand `P = G_X + 1` has `|μ_i^t(P)| ≤ (‖X‖ + 1)
γ_{t,i}(128)` for all large `i` and every `t ≥ 0`. -/
theorem diagPolynomialAprioriWitness_sum :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (fun Â ↦ Complex.exp
                ((∑ σ ∈ (∅ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
                  (fun _ ↦ (0 : ℝ)) σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
                    Complex.I) • (fun Â' ↦ witnessInsertion Â' + 1) Â) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1)‖ ≤
        (∑ a ∈ (Finset.univ : Finset (Fin 2)), ‖(1 : ℂ)‖ * ![‖witnessHeat‖, 1] a) *
          Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3 +
          ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have key := diag_polynomial_apriori_of_normalForm (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) 256 128 hdiv hL h16 hdvd h4'' h2k
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hX := isWeylInsertion_witnessInsertion
  have hG := hX.mem_boxObsEven one_pos (mul_one (2 * Real.pi)) (by norm_num)
  have hC := hX.coordinateBound one_pos (by positivity) (mul_one (2 * Real.pi)) zero_le_one
    zero_le_one (by norm_num [abs_of_pos]) 0
  have hR0 : 0 ≤ insBoxSharpRadius (0 : ℤ) witnessSites := by
    unfold insBoxSharpRadius
    have h := Finset.le_sup' (fun μ : Fin 3 ↦ (insBoxHi (0 : ℤ) witnessSites μ -
      insBoxLo (0 : ℤ) witnessSites μ) / 2) (Finset.mem_univ 0)
    have h0 := insBoxLo_le_insBoxHi (0 : ℤ) witnessSites 0
    linarith
  have hY : ∀ a ∈ (Finset.univ : Finset (Fin 2)), (fun Â ↦ Complex.exp ((∑ σ ∈
      (∅ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))), (fun _ ↦ (0 : ℝ)) σ *
        coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
          (![witnessInsertion, 1] : Fin 2 → _) a Â) ∈ boxObsEven (Fin 2 ⊕ Fin 2) (2 * Real.pi)
            (insBoxSharpCenter (0 : ℤ) witnessSites) (insBoxSharpRadius (0 : ℤ) witnessSites) :=
    fun a _ ↦ character_smul_mem_boxObsEven (by
      fin_cases a
      exacts [hG, one_mem_boxObsEven _ _ _]) ∅ (by simp) _
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  refine hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 (insBoxSharpCenter (0 : ℤ) witnessSites) Finset.univ
    (fun _ ↦ 1) (fun _ ↦ ∅) (fun _ _ ↦ 0) ![witnessInsertion, 1] ![‖witnessHeat‖, 1]
    (fun a _ ↦ by fin_cases a; exacts [hG, one_mem_boxObsEven _ _ _])
    (fun a _ ↦ by fin_cases a; exacts [hC, coordinateBound_one (by positivity) _ _ _ _ _])
    (fun _ _ ↦ by simp) _ ∅ (by simp) (fun _ ↦ 0) t ht _ _ hτ hbD (fun Φ hΦ hK ↦ ?_)
  obtain ⟨K, hK⟩ := hK
  have hsum := chamberFunctional_smul_coverTwist_liftRead_sum
    (QuotientAddGroup.mk' (witnessTorus i)) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    (fun _ ↦ 1) (1 / 2) 0 (witnessBackground i)
    (by positivity) (witnessTrivialization i) Finset.univ hY
    (embeds_witnessTorus i _ hR0 insBoxSharpRadius_witnessSites_le) hΦ hK
  have hP : (fun Â' ↦ witnessInsertion Â' + 1) = fun Â ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
      Complex.exp ((∑ σ ∈ (∅ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
        (fun _ ↦ (0 : ℝ)) σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
          (![witnessInsertion, 1] : Fin 2 → _) a Â := funext fun Â ↦ by
    simp [Fin.sum_univ_two]
  rw [hP]
  refine hsum.trans ?_
  simp only [one_mul]

/-! ### The exponential moments at the witness data -/

open scoped ComplexOrder in
open Classical in
/-- **eq:diag-tilted-domination at the witness data** (`diag_tilted_domination` instantiated,
with the presentation and every instance argument built here): at the data of
`diagAmplificationWitness`, with the box `B = (17/2, 1/2, 8) + [-½, ½]³` of the plaquette `p` and
`β = s 1_p`, `s` real, for all large `i` and every `t ≥ 0`,
`μ_i^t(e^{s F_p}) ≤ e^{s²/2} γ_{t,i}(128)` in the order of `ℂ`. The coordinate bound `e^{s²/2}` of
`e^{s F_p}` is that of Gaussian domination (`coordinateBound_exp_pairing`). -/
theorem diagTiltedDominationWitness (s : ℝ) :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (fun Â ↦
                algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
                  (Real.exp (∑ σ ∈ ({witnessPlaquette} :
                    Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
                      s * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) ≤
        ((Real.exp ((∑ _σ ∈ ({witnessPlaquette} :
            Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))), s ^ 2) / 2) *
          Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3 +
          ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) : ℝ) : ℂ) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ := diagAmplificationWitness_widths (R := 1 / 2)
    (by norm_num)
  have key := diag_tilted_domination (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h) (1 / 2)
    256 128 hdiv hL h16 hdvd h4'' h2k
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hp : ∀ σ ∈ ({witnessPlaquette} : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
      cellSet σ ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2) := fun σ hσ ↦ by
    rw [Finset.mem_singleton.1 hσ]
    exact cellSet_witnessPlaquette_subset
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  exact hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 ![17 / 2, 1 / 2, 8] {witnessPlaquette} hp (fun _ ↦ s) t ht _ _
    hτ hbD

open Classical in
/-- **The coordinate tail at the witness data** (`diag_tilted_tail` instantiated, with the
presentation and every instance argument built here): at the data of `diagAmplificationWitness`,
for the plaquette `p` in its box `(17/2, 1/2, 8) + [-½, ½]³`, every `s ≥ 0` and tail radius `R'`,
for all large `i` and `t ≥ 0`, `ν_i^t(|F_p| ≥ R') ≤ 2 e^{-sR' + s²/2} γ_{t,i}(128)`, `ν_i^t` the
curvature law of `D_i` tilted by `t (2 cos F_p)^{fold}`. -/
theorem diagTiltedTailWitness (s : ℝ) (hs : 0 ≤ s) (R' : ℝ) :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      (((chamberLaw (QuotientAddGroup.mk' (witnessTorus i)) pauli (fun _ ↦ 1) (1 / 2) 0
        (witnessBackground i) (2 * Real.pi)).map (fieldStrength _ (2 * Real.pi) 1)).tilted
          fun F ↦ t * torusFold ![0, 0, 1] (2 * ((32 : ℕ) : ℤ)) 2
            (fun F ↦ 2 * Real.cos (F witnessPlaquette)) F).real
        {F | R' ≤ |F ⟨QuotientAddGroup.mk' (witnessTorus i) witnessPlaquette.site,
          witnessPlaquette.dirs⟩|} ≤
        2 * Real.exp (-(s * R') + s ^ 2 / 2) *
          Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3 +
          ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ := diagAmplificationWitness_widths (R := 1 / 2)
    (by norm_num)
  have key := diag_tilted_tail (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h) (1 / 2)
    256 128 hdiv hL h16 hdvd h4'' h2k
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  exact hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 ![17 / 2, 1 / 2, 8] witnessPlaquette
    cellSet_witnessPlaquette_subset t ht _ _ hτ hbD s hs R'

open Classical in
/-- **The weak limits of the tilted laws at the witness data** (`exists_diag_tilted_laws`,
`diag_tilted_weakLimit` and `diag_limit_domination` instantiated, with the presentation and every
instance argument built in `exists_diag_tilted_laws`): at the data of `diagAmplificationWitness`
and every `t ≥ 0` there are laws `μ_i` that are, for all large `i`, the periodic extensions of the
tilted curvature laws `ν_i^t` of `D_i` (tilt `t (2 cos F_p)^{fold}`), a subsequence converging
weakly to a law `ν` carried by the closed fields `Ω`, and `∫ e^{s F_p} dν ≤ e^{s²/2 + 2t|O|₁128³}`
for every real `s` (eq:diag-limit-domination at the box `(17/2, 1/2, 8) + [-½, ½]³` of `p`). -/
theorem diagLimitDominationWitness (t : ℝ) (ht : 0 ≤ t) :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((2 ^ (i + 6) / 2 : ℕ) : ℤ)
            ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, 1] (2 * ((32 : ℕ) : ℤ))
            ![2 * ((2 ^ (i + 6) / 2 : ℕ) : ℤ), 2 * ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ),
              ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((2 ^ (i + 6) / 2 : ℕ) : ℤ)
            ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ)) (Fin 3) 1 →
              Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((2 ^ (i + 6) / 2 : ℕ) : ℤ)
            ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((2 ^ (i + 6) / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) =
              -bD y ∧
            bD (y + ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (μ i : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((2 ^ (i + 6) / 2 : ℕ) : ℤ)
              ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ) ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ))) pauli
                (fun _ ↦ 1) (1 / 2) 0 τ (2 * Real.pi)).map
                  (fieldStrength _ (2 * Real.pi) 1)).tilted fun F ↦ t * torusFold ![0, 0, 1]
                    (2 * ((32 : ℕ) : ℤ)) 2 (fun F ↦ 2 * Real.cos (F witnessPlaquette)) F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus
                    ((2 ^ (i + 6) / 2 : ℕ) : ℤ) ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ)
                      ((2 * (2 ^ (i + 6) / 2) : ℕ) : ℤ))) 2))) ∧
      ∃ (ν : MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
        (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (μ ∘ φ) Filter.atTop (nhds ν) ∧
        (∀ᵐ F ∂(ν : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)),
          coboundary (fun j ↦ Pi.single j 1) 2 F = 0) ∧
        ∀ s : ℝ, ∫⁻ F, ENNReal.ofReal (Real.exp (s * F witnessPlaquette))
            ∂(ν : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ENNReal.ofReal (Real.exp (s ^ 2 / 2 +
            2 * t * AddMonoidAlgebra.l1Norm witnessTilt * ((128 : ℕ) : ℝ) ^ 3)) := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ := diagAmplificationWitness_widths (R := 1 / 2)
    (by norm_num)
  have h8 : ∀ᶠ i in Filter.atTop, 8 ∣ 2 ^ (i + 6) :=
    (eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h
  have h4 : ∀ᶠ i in Filter.atTop, 4 * 32 ∣ 2 ^ (i + 6) :=
    (eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h
  have hsupp : ∀ β ∈ witnessTilt.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, 1] (2 * ((32 : ℕ) : ℤ)) 0 2 := fun β hβ c hc ↦ by
    rw [mem_support_witnessTilt hβ hc]
    exact witnessPlaquette_mem_frameCell
  have hOsupp : ∀ β ∈ witnessTilt.coeff.support, ∀ c ∈ β.support,
      cellSet c ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2) := fun β hβ c hc ↦ by
    rw [mem_support_witnessTilt hβ hc]
    exact cellSet_witnessPlaquette_subset
  obtain ⟨μ, hμ⟩ := exists_diag_tilted_laws (n := fun i ↦ 2 ^ (i + 6)) tendsto_two_pow_add_six
    (h := 32) (by norm_num) h4 ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt (r := 2 * Real.pi)
    (by positivity) (w := fun _ ↦ 1) (fun _ ↦ one_pos) (ρ := 1 / 2) (by norm_num [abs_of_pos])
    0 t
  obtain ⟨⟨ν, φ, hφ, hlim⟩, hC⟩ := diag_tilted_weakLimit (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six h8 infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num)
    ⟨16, rfl⟩ h4 ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt hsupp (1 / 2) ![17 / 2, 1 / 2, 8]
    hOsupp (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 t ht μ hμ
  have hLle : Filter.map φ Filter.atTop ≤ Filter.atTop := hφ.tendsto_atTop
  have hlim' : Filter.Tendsto μ (Filter.map φ Filter.atTop) (nhds ν) :=
    Filter.tendsto_map'_iff.2 hlim
  refine ⟨μ, hμ, ν, φ, hφ, hlim, hC ν _ hLle hlim', fun s ↦ ?_⟩
  have hp : ∀ σ ∈ ({witnessPlaquette} : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
      cellSet σ ⊆ cube ![17 / 2, 1 / 2, 8] (1 / 2) := fun σ hσ ↦ by
    rw [Finset.mem_singleton.1 hσ]
    exact cellSet_witnessPlaquette_subset
  have key := diag_limit_domination (n := fun i ↦ 2 ^ (i + 6)) (h := 32) tendsto_two_pow_add_six
    h8 infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩ h4 (1 / 2) 256 128
    hdiv hL h16 hdvd h4'' h2k ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt hsupp (1 / 2) ![17 / 2, 1 / 2, 8]
    hOsupp (by norm_num) (2 * Real.pi) (by positivity) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 t ht μ hμ ν (Filter.map φ Filter.atTop) hLle hlim'
    ![17 / 2, 1 / 2, 8] {witnessPlaquette} hp (fun _ ↦ s)
  simpa only [Finset.sum_singleton] using key

open Classical in
open scoped ComplexConjugate in
/-- **eq:diag-near-hermitian at the witness data** (`diag_near_hermitian` instantiated, with the
presentation and every instance argument built here): at the data of
`diagAmplificationWitness_weyl` (charge `q = 1`, the crossing sites `(0, 0; 1)`, `(0, e₀; 1)`, the
link `S` joining them, its cube `B♯`), for the electric heat operator `X = e^{-|E_S|²} ∈ 𝔚(S, Λ)`,
all large `i` and every `t ≥ 0`, the insertion functional `o_i^t(Y) = μ_i^t(G_Y)`
(`weylInsertion` at the heat parameter `1/4`) has
`|o_i^t(X^*) - \overline{o_i^t(X)}| ≤ 4√(γ² - 1)‖X‖`, `γ = γ_{t,i}(128)`. -/
theorem diagNearHermitianWitness :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 4) (star witnessHeat)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) -
        conj (chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 4) witnessHeat) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1))‖ ≤
        4 * √(Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt *
          ((128 : ℕ) : ℝ) ^ 3 + ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) ^ 2 - 1) * ‖witnessHeat‖ := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have key := diag_near_hermitian (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  have hJ : Function.Injective fun j : Fin 2 ↦ (witnessSites j, (1 : SignedPerm (Fin 3))) :=
    fun a b hab ↦ by
      have h0 := congrArg Prod.fst hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h0 hne
      · exact absurd h0.symm hne
      · rfl
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩
    ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 0 witnessSites (fun _ ↦ 1)
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a b _ ↦ Subsingleton.elim a b) hJ (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, by simp [witnessSites]⟩⟩) rfl
    1 1 (by simp) (fun v ↦ by simp) t ht _ _ hτ hbD witnessHeat
    (fourierMultiplier_heatSymbol_mem_localWeylAlgebra _ _ _ zero_le_one)


open Classical in
open scoped ComplexConjugate in
/-- **The reduction of eq:diag-two-layer-finite-error at the witness data**
(`diag_two_layer_finite_error_weylInsertion` instantiated; the presentation and every instance
argument are built here): at the data of `diagNearHermitianWitness`, with
`X = e^{-|E_S|²}` and `Z = e^{-|E_S|²} (1 - n₀)` (`witnessHeat`, `witnessHeatVacancy`), all
large `i` and every `t ≥ 0`, `|μ_i^t(G_{X^*} + G'_{Z^*}) - \overline{μ_i^t(G_X + G'_Z)}| ≤
4√(γ² - 1)‖X‖ + 2 · 2^{|S|/2} γ ‖Z‖`, `|S| = 1`, `γ = γ_{t,i}(128)`. -/
theorem diagTwoLayerFiniteErrorWitness :
    ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 4) (star witnessHeat) + weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 8) (star witnessHeatVacancy)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) -
        conj (chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 4) witnessHeat + weylInsertion (fun _ ↦ 1) (1 / 2)
                1 0 witnessSites (fun _ ↦ 1) (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                (1 / 8) witnessHeatVacancy) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1))‖ ≤
        4 * √(Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt *
          ((128 : ℕ) : ℝ) ^ 3 + ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
            (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
            cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
              ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) ^ 2 - 1) * ‖witnessHeat‖ +
          2 * (2 : ℝ) ^ ((Fintype.card (Fin 1) : ℝ) / 2) *
            Real.exp (2 * t * AddMonoidAlgebra.l1Norm witnessTilt *
              ((128 : ℕ) : ℝ) ^ 3 + ((32 : ℕ) : ℝ) ^ 3 / 2 * ((128 : ℕ) : ℝ) ^ 3 *
                (cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
                  ![2 ^ (i + 6) / 2, 2 * 2 ^ (i + 6), 2 ^ (i + 6)] -
                cubicPressure pauli (fun _ ↦ 1) (1 / 2) 0 (2 * Real.pi)
                  ![2 ^ (i + 6), 2 ^ (i + 6), 2 ^ (i + 6)])) * ‖witnessHeatVacancy‖ := by
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have key := diag_two_layer_finite_error_weylInsertion (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  have hJ : Function.Injective fun j : Fin 2 ↦ (witnessSites j, (1 : SignedPerm (Fin 3))) :=
    fun a b hab ↦ by
      have h0 := congrArg Prod.fst hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h0 hne
      · exact absurd h0.symm hne
      · rfl
  filter_upwards [key] with i hi
  intro t ht
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using hi (2 ^ (i + 5)) (by ring) ![0, 0, 1] ⟨0, rfl⟩
    ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 0 witnessSites (fun _ ↦ 1)
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a b _ ↦ Subsingleton.elim a b) hJ (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, by simp [witnessSites]⟩⟩) rfl
    1 1 (by simp) (fun v ↦ by simp) t ht _ _ hτ hbD witnessHeat
    (fourierMultiplier_heatSymbol_mem_localWeylAlgebra _ _ _ zero_le_one) witnessHeatVacancy
    witnessHeatVacancy_mem_localWeylAlgebra

open Classical in
open scoped ComplexConjugate in
/-- **The reduction of prop:diag-two-layer-principle at the witness data**
(`diag_two_layer_principle_kernel` instantiated; every presentation and instance argument is
built here): at the data of `diagTwoLayerFiniteErrorWitness`, `δ₀ = δ₁ = 0` and the Fock matrix
`Υ = 1 - n₀` (`witnessVacancyWeight`, diagonal, so of grade `0`), `Y = G[k^0]` with
`k^0(A', A) = ∏ g₁(A' - A) (1 - n₀)`: for every `η > 0` there is `t₁ > 0` such that
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i` and all `t ∈ [0, t₁)`. -/
theorem diagTwoLayerPrincipleWitness :
    ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i))
                (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                (by simp [dotProduct, Pi.single_apply]) (2 * 0 + 1))
                (fromBlocks (pauli 0) 0 0 (-pauli 0)) (coverLatticeInsKernel
                (fun j ↦ (Fin.cons 0 (witnessSites j), 1)) (fun _ ↦ Fin.last 3)
                hadamardUnitaryDouble
                (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                (fun _ ↦ 1) (1 / 2) 1 0 (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                witnessSites (fun B' B : Fin 1 → ℝ ↦ (Complex.exp
                  ((inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 B') : ℂ) * Complex.I +
                    (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                  ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                  @ExteriorAlgebra.fockWeight ℂ (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
                    (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance) _
                    witnessVacancyWeight))) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) -
        conj (chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i)) (coverLatticeInsKernel
                (fun j ↦ (Fin.cons 0 (witnessSites j), 1)) (fun _ ↦ Fin.last 3)
                hadamardUnitaryDouble
                (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                (fun _ ↦ 1) (1 / 2) 1 0 (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2)))
                witnessSites (fun B' B : Fin 1 → ℝ ↦ (Complex.exp
                  ((inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 B') : ℂ) * Complex.I +
                    (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                  ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                  @ExteriorAlgebra.fockWeight ℂ (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2))
                    (@LinearOrder.toDecidableEq (Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance) _
                    witnessVacancyWeight)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1))‖ ≤ η := by
  intro η hη
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  have hJ : Function.Injective fun j : Fin 2 ↦ (witnessSites j, (1 : SignedPerm (Fin 3))) :=
    fun a b hab ↦ by
      have h0 := congrArg Prod.fst hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h0 hne
      · exact absurd h0.symm hne
      · rfl
  have hΥ : witnessVacancy ∈ gaugeGrading (fockGauge 1
      (fun m : Fin 2 × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (witnessSites m.1))
      ExteriorAlgebra.modeCharge) (linkCoboundary 0
        (fun _ : Fin 1 ↦ linkEquiv ((0 : Fin 2 → ℤ), (0 : Fin 2)))).toAddMonoidHom
      ((0 : EuclideanSpace ℝ (Fin 1)) + 0) := by
    rw [add_zero]
    exact toEuclideanCLM_diagonal_mem_gaugeGrading _
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle_kernel (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
    ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 0 witnessSites (fun _ ↦ 1)
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a b _ ↦ Subsingleton.elim a b) hJ (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, by simp [witnessSites]⟩⟩) rfl
    1 1 (by simp) (fun v ↦ by simp) 0 0 _ hΥ η hη
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key] with i hi
  intro t ht ht'
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using
    hi (2 ^ (i + 5)) (by ring) t ht ht' _ _ hτ hbD

section TwoLayerMonomial

attribute [local instance] twoLayerWitnessSiteOrder

open Classical in
open scoped ComplexConjugate in
/-- **The reduction of prop:diag-two-layer-principle at a two-layer monomial, at the witness data**
(`diag_two_layer_principle_monomial` instantiated; every hypothesis is discharged here): at the
data of `diagTwoLayerPrincipleWitness` (two crossing bonds over `(0, 0)` and `(0, e₀)` at
`t₀ = 0`, the spatial link `(0, 0) → (0, e₀)`), the gauge invariant hopping monomial
`Y = e^{i Â(b)} ψ̄(x) ψ(x')` across the crossing bond `x = (0, 0; 1) → x'`, `b` the temporal link
over `(0, 0)` (`twoLayerWitnessMonomial`, `δ₀ = δ₁ = 0`, `δ_⊥ = 1_0`): its fields lie at the ends
of the bonds, `d_s*(δ₀ + δ₁) = q 𝔮(Ψ)` (both sides vanish) and `d_s*δ₀ - δ_⊥ = q 𝔮₋` (both sides
are `-a(0)`); for every `η > 0` there is `t₁ > 0` such that
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i` and all `t ∈ [0, t₁)`. -/
theorem diagTwoLayerMonomialWitness :
    ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i))
                (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                (by simp [dotProduct, Pi.single_apply]) (2 * 0 + 1))
                (fromBlocks (pauli 0) 0 0 (-pauli 0))
                (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ Complex.exp
                  (((inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ ↦
                      Â (linkEquiv (Fin.cons ((0 : ℤ) + 1) (0 : Fin 2 → ℤ), (0 : Fin 2).succ))) +
                    inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ ↦
                      Â (linkEquiv (Fin.cons (0 : ℤ) (0 : Fin 2 → ℤ), (0 : Fin 2).succ))) +
                    pairing (Finsupp.single (0 : Fin 2 → ℤ) 1)
                      (fun y ↦ Â (linkEquiv (Fin.cons (0 : ℤ) y, 0))) : ℝ) : ℂ) * Complex.I) •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                    (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
                      twoLayerWitnessMonomial)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) -
        conj (chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i))
                (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ Complex.exp
                  (((inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ ↦
                      Â (linkEquiv (Fin.cons ((0 : ℤ) + 1) (0 : Fin 2 → ℤ), (0 : Fin 2).succ))) +
                    inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ ↦
                      Â (linkEquiv (Fin.cons (0 : ℤ) (0 : Fin 2 → ℤ), (0 : Fin 2).succ))) +
                    pairing (Finsupp.single (0 : Fin 2 → ℤ) 1)
                      (fun y ↦ Â (linkEquiv (Fin.cons (0 : ℤ) y, 0))) : ℝ) : ℂ) * Complex.I) •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                    (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
                      twoLayerWitnessMonomial) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1))‖ ≤ η := by
  intro η hη
  obtain ⟨hdiv, hL, h16, hdvd, h4'', h2k⟩ :=
    diagAmplificationWitness_widths insBoxSharpRadius_witnessSites_le
  have hne : witnessSites 0 ≠ witnessSites 1 := fun h ↦ by
    have := congrFun h 0
    simp [witnessSites] at this
  have hJ : Function.Injective fun j : Fin 2 ↦ (witnessSites j, (1 : SignedPerm (Fin 3))) :=
    fun a b hab ↦ by
      have h0 := congrArg Prod.fst hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h0 hne
      · exact absurd h0.symm hne
      · rfl
  have hx' : (chamberNeighbor (AddMonoidHom.id _) ((Fin.cons 0 0 : Fin 3 → ℤ),
      (1 : SignedPerm (Fin 3))) (Fin.last 3)).1 = Fin.cons (0 + 1) 0 :=
    chamberNeighbor_last_fst_cons 0 0 rfl rfl
  have hne' : toLex ((((Fin.cons 0 0 : Fin 3 → ℤ), (1 : SignedPerm (Fin 3))),
      (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (1 : Fin 2)) ∉
      ({toLex ((chamberNeighbor (AddMonoidHom.id _) ((Fin.cons 0 0 : Fin 3 → ℤ),
        (1 : SignedPerm (Fin 3))) (Fin.last 3), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (0 : Fin 2))} :
          Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))) := by
    rw [Finset.mem_singleton]
    intro h
    have := congrArg (fun g : CoverGen 2 (Fin 2 ⊕ Fin 2) ↦ (ofLex g).2) h
    simp at this
  have hΨs : ∀ g ∈ twoLayerWitnessMonomial, ∃ (j : Fin 2) (α : Fin 2 ⊕ Fin 2) (e : Fin 2),
      g = toLex ((((Fin.cons (0 : ℤ) (witnessSites j) : Fin 3 → ℤ), (1 : SignedPerm (Fin 3))),
        α), e) ∨
      g = toLex ((chamberNeighbor (AddMonoidHom.id _) ((Fin.cons (0 : ℤ) (witnessSites j) :
        Fin 3 → ℤ), (1 : SignedPerm (Fin 3))) (Fin.last 3), α), e) := fun g hg ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨0, Sum.inl 0, 1, Or.inl (by simp [witnessSites])⟩
    · exact ⟨0, Sum.inl 0, 0, Or.inr (by simp [witnessSites])⟩
  have hδ : ∀ a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
      inner ℝ ((0 : EuclideanSpace ℝ (Fin 1)) + 0)
        (linkCoboundary 0 (fun _ : Fin 1 ↦ linkEquiv ((0 : Fin 2 → ℤ), (0 : Fin 2))) a) =
        1 * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v))))
          twoLayerWitnessMonomial := fun a ↦ by
    rw [chargePairing, Finset.sum_insert hne', Finset.sum_singleton]
    simp only [ofLex_toLex, Equiv.symm_apply_apply, hx', Fin.tail_cons]
    simp
  have hgauss : ∀ a : (Fin 2 → ℤ) → ℝ, inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (linkGradient (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) a)) -
      pairing (Finsupp.single 0 1) a = 1 * chargePairing (fun v ↦ if (vertexEquiv.symm v) 0 = 0 then
        a (Fin.tail (vertexEquiv.symm v)) else 0) twoLayerWitnessMonomial := fun a ↦ by
    rw [chargePairing, Finset.sum_insert hne', Finset.sum_singleton]
    simp only [ofLex_toLex, Equiv.symm_apply_apply, hx', Fin.tail_cons, Fin.cons_zero]
    simp [pairing]
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle_monomial (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    (insBoxSharpRadius (0 : ℤ) witnessSites) (Fin 2) (Fin 1) 256 128 hdiv hL h16 hdvd h4'' h2k
    ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 0 witnessSites (fun _ ↦ 1)
    (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (0 : Fin 2))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a b _ ↦ Subsingleton.elim a b) hJ (fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, by simp [witnessSites]⟩⟩) rfl
    1 1 (by simp) (fun v ↦ by simp) 0 0 (Finsupp.single 0 1) twoLayerWitnessMonomial hΨs hδ hgauss
    η hη
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key] with i hi
  intro t ht ht'
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  simpa only [obsIsometry_inr_one_one] using
    hi (2 ^ (i + 5)) (by ring) t ht ht' _ _ hτ hbD

/-- **The witness chamber label** `r = (0 2)` without signs: `r e₀ = e₂`, so the type-3 bond at
`(0; r)` crosses the coordinate link plane `x₂ = ½`. -/
abbrev twoLayerWitnessLabel : SignedPerm (Fin 3) :=
  SemidirectProduct.inr (Equiv.swap 0 2)

/-- The witness monomial `ψ̄(x) ψ(x')` at the bond `x = (0; r) → x'` of type `3` crossing the
coordinate link plane `x₂ = ½` (`r = twoLayerWitnessLabel`). -/
abbrev twoLayerWitnessMonomialSpatial : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)) :=
  {toLex ((((0 : Fin 3 → ℤ), twoLayerWitnessLabel), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (1 : Fin 2)),
    toLex ((chamberNeighbor (AddMonoidHom.id _) ((0 : Fin 3 → ℤ), twoLayerWitnessLabel)
      (Fin.last 3), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (0 : Fin 2))}

/-- **The upper end of the spatial witness bond** lies over `e₂` (`chamberNeighbor_last_fst`:
`r = (0 2)` sends `e₀` to `e₂`). -/
theorem chamberNeighbor_twoLayerWitnessLabel_fst :
    (chamberNeighbor (AddMonoidHom.id _) ((0 : Fin 3 → ℤ), twoLayerWitnessLabel)
      (Fin.last 3)).1 = Pi.single 2 1 := by
  rw [chamberNeighbor_last_fst]
  simp [twoLayerWitnessLabel]

/-- **The gauge invariance of the spatial witness monomial**: `d*1_b = 𝔮(ψ̄(x) ψ(x'))` for
`b = (0; e₂)` (both pair a gauge `λ` to `λ(e₂) - λ(0)`). -/
theorem pairing_coboundary_twoLayerWitnessSpatial (l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ) :
    pairing (Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ))
      (coboundary (fun i ↦ Pi.single i 1) 0 l) =
      1 * chargePairing l twoLayerWitnessMonomialSpatial := by
  have hne' : toLex ((((0 : Fin 3 → ℤ), twoLayerWitnessLabel), (Sum.inl 0 : Fin 2 ⊕ Fin 2)),
      (1 : Fin 2)) ∉ ({toLex ((chamberNeighbor (AddMonoidHom.id _) ((0 : Fin 3 → ℤ),
        twoLayerWitnessLabel) (Fin.last 3), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (0 : Fin 2))} :
          Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))) := by
    rw [Finset.mem_singleton]
    intro h
    have := congrArg (fun g : CoverGen 2 (Fin 2 ⊕ Fin 2) ↦ (ofLex g).2) h
    simp at this
  rw [pairing_single, coboundary_zero_apply, zero_add, chargePairing, Finset.sum_insert hne',
    Finset.sum_singleton]
  simp only [ofLex_toLex, chamberNeighbor_twoLayerWitnessLabel_fst]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
  ring

open Classical in
open scoped ComplexConjugate in
/-- **[QED3, prop:diag-two-layer-principle] at the witness data, at a spatial coordinate link
plane** (`diag_two_layer_principle` instantiated at `ν = 2`; every hypothesis is discharged here):
at the data of `diagTwoLayerPrincipleWitness` and the coordinate link plane `x₂ = ½`, the one-term
polynomial `Y = e^{i⟨1_b, Â⟩} ψ̄(x) ψ(x') ∈ 𝒫₁(x₂ = ½)`, `b` the link `(0; e₂)` from the origin and
`x = (0; r) → x'` the crossing bond of the label `r = (0 2)` (`r e₀ = e₂`, no signs):
`d*1_b = 𝔮(Ψ)` (both pair a gauge `λ` to `λ(e₂) - λ(0)`), `b` joins the planes `x₂ = 0` and
`x₂ = 1`, and the fields lie at the two ends of the crossing bond. For every `η > 0` there is
`t₁ > 0` such that `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i` and all
`t ∈ [0, t₁)`, `Θ_c` the Grassmann reflection in `x₂ = ½` (`γ₂`): the coordinate transport of the
time-direction principle (a permutation `π`, `π e₀ = e₂`, with a spin intertwiner) at `D_i`. -/
theorem diagTwoLayerPolynomialWitness :
    ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      ‖chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i))
                (obsReflect (mirrorReflection (Pi.single (2 : Fin 3) 1)
                (by simp [dotProduct, Pi.single_apply]) (2 * 0 + 1))
                (fromBlocks (pauli 2) 0 0 (-pauli 2))
                (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
                  ∑ _ ∈ (Finset.univ : Finset Unit), (1 : ℂ) • (RandomField.char
                    (Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ)) Â •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                    (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
                      twoLayerWitnessMonomialSpatial))) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1) -
        conj (chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            coverTwist (QuotientAddGroup.mk' (witnessTorus i)) (witnessTrivialization i)
              (liftRead (QuotientAddGroup.mk' (witnessTorus i))
                (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
                  ∑ _ ∈ (Finset.univ : Finset Unit), (1 : ℂ) • (RandomField.char
                    (Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ)) Â •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                    (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
                      twoLayerWitnessMonomialSpatial)) c)) /
        chamberFunctional (QuotientAddGroup.mk' (witnessTorus i))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (fun _ ↦ 1) (1 / 2) 0
          (witnessBackground i) (2 * Real.pi)
          (fun c ↦ NormedSpace.exp ((t : ℂ) •
            AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame ![0, 0, 1]
              (2 * ((32 : ℕ) : ℤ)) ![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
                ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] 2 witnessTilt)) (fieldStrength _ (2 * Real.pi) 1 c) •
            1))‖ ≤ η := by
  intro η hη
  have hgi : ∀ a ∈ (Finset.univ : Finset Unit), ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        1 * chargePairing l twoLayerWitnessMonomialSpatial :=
    fun _ _ l ↦ pairing_coboundary_twoLayerWitnessSpatial l
  have hsupp : ∀ a ∈ (Finset.univ : Finset Unit), ∀ b ∈ (Finsupp.single (linkEquiv
      ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ)).support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3),
        b = linkEquiv (x, μ) ∧ ((x 2 = 0 ∨ x 2 = 0 + 1) ∧ μ ≠ 2 ∨ x 2 = 0 ∧ μ = 2) :=
    fun _ _ b hb ↦ by
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hb
      exact ⟨0, 2, hb, Or.inr ⟨rfl, rfl⟩⟩
  have hΨ : ∀ a ∈ (Finset.univ : Finset Unit), ∀ g ∈ twoLayerWitnessMonomialSpatial,
      ∃ (x : Fin 3 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) (e : Fin 2),
        x 2 = 0 ∧ r.left 2 = 1 ∧ r.right 0 = 2 ∧ (g = toLex (((x, r), α), e) ∨
          g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last 3), α), e)) :=
    fun _ _ g hg ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨0, twoLayerWitnessLabel, Sum.inl 0, 1, rfl, rfl, Equiv.swap_apply_left 0 2,
          Or.inl rfl⟩
      · exact ⟨0, twoLayerWitnessLabel, Sum.inl 0, 0, rfl, rfl, Equiv.swap_apply_left 0 2,
          Or.inr rfl⟩
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle (n := fun i ↦ 2 ^ (i + 6)) (h := 32)
    tendsto_two_pow_add_six
    ((eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    infinite_setOf_eventually_dvd_two_pow_add_six (by norm_num) ⟨16, rfl⟩
    ((eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h)
    ![0, 0, 1] ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ witnessTilt
    (fun F ↦ 2 * Real.cos (F witnessPlaquette)) lift_witnessTilt
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact witnessPlaquette_mem_frameCell)
    (1 / 2) ![17 / 2, 1 / 2, 8]
    (fun β hβ c hc ↦ by rw [mem_support_witnessTilt hβ hc]; exact cellSet_witnessPlaquette_subset)
    (by norm_num) 1 one_pos (2 * Real.pi) (mul_one _) (fun _ ↦ 1) (fun _ ↦ one_pos) (1 / 2)
    (by norm_num [abs_of_pos]) 0 2 0 (Finset.univ : Finset Unit) (fun _ ↦ 1)
    (fun _ ↦ Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) 1)
    (fun _ ↦ twoLayerWitnessMonomialSpatial) hgi hsupp hΨ η hη
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key] with i hi
  intro t ht ht'
  obtain ⟨hτ, hbD⟩ := witness_presentation i
  exact hi (2 ^ (i + 5)) (by ring) t ht ht' _ _ hτ hbD

/-- **The filling of an exponent at the witness data** (`exists_chargePairing_filling_of_box`
instantiated, QED3.tex 31a47c5:3731–3754; every hypothesis is discharged here): the exponent
`1_b`, `b = (0; e₂)`, of the spatial witness monomial `ψ̄(x) ψ(x')` (`d*1_b = 𝔮`,
`pairing_coboundary_twoLayerWitnessSpatial`), in the box `[0, e₂]` containing `b` and the sites
`0`, `e₂` of the fields, is `d*β + j` with an integer chain `j` on the links of the box carrying
the charge and a real chain `β` on the plaquettes of the box. -/
theorem twoLayerFillingWitness :
    ∃ (j : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℤ) (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ),
      (∀ c ∈ j.support, ∀ i, (0 : Fin 3 → ℤ) i ≤ c.site i ∧
        c.site i + (if i ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) ≤
          (Pi.single 2 1 : Fin 3 → ℤ) i) ∧
      (∀ σ ∈ β.support, ∀ i, (0 : Fin 3 → ℤ) i ≤ σ.site i ∧
        σ.site i + (if i ∈ (σ.dirs : Finset (Fin 3)) then 1 else 0) ≤
          (Pi.single 2 1 : Fin 3 → ℤ) i) ∧
      (∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          chargePairing l twoLayerWitnessMonomialSpatial) ∧
      ∀ A : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ,
        pairing (Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3))) (1 : ℝ)) A =
          pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) +
            1 * pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) A := by
  refine exists_chargePairing_filling_of_box 0 (Pi.single 2 1) one_ne_zero
    pairing_coboundary_twoLayerWitnessSpatial (fun c hc ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc
    subst hc
    intro i
    fin_cases i <;> simp [linkEquiv_apply]
  · rw [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;>
      simp only [ofLex_toLex, chamberNeighbor_twoLayerWitnessLabel_fst] <;> intro i <;>
        fin_cases i <;> simp

/-- **The hypotheses of `diag_polynomial_normalForm` hold jointly** (DiagonalPolynomialNormalForm,
eq:diag-polynomial-normal-form at `D_i`, QED3.tex 31a47c5:3720–3754): at `w = 1`, `ρ = ½`, `q = 1`,
`r = 2π` and the one-term polynomial `P = e^{i⟨1_b, Â⟩} ψ̄(x) ψ(x')` (`b = (0; e₂)`, the spatial
witness monomial), the weights are nonzero, `ρ² ≠ 1`, `q > 0`, `r q = 2π` and `P ∈ 𝒫`:
`d*1_b = q 𝔮(ψ̄(x) ψ(x'))` (`pairing_coboundary_twoLayerWitnessSpatial`). -/
theorem polynomialNormalFormWitness :
    (∀ i : Fin 4, (fun _ ↦ (1 : ℝ)) i ≠ 0) ∧ (1 / 2 : ℝ) ^ 2 ≠ 1 ∧ (0 : ℝ) < 1 ∧
      2 * Real.pi * 1 = 2 * Real.pi ∧
      ∀ u ∈ ({()} : Finset Unit), ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
        pairing ((fun _ : Unit ↦ Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3)))
          (1 : ℝ)) u) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          1 * chargePairing l ((fun _ : Unit ↦ twoLayerWitnessMonomialSpatial) u) :=
  ⟨fun _ ↦ one_ne_zero, by norm_num, one_pos, mul_one _,
    fun _ _ l ↦ pairing_coboundary_twoLayerWitnessSpatial l⟩

/-- **The hypotheses of `diag_polynomial_apriori` hold jointly** (DiagonalPolynomialNormalForm,
eq:diag-polynomial-apriori, QED3.tex 31a47c5:3756–3768): the side sequence `nᵢ = 2^{i+6}` (`→ ∞`,
`8 ∣ nᵢ`, `𝒟` infinite), the fine width `h = 32` (even, `4h ∣ nᵢ` eventually; the standing data
of `diagAmplificationWitness`), `q = 1`, `r = 2π`, `w = 1`, `|½| < 1`, and the one-term
polynomial `P = e^{i⟨1_b, Â⟩} ψ̄(x) ψ(x') ∈ 𝒫` of `polynomialNormalFormWitness`. -/
theorem polynomialAprioriWitness :
    Filter.Tendsto (fun i : ℕ ↦ 2 ^ (i + 6)) Filter.atTop Filter.atTop ∧
      (∀ᶠ i in Filter.atTop, 8 ∣ 2 ^ (i + 6)) ∧
      {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ 2 ^ (i + 6)}.Infinite ∧ 0 < 32 ∧ Even 32 ∧
      (∀ᶠ i in Filter.atTop, 4 * 32 ∣ 2 ^ (i + 6)) ∧ (0 : ℝ) < 1 ∧
      2 * Real.pi * 1 = 2 * Real.pi ∧ (∀ i : Fin 4, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) i) ∧
      |(1 / 2 : ℝ)| < 1 ∧
      ∀ u ∈ ({()} : Finset Unit), ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
        pairing ((fun _ : Unit ↦ Finsupp.single (linkEquiv ((0 : Fin 3 → ℤ), (2 : Fin 3)))
          (1 : ℝ)) u) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          1 * chargePairing l ((fun _ : Unit ↦ twoLayerWitnessMonomialSpatial) u) :=
  ⟨tendsto_two_pow_add_six,
    (eventually_pow_dvd_two_pow_add_six 3).mono fun _ h ↦ by norm_num at h ⊢; exact h,
    infinite_setOf_eventually_dvd_two_pow_add_six, by norm_num, ⟨16, rfl⟩,
    (eventually_pow_dvd_two_pow_add_six 7).mono fun _ h ↦ by norm_num at h ⊢; exact h,
    one_pos, mul_one _, fun _ ↦ one_pos, by norm_num [abs_of_pos],
    polynomialNormalFormWitness.2.2.2.2⟩

end TwoLayerMonomial

end AbelianGauge
